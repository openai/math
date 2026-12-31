module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Palette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.FormSliceMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Old decks: Crew

Part of P1 realization:F:comparison.

Locally pack palette legs after shifting them.

Input direction: each incoming leg is integral from its shifted
lattice. Put them all in one port (the ship) via direct sum. We
get an arrow into the claimed printed form. It is an epi because
of the mapping property in Print. Output direction is dual
(saturated mono). If the rank sum condition (`Trust`) is met,
this port already *is* the crate up to iso.

Keep track of the inclusions/projections for pricing (`Crew`).
-/

@[expose] public section

noncomputable section

/-! ## Merging the shifted palette -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

variable {R : Arith}

/-- Form of a bundle, on the generic fiber as given by the generic functor. -/
abbrev sheet (A : R.B) : Form (R.gen A) := Bundle.form A

lemma sheet_iff (A D : R.B) (g : Mor (R.gen A) (R.gen D)) :
    (sheet A).Integral (sheet D) g ↔ ∃ f, R.gen.map f = g :=
  Bundle.integral_form A D g

lemma sheet_gen {A D : R.B} (f : Mor A D) :
    (sheet A).Integral (sheet D) (R.gen.map f) :=
  (sheet_iff ..).mpr ⟨f, rfl⟩

section
variable {A D : R.B} {f : Mor A D}

private lemma iso (e : (R.gen.map f).IsIso)
    (h : (sheet D).Integral (sheet A) e.iso.inv) :
    f.IsIso := by
  obtain ⟨g, hg⟩ := (sheet_iff ..).mp h
  refine ⟨g, R.faithful_gen ?_, R.faithful_gen ?_⟩ <;>
    rw [AF.map_seq, AF.map_aid, hg]
  · exact e.iso.hom_inv
  · exact e.iso.inv_hom

private lemma isoQ (h : (sheet A).IsQuot (R.gen.map f) (sheet D))
    (r : Bundle.rank A = Bundle.rank D) : f.IsIso := by
  have e : (R.gen.map f).IsIso := by
    refine Mor.Monic.isIso ?_ h.epic
    exact Measured.faithful.monic_of_rk (((len R.G).rk_epic h.epic).trans r.symm)
  refine iso e ((h.test _ _).mpr ?_)
  have x : R.gen.map f ≫ₐ e.iso.inv = aid _ := e.iso.hom_inv
  rw [x]; exact Form.integral_aid _

private lemma isoS (h : (sheet D).IsSub (R.gen.map f) (sheet A))
    (r : Bundle.rank D = Bundle.rank A) : f.IsIso := by
  have e : (R.gen.map f).IsIso := by
    refine h.monic.isIso ?_
    exact Measured.faithful.epic_of_rk (((len R.G).rk_monic h.monic).trans r.symm)
  refine iso e ((h.test _ _).mpr ?_)
  have x : e.iso.inv ≫ₐ R.gen.map f = aid _ := e.iso.inv_hom
  rw [x]; exact Form.integral_aid _
end

section
variable {I : Type} [Finite I] (D : I → R.B) (X : R.B)

private lemma desc (f : ∀ i, Mor (R.gen (D i)) (R.gen X))
    (joint : ∀ {Y : R.G} (g : Mor (R.gen X) Y), (∀ i, f i ≫ₐ g = 0) → g = 0)
    (test : ∀ {Y : R.G} (N : Form Y) (g : Mor (R.gen X) Y),
      (sheet X).Integral N g ↔ ∀ i, (sheet (D i)).Integral N (f i ≫ₐ g)) :
    ∃ a : Mor (bipro D) X,
      (sheet (bipro D)).IsQuot (R.gen.map a) (sheet X) ∧
      ∀ i, R.gen.map (bipro.incl D i ≫ₐ a) = f i := by
  have ex (i) := (test _ _).mp (Form.integral_aid _) i
  simp only [Mor.seq_aid, sheet_iff] at ex
  choose k hk using ex
  let a := bipro.desc k
  have e (i) : R.gen.map (bipro.incl D i ≫ₐ a) = f i := by rw [bipro.incl_desc, hk]
  refine ⟨a, ⟨?_, ?_⟩, e⟩
  · refine Mor.epic_of_cancel (fun g h gh => sub_eq_zero.mp (joint _ (fun i => ?_)))
    rw [← e, AF.map_seq, Mor.seq_assoc, Mor.seq_sub, gh, sub_self, Mor.seq_zero]
  · intro Y N g
    refine ⟨fun h => (sheet_gen a).seq h, fun h => (test N g).mpr (fun i => ?_)⟩
    rw [← e, AF.map_seq, Mor.seq_assoc]
    exact (sheet_gen _).seq h

private lemma lift (f : ∀ i, Mor (R.gen X) (R.gen (D i)))
    (joint : ∀ {Y : R.G} (g : Mor Y (R.gen X)), (∀ i, g ≫ₐ f i = 0) → g = 0)
    (test : ∀ {Y : R.G} (N : Form Y) (g : Mor Y (R.gen X)),
      N.Integral (sheet X) g ↔ ∀ i, N.Integral (sheet (D i)) (g ≫ₐ f i)) :
    ∃ a : Mor X (bipro D),
      (sheet (bipro D)).IsSub (R.gen.map a) (sheet X) ∧
      ∀ i, R.gen.map (a ≫ₐ bipro.proj D i) = f i := by
  have ex (i) := (test _ _).mp (Form.integral_aid _) i
  simp only [Mor.aid_seq, sheet_iff] at ex
  choose k hk using ex
  let a := bipro.lift k
  have e (i) : R.gen.map (a ≫ₐ bipro.proj D i) = f i := by rw [bipro.lift_proj, hk]
  refine ⟨a, ⟨?_, ?_⟩, e⟩
  · refine Mor.monic_of_cancel (fun g h gh => sub_eq_zero.mp (joint _ (fun i => ?_)))
    rw [← e, AF.map_seq, ← Mor.seq_assoc, Mor.sub_seq, gh, sub_self, Mor.zero_seq]
  · intro Y N g
    refine ⟨fun h => h.seq (sheet_gen a), fun h => (test N g).mpr (fun i => ?_)⟩
    rw [← e, AF.map_seq, ← Mor.seq_assoc]
    exact h.seq (sheet_gen _)
end

variable {A : R.Bundle} {v : R.Place} {x : v.Lat A} {z : ℝ}

theorem Inks.Print.pack {d : Inks A} (h : d.Print z x) :
    ∃ a : Mor (bipro (d.moved v z)) x.form.rep.inB,
      (R.obj.map a).Epic ∧
      (d.Trust A → a.IsIso) ∧
      ∀ i, R.gen.map (bipro.incl (d.moved v z) i ≫ₐ a) = R.gen.map (d.leg i) := by
  obtain ⟨a, p, e⟩ := desc (d.moved v z) x.form.rep.inB
    (fun i => let u := R.gen.map (d.leg i); u) h.joint (by
      intro Y N g
      have t := h.test N g
      simp only [Bundle.shift_form] at t
      rw [← Form.form_rep x.form] at t
      exact t)
  refine ⟨a, (Bundle.isQuot_map_iff (bipro (d.moved v z)) x.form.rep (R.obj.map a)).mp p,
    fun k => isoQ p ?_, e⟩
  rw [rank_bipro]
  exact k

theorem Dyes.Print.pack {d : Dyes A} (h : d.Print z x) :
    ∃ a : Mor x.form.rep.inB (bipro (d.moved v z)),
      (R.obj.map a).SatMono ∧
      (d.Trust A → a.IsIso) ∧
      ∀ i, R.gen.map (a ≫ₐ bipro.proj (d.moved v z) i) = R.gen.map (d.leg i) := by
  obtain ⟨a, p, e⟩ := lift (d.moved v z) x.form.rep.inB
    (fun i => let u := R.gen.map (d.leg i); u) h.joint (by
      intro Y N g
      have t := h.test N g
      simp only [Bundle.shift_form] at t
      rw [← Form.form_rep x.form] at t
      exact t)
  refine ⟨a, (Bundle.isSub_map_iff x.form.rep (bipro (d.moved v z)) (R.obj.map a)).mp p,
    fun k => isoS p ?_, e⟩
  rw [rank_bipro]
  exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Crew: port presenting a local merge -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

variable {R : Arith} {v : R.Place} [v.Central]

section

private lemma seen (v : R.Place) [v.Central] {P Q : R.B} (f : Mor P Q) :
    v.Visible P Q (R.gen.map f) :=
  Rendering.can_integral (A := P) (B := Q) ..

private lemma match_leg {P Q P' Q' : R.B} (f : Mor P Q) (g : Mor P' Q')
    {h : Mor (R.gen P) (R.gen P')} {k : Mor (R.gen Q') (R.gen Q)}
    (s : v.Visible P P' h) (t : v.Visible Q' Q k)
    (he : h ≫ₐ R.gen.map g ≫ₐ k = R.gen.map f) :
    v.atL.map f = v.showing P P' h ≫ₐ v.atL.map g ≫ₐ v.showing Q' Q k := by
  have map (A D : R.B) (u : Mor A D) :
      v.atL.map u = v.showing A D (R.gen.map u) := (v.showing_map A D u).symm
  erw [map, map, ← v.showing_seq (seen v g) t, ← v.showing_seq s ((seen v g).seq t), he]
end

namespace Palette
variable (d : Palette R) (v : R.Place) [v.Central] (z : ℝ)

abbrev unit (i) : IsoA (v.atL (d.raw i)) (v.atL (d.moved v z i)) :=
  v.showingTwist (d.P i) (Twist.split_path (z*d.score i))

lemma bound_hom (i) : v.HasBound (d.unit v z i).hom (-(z*d.score i)) :=
  v.hasBound_showingTwist_hom ..
lemma bound_inv (i) : v.HasBound (d.unit v z i).inv (z*d.score i) :=
  v.hasBound_showingTwist_inv ..

abbrev ship := bipro (d.moved v z)

omit [v.Central]

lemma ship_good [Full R] [R.BsClosed] :
    Bundle.BoundedSlopes (d.ship v z) := by
  refine good_bipro fun i => ?_
  change ((d.P i).twist (v.twist (z*d.score i))).BoundedSlopes
  have h := Bundle.boundedSlopes_iff_bounded.mp (d.good i)
  rw [Bundle.boundedSlopes_iff_bounded, Bundle.hn_twist]
  exact h.addConst _

lemma crew_good [Full R] [R.BsClosed] {Q : R.B} (e : IsoA (d.ship v z) Q) :
    Bundle.BoundedSlopes Q := by
  obtain ⟨a, b, h⟩ := d.ship_good v z
  exact ⟨_, _, h.iso (R.obj.iso e)⟩
end Palette

variable {A : R.Bundle}

def Inks.Crew (d : Inks A) (z : ℝ) (u : Inlet (v.atL A.inB)) : Prop :=
  ∃ e : IsoA (d.ship v z) (v.ofL u.port).inB, ∀ i,
    v.atL.map (d.leg i) =
    (d.unit v z i).hom ≫ₐ v.atL.map (bipro.incl (d.moved v z) i ≫ₐ e.hom) ≫ₐ u.f

def Dyes.Crew (d : Dyes A) (z : ℝ) (u : Outlet (v.atL A.inB)) : Prop :=
  ∃ e : IsoA (v.ofL u.port).inB (d.ship v z), ∀ i,

    v.atL.map (d.leg i) =
    u.f ≫ₐ v.atL.map (e.hom ≫ₐ bipro.proj (d.moved v z) i) ≫ₐ (d.unit v z i).inv

variable [Full R] [R.BsClosed] {z : ℝ} {x : v.Lat A}

theorem Inks.Print.crew {d : Inks A} (h : d.Print z x) :
    (∃ u, d.Crew z u ∧ Feeds u (Crate.canonical x)) ∧
    (d.Trust A → d.Crew z (low x)) := by
  obtain ⟨a, p, k, eq⟩ := h.pack
  have m (i) : v.atL.map (d.leg i) =
      (d.unit v z i).hom ≫ₐ v.atL.map (bipro.incl (d.moved v z) i ≫ₐ a) ≫ₐ
        (Crate.canonical x).g.hom := by
    refine match_leg (d.leg i) (bipro.incl (d.moved v z) i ≫ₐ a)
      (v.visible_of_split ((d.P i).to_twist (v.twist (z*d.score i)))
        (Twist.split_path (z*d.score i)).neg) x.repOut ?_
    erw [Mor.aid_seq, Mor.seq_aid]
    exact eq i
  refine ⟨⟨⟨_, v.atL.map a ≫ₐ _⟩, ⟨.refl _, ?_⟩,
    d.ship_good v z, a, p, rfl⟩, fun t => ⟨(k t).iso, m⟩⟩
  intro i
  simpa only [IsoA.refl, Mor.seq_aid, AF.map_seq, Mor.seq_assoc] using m i

theorem Dyes.Print.crew {d : Dyes A} (h : d.Print z x) :
    (∃ u, d.Crew z u ∧ Reads u (Crate.canonical x)) ∧
    (d.Trust A → d.Crew z (high x)) := by
  obtain ⟨a, p, k, eq⟩ := h.pack
  have m (i) : v.atL.map (d.leg i) =
      (Crate.canonical x).g.inv ≫ₐ
        v.atL.map (a ≫ₐ bipro.proj (d.moved v z) i) ≫ₐ (d.unit v z i).inv := by
    refine match_leg (d.leg i) (a ≫ₐ bipro.proj (d.moved v z) i)
      x.repIn (v.visible_of_split ((d.P i).from_twist (v.twist (z*d.score i)))
        (Twist.split_path (z*d.score i))) ?_
    erw [Mor.aid_seq, Mor.seq_aid]
    exact eq i
  refine ⟨⟨⟨_, _ ≫ₐ v.atL.map a⟩, ⟨.refl _, ?_⟩,
    d.ship_good v z, a, p, rfl⟩, fun t => ⟨(k t).iso, m⟩⟩
  intro i
  change _ = (_ ≫ₐ _) ≫ₐ v.atL.map (aid (bipro (d.moved v z)) ≫ₐ bipro.proj (d.moved v z) i) ≫ₐ _
  simpa only [Mor.aid_seq, AF.map_seq, Mor.seq_assoc] using m i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
