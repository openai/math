module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Benz
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Joining a disjoint grain

Refine spool comparison to literal tapes even after fusing the spare
grain into a seed. Work on seeds whose words are disjoint from it in
*every* year; allows tags and relations to remain literal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Supply PIT

variable {I : Type} {M : Machine I}

def Apart (x y : Grain M.N) :=
  ∀ i, Disjoint (x.w i) (y.w i)

namespace Apart

variable {x x' y y' : Grain M.N}

theorem year (a : Apart x y) (i) : (x*y).year i = x.year i + y.year i :=
  Tokens.width_union (a i)

def zip (a : Apart x y) : Rib (x*y).box (x.box.mul y.box) :=
  fun i => {
    reindex := ⟨fun _ => ((),()),fun _ => (),fun _ => rfl,fun _ => rfl⟩
    degree := fun _ => deg_union (a i)
    iso := fun _ => .refl _ }

def first (a : Apart x y) (b : Apart x' y) (f : Shoot M x x') :
    Shoot M (x*y) (x'*y) :=
  (a.zip.band.seq ((f.tape.wr _).seq b.zip.rewind)).shoot

def second (a : Apart x y) (b : Apart x y') (f : Shoot M y y') :
    Shoot M (x*y) (x*y') :=
  (a.zip.band.seq ((f.tape.wl _).seq b.zip.rewind)).shoot


variable {H : Hedge M}

theorem grown (a : Apart x y) (vx : H.Grown x) (vy : H.Grown y) :
    H.Grown (x*y) := by
  have k := vx.ready.add vy.ready (.of_forall a)
  refine ⟨k.usage,k.width,?_⟩
  obtain ⟨r,rx⟩ := vx.bound
  obtain ⟨s,sy⟩ := vy.bound
  refine ⟨r*s, ?_⟩
  filter_upwards [rx, sy] with i x' y'
  refine le_of_eq_of_le ((M.bench i).rank_tensor _ _) ?_
  exact mul_le_mul x' y' ((M.bench i).rank_nonneg _)
    (((M.bench i).rank_nonneg _).trans x')

private theorem used {f : Shoot M x y} (h : H.Legal f) :
    f.tape.Uses H.st.U H.region :=
  h.supports.mono fun _ s _ _ => s

private theorem legal (g : H.guard = .any _)
    (width : ∀ᶠ i in H.st.U.f, x.year i ≤ y.year i)
    {f : Tape M x.box y.box} (u : f.Uses H.st.U H.region) : H.Legal f.shoot :=
  ⟨width, Filter.Eventually.mono u fun _ s => s _ _, by rw [g]; exact .of_forall fun _ => trivial⟩

theorem legal_first (g : H.guard = .any _)
    (a : Apart x y) (b : Apart x' y) {f} (h : H.Legal f) :
    H.Legal (a.first b f) := by
  apply legal g
  · filter_upwards [h.width] with i t
    rw [a.year,b.year]
    gcongr
  · exact (a.zip.clear_band _ _).seq (((used h).wr _).seq (b.zip.clear_rewind _ _))


theorem legal_second (g : H.guard = .any _)
    (a : Apart x y) (b : Apart x y') {f} (h : H.Legal f) :
    H.Legal (a.second b f) := by
  apply legal g
  · filter_upwards [h.width] with i t
    rw [a.year,b.year]
    gcongr
  · exact (a.zip.clear_band _ _).seq (((used h).wl _).seq (b.zip.clear_rewind _ _))

variable (w : Batch M.N)

def slide (a : Apart x y) (u : Batch M.N) :=
  ((a.zip.wl w).wr u).trans (spool _ _ _ _)

private theorem zip_pair {u v} (a : Apart x y) (b : Apart x' y')
    (f : Tape M (x.box.mul y.box) (x'.box.mul y'.box))
    (g : Tape M u v) :
    ((a.zip.band.wl w).wr u).seq (pair w f g) =
      (pair w (a.zip.band.seq (f.seq b.zip.rewind)) g).seq
        ((b.zip.band.wl w).wr v) := by
  rw [pair, pair, Tape.assoc, ← (b.zip.clear_band.wl w).left]
  rw [← Tape.assoc, ← Tape.assoc (Tape.wr _ u)]
  rw [← Tape.wr_seq, ← Tape.wr_seq, ← Tape.wl_seq, ← Tape.wl_seq]
  simp


theorem slide_first {u v} (a : Apart x y) (b : Apart x' y)
    (f : Shoot M x x') (g : Tape M u v) :
    (slide w a u).band.seq (pair w f.tape (g.wl y.box)) =
    (pair w (a.first b f).tape g).seq (slide w b v).band := by
  simp only [slide, Rib.band_trans, Rib.band_wr, Rib.band_wl, Tape.assoc, first,
    Tape.shoot_tape]
  rw [spool_sq, ← Tape.assoc, zip_pair, Tape.assoc]

theorem slide_second (a : Apart x y) (b : Apart x y')
    (u) (f : Shoot M y y') :
    (slide w a u).band.seq (pair w (Tape.id M x.box) (f.tape.wr u)) =
    (pair w (a.second b f).tape (Tape.id M u)).seq (slide w b u).band := by
  simp only [slide, Rib.band_trans, Rib.band_wr, Rib.band_wl, Tape.assoc, second,
    Tape.shoot_tape]
  rw [spool_free, ← Tape.assoc, zip_pair, Tape.assoc]

end Apart


open Shuttle _root_.CategoryTheory Filter

namespace Trim

variable {H : Hedge M} {v : Viewer M} {s t : Raw H v}

private theorem blink (r : Region M) (i : I)
    {x y : Atom (M.N i) Grade} (e : x = y) :
    ∃ f : Ent (M.R i) (v.lamp i).eye.active x y,
    ∃ g : Ent (M.R i) (v.lamp i).eye.active y x,
    (v.lamp i).eye.store.Supports (r i) f.arr ∧
    (v.lamp i).eye.store.Supports (r i) g.arr ∧
    f.seq g = Ent.id .. ∧ g.seq f = Ent.id .. := by
  subst y
  exact ⟨Ent.id .., Ent.id .., supports_id .., supports_id ..,
    Ent.id_seq _, Ent.id_seq _⟩

private theorem blink_iso
    (a : ∀ᶠ i in H.st.U.f, s.grain.atom i = t.grain.atom i)
    (b : ∀ᶠ i in H.st.U.f, s.grain.year i = t.grain.year i) :
    Nonempty (s ≅ t) := by
  obtain ⟨f,h⟩ := H.st.U.eventually_exists.mp
    (a.mono fun i => blink (v := v) H.region i)
  obtain ⟨g,h⟩ := H.st.U.eventually_exists.mp h
  have p : ∀ᶠ i in H.st.U.f, Safe v H.region s.grain t.grain i (f i) := by
    filter_upwards [h,b] with i h l
    exact ⟨h.1,fun k => (k l.le).elim⟩
  have q : ∀ᶠ i in H.st.U.f, Safe v H.region t.grain s.grain i (g i) := by
    filter_upwards [h,b] with i h l
    exact ⟨h.2.1,fun k => (k l.ge).elim⟩
  let F := Yard.hom s t f p
  let G := Yard.hom t s g q
  refine ⟨⟨F,G,Yard.year_ext ?_,Yard.year_ext ?_⟩⟩
  · filter_upwards [Yard.year_id s, Yard.year_comp F G, Yard.year_hom s t f p,
      Yard.year_hom t s g q, h] with i e c f g j
    rw [e,c,f,g]
    exact j.2.2.1
  · filter_upwards [Yard.year_id t, Yard.year_comp G F, Yard.year_hom s t f p,
      Yard.year_hom t s g q, h] with i e c f g j
    rw [e,c,f,g]
    exact j.2.2.2


/-- Change representatives to get literal disjointness from a
finite family. Identity up to isomorphism in the yard. -/
theorem seeds {A : Type} [Finite A] (ys : A → Grain M.N) (s : Raw H v)
    (d : ∀ j, ∀ᶠ i in H.st.U.f, Disjoint (s.grain.w i) ((ys j).w i)) :
    ∃ t : Raw H v, Nonempty (s ≅ t) ∧
      (∀ j, Apart t.grain (ys j)) ∧
      (∀ᶠ i in H.st.U.f, t.grain.year i = s.grain.year i) := by
  classical
  let D i := ∀ j, Disjoint (s.grain.w i) ((ys j).w i)
  let x : Grain M.N := {s.grain with w := fun i => if D i then s.grain.w i else ∅}
  have e : s.grain.w =ᶠ[H.st.U.f] x.w :=
    (eventually_all.mpr d).mono fun _ h => (ite_eq_left h).symm
  have l : s.grain.year =ᶠ[H.st.U.f] x.year :=
    e.mono fun _ => congrArg Tokens.width
  refine ⟨⟨x, s.grown.usage.mono (e.mono fun _ h => le_of_eq h.symm),
    s.grown.width.congr l, s.grown.bound⟩, blink_iso ?_ l, ?_, l.symm⟩
  · exact e.mono fun _ h => congrArg (fun w => Atom.mk (deg w) _) h
  · intro j i
    by_cases h : D i
    · simpa [x,h] using h j
    · simp [x,h]

end Trim
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

