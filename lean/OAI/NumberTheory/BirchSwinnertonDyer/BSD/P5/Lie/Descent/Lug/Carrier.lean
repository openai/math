module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Lug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotPort

/-!
# Moving legs: Plug

Form interval predicate. Close up with scalar retraction to get
rationality-preserving action on the pool.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

open Log P4 Bead

variable {C : Context} {P : Pool C}

namespace Lug

open P3 Mask

variable {I : Finset ℝ} {U : C.R.sat.C} {L M : Lug P} {B B' : HeadBead C}

abbrev post (Q : Pool C) (s : Spec) : HeadBead C := ⟨s.on C Q.head, Q, rfl⟩

/-- Interval action by the given mask test. -/
def Carriage (L : Lug P) (t : Test C.R I U) (B B' : HeadBead C) : Prop :=
  ∃ f : Bridge U B.S B'.S,
    (Bridge.send U B.ι).comp f =
      (Bridge.play (castNom t)).comp (Bridge.send U B'.ι) ∧
    ∀ (A : L.Camp B) (A' : L.Camp B'), A.Crosses A' f

/-- Second (more precise) part of moving-leg lemma. -/
def Carriable (L : Lug P) : Prop :=
  ∀ ⦃I U⦄ (t : Test C.R I U) (Q : Pool C), Disjoint Q.supp P.supp → realAxis Q.head ∈ I →
    ∀ {s s'}, Moving.Fits t.band.slope s s' → L.Carriage t (post Q s) (post Q s')

section
variable {a : L.X ⟶ M.X} {g : M.X ⟶ L.X}
  (ha : a.over (C.R.paletteAQ.live P.supp)) (hg : g.over (C.R.paletteAQ.live P.supp))
  (r : ∀ p : Nat.Primes, L.V p →ₗ[ℚ_[p]] M.V p)
  (h : ∀ p v, (L.jet p).col v ≫ a.toFinite p = (M.jet p).col (r p v))
include ha h

lemma Carriable.quot (e : g ≫ a = 𝟙 _) (k : L.Carriable) : M.Carriable := by
  intro _ _ t Q d hx _ _ m
  obtain ⟨f, ef, c⟩ := k t Q d hx m
  refine ⟨_, ef, fun D D' => ?_⟩
  obtain ⟨A⟩ := L.hasCamp D.away
  obtain ⟨A'⟩ := L.hasCamp D'.away
  exact (c A A').quot ha r h e

include hg in
lemma Carriable.sub (e : a ≫ g = 𝟙 _) (k : M.Carriable) : L.Carriable := by
  intro _ _ t Q d hx _ _ m
  obtain ⟨f, ef, c⟩ := k t Q d hx m
  refine ⟨_, ef, fun A A' => ?_⟩
  obtain ⟨D⟩ := M.hasCamp A.away
  obtain ⟨D'⟩ := M.hasCamp A'.away
  exact (c D D').sub ha hg r h e

end

lemma of_rows {t : Test C.R I U}
    (A : L.Camp B) (A' : L.Camp B')
    {f : C.R.Cast U B.bead.S B'.bead.S} (hf : FitsNom t B.bead B'.bead f)
    (g : Bridge U A.X A'.X)
    (tr : ∀ p u,
      g.face p ≫ (nearFunctor C.R U p).map ((A'.jet p).row u) =
        (nearFunctor C.R U p).map ((A.jet p).row u) ≫ perform p f) :
    L.Carriage t B B' := by
  refine ⟨.play f, Bridge.ext (fun p => ?_), ?_⟩

  · have s := congrArg (perform p) hf
    rw [perform_comp, perform_comp, perform_map, perform_map] at s
    exact s
  · suffices A.Crosses A' (.play f) from fun _ _ => this.change
    refine ⟨g, fun p => (A'.chart U p).row_ext (fun u => ?_)⟩
    rw [Camp.lift, Columns.tensor_row]
    exact tr p u

def chart (L : Lug P) (U : C.R.sat.C) (p : Nat.Primes) :=
  (L.jet p).push (nearFunctor C.R U p)

section
variable (A : L.Camp B) (U : C.R.sat.C) (p : Nat.Primes)
local notation "F" => faceFunctor U p
local notation "cross" => Support.crossUnion (Support.live (C.R.paletteFPlus p)) A.away

lemma plug :
    (F).map (A.k.plug B.ι) =
      (L.chart U p).tensor (A.chart U p) ((F).map B.ι) .id := by
  refine (L.chart U p).col_ext fun v => ?_
  rw [Columns.col_tensor]
  have s :
      (L.jet p).col v ≫ (A.k.plug B.ι).toFinite p =
        B.ι.toFinite p ≫ (A.jet p).col v := by
    rw [Proj.Hom.toFinite, Knot.push_plug]
    exact (Pool.simple_unit_finite C p).col_plug cross (L.over.toFinitePlus p)
      (B.ι_over.toFinitePlus p) ((L.lit p).col _)
  exact ((CommSq.mk s).map (nearFunctor C.R U p)).w

lemma drain {a : B.S ⟶ (Raw.unit C.R.A).rational} (ha : a.over (C.R.paletteAQ.live B.supp)) :
    (F).map (A.k.drain a) =
      (A.chart U p).tensor (L.chart U p) ((F).map a) .id := by
  refine (A.chart U p).col_ext fun v => ?_
  rw [Columns.col_tensor]
  have s :
      (A.jet p).col v ≫ (A.k.drain a).toFinite p =
        a.toFinite p ≫ (L.jet p).col v := by
    rw [Proj.Hom.toFinite, Knot.push_drain]
    exact (A.tight.push _).col_drain (Pool.simple_unit_finite C p) cross (B.S_over.toFinitePlus p)
      (L.over.toFinitePlus p) (ha.toFinitePlus p) ((L.lit p).col _)
  exact ((CommSq.mk s).map (nearFunctor C.R U p)).w

end

/-- Moving-leg lemma: first part (for a test), from second. -/
lemma Carriable.nominal (k : L.Carriable) (t : Test C.R I U)
    (Q : Pool C) (d : Disjoint Q.supp P.supp) (hx : realAxis Q.head ∈ I) :
    ∃ g : Bridge U L.X L.X, ∀ p, g.face p =
      (L.chart U p).tensor (L.chart U p) (perform p (castNom t)) .id := by
  obtain ⟨s, s', fits, wide⟩ := Moving.spans _ t.narrow C.R.b
  let B := post Q s
  let B' := post Q s'
  obtain ⟨a, e, ha⟩ := B'.retract wide
  obtain ⟨f, ef, c⟩ := k t Q d hx fits
  obtain ⟨A⟩ := L.hasCamp (B := B) d
  obtain ⟨A'⟩ := L.hasCamp (B := B') d
  obtain ⟨g, hg⟩ := c A A'
  refine ⟨((Bridge.send U (A.k.plug B.ι)).comp g).comp (.send U (A'.k.drain a)), fun p => ?_⟩
  have n : (faceFunctor U p).map B.ι ≫ f.face p =
      perform p (castNom t) ≫ (faceFunctor U p).map B'.ι :=
    congrArg (Bridge.face · p) ef
  rw [Bridge.face_comp, Bridge.face_comp, Bridge.face_send, Bridge.face_send, hg,
    Camp.lift, plug, drain _ _ _ ha, Columns.tensor_comp, Columns.tensor_comp, n,
    Category.assoc, ← Functor.map_comp, e, (faceFunctor U p).map_id]
  erw [Category.comp_id]
  rfl

lemma Carriable.mobile (k : L.Carriable) (p : Nat.Primes) {i : Type} [Finite i]
    (v : i → L.V p) (m : Matrix L.X.shape i (C.R.F p))
    (e : ∀ j a, m j a = ((L.jet p).col (v a)).matrix j ()) :
    Mobile (domain m) := by
  obtain ⟨Q, d⟩ := Pool.exists_disjoint C P.countable_supp
  refine ⟨{realAxis (Q.root 0), realAxis (Q.root 1)}, ?_⟩
  intro U t a x
  have eq := accept_axis (U := U) m a ((L.jet p).col (v a)) (fun _ => e _ _)
  rw [eq, eq]
  intro h
  obtain ⟨g, hg⟩ := k.nominal t (Q.sub 0) (d.mono_left (Q.sub_supp _)) (Finset.mem_insert_self _ _)
  refine h.move (CategoryTheory.End.coeEnd t.nom) g ?_
  rw [hg]
  exact (L.chart U p).col_tensor _ _ _ _

end Lug
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
