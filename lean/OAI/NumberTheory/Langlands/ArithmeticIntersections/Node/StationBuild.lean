module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.ConsoleBuild
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Station and old embeddings

Old spread points on the scalar bounded locus are linked pointwise to
the console system: spread is monotone there by shear, so there is a
scalar bound also in the raw system, around the reference (zero on old
rows). Equality of mean squared distances passes to an isometric Rel.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

theorem Raw.Spreads.mono {n ω} (hs : P.Spreads i n ω)
    {A} {x y : P.O i A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y)
    (h : x ≤ y) : P.spread i n ω x ≤ P.spread i n ω y := by
  rw [← (P.old i n ω).shear_sum_eq_iff, ← hs.sum _ _ _ hx hy,
    ← hs.act _ _ (bound_sum hx hy _), ((P.O i).shear_sum_eq_iff _ _).mpr h]

namespace Console
variable (D : Console R i) (sound : P.Sound)

include sound in
theorem exists_report {A} (x : P.O i A) (hx : IsScalarBound 0 x) :
    ∃ z, D.Link (R.old A) (P.report x) z := by
  obtain ⟨t, lx, ux⟩ := hx
  have hx := (show IsScalarBound 0 x from ⟨t, lx, ux⟩)
  apply D.scalar _ _ (max 0 t) (le_max_left ..)
  filter_upwards with j
  have s := sound.spreads i j.n j.ω
  have lo := s.mono ((IsScalarBound.refl _).shift _) hx lx
  have hi := s.mono hx ((IsScalarBound.refl _).shift _) ux
  rw [s.shift _ (.refl _), s.zero] at lo hi
  rw [Ix.ref, sound.heat_old]
  exact ⟨(shift_mono_right _ (neg_le_neg (le_max_right ..))).trans lo,
    hi.trans (shift_mono_right _ (le_max_right ..))⟩

def rel (sound : P.Sound) : (P.O i).Rel (D.T.pull L.inclR) where
  has {A} x z := IsScalarBound 0 x ∧ D.Link (R.old A) (P.report x) z
  zero A := by
    refine ⟨.refl _, (D.ref _).congr ?_⟩
    filter_upwards with j
    rw [Ix.ref, sound.heat_old]
    exact ((sound.spreads ..).zero _).symm
  shift h t := by
    refine ⟨h.1.shift t, (D.move h.2 t).congr ?_⟩
    exact .of_forall fun _ => ((sound.spreads ..).shift _ h.1 t).symm
  act h e := by
    refine ⟨bound_act h.1 e, D.act _ h.2 (L.inclR.rowIso e) ?_⟩
    filter_upwards [(P.big_stage i).eventually (R.old_act e)] with _ hm
    exact ⟨_, hm, ((sound.spreads ..).act e _ h.1).symm⟩
  sum hx hy h := by
    refine ⟨bound_sum hx.1 hy.1 h, ?_⟩
    refine D.act _
      (D.sum hx.2 hy.2 (L.inclR.same h) (fun n => (P.K n).inclR.same h))
      (L.inclR.sumIso h) ?_
    filter_upwards [(P.big_stage i).eventually (R.old_sum h)] with _ hm
    exact ⟨_, hm, ((sound.spreads ..).sum h _ _ hx.1 hy.1).symm⟩
  mul {A B} _ _ _ _ hx hy := by
    refine ⟨bound_mul hx.1 hy.1, D.act _ (D.mul hx.2 hy.2) (L.inclR.mulIso A B) ?_⟩
    filter_upwards [(P.big_stage i).eventually (R.old_mul A B)] with _ hm
    exact ⟨_, hm, ((sound.spreads ..).mul _ _ hx.1 hy.1).symm⟩

theorem rel_isometric : (D.rel sound).Isometric := by
  intro A x y z w hx hy
  refine ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hx.2.dist_sq_of_mean hy.2 ?_)).symm
  exact tendsto_const_nhds.congr fun r => (sound.mean i r.2 x y hx.1 hy.1).symm

theorem rel_gen : (P.O i).Generates fun x => ∃ z, (D.rel sound).has x z := by
  intro F h A x
  refine (dense_isScalarBound (0 : P.O i A)).induction ?_ (F.closed A) x
  intro y hy
  obtain ⟨z, hz⟩ := D.exists_report sound y hy
  exact h ⟨z, hy, hz⟩

include sound in
theorem exists_old [RelTheory.{0}] :
    ∃ old : (P.O i).Embedding (D.T.pull L.inclR), ∀ {A} (x : P.O i A),
      IsScalarBound 0 x → D.Link (R.old A) (P.report x) (old x) := by
  obtain ⟨old, h, -⟩ := RelTheory.embedding _ (D.rel_isometric sound) (D.rel_gen sound)
  refine ⟨old, ?_⟩
  intro A x hx
  obtain ⟨z, hz⟩ := D.exists_report sound x hx
  rw [h ⟨hx, hz⟩]
  exact hz

end Console

variable (P L)

public theorem loaded_station [VLimitTheory.{0}] [ResizeTheory.{0}] [HaveAggregation.{0,0}]
    [RelTheory.{0}] [TitsTheory.{0}] (sound : P.Sound) :
    ∃ S : Station P L, S.Loaded := by
  obtain ⟨R, rows, h⟩ := loaded_console P L sound
  choose D q using h
  choose old report using fun i => (D i).exists_old sound
  exact ⟨{
    sound := sound
    reg := R
    D := D
    tits := fun i => (TitsTheory.exists_tits (D i).T).some
    old := old
    report := report _
  }, rows, q⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
