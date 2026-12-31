module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tangent fibre

Specialization of arbitrary (not necessarily rational) cuts at an evaluation point.
We take a representative functor to a measured tensor category.
Evaluate the star lattice through duration 1. The length in this fibre
of a **join** of specialized cuts with linear length at the origin
reads off exactly the linear coefficient; in particular each individual
length is preserved.

This provides a simple substitute for the length-flat ultralimit used at
P9 step P5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections Arith Ac

/-- Evaluation point on arithmetic with specialization. -/
structure Fibre {R : Arith} {v : R.Place} (s : Specialization v) (e : v.Eval)
    extends _root_.OAI.NumberTheory.Langlands.FundamentalCurve.PointFunctor R where
  len_obj (X : R.C) : len D (F X) = e.slope X 0

namespace Fibre

variable {R : Arith} {v : R.Place} {s : Specialization v} {e : v.Eval}
variable (P : Fibre s e)

/-- Integral lattice testing the cut. -/
def rep (s : Specialization v) (A : R.Bundle) (x : A.Cut) : Sb A.obj :=
  (v.shiftUnit A.obj).hom.push (s.star (-1) 0 A x)

/-- Specialize the cut at the evaluation point. -/
def focus (A : R.Bundle) (x : A.Cut) : Sb (P.F A.obj) := P.F.toAF.sub (rep s A x)

variable [s.Good]

omit [s.Good] in
theorem reduce_unit {t : ℝ} {X : R.C} (U : Sb (v.shift 0 X)) :
    (v.reduce (-t) 0).sub ((v.shiftUnit X).hom.push U) = (v.proj (-t) 0 X).push U := by
  let V := (v.shiftUnit X).hom.push U
  have aux : ((v.shift 0).map V.incl).range = U := by
    apply (v.shiftUnit X).hom_monic.push_injective
    rw [← Mor.range_seq, v.shiftUnit_nat, (v.shiftUnit _).hom_epic.range_seq, Sb.range_incl]
  change ((v.reduce _ _).map V.incl).range = _
  rw [← (v.proj_epic (-t) 0 _).range_seq, ← v.proj_nat, Mor.range_seq, aux]

theorem reduce_rep {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) (A : R.Bundle) (x : A.Cut) :
    (v.reduce (-t) 0).sub (rep s A x) = s.sp (-t) 0 A x := by
  apply (v.proj_epic (-t) 0 _).pull_injective
  rw [rep, reduce_unit, Mor.pull_push, ← (v.proj_exact (neg_nonpos.mpr ht) _).range]
  exact Specialization.Good.star_sup_range' (neg_le_neg h) (neg_nonpos.mpr ht) A x

theorem focus_inc {A B : R.Bundle} {x : A.Cut} {y : B.Cut}
    (f : Mor A.obj B.obj) (h : (A.map B f).push x ≤ y) :
    (P.F.map f).push (P.focus A x) ≤ P.focus B y := by
  rw [focus, focus, ← P.rightExact.sub_push]
  apply P.F.toAF.sub_mono
  rw [rep, ← Mor.seq_push, ← v.shiftUnit_nat, Mor.seq_push]
  apply Mor.push_mono
  rw [Specialization.star, Specialization.star, ← Mor.push_le_iff, ← Mor.seq_push, v.proj_nat,
    Mor.seq_push, (v.proj_epic _ _ _).push_pull]
  exact Specialization.Good.push_sp_le' _ _ _ _ f h

private theorem seq {C D : Ac} [Abel C] [Abel D] {F : AF C D} (h : F.RightExact)
    {X : C} (V : Sb X) : ShortExactA (F.sub V).incl (F.map V.proj) :=
  ⟨Sb.incl_monic _,ExactA.iff_range.mpr ((Sb.range_incl _).trans (h.sub_eq_ker_proj _)),
   h.map_epic V.proj_epic⟩

open Filter Topology

omit [s.Good] in
theorem len_sub {X : R.C} [IsBundle X] (V : Sb X) {d δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, 0 ≤ t → t ≤ δ → e.len ((v.reduce (-t) 0).sub V).obj = t * d) :
    (len P.D).sb (P.F.toAF.sub V) = d := by
  have ht (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ δ) :
      e.trace V.quot t = t * (R.rk X - d) := by
    rw [Place.Eval.trace, mul_sub, ← h t ht ht', eq_sub_iff_add_eq', ←
      e.len_exact (v.isLocal_reduce ..) (seq (v.reduce_rightExact ..) V)]
    simp [width, ht]
  have hg : e.trace V.quot =ᶠ[𝓝[>] 0] fun t => t * (R.rk X - d) := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht'
    exact ht t ht'.1.le ht'.2
  have : len P.D (P.F V.quot) = R.rk X - d := by
    rw [P.len_obj, Place.Eval.slope, max_self, hg.derivWithin_eq (ht 0 le_rfl hδ.le)]
    have hab := (hasDerivAt_id' (0:ℝ)).mul_const (R.rk X - d)
    rw [one_mul] at hab
    exact hab.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  have k := (len _).add (seq P.rightExact V)
  rw [this, P.rank_bundle] at k
  exact (eq_sub_iff_add_eq.mpr k.symm).trans (sub_sub_cancel _ _)

private theorem sub_finset {C D : Ac} [Abel C] [Abel D] {F : AF C D} (h : F.RightExact)
    {X : C} {ι : Type*} (a : Finset ι) (f : ι → Sb X) :
    F.sub (a.sup f) = a.sup (fun i => F.sub (f i)) := by
  classical
  induction a using Finset.induction with
  | empty => simp
  | @insert i a _ ih => rw [Finset.sup_insert, h.sub_sup, ih, Finset.sup_insert]

theorem len_focuses {ι : Type*} (a : Finset ι) (A : R.Bundle) (x : ι → A.Cut) {d δ : ℝ}
    (hδ : 0 < δ) (h : ∀ t, 0 ≤ t → t ≤ δ →
      e.len (a.sup (fun i => s.sp (-t) 0 A (x i))).obj = t * d) :
    (len P.D).sb (a.sup (fun i => P.focus A (x i))) = d := by
  unfold focus
  rw [← sub_finset P.rightExact]
  apply P.len_sub _ (lt_min hδ one_pos)
  intro t ht ht'
  rw [sub_finset (v.reduce_rightExact ..)]
  simp only [reduce_rep ht (le_min_iff.mp ht').2]
  exact h t ht (le_min_iff.mp ht').1

theorem len_focus [EvalRank] (A : R.Bundle) (x : A.Cut) :
    (len P.D).sb (P.focus A x) = R.rank x.obj := by
  apply P.len_sub _ one_pos
  intro t ht ht'
  rw [reduce_rep ht ht', e.len_sp]
  simp [width, ht]

end Fibre
end OAI.NumberTheory.Langlands.BlochKato.Spines

/-! # Compatibility of focusing with tensor product -/

namespace OAI.NumberTheory.Langlands.BlochKato.Spines.Fibre

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Ac

variable {R : Arith} {v : R.Place}

private theorem unit (A : R.Bundle) :
    (A.shift v 0).map A (v.shiftUnit A.obj).hom = aid _ := by
  unfold Bundle.shift
  rw [Bundle.map_from_reframe, v.shiftUnit_hom,
    Bundle.map_seq _ (A.tensor R.unit), Bundle.map_tensor, Bundle.map_aid, v.map_lineUnit_hom,
    Bundle.map_tRUnit_hom, tMap_aid]
  rw (transparency := .instances) [Mor.aid_seq, IsoA.inv_hom]
  rfl

private theorem unit_inv (A : R.Bundle) :
    A.map (A.shift v 0) (v.shiftUnit A.obj).inv = aid _ := by
  have h := Bundle.map_seq A (A.shift v 0) A (v.shiftUnit A.obj).inv (v.shiftUnit A.obj).hom
  rwa [unit, IsoA.inv_hom, Mor.seq_aid, Bundle.map_aid, eq_comm] at h

variable {s : Specialization v} [s.Good] {e : v.Eval}

theorem rep_tensor (A B : R.Bundle) (x : A.Cut) (y : B.Cut) :
    (rep s A x).tensor (rep s B y) ≤ rep s (A.tensor B) (x.tensor y) := by
  rw [rep, rep, rep, ← Sb.push_tensor, IsoA.push_eq_pull, ← Mor.push_le_iff, ← Mor.seq_push]
  have h := Specialization.Good.star_tensor' (s := s) 0 0 (h := 1) zero_le_one A B x y
  rw [add_zero, zero_sub] at h
  apply h
  rw [Bundle.map_seq _ (A.tensor B), Bundle.map_tensor, unit, unit, unit_inv,
    tMap_aid]
  rw (transparency := .instances) [Mor.aid_seq]
  rfl

theorem sb_tensor {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
    {X Y : C} (U : Sb X) (V : Sb Y) :
    (len C).sb (U.tensor V) = (len C).sb U * (len C).sb V := by
  change (len C).rk (_ ⊗ₐ _) = _
  rw [rk_tensor_map, Length.rk, Length.rk, Sb.range_incl, Sb.range_incl]

theorem focus_tensor [EvalRank] (P : Fibre s e) (A B : R.Bundle) (x : A.Cut) (y : B.Cut) :
    P.focus (A.tensor B) (x.tensor y) =
      (P.F.mul A.obj B.obj).hom.push ((P.focus A x).tensor (P.focus B y)) := by
  symm
  refine (show ∀ {X : P.D} {U V : Sb X}, U ≤ V →
      (len _).sb V ≤ (len _).sb U → U = V from
      fun h k => by_contra fun ne => k.not_gt
        ((len_faithful _).sb_strictMono _ (h.lt_of_ne ne))) ?_ ?_
  · unfold focus
    rw [← P.F.sub_tensor P.rightExact]
    exact P.F.toAF.sub_mono (rep_tensor ..)
  · rw [Length.sb_push_monic _ (IsoA.hom_monic _), sb_tensor, P.len_focus, P.len_focus, P.len_focus]
    exact (sb_tensor x y).le

end OAI.NumberTheory.Langlands.BlochKato.Spines.Fibre
