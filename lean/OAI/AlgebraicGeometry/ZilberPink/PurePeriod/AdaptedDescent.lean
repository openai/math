module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicFlagLine
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Adapt
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsTwist

/-!
# Adaptation via contractions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}
open IteratedPeriods (standardFiltration)

omit [QForm C.T] [QForm V.X] in
lemma push_mark {p : s.n → ℤ}
    (h : push (e (C.p d)) (standardFiltration p) = s.F s.o) :
    push (C.mark e d) (standardFiltration p) = s.F d := by rw [mark,push_mul,h,C.gauge_push]
lemma AlgebraicSNCModel.adapt (G : C.AlgebraicSNCModel) (P : FormEmbedding V) (x : C.T) :
    ∃ p e, ∀ᶠ y in qnhds x, C.QF e y ∧ push (e y) (standardFiltration p) = s.F s.o := by
  obtain ⟨e,h⟩ := G.qf x
  obtain ⟨p,A,a⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive (s.positive s.o)
  obtain ⟨v,n,q⟩ := h.light P
  let b y := v y • P.L.ray (e y)
  let S y := (e y)⁻¹ * A
  choose K rat span using fun i => P.L.code (p i)
  have u y (m : IsUnit (e y)) : IsUnit (S y) := (mat_inv_unit m).mul a.isUnit
  let f y i (k : K i) := k.val *ᵥ b y
  have sp y (m : IsUnit (e y)) (l : b y ≠ 0) i :
      Submodule.span ℂ (range (f y i)) = push (S y) (standardFiltration p) (p i) := by
    have eq : range (f y i) = _ := range_domRestrict (fun k => k *ᵥ b y) (K i)
    dsimp only [S]
    rw [eq,push_mul,a.push]
    apply span i _ (mat_inv_unit m) _ _ l
    rw [P.L.push _ (mat_inv_unit m)]
    exact Submodule.smul_mem _ _ ⟨_,P.L.baseGenerator_mem,rfl⟩
  obtain ⟨k,kx⟩ := std_choose (u x h.unit) (f x)
    (sp x h.unit (smul_ne_zero n (P.L.ray_ne h.unit)))
  let R y := (Matrix.of fun i => f y i (k i))ᵀ
  have qr : QMorphAt R x :=
    qmorphAt_matrix_iff.mpr fun j i =>
      ((QMorphAt.const (qpt_iff_isRationalPoint.mpr (rat i _ (k i).prop))).matrix_mulVec q).apply j
  refine ⟨p,(fun y => e y * R y),?_⟩
  filter_upwards [h.eventually,qr.eventually,qr.ev_unit kx] with y hy qy uy
  refine ⟨hy.mul qy uy,?_⟩
  have eq : push (R y) (standardFiltration p) = push (S y) (standardFiltration p) := by
    refine std_col_eq (u y hy.unit) uy fun i => ?_
    change (k i).val *ᵥ b y ∈ _
    by_cases l : b y = 0
    · rw [l,mulVec_zero]
      exact Submodule.zero_mem _
    rw [← sp y hy.unit l]
    exact Submodule.subset_span (mem_range_self (k i))
  rw [push_mul,eq,← push_mul,mir hy.unit,a.push]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
