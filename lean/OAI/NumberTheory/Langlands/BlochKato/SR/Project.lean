module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI
public import OAI.Analysis.Langlands.Age.Score.Compatible
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Projecting to a smaller score
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands
open _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G'] [MeasurableSpace G'] [BorelSpace G']

variable (M : Age.Score G) (M' : Age.Score G') (q : G' →ₜ* G) (hq : Function.Surjective q)

structure Console where
  compat : M.Compatible M' q hq
  π : M'.Space →ₗ[ℝ] M.Space
  norm (x) : ‖π x‖ ≤ ‖x‖
  inner (f) (x) : ⟪M.vec f, π x⟫ = ⟪M'.vec (f.pull q hq), x⟫

variable {M M' q hq}

theorem console (hd : DenseRange M.vec) (h : M.Compatible M' q hq) :
    Nonempty (Console M M' q hq) := by
  let V := M'.vec.comp (Age.pullLinear q hq)
  have hv f : ‖V f‖ ≤ 1 * ‖M.vec f‖ := by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact (h.inner _ _).le
  let D := V.extendOfNorm M.vec
  have hdD : ‖D.adjoint‖ ≤ 1 := by
    simpa [D] using LinearMap.opNorm_extendOfNorm_le hd zero_le_one hv
  refine ⟨⟨h, D.adjoint.toLinearMap, fun x =>
    (D.adjoint.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hdD), fun f x => ?_⟩⟩
  have e : D (M.vec f) = M'.vec (f.pull q hq) := LinearMap.extendOfNorm_eq hd ⟨_,hv⟩ f
  exact (D.adjoint_inner_right _ _).trans (by rw [e])

namespace Console

variable (C : Console M M' q hq)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {lab : Ω → TimeGroup G'}
variable (B : Mint M' μ lab) {f : Age G}

include C in
theorem paper (hf : Paper M f) : Paper M' (f.pull q hq) where
  nonneg _ := hf.nonneg _
  compact := by
    obtain ⟨r,hr⟩ := hf.compact
    exact ⟨r, fun z => hr (TimeGroup.map q z)⟩
  continuous := hf.continuous.comp (TimeGroup.map q).continuous
  test := C.compat.test hf.test

def mint : Mint M μ (TimeGroup.map q ∘ lab) where
  X := B.X
  d := B.d
  w x := C.π (B.w x)
  χ := B.χ
  P := B.P
  bill := B.bill
  Earn g := B.Earn (g.pull q hq)

lemma fare (f : Age G) (x : B.X) :
    (C.mint B).fare f x = B.fare (f.pull q hq) x := by
  unfold Mint.fare
  rw [Age.H_pull, Age.V_pull, ← C.inner]
  rfl

private lemma pay_r (g : Age G) (hf : Paper M f) (t : Ω → ℝ) :
    (C.mint B).pay g (fun ω => M.r f (TimeGroup.map q (lab ω)) * t ω) =
      B.pay (g.pull q hq) (fun ω => M'.r (f.pull q hq) (lab ω) * t ω) := by
  simp only [C.compat.r hf.test]
  rfl

lemma save (hf : Paper M f) (m n : B.Edit) :
    (C.mint B).save f m n = B.save (f.pull q hq) m n :=
  pay_r C B f hf (fun ω => (B.P ω).defect (f (TimeGroup.map q (lab ω))) _ _)

lemma charge (g : Age G) (m : B.Edit) (z : B.X) (hf : Paper M f) :
    (C.mint B).charge g m z f = B.charge (g.pull q hq) m z (f.pull q hq) :=
  pay_r C B g hf (B.γ (g.pull q hq) m z)

lemma deduction (hf : Paper M f) (m : B.Edit) :
    (C.mint B).deduction f m = B.deduction (f.pull q hq) m :=
  pay_r C B f hf (fun ω => halfDist (m ω) 0 / f (TimeGroup.map q (lab ω)) ^ 2)

theorem law [HS.TraceAPI] (h : B.Law) : (C.mint B).Law where
  proj := (TimeGroup.kappa_preserving q hq).comp h.proj
  pool := h.pool
  trace := HS.TraceAPI.post C.π h.trace C.norm (fun x _ y _ => (map_sub ..).symm)
  jensen_h := fun hf => h.jensen_h (C.paper hf)
  jensen_v := fun hf => h.jensen_v (C.paper hf)
  backed hf hm := h.backed (C.paper hf) hm
  rate hf hm := h.rate (C.paper hf) hm
  solar hf x hx := by
    erw [C.fare]
    exact h.solar (C.paper hf) x hx
  mid hf hm hn := by
    erw [C.save B hf]
    exact h.mid (C.paper hf) hm hn
  upper hf hm a b ha hb x := by
    dsimp only
    erw [C.fare, C.charge B _ _ _ hf]
    exact h.upper (C.paper hf) hm a b ha hb x
  combine hf hg sep hm hn a b ha hb x := by
    dsimp only
    erw [C.charge B _ _ _ hf, C.charge B _ _ _ hg]
    exact h.combine (C.paper hf) (C.paper hg) (fun _ => sep _) hm hn a b ha hb x

variable {X : Type} [PseudoMetricSpace X] (F : Fleet M' μ lab X)

def fleet : Fleet M μ (TimeGroup.map q ∘ lab) X where
  I := F.I
  U := F.U
  B i := C.mint (F.B i)
  path := F.path

theorem ready [HS.TraceAPI] {d c χ} (h : F.Ready d c χ) : (C.fleet F).Ready d c χ :=
  ⟨fun i => C.law _ (h.law i), h.scale, h.grades, h.intercept⟩

theorem sees {D} (h : F.Sees (f.pull q hq) D) : (C.fleet F).Sees f D := h

theorem swims (hf : Paper M f) {N ε χ j} (h : F.Swims (f.pull q hq) N ε χ j) :
    (C.fleet F).Swims f N ε χ j := by
  obtain ⟨m,a,hm,ha,hd,hj⟩ := h
  refine ⟨m,a,?_,ha,hd,hj⟩
  refine hm.mono fun i hi => ?_
  change (C.mint (F.B i)).Earn _ _ (_ - (C.mint (F.B i)).deduction f _)
  rw [C.deduction _ hf]
  exact hi

end Console
end OAI.NumberTheory.Langlands.BlochKato.SR
