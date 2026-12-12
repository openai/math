module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatible

/-!
# Constants and linear changes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [DecidableEq I] {δ : CDer} {s : X → Slot δ E} {f g : X → E}

variable [Plots X] [Plots E]

lemma calm_fixed (hz : HolIsoAt z x) (s : X → Slot δ E) (c v : E)
    (h : ∀ᶠ y in 𝓝 x, (s y).act c = v) :
    DerivationCompatible z s (fun _ => c) x := by
  have e : coefficientDeriv z s (fun _ => c) =ᶠ[𝓝 x] fun _ => v := by simpa [funext (coefficientDeriv_const z s c)]
  refine ⟨regAt_const,regAt_const.congr e.symm, fun i => ?_⟩
  rw [ax_congr hz e,ax_const,funext (ax_const z i c),coefficientDeriv_zero]

variable [NormedSpace ℝ E] [IsHolModel E] [CompleteSpace E]

lemma fixed_of_calm (hz : HolIsoAt z x) {c : E} (h : ∀ᶠ y in 𝓝 x, DerivationCompatible z s (fun _ => c) y) :
    ∀ᶠ y in 𝓝 x, (s y).act c = (s x).act c := by
  have p := h.self_of_nhds.good
  rw [funext (coefficientDeriv_const z s c)] at p
  refine const_of_ax hz p (h.mono fun y hy i => ?_)
  rw [← funext (coefficientDeriv_const z s c),hy.comm,funext (ax_const z i c),coefficientDeriv_zero]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [DecidableEq I] in
lemma coefficientDeriv_linear (hz : HolIsoAt z x) (hf : HolAt f x)
    (L : E →L[ℂ] F) (t : X → Slot δ F)
    (h : ∀ v, (t x).act (L v) = L ((s x).act v)) :
    coefficientDeriv z t (fun y => L (f y)) x = L (coefficientDeriv z s f x) := by
  rw [coefficientDeriv,h,chart_clm hz hf,coefficientDeriv,map_sub]

variable [NormedSpace ℝ F] [Plots F] [IsHolModel F]

lemma DerivationCompatible.linear (h : DerivationCompatible z s f x) (hz : HolIsoAt z x)
    (L : E →L[ℂ] F) (t : X → Slot δ F)
    (p : ∀ y v, (t y).act (L v) = L ((s y).act v)) :
    DerivationCompatible z t (fun y => L (f y)) x := by
  have ev := hz.eventually.and h.hol.eventually
  have e := ev.mono fun y r => coefficientDeriv_linear r.1 r.2 L t (p y)
  refine ⟨(regAt_clm L).comp h.hol,((regAt_clm L).comp h.good).congr (EventuallyEq.symm e),
    fun i => ?_⟩
  have a (g : X → E) (y : X) (hy : HolIsoAt z y) (hg : HolAt g y) :
      ax z i (fun y => L (g y)) y = L (ax z i g y) :=
    chart_clm hy hg L _
  rw [ax_congr hz e,a _ x hz h.good,h.comm,
      coefficientDeriv_congr hz (ev.mono fun y r => a f y r.1 r.2),
      coefficientDeriv_linear hz (ax_hol hz h.hol i) L t (p x)]

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
