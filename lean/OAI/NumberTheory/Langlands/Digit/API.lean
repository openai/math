module

public import OAI.NumberTheory.Langlands.Digit.DirectPi

/-!
# Physical geometry API
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands


open Function

/-- Coherence for finitely generated lattices on a finite p-group label. -/
class Coherent (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] : Prop where
  boxSmall {V : Raw p (DA p D)} (hV : IsLat V) (hfg : V.FG)
      {N : Submodule (AinfC p) (Loc p (DA p D) ⧸ V)} :
    N.FG → BoxSmall p N
  gap_zero {U V : Raw p (DA p D)} :
    IsLat U → IsLat V → V.FG → boxGap p U V = 0 → U ≤ V
  fg_inf_comap {V : Raw p (DA p D)} (hV : IsLat V) (hfg : V.FG)
      {N : Type} [AddCommGroup N] [Module (AinfC p) N]
      {U : Submodule (AinfC p) N} (hU : U.FG)
      (f : N →ₗ[AinfC p] Loc p (DA p D)) :
    (U ⊓ V.comap f).FG

/-- Main physical geometry API. -/
class API : Prop extends ShellAPI where
  slope_DA (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] [PPower p D] :
    slope p (DA p D) = Real.log (Nat.card D) / logP p
  coherent (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] [PPower p D] :
    Coherent p D

export API (slope_DA)
attribute [instance] API.coherent

variable {p : ℕ} [Fact p.Prime] {D E : Type} [AddCommGroup D] [AddCommGroup E]

variable (p D) in
lemma mass_physical [API] [Finite D] [PPower p D] :
    (physical p D).mass = Real.log (Nat.card D) := by
  change max (0 - -logP p) 0 * slope p (DA p D) = _
  rw [slope_DA, sub_neg_eq_add, zero_add, max_eq_left (logP_pos p).le]
  exact mul_div_cancel₀ _ (logP_pos p).ne'

lemma fg_inf [Coherent p D] {U V : Raw p (DA p D)}
    (hv : IsLat V) (hV : V.FG) (hU : U.FG) : (U ⊓ V).FG :=
  Coherent.fg_inf_comap hv hV hU LinearMap.id

lemma fg_comap [Coherent p D] {V : Raw p (DA p D)} (hv : IsLat V) (hV : V.FG)
    {N : Type} [AddCommGroup N] [Module (AinfC p) N] [Module.Finite (AinfC p) N]
    {f : Loc p N →ₗ[AinfC p] Loc p (DA p D)} (hf : IsLat (V.comap f)) : (V.comap f).FG := by
  obtain ⟨q, _, _, h⟩ := isLat_iff.mp hf
  rw [← inf_eq_right.mpr h]
  exact Coherent.fg_inf_comap hv hV (fg_qshift fg_std q) _

variable {a b : ℝ} {U V : DShell p D}

lemma FGOn.sup (hU : FGOn U a b) (hV : FGOn V a b) : FGOn (U ⊔ V) a b where
  step := hU.step.map₂ hV.step (· ⊔ ·)
  isLat _ h := (hU.isLat h).sup (hV.isLat h)
  fg _ h := (hU.fg h).sup (hV.fg h)

lemma FGOn.inf [Coherent p D] (hU : FGOn U a b) (hV : FGOn V a b) : FGOn (U ⊓ V) a b where
  step := hU.step.map₂ hV.step (· ⊓ ·)
  isLat _ h := (hU.isLat h).inf (hV.isLat h)
  fg _ h := fg_inf (hV.isLat h) (hV.fg h) (hU.fg h)

lemma FGOn.qshift (hU : FGOn U a b) {r : ℝ → ℚ} (h : StepOn r (Set.Ioc a b)) :
    FGOn (fun u => qshift (r u) (U u)) a b where
  step := h.map₂ hU.step Digit.qshift
  isLat _ hu := (hU.isLat hu).qshift _
  fg _ hu := fg_qshift (hU.fg hu) _

lemma fgOn_std [Finite D] : FGOn (fun _ => std p (DA p D)) a b where
  step := StepOn.const _
  isLat _ _ := isLat_std ..
  fg _ _ := fg_std

lemma FGOn.direct (hU : FGOn U a b) {W : DShell p E} (hW : FGOn W a b) :
    FGOn (direct U W) a b where
  step := hU.step.map₂ hW.step dprod
  isLat _ h := (hU.isLat h).dprod (hW.isLat h)
  fg _ h := ((hU.fg h).map _).sup ((hW.fg h).map _)

variable [Finite D] [PPower p D] [Finite E] [PPower p E]
variable [API]

lemma FGOn.project (hU : FGOn U a b) {f : D →+ E} (hf : Surjective f) :
    FGOn (project f U) a b where
  step := hU.step.map (Submodule.map _)
  isLat _ h := (hU.isShellOn.project hf).isLat h
  fg _ h := (hU.fg h).map _

lemma FGOn.restrict (hU : FGOn U a b) {f : E →+ D} (hf : Injective f) :
    FGOn (restrict f U) a b where
  step := hU.step.map (Submodule.comap _)
  isLat _ h := (hU.isShellOn.restrict hf).isLat h
  fg _ h := fg_comap (hU.isLat h) (hU.fg h) ((hU.isShellOn.restrict hf).isLat h)

end OAI.NumberTheory.Langlands.Digit
