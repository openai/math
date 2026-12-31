module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Estimates for continuous (multi)linear maps

Application, composition, and testing (`of_clm`: control images of
all vectors of size at most one in the gauge to control the map).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

open scoped Est

variable {G : Gauge} {a b : ℋ ℝ} {K : Scale} {p q : ℝ}
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F H : ℋ (Type*)}
  [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace 𝕜 E]
  [∀ [Cur], SeminormedAddCommGroup F] [∀ [Cur], NormedSpace 𝕜 F]
  [∀ [Cur], SeminormedAddCommGroup H] [∀ [Cur], NormedSpace 𝕜 H]

section

variable {A : ℋ (F →L[𝕜] H)} {B : ℋ (E →L[𝕜] F)}

namespace Gauge.Dom

@[est] theorem clm_apply {x : ℋ E} (hB : G.Dom B a) (hx : G.Dom x b) :
    G.Dom (B x) (a*b) :=
  (hB.norm.mul hx.norm).mono_left (Ev.all ((B.le_opNorm x).trans (le_abs_self _)))

@[est] theorem clm_comp (hA : G.Dom A a) (hB : G.Dom B b) :
    G.Dom (A.comp B) (a*b) :=
  (hA.norm.mul hB.norm).mono_left (Ev.all ((A.opNorm_comp_le B).trans (le_abs_self _)))

variable [NormedAlgebra ℝ 𝕜]

theorem of_clm (h : ∀ x : ℋ E, G.Dom x 1 → G.Dom (B x) a) :
    G.Dom B a := by
  obtain ⟨c, hc, h₀⟩ := uniform (G := G) (p := fun x : E => ‖x‖ = 1)
    (x := ⇑B) (a := fun _ => a)
    (fun x hx => h x (.of_le (hx.mono fun e => by rw [e, abs_one])))
  refine hc.apply ?_
  evt [h₀]
  exact B.opNorm_le_of_unit_norm (mul_nonneg (zero_le_one.trans h₀.1) (abs_nonneg _)) h₀.2

theorem of_clm_scaled (hb : Ev (b ≠ 0))
    (h : ∀ x : ℋ E, G.Dom x b → G.Dom (B x) a) :
    G.Dom B (a/b) := by
  refine of_clm fun x hx => ?_
  let s : ℋ 𝕜 := algebraMap ℝ 𝕜 b
  have hs : G.Dom s b := of_le (Ev.all (norm_algebraMap' _ _).le)
  have hm := h (s • x) ((hs.smul hx).congr_right (Ev.all (mul_one _)))
  have ht : G.Dom s⁻¹ b⁻¹ := by
    refine of_le (Ev.all ?_)
    intro
    rw [norm_inv, norm_algebraMap', abs_inv]
    exact le_rfl
  refine ((ht.smul hm).congr_right (Ev.all (div_eq_inv_mul ..).symm)).congr ?_
  evt [hb]
  dsimp only [s]
  rw [map_smul, inv_smul_smul₀ _]
  exact (map_ne_zero _).mpr hb

end Gauge.Dom

namespace Scale.Bd

@[est] theorem clm_apply {x : ℋ E} (hB : K.Bd p B) (hx : K.Bd q x) :
    K.Bd (p+q) (B x) :=
  (hB.norm.mul hx.norm).mono_left (Ev.all ((B.le_opNorm x).trans (le_abs_self _)))

@[est] theorem clm_comp (hA : K.Bd p A) (hB : K.Bd q B) :
    K.Bd (p+q) (A.comp B) :=
  (hA.norm.mul hB.norm).mono_left (Ev.all ((A.opNorm_comp_le B).trans (le_abs_self _)))

variable [NormedAlgebra ℝ 𝕜]

theorem of_clm (h : ∀ x : ℋ E, K.Bd 0 x → K.Bd p (B x)) :
    K.Bd p B :=
  of_dom (Gauge.Dom.of_clm (fun x hx => (h x (zero_iff.mpr hx)).dom))

theorem of_clm_scaled (h : ∀ x : ℋ E, K.Bd q x → K.Bd p (B x)) :
    K.Bd (p-q) B :=
  of_dom ((Gauge.Dom.of_clm_scaled (Ev.all (Real.rpow_pos_of_pos K.pos _).ne')
    (fun x hx => (h x (of_dom hx)).dom)).congr_right (Ev.all (Real.rpow_sub K.pos _ _).symm))

end Scale.Bd

end

section
variable {ι : Type*} [Fintype ι] {Es : ℋ (ι → Type*)}
  [∀ [Cur] (i : ι), SeminormedAddCommGroup (Es i)]
  [∀ [Cur] (i : ι), NormedSpace 𝕜 (Es i)]
variable {A : ℋ (ContinuousMultilinearMap 𝕜 Es F)} {x : ℋ (∀ i, Es i)}

@[est] theorem Gauge.Dom.cmlm_apply (hA : G.Dom A a) (hx : G.Dom x b) :
    G.Dom (A x) (a * b ^ Fintype.card ι) :=
  (hA.norm.mul (hx.norm.pow _)).mono_left (Ev.all
    ((A.le_opNorm_mul_pow_card_of_le le_rfl).trans (le_abs_self _)))

@[est] theorem Scale.Bd.cmlm_apply (hA : K.Bd p A) (hx : K.Bd q x) :
    K.Bd (p+q*Fintype.card ι) (A x) :=
  (hA.norm.mul (hx.norm.pow _)).mono_left (Ev.all
    ((A.le_opNorm_mul_pow_card_of_le le_rfl).trans (le_abs_self _)))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
