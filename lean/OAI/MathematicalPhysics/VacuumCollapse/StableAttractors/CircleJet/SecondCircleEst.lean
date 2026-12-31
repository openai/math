module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet.SecondCircleJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# The Hessian spike

Leading estimates from the circle-jet calculation. The potentially
unbounded Hessian term has rank-one form in the two derivative
indices. Its amplitude kW is the frequency times a second angle
derivative. kW times the phase covector agrees to leading order
with the gradient of `B`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "θ" => Sum.inr ()

section
variable (k : ℝ) (φ : X 4 → ℝ) (V : X 4 × ℝ → E) (x : X 4)

def graph (k : ℝ) (φ : X 4 → ℝ) (x : X 4) := (x, k * φ x)

def wave := k⁻¹ • V (graph k φ x)

def B := pd θ V (graph k φ x)

def W := pd θ (pd θ V) (graph k φ x)

variable {k φ V x}

theorem B_reg {n : ℕ∞} (hp : CAt n φ x) (hv : CAt (n+1) V (graph k φ x)) :
    CAt n (B k φ V) x := /-impl-/
  (hv.pd θ le_rfl).chain (contDiffAt_id.prodMk (contDiffAt_const.mul hp))

theorem dark (h : ∀ r, V (x, r) = 0) :
    B k φ V x = 0 ∧ W k φ V x = 0 := /-impl-/ by
  have next {f : X 4 × ℝ → E} (h : ∀ r, f (x, r) = 0) (r) :
      pd θ f (x, r) = 0 := by
    by_cases hd : DifferentiableAt ℝ f (x, r)
    · simp [pd_inr () hd, h]
    · simp [pd, fderiv_zero_of_not_differentiableAt hd]
  exact ⟨next h _, next (next h) _⟩

-- begin internal

private theorem turned_zero : turned k φ 0 = graph k φ :=
  funext fun _ => by simp [turned, graph]

private theorem tone_zero : tone k⁻¹ k φ V 0 = wave k φ V :=
  funext fun _ => by rw [tone, turned_zero]; rfl

-- end internal

end

variable {K : Scale} {φ : ℋ (X 4 → ℝ)} {V : ℋ (X 4 × ℝ → E)} {x : ℋ (X 4)} {d r : ℋ ℝ}

/-- `B` and `W` estimate the leading derivatives. `d` = phase drift size,
`r` = profile cost. -/
structure Leading (K : Scale) (φ : ℋ (X 4 → ℝ)) (V : ℋ (X 4 × ℝ → E))
    (x : ℋ (X 4)) (d r : ℋ ℝ) : Prop where
  amp : K.g.Dom (B K.val φ V x) r
  kick : K.g.Dom (W K.val φ V x) r
  slope (i) : K.g.Dom
    (pd i (B K.val φ V) x - pd i φ x • (K.val • W K.val φ V x)) r
  reg : Ev (CAt 2 (wave K.val φ V) x)
  val : K.g.Dom (wave K.val φ V x) (K.val⁻¹ * r)
  first (i) : K.g.Dom (pd i (wave K.val φ V) x) (d*r)
  second (i j) : K.g.Dom (pd i (pd j (wave K.val φ V)) x -
    (pd i φ x * pd j φ x) • (K.val • W K.val φ V x)) (d*r)

theorem one_less {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F ι]
    {G : Gauge} {f : ℋ (F → E)} {t : ℋ F} (l : ℕ∞) (h : G.Drift (l+1) f t 1 r) (i) :
    G.Sym l (pd i f) t 1 r := /-impl-/ by
  simpa only [Pi.one_apply, mul_one] using! h.pd i le_rfl

/-- The profiled Hessian term, with errors at size 'phase drift d × profile cost r'. -/
theorem leading (hd : Ev (1 ≤ d)) (hp : K.g.Drift 2 φ x 1 d)
    (hv : K.g.Sym 2 V (graph K.val φ x) 1 r) : Leading K φ V x d r := /-impl-/ by
  have hp₁ := one_less 1 hp
  have hv₁ := one_less 1 hv.drift
  have hp₂ i j := (one_less 0 (hp₁ j).drift i).val
  have hv₂ i j := (one_less 0 (hv₁ j).drift i).val
  have hv' : K.g.Sym 2 V (turned K.val φ 0 x) 1 r := by simpa only [turned_zero]
  have h₂ := (hp.uc 2 le_rfl).and (hv'.uc 2 le_rfl)
  have h₁ := (hp.uc 1 (by decide)).and (hv'.uc 1 (by decide))
  have hk : K.g.Dom K.val⁻¹ d := .of_le <| hd.mono fun h =>
    (show ‖K.val⁻¹‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr K.pos)]
      exact inv_le_one_of_one_le₀ K.one_lt.le).trans (h.trans (le_abs_self _))
  refine ⟨(hv₁ θ).val, hv₂ θ θ, fun i => ?_, ?_, .smul .refl hv.val,
    fun i => ?_, fun i j => ?_⟩
  · refine (hv₂ (Sum.inl i) θ).congr ?_
    evt [h₂] with h
    unfold B W
    rw [← turned_zero, through (h.1.lower (by decide)) (h.2.pd θ le_rfl),
      smul_smul, mul_comm K.val, add_sub_cancel_right]
  · evt [h₂] with h
    rw [← tone_zero]
    exact tone_reg h.1 h.2
  · refine ((hk.smul (hv₁ (Sum.inl i)).val).add ((hp₁ i).val.smul (hv₁ θ).val)).congr ?_
    evt [h₁] with h
    rw [← tone_zero, ← turned_zero, pd_tone (inv_mul_cancel₀ K.pos.ne') h.1 h.2]
  · refine ((hk.smul (hv₂ (Sum.inl i) (Sum.inl j))).add
      ((((hp₂ i j).smul (hv₁ θ).val).add ((hp₁ i).val.smul (hv₂ (Sum.inl j) θ))).add
        ((hp₁ j).val.smul (hv₂ (Sum.inl i) θ)))).congr ?_
    evt [h₂] with h
    rw [← tone_zero, W, ← turned_zero, pd_pd_tone (inv_mul_cancel₀ K.pos.ne') h.1 h.2,
      smul_smul, mul_assoc K.val, mul_comm K.val, add_sub_cancel_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet
