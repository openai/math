module

public import OAI.NumberTheory.Langlands.GlimAttr
public import OAI.NumberTheory.Langlands.UFrame.Real

/-!
# Rewriting lemmas for glim

Use `simp only [glim_rules]` to push `glim` through arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Pulse

variable [Scope]
variable (x y : ∀ [Tick], ℝ)

attribute [glim_rules] glim_grep

@[glim_rules low]
lemma glim_std (a : ℝ) : glim a = uf.std a := rfl

@[glim_rules] lemma glim_zero : glim (fun [Tick] => (0 : ℝ)) = 0 := rfl

@[glim_rules] lemma glim_one : glim (fun [Tick] => (1 : ℝ)) = 1 := rfl

@[glim_rules] lemma glim_ofNat (n : ℕ) [n.AtLeastTwo] :
    glim (fun [Tick] => (ofNat(n) : ℝ)) = ofNat(n) := rfl

@[glim_rules] lemma glim_add : glim (x + y) = glim x + glim y := rfl

@[glim_rules] lemma glim_sub : glim (x - y) = glim x - glim y := rfl

@[glim_rules] lemma glim_mul : glim (x * y) = glim x * glim y := rfl

@[glim_rules] lemma glim_div : glim (x / y) = glim x / glim y := rfl

@[glim_rules] lemma glim_neg : glim (-x) = -glim x := rfl

@[glim_rules] lemma glim_abs : glim |x| = |glim x| := rfl

@[glim_rules] lemma glim_inv : glim (x⁻¹) = (glim x)⁻¹ := rfl

@[glim_rules] lemma glim_max : glim (max x y) = max (glim x) (glim y) := rfl

@[glim_rules] lemma glim_min : glim (min x y) = min (glim x) (glim y) := rfl

@[glim_rules] lemma glim_pow (n : ℕ) : glim (x^n) = glim x ^ n := rfl

@[glim_rules] lemma glim_zpow (n : ℤ) : glim (x^n) = glim x ^ n := rfl

@[glim_rules] lemma glim_rpow : glim (x^y) = glim x ^ glim y := rfl

@[glim_rules] lemma glim_sqrt : glim (Real.sqrt x) = (glim x).sqrt := rfl

@[glim_rules] lemma glim_exp : glim (Real.exp x) = (glim x).exp := rfl

@[glim_rules] lemma glim_log : glim (Real.log x) = (glim x).log := rfl

end OAI.Logic.Langlands.Pulse
