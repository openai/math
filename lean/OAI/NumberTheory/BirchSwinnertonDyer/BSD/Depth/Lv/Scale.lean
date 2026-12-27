module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Eval

/-! # Unit coordinates

For positive-radius disks, express the weight condition as
overconvergence in the unit coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.Bound

namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C]
  {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] {X Y Z : Formal C}

def scale (s : 𝕜) (f : X ⟶ Y) : X ⟶ Y :=
  fun n => s^n • f n

@[simp] theorem scale_apply (s : 𝕜) (f : X ⟶ Y) (n) :
    scale s f n = s^n • f n := rfl

@[simp] theorem scale_one (f : X ⟶ Y) : scale (1:𝕜) f = f := by ext; simp
@[simp] theorem scale_scale (s t : 𝕜) (f : X ⟶ Y) :
    scale s (scale t f) = scale (s*t) f := by ext; simp [mul_pow,smul_smul]

theorem scale_id (s : 𝕜) : scale s (𝟙 X) = 𝟙 X := by
  ext n; cases n <;> simp [Formal.id_apply]

theorem scale_add (s : 𝕜) (f g : X ⟶ Y) :
    scale s (f+g) = scale s f + scale s g := by ext; simp [smul_add]

theorem scale_comp (s : 𝕜) (f : X ⟶ Y) (g : Y ⟶ Z) :
    scale s (f ≫ g) = scale s f ≫ scale s g := by
  ext n
  rw [scale_apply,Formal.comp_apply,Formal.comp_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp => by
    rw [scale_apply,scale_apply,Linear.smul_comp,Linear.comp_smul,smul_smul,
      ← pow_add,Finset.mem_antidiagonal.mp hp]

variable [CostCat C]

theorem eval_scale (s z : 𝕜) (f : X ⟶ Y) :
    Formal.eval (scale s f) z = Formal.eval f (z*s) :=
  tsum_congr fun _ => by rw [scale_apply,smul_smul,mul_pow]

variable {I : Type*} {u w : I → ℝ} {A B : I → C} {F : ∀ i, Series (A i) (B i)}

theorem lWeight_unit_iff :
    LWeight 1 u w F ↔
      ∃ c > (0:ℝ), Weight (fun p : I × ℕ => |u p.1| + ell p.2)
        (fun p => w p.1 - c * p.2) (fun p => F p.1 p.2) :=
  exists_congr fun _ => and_congr Real.one_lt_exp_iff Iff.rfl

variable [CostLinear 𝕜 C]

theorem LWeight.scale {r : ℝ} {s : 𝕜} (h : LWeight (r*‖s‖) u w F) (hs : s ≠ 0) :
    LWeight r u w (fun i => scale s (F i)) := by
  obtain ⟨b,hb,h⟩ := h.coeffs
  have hs' := norm_pos_iff.mpr hs
  have hb' : r < Real.exp (b - Real.log ‖s‖) := by
    rwa [Real.exp_sub,Real.exp_log hs',lt_div_iff₀ hs']
  have e (n : ℕ) : ‖s^n‖ ≤ Real.exp (n * Real.log ‖s‖) := by
    rw [norm_pow,Real.exp_nat_mul,Real.exp_log hs']
  exact LWeight.of_coeffs hb'
    ((h.smul fun p => e p.2).of_le fun _ => le_of_eq (by ring))

theorem lWeight_scale_iff {s : 𝕜} (hs : s ≠ 0) :
    LWeight 1 u w (fun i => scale s (F i)) ↔ LWeight ‖s‖ u w F := by
  constructor
  · intro h
    have g : LWeight ‖s‖ u w (fun i => scale s⁻¹ (scale s (F i))) :=
      LWeight.scale (by simpa [hs] using h) (inv_ne_zero hs)
    simpa [hs] using g
  · intro h
    exact LWeight.scale (by simpa using h) hs

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
