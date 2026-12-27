module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Altitude

/-!
# Normalized Taylor coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open Real

/-- The exponential type penalty for full passage. -/
def headwind (T : ℝ) (z : ℂ) : ℝ :=
  max (-(0.08 * T) * z.re) (-(2 * T) * z.re)

/-- Normalization of Taylor coefficients, log scalar (B positive in applications). -/
def tag (T B : ℝ) (z : ℂ) (l : ℕ) : ℝ :=
  -headwind T z + log (l.factorial / B^l)

/-- Normalization of Taylor coefficients. -/
def token (T B : ℝ) (z : ℂ) (l : ℕ) : ℂ :=
  ↑(exp (tag T B z l))

section

variable (T B : ℝ) (z : ℂ) (l : ℕ)

theorem token_ne : token T B z l ≠ 0 := by unfold token; exact_mod_cast (exp_pos _).ne'

theorem norm_token : ‖token T B z l‖ = exp (tag T B z l) := by
  rw [token, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

theorem tag_zero : tag T B z 0 = -headwind T z := by simp [tag]

theorem token_eq (p : 0 < B) :
    token T B z l = ((exp (-headwind T z) * (l.factorial / B^l) : ℝ) : ℂ) := by
  rw [token, tag, exp_add, exp_log (by positivity)]

end

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable [Linear ℂ C] [CostLinear ℂ C]
variable (T B : ℝ) (z : ℂ) (l : ℕ) {X Y Z : EntCat C}

/-- Taylor coefficient (static arrow). -/
def specimen (W : X ⟶ Y) : X.seq.base.prop ⟶ Y.seq.base.prop :=
  (EntCat.forget C).map ((EntCat.center z 1).map W) l

theorem specimen_mat (W : X ⟶ Y) :
    (specimen z l W).mat = (W.mat.center z 1).coeff l := rfl

theorem specimen_head (W : X ⟶ Y) :
    specimen z 0 W = (EntCat.eval z).map W := EntCat.center_head z 1 W

theorem specimen_pre {U V : PropCat C} (f : U ⟶ V) (W : (EntCat.static C).obj V ⟶ Y) :
    specimen z l ((EntCat.static C).map f ≫ W) = f ≫ specimen z l W := by
  rw [specimen, Functor.map_comp, EntCat.center_static, Functor.map_comp,
    EntCat.forget_static, Formal.const_comp_apply]
  rfl

theorem specimen_post {U V : PropCat C} (W : X ⟶ (EntCat.static C).obj U) (f : U ⟶ V) :
    specimen z l (W ≫ (EntCat.static C).map f) = specimen z l W ≫ f := by
  rw [specimen, Functor.map_comp, EntCat.center_static, Functor.map_comp,
    EntCat.forget_static, Formal.comp_const_apply]
  rfl

/-- Normalized Taylor coefficient (static arrow). -/
def voucher (W : X ⟶ Y) : X.seq.base.prop ⟶ Y.seq.base.prop :=
  token T B z l • specimen z l W

theorem voucher_mat (W : X ⟶ Y) :
    (voucher T B z l W).mat = token T B z l • (W.mat.center z 1).coeff l := rfl

theorem voucher_head (W : X ⟶ Y) :
    voucher T B z 0 W = token T B z 0 • (EntCat.eval z).map W := by
  rw [voucher, specimen_head]

theorem voucher_pre {U V : PropCat C} (f : U ⟶ V) (W : (EntCat.static C).obj V ⟶ Y) :
    voucher T B z l ((EntCat.static C).map f ≫ W) = f ≫ voucher T B z l W := by
  rw [voucher, specimen_pre, voucher, Linear.comp_smul]

theorem voucher_post {U V : PropCat C} (W : X ⟶ (EntCat.static C).obj U) (f : U ⟶ V) :
    voucher T B z l (W ≫ (EntCat.static C).map f) = voucher T B z l W ≫ f := by
  rw [voucher, specimen_post, voucher, Linear.smul_comp]

theorem Pinned.voucher_pre {f : X ⟶ Y} (h : Pinned f) (W : Y ⟶ Z) :
    voucher T B z l (f ≫ W) = (EntCat.head C).map f ≫ voucher T B z l W := by
  nth_rw 1 [← h.back]
  exact Windows.voucher_pre T B z l ((EntCat.head C).map f) W

theorem Pinned.voucher_post {f : Y ⟶ Z} (h : Pinned f) (W : X ⟶ Y) :
    voucher T B z l (W ≫ f) = voucher T B z l W ≫ (EntCat.head C).map f := by
  nth_rw 1 [← h.back]
  exact Windows.voucher_post (U := Y.seq.base.prop) T B z l W ((EntCat.head C).map f)

theorem tag_change (B' : ℝ) (h : 0 < B) (h' : 0 < B') :
    tag T B' z l = log ((B/B')^l) + tag T B z l := by
  have hp : 0 < (l.factorial : ℝ) := by positivity
  rw [tag,tag,div_pow,log_div hp.ne' (by positivity),log_div (by positivity) (by positivity),
    log_div hp.ne' (by positivity)]
  ring

theorem voucher_change (W : X ⟶ Y) (B' : ℝ) (h : 0 < B) (h' : 0 < B') :
    voucher T B' z l W = (((B/B')^l : ℝ) : ℂ) • voucher T B z l W := by
  rw [voucher,voucher,smul_smul,token,token,tag_change T B z l B' h h',
    exp_add,exp_log (by positivity),Complex.ofReal_mul]

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
