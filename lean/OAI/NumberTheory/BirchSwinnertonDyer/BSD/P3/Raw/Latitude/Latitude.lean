module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Time translation and propagation

Translation of arbitrary guard data in the rightward time direction
(both signs allowed), using the scale symmetries of similarity and
archimedean distance. Used in Coins exactly to get uniformity of
travel costs.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Latitude

open P2 Rx Guard MeasureTheory Real
open scoped ENNReal
variable {F : Level} {P Q : Rx} (a : ℝ)

def shift (P : Rx) : Rx := ⟨P.seam.left ⟨a,1⟩,P.x,P.y⟩

lemma level (hp : P.AtLevel F) : (shift a P).AtLevel F :=
  ⟨hp.seam.left _,hp.x,hp.y⟩

def push : F.Time ≃ F.Time := Equiv.mulLeft ⟨a,1⟩

lemma push_t (z : F.Time) : (push a z).t = a + z.t := rfl

lemma push_g (z : F.Time) : (push a z).g = z.g := one_mul _

def lift : Point F ≃ Point F := Equiv.optionCongr (push a)

lemma shift_add : shift a (P+Q) = shift a P + shift a Q := rfl

lemma down (hp : P.AtLevel F) (z : F.Time) :
    (shift a P).seam.down F (push a z) = P.seam.down F z := by
  rw [shift,hp.seam.down_left]
  simp [push]

lemma depth_shift (hp : P.AtLevel F) (v : Place F) (x : Point F) :
    depth v (shift a P) (lift a x) = depth v P x := by
  rcases x with (_|x)
  · rfl
  exact down a hp _

section

variable (w : FPlace F)

lemma weight_shift (hp : P.AtLevel F) (v : Place F) (x : Point F) :
    weight w v (shift a P) (lift a x) = weight w v P x := by
  rcases x with (_|x)
  · rfl
  exact congrArg ENNReal.ofReal (down a hp x)

lemma M_lift (x y : Point F) :
    M w (lift a x) (lift a y) = ENNReal.ofReal (exp a) * M w x y := by
  have e (x : Point F) : radius (lift a x) = ENNReal.ofReal (exp a) * radius x := by
    rcases x with (_|x)
    · exact (ENNReal.mul_top (by positivity)).symm
    change ENNReal.ofReal (exp (a+x.t)) = _
    rw [exp_add, ENNReal.ofReal_mul (by positivity)]
    rfl
  have k : indices w (lift a x) (lift a y) = indices w x y := by
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    exact indices_mul_left w _ _ _
  rw [M,M,k,e,e,← mul_min]
  ac_rfl

lemma lift_orbit (z : F.Time) (x : Point F) :
    lift a x ∈ points (orbit w (push a z)) ↔ x ∈ points (orbit w z) := by
  rcases x with (_|x)
  · simp [lift]
  change some (push a x) ∈ _ ↔ _
  rw [some_mem_points, some_mem_points]
  exact sameOrbit_mul_left_iff

lemma finiteSum_shift (hp : P.AtLevel F) (v : Place F) (z : F.Time) (x y : Point F) :
    finiteSum w v (orbit w (push a z)) (shift a P) (lift a x) (lift a y) =
      ENNReal.ofReal (exp a) * finiteSum w v (orbit w z) P x y := by
  let e : points (orbit w z) ≃ points (orbit w (push a z)) :=
    (lift a).subtypeEquiv fun _ => (lift_orbit a w z _).symm
  rw [finiteSum,finiteSum,← e.tsum_eq,← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [show (e t).val = lift a t.val from rfl,
    weight_shift _ _ hp, M_lift, M_lift, ← mul_min, mul_left_comm]

lemma fin (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    cost F (.finite w) (shift a P) (shift a Q) ≤
      ENNReal.ofReal (exp a) * cost F (.finite w) P Q := by
  rw [cost_fin_le]
  intro b
  obtain ⟨b,rfl⟩ := (push a).surjective b
  rw [push_g]
  intro x hx y hy dx dy
  obtain ⟨x,rfl⟩ := (lift a).surjective x
  obtain ⟨y,rfl⟩ := (lift a).surjective y
  rw [lift_orbit] at hx hy
  rw [depth_shift a hp] at dx
  rw [depth_shift a hq] at dy
  rw [← shift_add, finiteSum_shift _ _ (hp.add hq)]
  exact mul_le_mul' le_rfl (finiteSum_le_cost w b hx hy dx dy)

end

section

lemma bill (z : ℝ) (x : ℝ≥0∞) :
    x / ENNReal.ofReal |exp (-a)*z| =
      ENNReal.ofReal (exp a) * (x / ENNReal.ofReal |z|) := by
  rw [abs_mul, abs_of_pos (exp_pos _), ENNReal.ofReal_mul (by positivity)]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
    exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos _),inv_inv,mul_left_comm]

lemma ray_sum (g : F.G) (hp : P.AtLevel F) (z : ℝ) :
    (∫⁻ t : ℝ, ray g (shift a P) (exp (-a)*z) t) =
      ENNReal.ofReal (exp a) * ∫⁻ t, ray g P z t := by
  rw [← lintegral_add_left_eq_self _ a, ← lintegral_const_mul _ (measurable_ray ..)]
  refine lintegral_congr fun t => ?_
  rw [ray,ray, show (⟨a+t,g⟩ : F.Time) = push a ⟨t,g⟩ from TimeType.ext rfl (push_g a _).symm,
    down a hp, neg_add, exp_add, ←mul_sub, bill]

variable (w : IPlace F) (g : F.G)

lemma eval_shift (hp : P.AtLevel F) (z : ℝ) :
    archEval w g (shift a P) (exp (-a)*z) =
      ENNReal.ofReal (exp a) * archEval w g P z := by
  rw [archEval,archEval,bill,←mul_neg,ray_sum _ _ hp,ray_sum _ _ hp, mul_add]
  rw [←mul_add]
  simp only [div_eq_mul_inv,mul_assoc]
  rfl

lemma lift_chart (x : Point F) :
    lift a x ∈ points (chart w g) ↔ x ∈ points (chart w g) := by
  rcases x with (_|x)
  · simp [lift]
  change some (push a x) ∈ _ ↔ _
  rw [some_mem_points, some_mem_points, mem_chart, mem_chart, push_g]

lemma coord_lift (x : Point F) :
    coord g (lift a x) = exp (-a)*coord g x := by
  rcases x with (_|x)
  · exact (mul_zero _).symm
  change coord _ (some (push a x)) = _
  by_cases e : x.g = g
  · rw [coord, coord, _root_.ite_eq_left ((push_g _ _).trans e), _root_.ite_eq_left e, push_t, neg_add, exp_add]
  · rw [coord, coord, _root_.ite_eq_right (fun h => e ((push_g _ _).symm.trans h)), _root_.ite_eq_right e,
      push_t, neg_add, exp_add, mul_neg]

lemma test_shift (hp : P.AtLevel F) (x y : Point F) :
    archTest w g (shift a P) (lift a x) (lift a y) ≤
      ENNReal.ofReal (exp a) * archTest w g P x y := by
  unfold archTest
  simp only [coord_lift, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun z hz => iInf₂_le_of_le (exp (-a)*z) ?_ (eval_shift _ _ _ hp z).le
  rw [Set.uIoo, Set.mem_Ioo] at hz ⊢
  rw [← mul_min_of_nonneg _ _ (exp_pos _).le, ← mul_max_of_nonneg _ _ (exp_pos _).le]
  simpa only [mul_lt_mul_iff_right₀ (exp_pos _)] using hz

lemma arch (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    cost F (.infinite w) (shift a P) (shift a Q) ≤
      ENNReal.ofReal (exp a) * cost F (.infinite w) P Q := by
  rw [cost_arch_le]
  intro g x hx y hy dx dy
  obtain ⟨x,rfl⟩ := (lift a).surjective x
  obtain ⟨y,rfl⟩ := (lift a).surjective y
  rw [lift_chart] at hx hy
  rw [depth_shift a hp] at dx
  rw [depth_shift a hq] at dy
  rw [← shift_add]
  exact (test_shift a w g (hp.add hq) x y).trans
    (mul_le_mul' le_rfl (archTest_le_cost w g hx hy dx dy))

end

variable {A : Pole}

lemma guards (h : Guards P Q A) :
    Guards (shift a P) (shift a Q) (exp a • A) := by
  obtain ⟨F,h⟩ := h
  refine ⟨_,smul_nonneg (exp_pos _).le h.nonneg, h.pin.smul _,
    level a h.left,level a h.right,h.level.smul _,fun w => ?_⟩
  rw [Pole.down_smul, ENNReal.ofReal_mul (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul' le_rfl (h.bound w))
  cases w with
  | finite w => exact fin a w h.left h.right
  | infinite w => exact arch a w h.left h.right

lemma via_right (p : Profile) : p.left ⟨a,1⟩ = p.right ⟨a,1⟩ := by
  ext
  rw [Profile.left_apply, Profile.right_apply]
  congr 1
  ext <;> simp [add_comm]

/-- In a forward test, the times translate; pin durations on the
input side are unchanged while the guard durations scale. -/
public theorem seam_seam {p q : Profile}
    (h : Guards (ofSeam p) (ofSeam q) A) :
    Guards (ofSeam (p.right ⟨a,1⟩)) (ofSeam (q.right ⟨a,1⟩)) (exp a • A) := by
  rw [← via_right, ← via_right]
  exact guards a h

public theorem seam_pin {p : Profile} {B : Pole}
    (h : Guards (ofSeam p) (ofX B) A) :
    Guards (ofSeam (p.right ⟨a,1⟩)) (ofX B) (exp a • A) := by
  rw [← via_right]
  exact guards a h


/-- In a reverse test the times translate in the opposite direction;
also the transpose heights scale as durations on the output side. -/
public theorem reverse {p : Profile} {B : Pole}
    (h : Guards (ofSeam p.transpose) (ofX B) A) :
    Guards (ofSeam (p.right ⟨a,1⟩).transpose) (ofX (exp a • B)) A := by
  rw [← via_right, Profile.transpose_left,
    show (⟨a,1⟩ : TimeAxis)⁻¹ = ⟨-a,1⟩ by ext <;> simp]
  have k := (seam_pin (-a) h).smul (exp_pos a).le
  rw [smul_smul, ←exp_add, add_neg_cancel, exp_zero, one_smul] at k
  rw [ofSeam_smul,ofX_smul]
  exact k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Latitude
