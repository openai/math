module

public import OAI.NumberTheory.Langlands.ED.Code.Lagrange
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic
public import OAI.NumberTheory.Langlands.ED.Code.Phases

/-!
# Normalizing theta frames
-/

@[expose] public section

noncomputable section

/-!
## Deck behavior on the first generator

Before a choice of normalized frames, the action of the period 1 on
theta is already given by a character times a constant. Indeed,
centering the products θ(x+s+1)θ(x), θ(x+s)θ(x+1) gives two sections
of degree 2 sharing a zero.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open Filter

lemma char_ne (h : AddChar P K0) (x) : h x ≠ 0 := by
  intro e
  have m := h.map_add_eq_mul x (-x)
  rw [add_neg_cancel, h.map_zero_eq_one, e, zero_mul] at m
  exact one_ne_zero m

lemma char_sum (h : AddChar P K0) {ι : Type} (s : Finset ι) (x : ι → P) :
    h (∑ i ∈ s, x i) = ∏ i ∈ s, h (x i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [h.map_zero_eq_one, h.map_add_eq_mul]

namespace Generator

variable [Division] [TorsionData] [TorsionLaws]

private lemma pair_proportional (a : P) :
    ∃ c : K0, ∀ x : P, thetaFn (x+a) * thetaFn (x-a) =
      c * (thetaFn (x+(a-1)) * thetaFn (x-(a-1))) := by
  let b := a-1
  let f a x := thetaFn (x+a) * thetaFn (x-a)
  have hnot : ∀ᶠ x in gen, f b x ≠ 0 := by
    filter_upwards [(gen_add b).eventually theta_not_zero_gen,
      (gen_add (-b)).eventually theta_not_zero_gen] with x hx hx'
    exact mul_ne_zero hx (by rwa [sub_eq_add_neg])
  obtain ⟨x,hx,hxa,hxa'⟩ := (hnot.and ((gen_ne (red a)).and
    ((gen_add a).eventually gen_not_period))).exists
  let c := f a x / f b x
  have he : f a = c • f b := by
    refine (section_full (by decide : (0:ℤ) < 2)).eq_two (section_pair _)
      (Submodule.smul_mem _ _ (section_pair _)) ?_ ?_ hxa (by rwa [zero_add])
    · exact (div_mul_cancel₀ _ hx).symm
    · change thetaFn _ * thetaFn (a-a) = c * (thetaFn _ * thetaFn (a-(a-1)))
      rw [sub_self, sub_sub_cancel, theta_zero_iff.mpr period_zero, theta_zero_iff.mpr period_one]
      simp only [mul_zero]
  exact ⟨c, fun y => congrFun he y⟩

private def R (x : P) := thetaFn (x+1) / thetaFn x

private lemma R_ne {x} (hx : ¬Period x) : R x ≠ 0 := by
  refine div_ne_zero ?_ (mt theta_zero_iff.mp hx)
  intro e
  apply hx
  simpa using (theta_zero_iff.mp e).sub period_one

private lemma R_shift (s : P) :
    ∃ c : K0, ∀ x, ¬Period x → ¬Period (x+s) → R (x+s) = c * R x := by
  let a := (s+1)/2
  obtain ⟨c,h⟩ := pair_proportional a
  refine ⟨c, fun x hx hs => ?_⟩
  specialize h (x+a)
  rw [show x+a+a = x+s+1 by unfold a; ring, add_sub_cancel_right,
    show x+a+(a-1) = x+s by unfold a; ring, show x+a-(a-1) = x+1 by ring] at h
  unfold R
  rw [← mul_div_assoc, div_eq_div_iff (mt theta_zero_iff.mp hs) (mt theta_zero_iff.mp hx), h]
  ring

theorem exists_char : ∃ (h : AddChar P K0) (c : K0),
    ∀ x, thetaFn (x+1) = c * h x * thetaFn x := by
  choose H e using R_shift
  obtain ⟨x₀,hx₀⟩ := gen_not_period.exists
  have e₀ : H 0 = 1 := by
    apply mul_right_cancel₀ (R_ne hx₀)
    rw [← e 0 _ hx₀ (by rwa [add_zero]), add_zero, one_mul]
  have em (s t) : H (s+t) = H s * H t := by
    obtain ⟨x,hx,hxs,hxst⟩ := (gen_not_period.and
      (((gen_add s).eventually gen_not_period).and
        ((gen_add (s+t)).eventually gen_not_period))).exists
    apply mul_right_cancel₀ (R_ne hx)
    rw [← e _ _ hx hxst, ← add_assoc, e _ _ hxs (by rwa [add_assoc]), e _ _ hx hxs]
    ring
  refine ⟨⟨H,e₀,em⟩, H (-x₀) * R x₀, fun x => ?_⟩
  by_cases hx : Period x
  · rw [theta_zero_iff.mpr hx, mul_zero, theta_zero_iff.mpr (hx.add period_one)]
  rw [← div_eq_iff (mt theta_zero_iff.mp hx)]
  change R x = _ * H x
  have ex : x₀+(-x₀+x) = x := by abel
  have k := e (-x₀+x) x₀ hx₀ (by rwa [ex])
  rw [ex,em] at k
  rw [k]
  ring

end Generator

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Changing torsion frames by a quadratic factor

This gauge transformation preserves all torsion laws, since it is
natural under matrix pullback and compatible with forming zero-sum
products up to a constant.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Reframe

variable (h : AddChar P K0) {d e : Type} [Fintype d] [Fintype e]

def weight (W : Width d) (x : d → P) : K0 :=
  h (-(star x ⬝ᵥ W.val *ᵥ x)/2)

def scalar (n : ℤ) (x : P) : K0 :=
  h (-((n:P) * star x * x)/2)

lemma weight_add (W V : Width d) (x) :
    weight h (W+V) x = weight h W x * weight h V x := by
  rw [weight, show (W+V).val = W.val + V.val by rfl, add_mulVec, dotProduct_add, neg_add, add_div,
    h.map_add_eq_mul]; rfl

lemma weight_zero (x : d → P) : weight h 0 x = 1 := by
  simp [weight, h.map_zero_eq_one]

lemma weight_pull (W : Width d) (T : Matrix d e P) (x) :
    weight h (W.pull T) x = weight h W (T *ᵥ x) := by
  rw [weight, weight, Width.pull_val, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, star_mulVec]

lemma weight_sum (W : Width d) (V : Width e) (x) :
    weight h (W.sum V) x = weight h W (x ∘ Sum.inl) * weight h V (x ∘ Sum.inr) := by
  rw [weight, Width.sum_val, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    dotProduct, Fintype.sum_sum_type, neg_add, add_div, h.map_add_eq_mul]
  rfl

lemma weight_unit (n : ℤ) (x : Unit → P) :
    weight h ((n:ℚ) • (1 : Width Unit)) x = scalar h n (x ()) := by
  simp [weight, scalar, smul_mulVec, Rat.smul_def, dotProduct, mul_assoc]
  rw [mul_left_comm (star _)]

lemma weight_axis (i : d) (x : d → P) :
    weight h (axis i) x = scalar h 2 (x i) := by
  classical
  rw [weight, axis, selfAdjoint.val_smul, Width.sq_val, smul_mulVec, vecMulVec_mulVec,
    dotProduct_smul, dotProduct_smul]
  simp [scalar, Rat.smul_def, mul_assoc]

lemma scalar_add (m n) (x) :
    scalar h (m+n) x = scalar h m x * scalar h n x := by
  rw [scalar, Int.cast_add, add_mul, add_mul, neg_add, add_div, h.map_add_eq_mul]
  rfl

lemma scalar_scale (m n : ℤ) (x) :
    scalar h n (m*x) = scalar h (m^2*n) x := by
  unfold scalar
  congr 1
  rw [star_mul, star_intCast, Int.cast_mul, Int.cast_pow]
  ring

lemma star_I : star GaussRat.I = -GaussRat.I := by ext <;> simp

lemma scalar_rotate (n x) : scalar h n (GaussRat.I*x) = scalar h n x := by
  have e : (n:P) * (star x * -GaussRat.I) * (GaussRat.I * x) = n * star x * x := by
    rw [← mul_assoc, mul_assoc (n:P), mul_assoc (star x), neg_mul, GaussRat.I_mul_I,
      neg_neg, mul_one]
  rw [scalar, star_mul, star_I, e]
  rfl

lemma scalar_shifts {ι : Type} [Fintype ι] (s : ι → P) (hs : ∑ i, s i = 0) (x) :
    ∏ i, scalar h 1 (x + s i) =
      scalar h (Fintype.card ι) x * ∏ i, scalar h 1 (s i) := by
  unfold scalar
  rw [← char_sum, ← char_sum, ← h.map_add_eq_mul]
  congr 1
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  simp only [star_add, Int.cast_one, one_mul, Int.cast_natCast,
    Finset.sum_neg_distrib, mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← star_sum, hs, star_zero]
  ring

def twist (n : ℤ) : (P → K0) →ₗ[K0] P → K0 where
  toFun f x := scalar h n x * f x
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma twist_apply (n f x) : twist h n f x = scalar h n x * f x := rfl

variable [Division] [TorsionData]

@[instance_reducible]
def new : TorsionData where
  arEval {_ _ W V} :=
    (LinearMap.mulLeft K0 (weight h (V-W))).comp arEval
  thetaFn := twist h 1 thetaFn
  thetaX := twist h 2 thetaX
  sectionSpace n := (sectionSpace n).map (twist h n)

lemma ar_new {W V : Width d} (f : Division.Arrow W V) (x) :
    (new h).arEval f x = weight h (V-W) x * arEval f x := rfl

lemma theta_new (x) : (new h).thetaFn x = scalar h 1 x * thetaFn x := rfl
lemma x_new (x) : (new h).thetaX x = scalar h 2 x * thetaX x := rfl
lemma space_new (n) : (new h).sectionSpace n = (sectionSpace n).map (twist h n) := rfl

lemma unary_new (n : ℤ) :
    @unary _ (new h) n = (unary n).map (twist h n) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨a,ha⟩ := (@mem_unary _ (new h) _ _).mp hf
    let g (x : P) := arEval a (fun _ => x)
    have hg : g ∈ unary n := by
      rw [mem_unary]
      refine ⟨a,funext fun x => ?_⟩
      change arEval a x = arEval a (fun _ => x ())
      rw [show (fun _ : Unit => x ()) = x from funext (by rintro ⟨⟩; rfl)]
    refine ⟨g,hg,funext fun x => ?_⟩
    simpa only [ar_new, sub_zero, weight_unit, twist_apply, g] using congrFun ha (fun _ => x)
  · rintro f ⟨f,hf,rfl⟩
    obtain ⟨a,ha⟩ := (mem_unary _ _).mp hf
    rw [@mem_unary _ (new h)]
    refine ⟨a,funext fun x => ?_⟩
    rw [ar_new, sub_zero, weight_unit, ha]; rfl

omit [Division] [TorsionData] in
lemma scalar_ne (n x) : scalar h n x ≠ 0 := char_ne _ _

theorem laws [TorsionLaws] : @TorsionLaws _ (new h) := by
  apply @TorsionLaws.mk _ (new h)
  case injective =>
    intro _ _ W V f g e
    apply TorsionLaws.injective W V
    funext x
    have hx := congrFun e x
    rw [ar_new, ar_new] at hx
    exact mul_left_cancel₀ (show weight h (V-W) x ≠ 0 from char_ne _ _) hx
  case eval_id =>
    intro _ _ W
    funext x
    rw [ar_new, TorsionLaws.eval_id, sub_self, weight_zero, one_mul]
  case eval_comp =>
    intro _ _ W V U f g
    funext x
    rw [Pi.mul_apply, ar_new, ar_new, ar_new, TorsionLaws.eval_comp, Pi.mul_apply,
      show U-W = (V-W)+(U-V) by abel, weight_add]
    exact mul_mul_mul_comm ..
  case eval_tensor =>
    intro _ _ _ _ _ _ f g
    funext x
    rw [Pi.mul_apply, ar_new, ar_new, ar_new, TorsionLaws.eval_tensor, Pi.mul_apply,
      add_sub_add_comm, weight_add]
    exact mul_mul_mul_comm ..
  case eval_pull =>
    intro _ _ _ _ W V T f x
    have hw : (V-W).pull T = V.pull T - W.pull T := map_sub (Width.pullLinear ℚ T) _ _
    rw [ar_new, ar_new, TorsionLaws.eval_pull, ← hw, weight_pull]
  case eval_box =>
    intro _ _ _ _ _ _ _ _ f g x
    rw [ar_new, ar_new, ar_new, TorsionLaws.eval_box, ← Width.sum_sub, weight_sum]
    exact mul_mul_mul_comm ..
  case eval_s =>
    intro _ _ W i x
    rw [ar_new, TorsionLaws.eval_s, add_sub_cancel_left, weight_axis, theta_new,
      mul_pow, sq (scalar ..), ← scalar_add]
    rfl
  case eval_t =>
    intro _ _ W i x
    rw [ar_new, TorsionLaws.eval_t, add_sub_cancel_left, weight_axis, x_new]
  case zero_iff =>
    intro x
    rw [theta_new, mul_eq_zero, or_iff_right (scalar_ne _ _ _), theta_zero_iff]
  case rotate =>
    obtain ⟨c,hc,h⟩ := TorsionLaws.rotate
    refine ⟨c,hc,fun x => ?_⟩
    rw [theta_new, theta_new, h, scalar_rotate, mul_left_comm]
  case nonvanishing =>
    intro x
    rw [theta_new, x_new]
    exact (TorsionLaws.nonvanishing x).imp (mul_ne_zero (scalar_ne _ _ _)) (mul_ne_zero (scalar_ne _ _ _))
  case theta_mem => rw [space_new]; exact ⟨_,TorsionLaws.theta_mem,rfl⟩
  case thetaX_mem => rw [space_new]; exact ⟨_,TorsionLaws.thetaX_mem,rfl⟩
  case shifts =>
    intro _ _ s hs
    rw [space_new]
    refine ⟨_,Submodule.smul_mem _ (∏ i, scalar h 1 (s i)) (TorsionLaws.shifts s hs),?_⟩
    funext x
    simp only [twist_apply, Pi.smul_apply, smul_eq_mul, theta_new,
      Finset.prod_mul_distrib, scalar_shifts _ _ hs, mul_assoc]
  case mul =>
    simp only [space_new]
    rintro _ _ m n ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨_,TorsionLaws.mul hf hg,funext fun x => ?_⟩
    simp only [Pi.mul_apply, twist_apply, scalar_add]
    exact mul_mul_mul_comm ..
  case scale =>
    simp only [space_new]
    rintro _ n ⟨f,hf,rfl⟩ m
    refine ⟨_,TorsionLaws.scale hf m,funext fun x => ?_⟩
    rw [twist_apply, twist_apply, scalar_scale]
  case zero =>
    have e : twist h 0 = LinearMap.id := by
      apply LinearMap.ext
      intro f
      funext x
      simp [twist_apply,scalar,h.map_zero_eq_one]
    rw [space_new,e,Submodule.map_id,TorsionLaws.zero]
  case neg =>
    intro _ hn
    rw [space_new, TorsionLaws.neg hn, Submodule.map_bot]
  case finite =>
    intro n
    have := TorsionLaws.finite n
    rw [space_new]
    exact Module.Finite.map _ _
  case dim_le =>
    intro n hn
    have := TorsionLaws.finite n
    rw [space_new]
    exact (Submodule.finrank_map_le _ _).trans (TorsionLaws.dim_le hn)
  case tower =>
    intro n
    rw [unary_new, space_new]
    exact Submodule.map_mono (TorsionLaws.tower n)
  case descend =>
    simp only [unary_new, space_new]
    rintro n _ ⟨f,hf,rfl⟩
    obtain ⟨m,hm,hm'⟩ := TorsionLaws.descend hf
    refine ⟨m,hm,_,hm',funext fun x => ?_⟩
    rw [twist_apply, twist_apply, ← scalar_scale, Int.cast_natCast]

end Reframe

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Normalizing torsion phases

A generator's period action up to scalar is a character. Changing
frames quadratically removes its symmetric part. Rotation yields the
same description on the other generator, hence on the entire period
lattice. Rotation twice forces the remaining scalars to be signs.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Normalize

variable (h : AddChar P K0)

def alt (x y : P) := h ((star x*y - star y*x)/2)

lemma ne (x y) : alt h x y ≠ 0 := char_ne _ _

lemma add_left (x y z) : alt h (x+y) z = alt h x z * alt h y z := by
  unfold alt
  rw [← h.map_add_eq_mul, star_add]
  congr 1
  ring

lemma add_right (x y z) : alt h x (y+z) = alt h x y * alt h x z := by
  unfold alt
  rw [← h.map_add_eq_mul, star_add]
  congr 1
  ring

lemma self (x) : alt h x x = 1 := by simp [alt,h.map_zero_eq_one]

lemma balanced (c x y) : alt h (c*x) y = alt h x (star c * y) := by
  unfold alt
  rw [star_mul, star_mul, star_star]
  congr 1
  ring

lemma rotate (x y) :
    alt h (GaussRat.I * x) (GaussRat.I * y) = alt h x y := by
  rw [balanced, Reframe.star_I, ← mul_assoc, neg_mul, GaussRat.I_mul_I, neg_neg, one_mul]

variable [Division] [TorsionData]

def Factor (l : P) (c : K0) : Prop :=
  ∀ x, thetaFn (x+l) = c * alt h l x * thetaFn x

lemma zero : Factor h 0 1 := by
  intro x
  simp [alt,h.map_zero_eq_one]

variable {h}

lemma Factor.add {l k c d} (hl : Factor h l c) (hk : Factor h k d) :
    Factor h (l+k) (c*d*alt h l k) := by
  intro x
  rw [add_comm l k, ← add_assoc, hl, hk, add_right, add_left]
  ring

lemma generator {c : K0} (hc : ∀ x, thetaFn (x+1) = c * h x * thetaFn x) :
    ∃ d, @Factor h _ (Reframe.new h) 1 d := by
  refine ⟨c * h (-1/2), fun x => ?_⟩
  have e : Reframe.scalar h 1 (x+1) * h x =
      h (-1/2) * alt h 1 x * Reframe.scalar h 1 x := by
    unfold alt Reframe.scalar
    simp only [← h.map_add_eq_mul, star_add, star_one, Int.cast_one]
    congr 1
    ring
  rw [Reframe.theta_new, Reframe.theta_new, hc]
  linear_combination c * thetaFn x * e

variable [TorsionLaws]

lemma Factor.unique {l c d} (hc : Factor h l c) (hd : Factor h l d) : c = d := by
  obtain ⟨x,hx⟩ := theta_not_zero_gen.exists
  exact mul_right_cancel₀ (ne h l x) (mul_right_cancel₀ hx ((hc x).symm.trans (hd x)))

lemma Factor.rot {l c} (hc : Factor h l c) : Factor h (GaussRat.I*l) c := by
  obtain ⟨r,-,hr⟩ := TorsionLaws.rotate
  intro x
  obtain ⟨x,rfl⟩ : ∃ y, x = GaussRat.I*y :=
    ⟨-GaussRat.I*x, by rw [← mul_assoc, mul_neg, GaussRat.I_mul_I, neg_neg, one_mul]⟩
  rw [← mul_add, hr, rotate, hr, hc]
  ring

lemma Factor.neg {l c} (hc : Factor h l c) : Factor h (-l) c := by
  simpa only [← mul_assoc, GaussRat.I_mul_I, neg_one_mul] using hc.rot.rot

lemma Factor.sq {l c} (hc : Factor h l c) : c ^ 2 = 1 := by
  have hv := hc.add hc.neg
  have e : alt h l (-l) = 1 := by simp [alt,h.map_zero_eq_one]
  rw [e, mul_one, add_neg_cancel, ← pow_two] at hv
  exact hv.unique (zero h)

lemma exists_factor (h₁ : ∃ c, Factor h 1 c) {l} (hl : Period l) : ∃ c, Factor h l c := by
  let S : AddSubgroup P :=
    { carrier := {l | ∃ c, Factor h l c}
      zero_mem' := ⟨_,zero h⟩
      add_mem' := by rintro _ _ ⟨_,ha⟩ ⟨_,hb⟩; exact ⟨_,ha.add hb⟩
      neg_mem' := by rintro _ ⟨_,ha⟩; exact ⟨_,ha.neg⟩ }
  have h₂ : GaussRat.I ∈ S := by
    rw [← mul_one GaussRat.I]
    obtain ⟨c,hc⟩ := h₁
    exact ⟨_,hc.rot⟩
  obtain ⟨z,rfl⟩ := hl
  rw [show GaussRat.ofInt z = z.re • (1:P) + z.im • GaussRat.I by ext <;> simp]
  exact S.add_mem (S.zsmul_mem (show 1 ∈ S from h₁) _) (S.zsmul_mem h₂ _)

lemma exists_phases (h₁ : ∃ c, Factor h 1 c) : ∃ _ : Phases, PhaseLaws ∧ Compatible := by
  have hv (l : P) : ∃ c, c ^ 2 = 1 ∧ (Period l → Factor h l c) := by
    by_cases hl : Period l
    · obtain ⟨_,hc⟩ := exists_factor h₁ hl
      exact ⟨_,hc.sq,fun _ => hc⟩
    · exact ⟨1,one_pow _, fun hh => (hl hh).elim⟩
  choose d hd e using hv
  let : Phases := ⟨alt h, d⟩
  refine ⟨inferInstance, ⟨ne h, add_left h, add_right h, self h, balanced h, hd, ?_⟩, ?_⟩
  · intro x y hx hy
    exact (e _ (hx.add hy)).unique ((e x hx).add (e y hy))
  · exact ⟨fun x _ hl => e _ hl x⟩

end Normalize

variable [Division]

theorem normalized (h : ∃ _ : TorsionData, TorsionLaws) :
    ∃ (_ : TorsionData) (_ : Phases), TorsionLaws ∧ PhaseLaws ∧ Compatible := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨h,c,hc⟩ := Generator.exists_char
  have hv := Normalize.generator hc
  have ht' := Reframe.laws h
  obtain ⟨p,hp⟩ := @Normalize.exists_phases h _ (Reframe.new h) ht' hv
  exact ⟨_,p,ht',hp⟩

end OAI.NumberTheory.Langlands.ED.Code
