module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Wharf

/-! Frequency-independent strict wharf inequalities, in normalized form. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  {I : Box L}

variable {H : Axes B.R} {w : ℝ}

open Filter _root_.Topology


variable (σ)

def cabinFee (ℓ h : ℝ) :=
  Real.exp ℓ * (h*(1+σ.rate ℓ)+1) +
    σ.g * hankFee ℓ h pocket (radius 1 1 pocket) 1

structure Cabin (ℓ R : ℝ) (p : Nat.Primes) (h : ℝ) : Prop where
  narrow : Real.exp ℓ ≤ 1+mist
  age : Real.exp ℓ*h < mist
  deep : 0 < mainDepth R
  fits : h*ℓ / σ.g < pier R
  pays : bow*mainDepth R < pier R - h*ℓ / σ.g - h*logPrime p
  takes : (pier R + h*logPrime p)*Real.exp ℓ <
    bow*mainDepth R + tip*mainDepth R/2
  signal : mainDepth R < sonar R - h*logPrime p
  berth : Real.exp ℓ*(pier R + σ.rate ℓ*h) <
    bow*mainDepth R + tip*mainDepth R
  small : cabinFee σ ℓ h < tip*mainDepth R/2
  wide : h < pier R
  frost : Real.exp ℓ*(h+σ.fare ℓ*h) < tip*mainDepth R/2
  chill : 1 < tip*mainDepth R/2

variable {σ} {ℓ h R : ℝ}

lemma fee_eq (lo : I.band.lower = w) (hi : I.band.upper = Real.exp ℓ*w)
    (span : I.band.len = ℓ) :
    σ.quote I 1 w (drift w) w 1 = cabinFee σ ℓ I.age * w := by
  have eq : radius 1 w (drift w) = radius 1 1 pocket := by
    rw [radius,radius,drift]
    have p := (lo ▸ I.band.lower_pos)
    congr 1
    field_simp
  rw [Shirt.quote,cabinFee,span,lo,hi,eq]
  unfold hankFee spoolFee drift
  ring

lemma Cabin.wharf (c : Cabin σ ℓ R p I.age)
    (mesh : b.mesh = 1) (lo : I.band.lower = w) (span : I.band.len = ℓ) :
    Wharf b p I w R := by
  have hi : I.band.upper = Real.exp ℓ*w := by
    rw [←span,←lo,FBand.len,FBand.lower,←Real.exp_add,sub_add_cancel]; rfl
  have m : σ.mass I = I.age*ℓ / σ.g := by rw [Shirt.mass,Box.mass,span]
  have n := (lo ▸ I.band.lower_pos).le
  refine ⟨⟨lo,?_,?_⟩,c.deep,m.trans_le c.fits.le,?_,?_,?_,?_,?_,c.wide.le,?_,?_⟩
  · rw [hi]; exact mul_le_mul_of_nonneg_right c.narrow n
  · rw [hi,mul_right_comm]
    exact mul_le_mul_of_nonneg_right c.age.le n
  · rw [Box.lowerDepth,m,lo,voyage,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left c.pays.le) n
  · rw [Box.upperDepth,hi,voyage]
    linear_combination mul_le_mul_of_nonneg_right c.takes.le n
  · rw [Box.lowerDepth,lo,voyage]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left c.signal.le) n
  · rw [hi,span,voyage]
    linear_combination mul_le_mul_of_nonneg_right c.berth.le n
  · rw [mesh,fee_eq lo hi span,voyage]
    linear_combination mul_le_mul_of_nonneg_right c.small.le n
  · rw [hi,span,voyage]
    linear_combination mul_le_mul_of_nonneg_right c.frost.le n
  · rw [voyage]
    linear_combination mul_le_mul_of_nonneg_right c.chill.le n

lemma Cabin.openDoor (c : Cabin σ ℓ R p h) :
    ∀ᶠ x in 𝓝 h, Cabin σ ℓ R p x := by
  suffices ∀ᶠ x in 𝓝 h, Real.exp ℓ*x < mist ∧
      x*ℓ/σ.g < pier R ∧
      bow*mainDepth R < pier R-x*ℓ/σ.g-x*logPrime p ∧
      (pier R+x*logPrime p)*Real.exp ℓ < bow*mainDepth R+tip*mainDepth R/2 ∧
      mainDepth R < sonar R-x*logPrime p ∧
      Real.exp ℓ*(pier R+σ.rate ℓ*x) < bow*mainDepth R+tip*mainDepth R ∧
      cabinFee σ ℓ x < tip*mainDepth R/2 ∧
      x < pier R ∧ Real.exp ℓ*(x+σ.fare ℓ*x) < tip*mainDepth R/2 by
    filter_upwards [this] with x ⟨a,b,d,e,f,g,i,j,k⟩
    exact ⟨c.narrow,a,c.deep,b,d,e,f,g,i,j,k,c.chill⟩
  simp only [eventually_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply ContinuousAt.eventually_lt
  all_goals first
    | exact c.age
    | exact c.fits
    | exact c.pays
    | exact c.takes
    | exact c.signal
    | exact c.berth
    | exact c.small
    | exact c.wide
    | exact c.frost
    | unfold cabinFee hankFee spoolFee; fun_prop
    | fun_prop

lemma zero_cabin (e : Real.exp ℓ ≤ 1+mist) (n : 0 < mainDepth R)
    (oe : 1 < tip * mainDepth R / 2)
    (hi : cabinFee σ ℓ 0 < tip*mainDepth R/2) :
    Cabin σ ℓ R p 0 := by
  have pp : 0 < pier R := mul_pos (by norm_num [bow,τ]) n
  have low : bow*mainDepth R < pier R := mul_lt_mul_of_pos_right
    (lt_add_of_pos_right _ t_pos) n
  have high : pier R*Real.exp ℓ < bow*mainDepth R+tip*mainDepth R/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e pp.le)
    rw [pier,mul_right_comm,mul_div_right_comm,←add_mul]
    exact mul_lt_mul_of_pos_right (by norm_num [tip,bow,τ,mist]) n
  refine ⟨e,by simpa using mist_pos,n,by simpa using pp,by simpa using low,
    by simpa using high,?_,?_,hi,pp,?_,oe⟩
  · rw [zero_mul,sub_zero,sonar]; linarith only [n]
  · rw [mul_zero,add_zero,mul_comm]
    linarith only [high,mul_pos (show 0 < tip by norm_num [tip]) n]
  · rw [mul_zero,zero_add,mul_zero]
    exact lt_trans zero_lt_one oe

lemma all_zero (σ : Shirt Y G) (e : Real.exp ℓ ≤ 1+mist) :
    ∀ᶠ R in atTop, ∀ p, Cabin σ ℓ R p 0 := by
  have d : Tendsto mainDepth atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have f := (d.const_mul_atTop (show 0 < tip by norm_num [tip])).atTop_div_const
    (show (0:ℝ) < 2 by norm_num)
  filter_upwards [d.eventually (eventually_gt_atTop 0),
    f.eventually (eventually_gt_atTop (cabinFee σ ℓ 0)),
    f.eventually (eventually_gt_atTop 1)] with R n hi oe p
  exact zero_cabin e n oe hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
