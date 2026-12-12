import OAI.Geometry.Manifold.Gluing.Rounding

/-!
The partial derivatives of the rounding height depend only on the ratio of the two positive
coordinates. Bounds on intervals of log ratios control these derivatives.
-/

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open scoped ContDiff NNReal

open Rounding
noncomputable section

def height (x y : ℝ) := (polarMap (x, y)).2

lemma height_eq_snd (x y : ℝ≥0) (h : 0 < x) (g : 0 < y) :
    height x y = (roundQuadrant (x, y)).2 := by
  rw [roundQuadrant, ite_eq_right h.ne', ite_eq_right g.ne']; rfl

def partialX (x y : ℝ) := deriv (fun u => height u y) x

def partialY (x y : ℝ) := deriv (fun v => height x v) y

abbrev Octant := ℝ≥0 × ℝ≥0 × ℝ≥0

abbrev HalfSpace := ℝ × ℝ × ℝ≥0

def roundLeft : Octant ≃ₜ HalfSpace := by

 exact (Homeomorph.prodAssoc ..).symm |>.trans <|
   (quadrantEquiv.prodCongr (Homeomorph.refl _)) |>.trans <|
   (Homeomorph.prodAssoc ..) |>.trans <| (Homeomorph.refl _).prodCongr quadrantEquiv

def roundRight : Octant ≃ₜ HalfSpace :=
 ((Homeomorph.refl _).prodCongr quadrantEquiv) |>.trans <|

 ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm ..)) |>.trans <|
 (Homeomorph.prodAssoc ..).symm |>.trans <|
 (quadrantEquiv.prodCongr (Homeomorph.refl _))|>.trans <|
 (Homeomorph.prodAssoc ..)|>.trans <|
 (Homeomorph.refl _).prodCongr (Homeomorph.prodComm ..)

abbrev positiveRay : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

abbrev rayAtlas := (realLine.restrict positiveRay)

def includeInterior (x : positiveRay × positiveRay × positiveRay) : Octant :=
 (⟨x.1.val, x.1.2.le⟩, ⟨x.2.1.val, x.2.1.2.le⟩, ⟨x.2.2.val, x.2.2.2.le⟩)

/-- Support data. -/
structure HeightMatch where
 homeomorph : Octant ≃ₜ Octant
 ε : ℝ≥0
 positive : 0 < ε
 matches_near (x) (h : (roundLeft x).2.2 ≤ ε) : (roundRight (homeomorph x)).2.2 = (roundLeft x).2.2
 bounded_support : ∃ M : ℝ≥0, ∀ x : Octant, M < max x.1 (max x.2.1 x.2.2) → homeomorph x = x
 fixes_boundary (x : Octant) (h : (roundLeft x).2.2 = 0) : homeomorph x = x
 beyond (x) : ε ≤ (roundLeft x).2.2 → ε ≤ (roundRight (homeomorph x)).2.2
 lift : (rayAtlas.prod (rayAtlas.prod rayAtlas)).Diffeo (rayAtlas.prod (rayAtlas.prod rayAtlas))
 map_lift (x) : homeomorph (includeInterior x) = includeInterior (lift x)

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set Filter _root_.Topology
open scoped NNReal ContDiff
noncomputable section

open Rounding

abbrev leftHeight (x : Octant) : ℝ := (roundLeft x).2.2

abbrev rightHeight (x : Octant) : ℝ := (roundRight x).2.2

abbrev minCoord (x : Octant) : ℝ := min x.1 (min x.2.1 x.2.2)

abbrev maxCoord (x : Octant) := max x.1 (max x.2.1 x.2.2)

lemma continuous_leftHeight : Continuous leftHeight :=
  NNReal.continuous_coe.comp (continuous_snd.comp (continuous_snd.comp roundLeft.continuous))

lemma continuous_rightHeight : Continuous rightHeight :=
  NNReal.continuous_coe.comp (continuous_snd.comp (continuous_snd.comp roundRight.continuous))

lemma roundLeft_apply (x : Octant) :
    roundLeft x = ((roundQuadrant (x.1, x.2.1)).1, roundQuadrant ((roundQuadrant (x.1, x.2.1)).2,
          x.2.2)) := rfl

lemma roundRight_apply (x : Octant) :
    roundRight x = ((roundQuadrant (x.1, (roundQuadrant x.2).2)).1, (roundQuadrant x.2).1,
        (roundQuadrant (x.1, (roundQuadrant x.2).2)).2) := rfl

structure WidthControl : Type where
 s : ℝ
 one_lt : 1 < s
 left_lower (x) : minCoord x ≤ s*leftHeight x
 left_upper (x) : leftHeight x ≤ s*minCoord x
 right_lower (x) : minCoord x ≤ s*rightHeight x
 right_upper (x) : rightHeight x ≤ s*minCoord x
 agree (A : ℝ) (ha : 0 < A) : ∃ d : ℝ≥0, ∀ x, minCoord x ≤ A → d ≤ maxCoord x → leftHeight x = rightHeight x

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

/-! ## Statement in diagonal axes of the normalized unbounded corner -/

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set Prod Filter _root_.Topology
open scoped NNReal ContDiff
noncomputable section

open Rounding

abbrev Triple := ℝ × ℝ × ℝ

def leftReal (p : Triple) : ℝ := height (height p.1 p.2.1) p.2.2

def rightReal (p : Triple) : ℝ := height p.1 (height p.2.1 p.2.2)

def Positive (x : Triple) := 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2
/-- Derivative at x>0 along common diagonal. -/
def PositiveDiagDeriv (H : Triple → ℝ) : Prop :=
  ∀ x : Triple, Positive x→ ∃k : ℝ, 0 < k ∧ HasDerivAt (fun y : ℝ => H (x+(y, y, y))) k 0

structure IncreasingHeights : Prop where
  left : PositiveDiagDeriv leftReal
  right : PositiveDiagDeriv rightReal

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

namespace OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

noncomputable section
open Function _root_.Topology Set Filter Real Rounding
open scoped ContDiff

lemma height_formula (x y : ℝ) : height x y = Real.sqrt ((x^2+y^2)/(1+slope (log (y/x))^2)) := rfl

def angle (t : ℝ) := slope (log t)

def base (t : ℝ) := sqrt ((1+t^2)/(1+(angle t)^2))

def angularTerm (t : ℝ) := angle t* slopeDeriv (log t)/(1+(angle t)^2)

def logDerivative (t : ℝ) := t/(1+t^2) - angularTerm t / t

def yCoeff (t : ℝ) := base t * logDerivative t

def xCoeff (t : ℝ) := base t - t * yCoeff t

lemma base_pos (t : ℝ) : 0 < base t := by dsimp [base]; positivity

lemma radial {x : ℝ} (h : 0 < x) (y : ℝ) : height x y = x*base (y/x) := by
 rw [height_formula]
 unfold base angle
 calc
    _ = sqrt (x^2 * ((1+(y/x)^2)/(1+slope (log (y/x))^2))) := by congr 1; field_simp
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]

lemma base_deriv {t : ℝ} (h : 0 < t) : HasDerivAt base (yCoeff t) t := by
 have h' : t ≠ 0 := h.ne'
 have g := (hasDerivAt_slope (log t)).comp t (hasDerivAt_log h')
 let r := angle t
 have pos : 0<1+(angle t)^2 := by positivity
 have f:(0:ℝ)<(1+t^2)/(1+(angle t)^2) := by positivity
 have W : (sqrt ((1+t^2)/(1+(angle t)^2)))^2 = (1+t^2)/(1+(angle t)^2) := Real.sq_sqrt f.le
 have e :=
   (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)).div
       ((hasDerivAt_const t (1 : ℝ)).add (g.pow 2)) pos.ne').sqrt f.ne'
 convert! e using 1
 simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, id_eq, Function.comp_apply, Nat.reduceSubDiff,
     pow_one, mul_one, zero_add, Nat.cast_ofNat]
 change base t * logDerivative t = _ / (2*base t)
 rw [eq_div_iff (show 2*base t ≠ 0 by have := base_pos t; positivity)]
 calc
   _ = 2 * base t ^ 2 * logDerivative t := by ring
   _ = _ := by
     rw [show base t ^ 2 = _ from W]
     unfold logDerivative angularTerm
     change _ = (2*t * (1+(angle t)^2) - (1+t^2)*(2*angle t*(slopeDeriv (log t)*t⁻¹))) / _
     field_simp
     unfold angle
     ring

lemma partial_eq_coeff {x y : ℝ} (X : 0 < x) (Y : 0 < y) :
    partialX x y = xCoeff (y/x) ∧ partialY x y = yCoeff (y/x) := by
  constructor
  · have h : (fun u => height u y) =ᶠ[𝓝 x] (fun u => u*base (y/u)) :=
      (eventually_gt_nhds X).mono fun u h => radial h y
    unfold partialX
    rw [h.deriv_eq]
    have d := base_deriv (div_pos Y X)
    let f' := (hasDerivAt_id x).mul (d.comp x ((hasDerivAt_const x y).div (hasDerivAt_id x) X.ne'))
    have e :
        HasDerivAt (fun u => u*base (y/u)) (1*base (y/x)+ x*(yCoeff (y/x)* ((0*x-y*1)/x^2))) x := by
     exact f'
    rw [e.deriv]; unfold xCoeff
    field_simp; ring
  rw [partialY, funext (fun u => radial X u)]
  have d := base_deriv (div_pos Y X)
  have e : HasDerivAt (fun u => x*base (u/x)) (x*(yCoeff (y/x)*(1/x))) y := by
    convert! (d.comp y ((hasDerivAt_id y).div_const x)).const_mul x using 1
  rw [e.deriv]; field_simp

lemma step_neg (s : ℝ) : step (-s) = 1-step s := by
 let a := (s+1)/2
 change smoothTransition ((-s+1)/2) = 1-smoothTransition a
 rw [show (-s+1)/2 = 1-a by dsimp only [a]; ring]
 let b := expNegInvGlue a
 have d := Real.smoothTransition.pos_denom a
 rw [smoothTransition, smoothTransition, sub_sub_cancel]
 rw [add_comm (expNegInvGlue (1 - a))]
 field_simp [d.ne']
 ring

lemma slope_neg (s : ℝ) : Rounding.slope (-s) = - Rounding.slope s := by unfold Rounding.slope; rw [step_neg]; ring_nf

lemma height_swap {x y : ℝ} (X : 0 < x) (Y : 0 < y) : height x y = height y x := by
 have e : log (x/y)=-log (y/x):= by rw [Real.log_div X.ne' Y.ne',Real.log_div Y.ne' X.ne']; abel
 rw [height_formula, height_formula, e, slope_neg]; ring_nf

lemma partial_swap {x y : ℝ} (X : 0 < x) (Y : 0 < y) : partialX x y = partialY y x := by
 have e : (fun u => height u y) =ᶠ[𝓝 x] (fun u => height y u) :=
   (eventually_gt_nhds X).mono fun _ w => height_swap w Y
 exact e.deriv_eq

namespace Coefficients

lemma base_sq (t : ℝ) : base t^2 = (1+t^2)/(1+(angle t)^2) := Real.sq_sqrt (by positivity)
-- Identity and formulas.
lemma sum_eq (t : ℝ) : xCoeff t + yCoeff t = base t - (t-1)*yCoeff t := by rw [xCoeff]; ring

lemma xCoeff_eq (t : ℝ) (h : t ≠ 0) : xCoeff t = base t*(1/(1+t^2)+angularTerm t) := by
 unfold xCoeff yCoeff logDerivative; field_simp; ring

end Coefficients

lemma angle_nonneg {t : ℝ} (h : 1 ≤ t) : 0 ≤ angle t := by
 unfold angle
 have e : slope 0=0 := by simpa using eq_zero_of_neg_eq (show -(slope 0)=slope 0 by rw [← slope_neg, neg_zero])
 rw [← e]; exact strictMono_slope.monotone (log_nonneg h)

lemma step_logistic (s : ℝ) (L : -1 < s) (U : s < 1) : step s = (1+exp (-4*s/(1-s^2)))⁻¹ := by
 let a := (s+1)/2
 let b := 1-a
 have ha : 0<a := by dsimp [a]; linarith
 have hb : 0<b:= by dsimp[b,a]; linarith
 unfold step smoothTransition expNegInvGlue
 rw [ite_eq_right (not_le.mpr ha), ite_eq_right (not_le.mpr hb)]
 have e : -4*s/(1-s^2) = -b⁻¹-(-a⁻¹) := by
   have q : 1-s^2=4*a*b := by unfold a b; ring
   rw [q]; field_simp; unfold b a; ring
 rw [e, Real.exp_sub]
 change exp (-a⁻¹)/(exp (-a⁻¹)+exp (-b⁻¹)) = (1 + exp (-b⁻¹) / exp (-a⁻¹))⁻¹
 field_simp

lemma deriv_step (s : ℝ) (L : -1 < s) (U : s < 1) : deriv step s =
    step s*(1-step s)*(4*(1+s^2)/(1-s^2)^2) := by
 have J : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr U) (show 0<1+s by linarith)]
 have hL : step =ᶠ[𝓝 s] (fun t => (1+exp (-4*t/(1-t^2)))⁻¹) := by
   filter_upwards [(isOpen_Ioo.mem_nhds ⟨L, U⟩)] with i u using step_logistic i u.1 u.2
 let t := exp (-4*s/(1-s^2))
 have X : 0 < t := exp_pos _
 have e : HasDerivAt (fun i : ℝ => -4*i/(1-i^2)) (-4*(1+s^2)/(1-s^2)^2) s := by
    convert! (((hasDerivAt_id' s).const_mul (-4 : ℝ)).div ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).pow 2)) J.ne') using 1
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSubDiff]; ring
 rw [hL.deriv_eq]
 change deriv (((fun _ => 1)+fun x : ℝ => exp (-4*x/(1-x^2)))⁻¹) s = _
 rw [ (((hasDerivAt_const s (1 : ℝ)).add e.exp).inv (show 1+t ≠ 0 by positivity)).deriv]
 rw [step_logistic s L U]
 simp only [Pi.add_apply]; field_simp; ring

private lemma slopeDeriv_high {s : ℝ} (u : 1 ≤ s) : slopeDeriv s = exp s := by
 rw [slopeDeriv, step_high u]
 have h0 : deriv step s = 0 := IsLocalMax.deriv_eq_zero (f:=step) (a:=s) <| .of_forall fun y=> by rw [step_high u]; exact smoothTransition.le_one _
 simp [h0]

lemma exp_le_slopeDeriv {s : ℝ} (L : 0 ≤ s) : exp s ≤ slopeDeriv s := by
 obtain h|h:= lt_or_ge s 1
 · let x := step s
   have hL : -1<s:=by linarith
   have a0 : 0 ≤ x := smoothTransition.nonneg _
   have a1 : x ≤ 1 := smoothTransition.le_one _
   have aq : 1/2 ≤ x := by
     calc
       _ ≤ step 0 := by have h:= step_neg 0; rw [neg_zero] at h; linarith
       _ ≤ _ := step_mono L
   have E0 := exp_pos s; have E1 := exp_pos (-s)
   rw [slopeDeriv, deriv_step s hL h]
   let q := 4*(1+s^2)/(1-s^2)^2
   have jq : 0<1-s^2 := by nlinarith
   have Q : 2 ≤ q := by
     apply le_div_iff₀ (pow_pos jq _) |>.2
     nlinarith [sq_nonneg s, mul_nonneg jq.le (sq_nonneg s)]
   have k : 1 ≤ x*q := by nlinarith
   change _ ≤ x*(1-x)*q * _ + x*_ + (1-x)*_
   nlinarith [mul_nonneg E1.le (show 0 ≤ 1-x by linarith), mul_le_mul_of_nonneg_right k (mul_nonneg (sub_nonneg.mpr a1) (add_nonneg E0.le E1.le))]
 rw [slopeDeriv_high h]

lemma angle_le {t : ℝ} (L : 1 ≤ t) : angle t ≤ t := by
 have s := log_nonneg L; have T : 0<t := by linarith
 let x := step (log t)
 have h : 0 ≤ x := smoothTransition.nonneg _; have g : x ≤ 1 := smoothTransition.le_one _
 have e : angle t ≤ x*t := by
   unfold angle Rounding.slope
   rw [exp_log T]; exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr g) (by positivity))
 exact e.trans (by nlinarith)

lemma le_slopeDeriv_log {t : ℝ} (L : 1 ≤ t) : t ≤ slopeDeriv (log t) := by
  simpa only [exp_log (show 0 < t by linarith)] using exp_le_slopeDeriv (log_nonneg L)

lemma one_le_base {t : ℝ} (L : 1 ≤ t) : 1 ≤ base t := by
 have p := base_pos t
 have e : (1 : ℝ) ≤ (base t)^2 := by
   rw [Coefficients.base_sq, le_div_iff₀ (by positivity)]; rw [one_mul]; exact add_le_add_right (by nlinarith [angle_nonneg L, angle_le L]) _
 nlinarith

lemma angularTerm_nonneg {t : ℝ} (L : 1 ≤ t) : 0 ≤ angularTerm t :=
  div_nonneg (by nlinarith [angle_nonneg L, le_slopeDeriv_log L]) (by positivity)

lemma xCoeff_nonneg {t : ℝ} (L : 1 ≤ t) : 0 ≤ xCoeff t := by
 rw [Coefficients.xCoeff_eq _ (by positivity)]
 have := angularTerm_nonneg L; have := base_pos t; positivity

lemma one_le_sum {t : ℝ} (h : 1 ≤ t) : 1 ≤ xCoeff t + yCoeff t := by
 have tpos : 0<t:=by linarith
 by_cases g : 1/t ≤ angle t
 · have u : t^2*(1+(angle t)^2) ≤ angle t*slopeDeriv (log t)*(1+t^2) := by
     apply le_trans ?_ (show angle t*t*(1+t^2) ≤ angle t*slopeDeriv (log t)*(1+t^2) from by
       gcongr; exacts [angle_nonneg h, le_slopeDeriv_log h])
     have w : angle t*t ≥ 1 := (div_le_iff₀ tpos).mp g
     nlinarith only [(mul_nonneg tpos.le (mul_nonneg (sub_nonneg.mpr (angle_le h)) (sub_nonneg.mpr w)))]
   have l : logDerivative t ≤ 0 := by
     unfold logDerivative angularTerm; rw [sub_nonpos]
     field_simp
     nlinarith
   rw [Coefficients.sum_eq]
   have : yCoeff t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (base_pos t).le l
   nlinarith [one_le_base h]
 have u := le_of_lt <| not_le.mp g
 have w : t*angle t ≤ 1 := by
   grw [u]; field_simp; simp
 have d : t ≤ base t := by
   have m : t^2 ≤ (base t)^2 := by
     rw [Coefficients.base_sq, le_div_iff₀ (by positivity : 0 < 1+(angle t)^2)]
     have ht : (t*angle t)^2 ≤ 1^2 := (sq_le_sq₀ (by have := angle_nonneg h; positivity) (by norm_num)).2 w
     nlinarith
   nlinarith [base_pos t]
 have r : 0 ≤ angularTerm t*(1-1/t) :=
   mul_nonneg (angularTerm_nonneg h) (sub_nonneg.mpr (div_le_self (by norm_num) h))
 have t_eq : xCoeff t + yCoeff t = base t*((1+t)/(1+t^2)+angularTerm t*(1-1/t)) := by
   rw [Coefficients.xCoeff_eq _ tpos.ne', yCoeff, logDerivative]; ring
 rw [t_eq]
 refine (show 1 ≤ t *((1+t)/(1+t^2)) from ?_).trans ?_
 · field_simp; linarith
 calc
   _ ≤ base t*((1+t)/(1+t^2)) := by gcongr
   _ ≤ _ := by gcongr; exacts [le_of_lt (base_pos t), le_add_of_nonneg_right r]

end

end OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

namespace OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

open Function Filter Real _root_.Topology Set Finset Rounding
open scoped BigOperators
noncomputable section

namespace Exponential

def exponent (s : ℝ) := 4*s/(1-s^2)

lemma step_eq_exp_div (s : ℝ) (L : -1 < s) (U : s < 1) :
    step s = exp (exponent s)/(1+exp (exponent s)) := by
 rw [step_logistic _ L U]
 let q := exponent s
 rw [show -4*s/(1-s^2) = -q by dsimp [q, exponent]; ring, exp_neg]; field_simp; dsimp only [q]; ring

lemma deriv_step_upper {s} (h : 0.88 ≤ s) : deriv step s ≤ 0.1 := by
 have h0 : 0≤s:=by linarith
 by_cases u' : s < 1
 swap
 · have u := not_lt.mp u'
   rw [IsLocalMax.deriv_eq_zero (f := step) (a := s) (Filter.Eventually.of_forall fun y => by rw [step_high u]; exact smoothTransition.le_one _)]
   norm_num
 let Q := exponent s; let p := step s
 have w : 0<1-s^2 := by nlinarith
 have hq : Q*(1-s^2) = 4*s := div_mul_cancel₀ _ w.ne'
 have E : 15≤Q := by dsimp only [Q,exponent]; apply (le_div_iff₀ w).2; nlinarith
 have h1 : 1-p ≤ (exp Q)⁻¹ := by
   rw [show p = _ from step_eq_exp_div _ (by linarith) u']
   change 1-exp Q/(1+exp Q) ≤ _
   field_simp
   nlinarith [exp_pos Q]
 have he : Q^4/24 ≤ exp Q := by
   calc
    _ ≤ ∑ i ∈ Finset.range 5, Q^i/i.factorial := by norm_num [Finset.sum_range_succ, Nat.factorial]; positivity
    _ ≤ _ := sum_le_exp_of_nonneg (by linarith) _
 have qa : 0<Q:=by linarith
 have hm : Q^2 ≥225 := by nlinarith
 have h2 : 1 - p ≤ 24 / Q^4 := h1.trans (by
    rw [show (exp Q)⁻¹ = 1/(exp Q) from (one_div _).symm]
    apply (div_le_div_iff₀ (exp_pos _) (by positivity)).2
    linarith)

 rw [deriv_step s (by linarith) u']
 change p*(1-p)*_ ≤ _
 have pu : p≤1:= smoothTransition.le_one _; have cu : 0≤1-p:= by linarith
 calc
  _ ≤ 24/Q^4 * (4*(1+s^2)/(1-s^2)^2) := by
    refine mul_le_mul_of_nonneg_right (?_ : _ ≤ _) (by positivity); exact (mul_le_of_le_one_left cu pu).trans h2
  _ = 6*(1+s^2)/(Q^2*s^2) := by
    apply (mul_right_cancel₀ (show s ≠ 0 by linarith))
    field_simp
    rw [← mul_pow, hq]; ring
  _ ≤ _ := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hm, h, w]

noncomputable def taylorLower (x : ℝ) := ∑ i ∈ Finset.range 7, (x^i/i.factorial)

noncomputable def taylorUpper (x : ℝ) := taylorLower x + x^7 * (7 + 1) / ((Nat.factorial 7 : ℝ) * 7)

lemma exp_lower {x l : ℝ} (h : 0 ≤ x) (e : l ≤ taylorLower x) : l ≤ exp x :=
  e.trans (Real.sum_le_exp_of_nonneg h _)

lemma exp_upper {x u : ℝ} (h : 0 ≤ x) (t : x ≤ 1) (e : taylorUpper x ≤ u) : exp x ≤ u := by
 apply (@Real.exp_bound' _ h t 7 (by decide)).trans
 simpa [taylorUpper, taylorLower] using e

lemma exp_div_pow (x : ℝ) (i : ℕ) (g : i ≠ 0) : exp x = exp (x/i)^i := by
  rw [← exp_nat_mul]; congr; field_simp

lemma exp_upper_of_pow (x : ℝ) (i : ℕ) (u) (hi : i ≠ 0) (h : 0 ≤ x) (w : x/i ≤ 1)
    (ell : taylorUpper (x/i) ≤ u) {e : ℝ} (f : u^i ≤ e) :
    exp x ≤ e := by
 rw [exp_div_pow x i hi]; exact (pow_le_pow_left₀ (exp_pos _).le (exp_upper (by positivity) w ell) i).trans f

lemma step_lower {x} (h : -1 < x) (u : x < 1) {L p : ℝ} (hp : p ≤ 1) (g : L ≤ exp (exponent x))
    (e : p*(1+L) ≤ L) :
    p ≤ step x := by
 rw [step_eq_exp_div x h u]; apply (le_div_iff₀ (by positivity)).2; nlinarith

lemma step_upper {x} (h : -1 < x) (u : x < 1) {L p : ℝ} (hp : p ≤ 1) (g : exp (exponent x) ≤ L)
    (e : L ≤ p*(1+L)) :
    step x ≤ p := by
 rw [step_eq_exp_div x h u]; apply (div_le_iff₀ (by positivity)).2; nlinarith

end Exponential

end

end OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

namespace OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

open Function Filter Real _root_.Topology Set Rounding
open scoped ContDiff
noncomputable section

namespace IntervalBound
variable (l u p q k m d r M H J t : ℝ)

lemma angle_bounds (hl : 0 < l) (ht : 1 ≤ t)
    (tL : l ≤ t) (tU : t ≤ u) (ph : 0 ≤ p) (pL : p ≤ step (log t)) (pU : step (log t) ≤ q)
    (kl : k ≤ p*l-(1-p)*(1/l) ∨ k = 0) (ku : q*u-(1-q)*(1/u) ≤ m) (qu : q ≤ 1) : k ≤ angle t ∧
      angle t ≤ m := by
 have g := angle_nonneg ht
 unfold angle Rounding.slope at *
 rw [exp_neg, exp_log (by linarith : 0 < t)]
 have h := smoothTransition.nonneg ((log t+1)/2); change 0 ≤ step (log t) at h
 have r := smoothTransition.le_one ((log t+1)/2); change step (log t) ≤ 1 at r
 have te : t⁻¹ ≤ (1/l) := by rw [← one_div]; gcongr
 have ue : (1/u)≤t⁻¹ := by rw [← one_div]; gcongr
 constructor
 · obtain kl|rfl := kl
   · refine kl.trans ?_
     gcongr; linarith
   rw [exp_neg, exp_log (by linarith : 0 < t)] at g; exact g
 · refine le_trans ?_ ku
   have e:0<u := by linarith
   gcongr; first | positivity | linarith

lemma slopeDeriv_upper (hl : 0 < l) (ht : 1 ≤ t)
    (tL : l ≤ t) (tU : t ≤ u) (ph : 0 ≤ p) (pL : p ≤ step (log t)) (pU : step (log t) ≤ q)
    (u' : deriv step (log t) ≤ d) (hv : d*(u+(1/l))+q*u+(1-p)*(1/l) ≤ r) : slopeDeriv (log t) ≤
      r := by
 unfold slopeDeriv; rw [exp_neg, exp_log (by linarith : 0 < t)]
 have h := smoothTransition.nonneg ((log t+1)/2); change 0 ≤ step (log t) at h
 have p0 := smoothTransition.le_one ((log t+1)/2); change step (log t) ≤ 1 at p0
 have dp := step_mono.deriv_nonneg (x := log t)
 have hdp := dp.trans u'
 refine le_trans ?_ hv
 have te : t⁻¹ ≤ (1/l) := by rw [← one_div]; gcongr
 gcongr <;> linarith

lemma coefficient_bounds (hl : 0 < l) (ht : 1 ≤ t) (hℓ : l ≤ t) (hu : t ≤ u) (dk : 0 ≤ k)
    (tk : k ≤ angle t) (tm : angle t ≤ m) (v' : slopeDeriv (log t) ≤ r)
    (prior : m*r/(1+k^2) ≤ M) (b0 : 0 ≤ H) (vb : 1+u^2 ≤ (1+k^2)*H^2)
    (cj : J ≤ 0) (vj : J ≤ l/(1+u^2)-M/l) (A_ok : -1.2 ≤ H * J)
    (W_ok : H *((1+u)/(1+l^2)+M*(1-1/u)) ≤ 1.65) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 have h1 : 0<t:=by linarith
 have h2 : 0<u:=by linarith
 have vx : angularTerm t ≤ M := by
   unfold angularTerm
   refine le_trans ?_ prior
   have hp := le_slopeDeriv_log ht; have gk := dk.trans tk
   have i := h1.le.trans hp; have i := i.trans v'; have k := gk.trans tm
   gcongr
 have hx : base t ≤ H := by
   have hb : base t^2 ≤ H^2 := by
     rw [Coefficients.base_sq]
     calc
       _ ≤ (1+u^2)/(1+k^2) := by gcongr
       _ ≤ _ := by apply (div_le_iff₀ (by positivity)).2; rwa [mul_comm]
   exact (sq_le_sq₀ (base_pos _).le b0).1 hb
 have hM := (angularTerm_nonneg ht).trans vx
 constructor
 · have c : J ≤ DerivativeEstimates.logDerivative t := by
     unfold DerivativeEstimates.logDerivative
     apply vj.trans
     gcongr
   rw [yCoeff]; calc
     _ ≤ H*J := A_ok
     _ ≤ base t*J := mul_le_mul_of_nonpos_right hx cj
     _ ≤ _ := by gcongr; exact base_pos t |>.le
 · rw [Coefficients.xCoeff_eq t h1.ne', yCoeff, DerivativeEstimates.logDerivative]
   calc
     _ = base t*((1+t)/(1+t^2)+ angularTerm t*(1-1/t)) := by ring
     _ ≤ _ := ?_
   apply le_trans ?_ W_ok
   have hp := angularTerm_nonneg ht; have h0 : 0≤1-1/t := by field_simp; linarith
   gcongr

end IntervalBound
namespace IntervalBound
variable {a b d t p q : ℝ}

theorem deriv_step_upper (m : ℝ) (k : ℝ)
    (ha : 0 ≤ a) (hb : b < 1) (hs : a ≤ m) (us : m ≤ b)
    (pL : p ≤ step m) (pQ : step m ≤ q)
    (stop : q*(1-p)*(4*(1+b^2)/(1-b^2)^2) ≤ k) : deriv step m ≤ k := by
 rw [deriv_step m (by linarith) (by linarith)]
 refine le_trans ?_ stop
 have hp := smoothTransition.le_one ((m+1)/2); change step m ≤ 1 at hp
 have hp' := smoothTransition.nonneg ((m+1)/2); change 0 ≤ step m at hp'
 have ib : 0≤m :=by linarith
 have iq := hp'.trans pQ
 have ih : 0 < 1-b^2 := by nlinarith
 gcongr; try linarith [show 0 ≤ q * (1-p) from mul_nonneg iq (by linarith)]

variable (a b l u p q k m d r M H J : ℝ)

theorem bounds_of_deriv_le
    (hl : 0 < l) (ta : l ≤ exp a) (tb : exp b ≤ u)
    (ph : 0 ≤ p) (pL : p ≤ step a) (qu : q ≤ 1)
    (pU : ∀ s : ℝ, a ≤ s → s ≤ b → step s ≤ q)
    (dq : ∀ s : ℝ, a ≤ s → s ≤ b → deriv step s ≤ d)
    (dk : 0 ≤ k) (kl : k ≤ p*l-(1-p)*(1/l) ∨ k = 0) (ku : q*u-(1-q)*(1/u) ≤ m)
    (hv : d*(u+(1/l))+q*u+(1-p)*(1/l) ≤ r)
    (prior : m*r/(1+k^2) ≤ M) (b0 : 0 ≤ H) (vb : 1+u^2 ≤ (1+k^2)*H^2)
    (cj : J ≤ 0) (vj : J ≤ l/(1+u^2)-M/l) (A_ok : -1.2 ≤ H * J)
    (W_ok : H *((1+u)/(1+l^2)+M*(1-1/u)) ≤ 1.65)
    {t : ℝ} (ht : 1 ≤ t) (h : a ≤ log t) (g : log t ≤ b) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 have ip : 0<t:=by linarith
 have tL : l ≤ t := ta.trans ((exp_monotone h).trans (by rw [exp_log ip]))
 have tU : t ≤ u := le_trans (show t ≤ exp b by simpa [exp_log ip] using exp_monotone g) tb
 exact coefficient_bounds l u k m r M H J t hl ht tL tU dk
     (angle_bounds l u p q k m t hl ht tL tU ph (pL.trans (step_mono h)) (pU _ h g) kl ku qu).1
     (angle_bounds l u p q k m t hl ht tL tU ph (pL.trans (step_mono h)) (pU _ h g) kl ku qu).2
     (slopeDeriv_upper _ _ _ _ _ r _ hl ht tL tU ph (pL.trans (step_mono h)) (pU _ h g) (dq _ h g) hv)
     prior b0 vb cj vj A_ok W_ok

theorem bounds_of_endpoints (hl : 0 < l) (ha : 0 ≤ a) (hb : b < 1) (ta : l ≤ exp a) (tb : exp b ≤ u)
    (ph : 0 ≤ p) (pL : p ≤ step a) (pU : step b ≤ q) (qu : q ≤ 1)
    (stop : q*(1-p)*(4*(1+b^2)/(1-b^2)^2) ≤ d)
    (dk : 0 ≤ k) (kl : k ≤ p*l-(1-p)*(1/l) ∨ k = 0) (ku : q*u-(1-q)*(1/u) ≤ m)
    (hv : d*(u+(1/l))+q*u+(1-p)*(1/l) ≤ r)
    (prior : m*r/(1+k^2) ≤ M) (b0 : 0 ≤ H) (vb : 1+u^2 ≤ (1+k^2)*H^2)
    (cj : J ≤ 0) (vj : J ≤ l/(1+u^2)-M/l) (A_ok : -1.2 ≤ H * J)
    (W_ok : H *((1+u)/(1+l^2)+M*(1-1/u)) ≤ 1.65) {t : ℝ} (ht : 1 ≤ t) (h : a ≤ log t)
      (g : log t ≤ b) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := bounds_of_deriv_le a b l u p q k m d r M H J hl
      ta tb ph pL qu (fun _ _ e => (step_mono e).trans pU)
      (fun _ h g => deriv_step_upper _ _ ha hb h g (pL.trans (step_mono h))
        ((step_mono g).trans pU) stop)
       dk kl ku hv prior b0 vb cj vj A_ok W_ok ht h g

end IntervalBound

end

end OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates
