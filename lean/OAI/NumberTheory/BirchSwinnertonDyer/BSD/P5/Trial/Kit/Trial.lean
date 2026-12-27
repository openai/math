module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Acceleration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Motor.Schedule
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Radius.Radius

/-!
# The trial theorem: combining schedules, prices and trials

Take schedules at size `u = A * pace v`. In slow mode the jump
index is fixed once and for all, so weights are powers of the same
base regardless of width ratio bound.

In fast mode with parameter 1 ≤ r ≤ v, we choose jump index so that:
* index + 1 ≳ 1 + log r, hence step count ≲ v/(1+log r);
* charges (pulse width ratio required, log weight per step)
  ≲ r^ε for our given ε, and ≲ v.

This is possible because charges are only exponential in the
jump index (i.e. polynomial in jump ratio). It suffices that the
step count times a *linear* basic price controls final price.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

namespace Kit

variable {C : Type*} [Category* C] [Preadditive C] [Price C] {K : Kit C}

theorem equip (laws : K.Laws) (crop : K.CheapCrop)
    {P : Accelerator K} (acc : P.Laws) :
    ∃ Rc, K.Equipped P Rc := by
  obtain ⟨R,S,T,h⟩ := equip_three laws crop acc
  exact ⟨_,h ((R.add S).add T)
    ((R.le_add _).trans (Radius.le_add _ _))
    ((R.le_add' _).trans (Radius.le_add _ _))
    (Radius.le_add' _ _)⟩

variable {P : Accelerator K} {Rc : Radius .lin}
variable {ρ : Rate}

/-- A cash radius `R` independent of size and the schedule. -/
theorem account (h : K.Equipped P Rc) (Rp : Radius ρ)
    (scale : ∀ c, ∀ {f : ℝ → ℝ}, ρ.Allows id f → ρ.Allows id (fun v => c * f v))
    {A D : ℝ} (hA : 1 ≤ A) (hD : 0 ≤ D) :
    ∃ R : Radius ρ, ∀ {v B wt χ J},
      P.Drive J (A * pace v) B K.r wt →
      K.PulseAt Rp (1000 * (A * pace v)) J.B →
      J.L ≤ D * χ →
      K.TrialAt (fun t => χ * R.fee v t) v P.depth B wt := by
  let u (v) := A * pace v
  let s (v) := 1000 * u v
  have lu : Lin id u := (lin_pace id).const_mul _
  have ls : Lin id s := lu.const_mul _
  have up (v) : |v| ≤ u v :=
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (pace_pos v).le hA)
  have sp : Lin s id := (Lin.refl _).of_le' fun v => (up v).trans
    (le_mul_of_one_le_left ((abs_nonneg _).trans (up v)) (by norm_num))
  let M := Radius.minCash ρ
  let S := (Rc.allow ρ).add (Rp.add M)
  have c : Rc.fee ≤ S.fee := (Rc.allow ρ).le_add _
  have p : Rp.fee ≤ S.fee := (Rp.le_add _).trans (Radius.le_add' _ _)
  have m : M.fee ≤ S.fee := (Rp.le_add' _).trans (Radius.le_add' _ _)
  have d : 0 ≤ 100 * D := by positivity
  let R : Radius ρ :=
    { fee := fun v t => (100*D) * S.fee (s v) (t + 2000 * u v)
      nonneg := fun _ _ => mul_nonneg d (S.nonneg ..)
      mono := fun _ _ _ ht => mul_le_mul_of_nonneg_left (S.mono _ (add_le_add ht le_rfl)) d
      poly := Radius.of_poly <| (Poly.const ..).mul <|
        S.poly_fee ((ls.poly.comp Prod.fst).mono Radius.lon)
          (Radius.lat.add ((((lu.const_mul _).poly).comp Prod.fst).mono Radius.lon))
      rays := fun r => scale _
        (S.rate_fee ls ((((lin_pace _).const_mul r).add (lu.const_mul _)).mono sp)) }
  refine ⟨R, fun {v _ _ χ J} drive pulse L => ?_⟩
  refine h.run drive pulse (S.fee (s v)) ?_ (c _) (p _) ((le_abs_self _).trans (up v)) ?_
  · intro t
    exact ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans (m _ _)
  · intro t
    let b := S.fee (s v) (t + 2000 * u v)
    change 100 * J.L * b ≤ χ * (100 * D * b)
    rw [show χ * (100 * D * b) = 100 * (D * χ) * b by ring]
    have : 0 ≤ b := S.nonneg ..
    gcongr

/-- Use a fixed jump index and pulse width. -/
theorem slow (h : K.Equipped P Rc) (pulse : K.Pulses .slow) : K.Yields .slow := by
  obtain ⟨k,hk⟩ := exists_nat_gt Gear.κ
  refine ⟨P.depth, P.two_le_depth, P.base k, P.base_pos k, fun B => ?_⟩
  let W := P.barrier B K.r k
  obtain ⟨Rp,hp⟩ := pulse W
  obtain ⟨V,hV⟩ := Filter.eventually_atTop.mp hp
  let A := max (max W V) 1
  have hA : 1 ≤ A := le_max_right ..
  have hA0 := zero_le_one.trans hA
  obtain ⟨R,hR⟩ := account h Rp (fun _ _ => (Poly.const ..).mul) hA hA0
  let R' : Radius .poly :=
    { fee := fun v t => pace v * R.fee v t
      nonneg := fun v _ => mul_nonneg (pace_pos v).le (R.nonneg ..)
      mono := fun v _ _ ht => mul_le_mul_of_nonneg_left (R.mono v ht) (pace_pos v).le
      poly := Radius.of_poly <| (((lin_pace _).poly).mono Radius.lon).mul
        (R.poly_fee Radius.lon Radius.lat)
      rays := fun M => (lin_pace id).poly.mul (R.rays M) }
  refine ⟨R', 2*A, fun v => ?_⟩
  have u : A ≤ A * pace v := le_mul_of_one_le_right hA0 (one_le_pace v)
  have w : W ≤ A * pace v := (le_max_of_le_left (le_max_left ..)).trans u
  obtain ⟨J,n,drive,wj,-,hn,-⟩ :=
    P.schedules (by linarith only [hk]) h.laws.r_nonneg le_rfl w
  refine ⟨n, by rwa [mul_assoc], hR drive ?_ drive.quota⟩
  rw [wj]
  exact hV _ ((show V ≤ A from le_max_of_le_left (le_max_right ..)).trans
    (by linarith only [u,hA]))

/-- Buying a factor of order log r while paying arbitrarily small powers. -/
theorem index {b : ℕ → ℝ} (hb : ExpLin Nat.cast b) {p : ℝ} (hp : 0 < p) :
    ∃ A H : ℝ, 1 ≤ A ∧ 0 ≤ H ∧ ∀ r : ℝ, 1 ≤ r →
      ∃ k : ℕ, Gear.κ ≤ k + 1 ∧ b k ≤ A * r ^ p ∧ 1 + log r ≤ H * (k + 1) := by
  obtain ⟨j,hj⟩ := exists_nat_gt Gear.κ
  obtain ⟨M,hM,hm⟩ := hb.bound
  let D := (M+1)/p
  have hD : 0 < D := by unfold D; positivity
  refine ⟨exp (M*(1+j)), 1+D, one_le_exp (by positivity), by positivity, fun r hr => ?_⟩
  let n := ⌊log r / D⌋₊
  refine ⟨j+n, ?_, ?_, ?_⟩
  · push_cast; linarith
  · refine (le_abs_self _).trans ((hm _).trans ?_)
    rw [abs_of_nonneg (by positivity), Nat.cast_add, rpow_def_of_pos (by positivity),
      ← exp_add, exp_le_exp]
    have e : (n:ℝ) ≤ log r / D := Nat.floor_le (div_nonneg (log_nonneg hr) hD.le)
    rw [le_div_iff₀ hD, show D=(M+1)/p from rfl, ← mul_div_assoc, div_le_iff₀ hp] at e
    linarith
  · have e : log r / D < n + 1 := Nat.lt_floor_add_one _
    push_cast
    linarith [mul_nonneg hD.le (Nat.cast_nonneg j), (div_lt_iff₀ hD).mp e]

theorem narrow {R : Radius ρ} {v W W' : ℝ} (h : K.PulseAt R v W) (le : W' ≤ W) :
    K.PulseAt R v W' :=
  fun {_ _} xy _ nt _ _ _ _ fits ha lo hi =>
    h xy nt fits ha lo (hi.trans (mul_le_mul_of_nonneg_right le ha.le))

/-- Use variable jumps. -/
theorem fast (h : K.Equipped P Rc) (pulse : K.Pulses .fast) : K.Yields .fast := by
  obtain ⟨Rp,hp⟩ := pulse
  refine ⟨P.depth, P.two_le_depth, fun B ε hε => ?_⟩
  let p := min ε 1
  obtain ⟨A,H,hA,hH,i⟩ :=
    index (P.growth B K.r) (show 0 < p from lt_min hε zero_lt_one)
  have hc := Gear.κ_pos
  obtain ⟨R,hR⟩ := account h Rp (fun _ _ => Lin.const_mul _) hA
    (show 0 ≤ (Gear.κ * (2*A)) * H by positivity)
  refine ⟨R, (4*A)*A, one_le_mul_of_one_le_of_one_le (by linarith) hA, fun v r hr rv => ?_⟩
  obtain ⟨k,hk,barrier,save⟩ := i r hr
  have hv := hr.trans rv
  let u := A * pace v
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le hA (one_le_pace _)
  have upper : u ≤ 2*A * v := by
    rw [mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA)
    rw [pace, abs_of_nonneg (by positivity)]
    linarith
  have safe : A * r ^ p ≤ u := by
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA)
    have e := rpow_le_rpow_of_exponent_le hr (show p ≤ 1 from min_le_right ..)
    rw [rpow_one] at e
    unfold pace
    linarith [le_abs_self v]
  obtain ⟨J,n,drive,wj,length,hn,base⟩ :=
    P.schedules hk h.laws.r_nonneg barrier safe
  have log0 : 0 < 1 + log r := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hr)
  refine ⟨_, drive.positive, ?_, hR drive ?_ ?_⟩
  · rw [Nat.cast_pow, log_pow]
    calc
      _ ≤ n * (A * r ^ p) := by gcongr
      _ ≤ (4*A*v) * (A * r ^ ε) := by
        gcongr
        · linarith only [hn, upper]
        · exact min_le_left ..
      _ = _ := by ring
  · rw [wj]
    exact narrow (hp _ (show 1 ≤ 1000*u by linarith)) (show A * r ^ p ≤ 1000*u by linarith)
  · rw [length]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) log0]
    calc
      _ ≤ Gear.κ * (2*A*v) * (H * (k + 1)) := by gcongr
      _ = _ := by ring

/-- Continuation trials from pulses and accelerators. -/
public theorem yields (K : Kit C) {mode : Mode}
    (laws : K.Laws) (crop : K.CheapCrop) (pulse : K.Pulses mode)
    (P : Accelerator K) (acc : P.Laws) :
    K.Yields mode := by
  obtain ⟨_,h⟩ := equip laws crop acc
  cases mode
  · exact slow h pulse
  · exact fast h pulse

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
