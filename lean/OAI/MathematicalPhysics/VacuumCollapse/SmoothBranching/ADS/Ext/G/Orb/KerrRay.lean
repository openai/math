module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.LiftOff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The energy on the photon band

For the polar BL metric, freeze t and φ, use the shifted r
coordinate (physical radius = r + spin*c) and normalize the
positive root by the Schwarzschild frequency. Call this function
on phase space `nilK`.

* Compute it to second order around r=3 and normal momentum 0.
  First bring in the Kerr metric with a trial vector (`Trial.path`),
  exploiting the separated null equation to show the null defect
  third order. Then use `cross` with the actual root; this gives the
  answer with a metric perturbation term (`bill`), with swing bounds
  on the remainder (`Sway.residual`).
* Extract the singular log part of the perturbation term (and
  singular part of its radial derivative). Modeled on the latitude
  sine of a target oscillation, usable under `Lock` assumptions.
  `Lock.frequency` is for computing the yaw frequency, with an
  improved price on the first derivative of the error towards
  small-amplitude oscillations. `Lock.force` is for a sharp radial
  estimate, needing an extra derivative.
* Estimate the radial component of the Hamilton vector field
  (`Sway.speed`); for the error here, better than going through
  `residual`, by using the raised covector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Rule KArith

open ZoomCalc Set
open scoped FastAdd Rapid Matrix Slots

open Tor TS Aurora OpticK

variable [Request] [Design] [Block]

def drag (z : TS K) : K := spin * pφ z / 3

def turnTerm (c : K) : K := spin ^ 2 * (7 + 15 * c ^ 2) / 144

def spinUp (z : TS K) : K := turnTerm z.c * z.I

def ripple (z : TS K) : K := spin ^ 2 * z.I * (z.u ^ 2 - z.v ^ 2) / 144

def normalQ (z : TS K) : K := 3 * pr₁ z ^ 2 / (2 * z.I) - z.I * (radial z - 3) ^ 2 / 6

def second (z : TS K) : K := spinUp z + normalQ z - ripple z

def model (z : TS K) : K := z.I + drag z + spinUp z + normalQ z

def firstTwo (z : TS K) : K := z.I + drag z + second z

def BL (z : TS K) : K := radial z + spin * z.c

def deltaK (z : TS K) : K := KerrK.delta blackSpin (BL z)

def sigmaK (z : TS K) : K := KerrK.sigmaPolar blackSpin (BL z) (lat z)

def topK (z : TS K) : K := (BL z) ^ 2 + blackSpin ^ 2

def azK (z : TS K) : K := (K.cos (lat z)) ^ 2

theorem nu_exact : ExactPrice 0 nu := by unfold nu; zprice []

theorem nu_pos : 0 < nu := by unfold nu; zprice +sign[]

theorem nu_sq : nu ^ 2 = 1 / 27 := by rw [nu, div_pow, K.sq_sqrt (by norm_num), one_pow]

theorem spin_exact : ExactPrice S spin := by zprice []

theorem black_mul : 2 * blackSpin * nu = spin / 3 := by
  rw [blackSpin, nu, show (27 : K) = 3 ^ 2 * 3 by norm_num,
    K.sqrt_mul (sq_nonneg _), K.sqrt_sq (by norm_num)]
  field_simp [show K.sqrt 3 ≠ 0 by zprice []]

theorem black_sq : blackSpin ^ 2 = 3 * spin ^ 2 / 4 :=
  by rw [blackSpin, div_pow, mul_pow, K.sq_sqrt (by norm_num)]; norm_num

namespace Trial

local notation "a" => blackSpin

def energy (z : TS K) : K := nu * firstTwo z

def hot (z : TS K) : K := (topK z * energy z - a * pφ z) / deltaK z

def cold (z : TS K) : K := pφ z / azK z - a * energy z

def path (z : TS K) : KV 4 :=
  vec4 ((topK z * hot z +a * azK z * cold z) / sigmaK z)
  ((a * hot z + cold z) / sigmaK z) (deltaK z * pr₁ z / sigmaK z) (py z / sigmaK z)

def metal (z : TS K) : KMat 4 4 := stage a (BL z) (lat z)

variable {z : TS K}

structure Clear (z : TS K) : Prop where
  crown : z.Crown
  delta : deltaK z ≠ 0
  sigma : sigmaK z ≠ 0

theorem az_exact (h : z.Crown) : ExactPrice 0 (azK z) := by unfold azK; zprice [h.cos_low]

theorem top_id (z : TS K) : topK z = deltaK z + 2 * BL z := by unfold topK deltaK KerrK.delta; karith

theorem sigma_id (z : TS K) : topK z = sigmaK z + a ^ 2 * azK z := by
  unfold topK sigmaK KerrK.sigmaPolar azK
  linear_combination -a ^ 2 * K.sin_sq_add_cos_sq (lat z)

variable (h : Clear z)
include h

theorem hot_id : deltaK z * hot z = topK z * energy z - a * pφ z := mul_div_cancel₀ _ h.delta

theorem cold_id : azK z * cold z = pφ z - a * azK z * energy z := by
  rw [cold, mul_sub, mul_div_cancel₀ _ (by zprice [az_exact h.crown])]; karith

theorem time_id : sigmaK z * path z 0 = topK z * hot z + a * azK z * cold z :=
  mul_div_cancel₀ _ h.sigma

theorem angle_id : sigmaK z * path z 1 = a * hot z + cold z := mul_div_cancel₀ _ h.sigma

theorem radius_id : sigmaK z * path z 2 = deltaK z * pr₁ z := mul_div_cancel₀ _ h.sigma

theorem latitude_id : sigmaK z * path z 3 = py z := mul_div_cancel₀ _ h.sigma

theorem lower : metal z *ᵥ path z = cov z.2.2 (energy z) := by
  let c := azK z
  let t := topK z
  let u := sigmaK z
  let m := 2 * BL z / u
  have r : u * m = t - deltaK z :=
    by unfold t; rw [top_id, add_sub_cancel_left]; exact mul_div_cancel₀ _ h.sigma
  have j : path z 0 - a * azK z * path z 1 = hot z := by
    apply mul_left_cancel₀ h.sigma
    rw [mul_sub, time_id h, mul_left_comm _ (a * azK z), angle_id h, sigma_id]
    karith
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · change (-1 + m) * path z 0 + -m * a * c * path z 1 + 0 * _ + 0 * _ = -energy z
    apply mul_left_cancel₀ h.sigma
    -- lhs= -uX0 + u*m*j
    karith [time_id h, j * (u*m), r * hot z, hot_id h, cold_id h * a, sigma_id z * energy z]
  · change -m * a * c * path z 0 + (t + m * a ^ 2 * c) * c * path z 1 + 0 * _ + 0 * _ = pφ z
    apply mul_left_cancel₀ h.sigma
    karith [angle_id h * (t*c), j * (a*c*u*m), r * (a*c*hot z), hot_id h * (a*c),
      cold_id h * t, sigma_id z * pφ z]
  · change 0 * _ + 0 * _ + sigmaK z / deltaK z * path z 2 + 0 * _ = pr₁ z
    rw [zero_mul, zero_mul, zero_mul, zero_add, zero_add, add_zero, div_mul_eq_mul_div,
      radius_id h, mul_div_cancel_left₀ _ h.delta]
  · change 0 * _ + 0 * _ + 0 * _ + sigmaK z * path z 3 = py z
    simp [latitude_id h]

def defect (z : TS K) : K := cov z.2.2 (energy z) ⬝ᵥ path z

theorem carter :
    sigmaK z * defect z = -(topK z * energy z - a * pφ z) * hot z +
    (z.I ^ 2 - 2 * a * pφ z * energy z + a ^ 2 * azK z * energy z ^ 2) + deltaK z * pr₁ z ^ 2 := by
  have e : z.I ^ 2 = pφ z * (pφ z / azK z) + py z ^ 2 := by
    unfold azK
    rw [I_sq, div_pow, ← mul_div_assoc, ← sq]
  rw [defect, dotProduct, Fin.sum_univ_four, e]
  change sigmaK z * (-energy z * _ + pφ z * _ + pr₁ z * _ + py z * _) = _
  have f : cold z = pφ z / azK z - a * energy z := rfl
  karith [time_id h * energy z, angle_id h * pφ z, radius_id h * pr₁ z, latitude_id h * py z,
    f * pφ z, cold_id h * (a*energy z)]

def loss (z : TS K) : K := deltaK z - (topK z) ^ 2 * nu ^ 2

theorem test_poly :
    deltaK z * (sigmaK z * defect z)=
      loss z * firstTwo z ^ 2 +
      2 * (BL z - deltaK z) * drag z * firstTwo z +
      deltaK z * (drag z ^ 2 - 2 * z.I * second z - second z ^ 2) +
      a ^ 2 * (deltaK z * azK z * nu ^ 2 * firstTwo z ^ 2 - pφ z ^ 2) + deltaK z ^ 2 * pr₁ z ^ 2 :=
        by
  have f : 2 * a * nu * pφ z = drag z := by rw [black_mul, drag]; karith
  have b : z.I ^ 2 = firstTwo z ^ 2 - 2 * drag z * firstTwo z + drag z
    ^ 2 - 2 * z.I * second z - second z ^ 2 := by
    unfold firstTwo; karith
  have u := hot_id h
  rw [carter h, b]
  unfold loss
  unfold energy at u ⊢
  -- cross residual 2*(t-d)*a*p ν w -> BL
  karith [u * (topK z * (nu * firstTwo z) - a * pφ z),
    f * ((topK z-deltaK z)*firstTwo z), top_id z * (drag z*firstTwo z)]

omit h

def dr (z : TS K) : K := BL z - 3

def rising (z : TS K) : K := dr z ^ 2 + a ^ 2

theorem d_id (z : TS K) : deltaK z = 3 + 4 * dr z + rising z :=
  by unfold deltaK KerrK.delta rising dr; karith

theorem loss_id (z : TS K) : loss z =
    (a ^ 2 / 3 - dr z ^ 2) - (12 * dr z + rising z) * rising z / 27 := by
  rw [loss, nu_sq, d_id, topK]
  unfold rising dr; karith

def level (z : TS K) : K :=
  (a ^ 2 / 3 - dr z ^ 2) * z.I ^ 2 -
  6 * dr z * drag z * z.I +
  3 * (drag z ^ 2 - 2 * z.I * second z) +
  a ^ 2 * (3 * azK z * nu ^ 2 * z.I ^ 2 - pφ z ^ 2) + 9 * pr₁ z ^ 2

theorem level_zero (hz : z.Crown) : level z = 0 := by
  have p : pφ z = -(z.c * z.I) := by rw [TS.c, div_mul_cancel₀ _ hz.I_pos.ne', neg_neg]
  have q : z.I * normalQ z = 3 * pr₁ z ^ 2 / 2 - z.I ^ 2 * (radial z - 3) ^ 2 / 6 := by
    unfold normalQ; field_simp [hz.I_pos.ne']
  have e : azK z = 1 - z.u ^ 2 := Eq.symm (sub_eq_of_eq_add' (K.sin_sq_add_cos_sq _).symm)
  unfold level drag dr BL second ripple spinUp turnTerm
  rw [p, e, nu_sq, black_sq]
  karith [q, hz.circle * (spin ^ 2 * z.I ^ 2)]

/-- Grouping the third-order remainder. -/
def tail (z : TS K) : K :=
  let j := firstTwo z - z.I
  let k := j * (firstTwo z + z.I)
  let d := deltaK z - 3
  (a ^ 2 / 3 - dr z ^ 2) * k - (12 * dr z + rising z) * rising z * firstTwo z ^ 2 / 27
  - 2 * drag z * (3 * dr z * j + rising z * firstTwo z) +
  d * (drag z ^ 2 - 2 * z.I * second z) - deltaK z * second z ^ 2 +
  a ^ 2 * azK z * nu ^ 2 * (d * firstTwo z ^ 2 + 3 * k) +
  d * (deltaK z + 3) * pr₁ z ^ 2

include h

theorem defect_eq : defect z = tail z / deltaK z / sigmaK z := by
  have r : BL z - deltaK z = -3 * dr z - rising z := by rw [d_id]; unfold dr; karith
  rw [eq_div_iff h.sigma, mul_comm, eq_div_iff h.delta, mul_comm, test_poly h, r, loss_id]
  have b := level_zero h.crown
  unfold level at b
  dsimp only [tail]
  karith [b]

end Trial

/-- Leading null vector. -/
def beam (z : TS K) : KV 4 :=
  vec4 (3 * nu * z.I) (pφ z / (9 * azK z)) 0 (py z / 9)

def footP (z : TS K) : KV 3 := z.foot.2.2

section
variable {z : TS K} (h : z.Crown)
include h

theorem beam_lower : screen (lat z) *ᵥ beam z = cov (footP z) (nu * z.I) := by
  ext i
  rw [screen, Matrix.mulVec_diagonal]
  fin_cases i
  · change -(1 / 3) * (3 * nu * z.I) = -(nu * z.I); karith
  · exact mul_div_cancel₀ _ (show 9 * azK z ≠ 0 by zprice [Trial.az_exact h])
  · exact mul_zero _
  · exact mul_div_cancel₀ _ (show (9 : K) ≠ 0 by norm_num)

omit h in
theorem beam_null (z : TS K) : cov (footP z) (nu * z.I) ⬝ᵥ beam z = 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  change -(nu * z.I) * (3 * nu * z.I) + pφ z * (pφ z / (9 * azK z)) + 0 * 0 + py z * (py z / 9) = 0
  have e : z.I ^ 2 = pφ z ^ 2 * (azK z)⁻¹ + py z ^ 2 := by rw [I_sq, div_pow, ← div_eq_mul_inv]; rfl
  rw [div_eq_mul_inv _ (9 * _), mul_inv]
  karith [e, nu_sq * z.I^2]

variable [Silo.Warden.LowTheory]

theorem beam_ray : ray (screen (lat z)) (footP z) = beam z := by
  have j := healthy_screen h.cos_low
  apply ray_eq j
  rw [root_trial j _ _ (beam z) _ (beam_lower h) (beam_null z) _, beam_lower h]
  · exact fun e => h.west.ne (congrFun e 0)
  · exact (mul_pos (mul_pos (by norm_num) nu_pos) h.I_pos).le

end

section
variable [ArcTheory] [ElemTheory] {k : Tempo} {x : K → TS K}

namespace Sway
variable (hx : Sway k x)
include hx

theorem I : Swing k 0 (fun i => (x i).I) := (hx.glare fringe_I).self

theorem u : Swing k 0 (fun i => (x i).u) := (hx.glare sky_daylight.u.fringe).self

theorem v : Swing k 0 (fun i => (x i).v) := (hx.glare sky_daylight.v.fringe).self

omit [ElemTheory] in
theorem pp : Swing k 0 (fun i => pφ (x i)) := (hx.glare sky_daylight.pp.fringe).self

omit [ElemTheory] in
theorem py_swing : Swing k 0 (fun i => py (x i)) := (hx.glare sky_daylight.py.fringe).self

omit [ElemTheory] in
theorem y : Swing k 0 (fun i => lat (x i)) := (hx.glare sky_daylight.y.fringe).self

omit [ElemTheory] in
theorem drag_swing : Swing k S (fun i => drag (x i)) := by unfold drag; swing [hx.pp, spin_exact]

theorem spinUp_swing : Swing k (2 * S) (fun i => spinUp (x i)) := by
  unfold spinUp turnTerm; swing [hx.c, hx.I, spin_exact]

theorem ripple_swing : Swing k (2 * S) (fun i => ripple (x i)) := by
  unfold ripple; swing [hx.I, hx.u, hx.v, spin_exact]

theorem normalQ_swing : Swing k (2 * S) (fun i => normalQ (x i)) := by
  unfold normalQ; swing [hx.radial_shift, hx.normal, hx.I, hx.crown.I_exact]

theorem second_swing : Swing k (2 * S) (fun i => second (x i)) :=
  (hx.spinUp_swing.add hx.normalQ_swing).sub hx.ripple_swing

theorem firstTwo_swing : Swing k 0 (fun i => firstTwo (x i)) := by
  unfold firstTwo; swing [hx.I, hx.drag_swing, hx.second_swing]

open Trial

theorem firstTwo_sub : Swing k S (fun i => firstTwo (x i) - (x i).I) :=
  (hx.drag_swing.add (hx.second_swing.mono (by price []))).congr
    (fun _ _ => by dsimp [firstTwo]; abel)

theorem dr_swing : Swing k S (fun i => dr (x i)) := by
  simp only [dr, BL, ← sub_add_eq_add_sub]
  swing [hx.radial_shift, hx.c, spin_exact]

theorem rise_swing : Swing k (2 * S) (fun i => rising (x i)) := by
  unfold rising; swing [hx.dr_swing, black_exact]

theorem delta_sub : Swing k S (fun i => deltaK (x i) - 3) := by
  simp only [d_id, add_assoc, add_sub_cancel_left]
  swing [hx.dr_swing, hx.rise_swing]

theorem sigma_sub : Swing k S (fun i => sigmaK (x i) - 9) := by
  have e (z : TS K) : sigmaK z - 9 = dr z * (6 + dr z) + blackSpin ^ 2 * z.u ^ 2 := by
    unfold sigmaK KerrK.sigmaPolar TS.u dr; karith
  simp only [e]
  swing [hx.dr_swing, black_exact, hx.u]

theorem delta_swing : Swing k 0 (fun i => deltaK (x i)) := by
  simp only [d_id]
  swing [hx.dr_swing, hx.rise_swing]

theorem sigma_swing : Swing k 0 (fun i => sigmaK (x i)) :=
  ((hx.sigma_sub.mono (by price [])).add (.const (show Price 0 (9 : K) by zprice []))).congr
    (fun _ _ => sub_add_cancel ..)

theorem az : Swing k 0 (fun i => azK (x i)) := by unfold azK; swing [hx.y]

theorem top_swing : Swing k 0 (fun i => topK (x i)) := by
  simp only [sigma_id]
  swing [hx.sigma_swing, hx.az, black_exact]

theorem beam_swing : Swing k 0 (fun i => beam (x i)) := by
  unfold beam; swing [hx.pp, hx.az, az_exact hx.crown, hx.I, hx.py_swing, nu_exact]

theorem delta_low : Low 0 (deltaK (x 0)) := by zprice [hx.delta_sub.front]

theorem sigma_low : Low 0 (sigmaK (x 0)) := by zprice [hx.sigma_sub.front]

theorem clear : ∀ i ∈ delta, Clear (x i) := by
  intro i hi
  exact ⟨hx.throughout i hi, by zprice [hx.delta_sub.bound i hi],
    by zprice [hx.sigma_sub.bound i hi]⟩

theorem path_swing : Swing k 0 (fun i => path (x i)) := by
  unfold path hot cold energy
  swing [hx.pp, hx.normal, hx.py_swing, hx.delta_swing, hx.sigma_swing, hx.az, hx.top_swing,
  hx.firstTwo_swing, black_exact, nu_exact, hx.delta_low, hx.sigma_low, az_exact hx.crown]

theorem defect_swing : Swing k (3 * S) (fun i => defect (x i)) := by
  suffices Swing k (3 * S) (fun i => tail (x i) / deltaK (x i) / sigmaK (x i)) by
    exact this.congr (fun i hi => (defect_eq (hx.clear i hi)).symm)
  dsimp only [tail]
  swing [hx.firstTwo_sub, hx.delta_sub, hx.firstTwo_swing, hx.I, hx.delta_swing, hx.dr_swing,
  hx.rise_swing, hx.drag_swing, hx.second_swing, hx.az, hx.normal, hx.sigma_swing, hx.sigma_low,
  hx.delta_low, nu_exact, black_exact]

omit [ElemTheory] in
theorem footP_swing : Swing k 0 (fun i => footP (x i)) := by
  dsimp only[footP, TS.foot]; swing [hx.pp, hx.py_swing]

omit [ElemTheory] in
theorem footP_diff : Swing k S (fun i => (x i).2.2 - footP (x i)) := by
  apply Swing.pi
  intro j; fin_cases j
  · change Swing k S (fun i => pφ (x i) - pφ (x i)); simp only[sub_self]; exact .zero
  · exact hx.normal.sub .zero
  · change Swing k S (fun i => py (x i) - py (x i)); simp only[sub_self]; exact .zero

omit [ElemTheory] in
theorem p_swing : Swing k 0 (fun i => (x i).2.2) :=
  ((hx.footP_diff.mono (by price [])).add hx.footP_swing).congr (fun _ _ => sub_add_cancel ..)

omit [ArcTheory] [ElemTheory] in
theorem p_low : Low 0 (x 0).2.2 := fun e => hx.crown.unit.low (e.apply 0)

theorem screen_coat : Coat k (fun i => screen (lat (x i))) (fun i => footP (x i)) :=
  ⟨(sail_swing hx.radial_shift hx.y).1, hx.footP_swing,
    fun i hi => healthy_screen (hx.throughout i hi).cos_low, hx.foot.p_low⟩

variable [Silo.Warden.LowTheory]

theorem path_leading : Swing k S (fun i => path (x i) - beam (x i)) := by
  have t : Swing k S (fun i => metal (x i) - screen (lat (x i))) := (sail_swing hx.dr_swing hx.y).2
  suffices Swing k S (fun i => let z := x i; let g := screen (lat z);
    g⁻¹ *ᵥ (ktx (-(nu * (firstTwo z - z.I))) (z.2.2 - footP z) - (metal z - g) *ᵥ path z)) by
    apply this.congr
    intro i hi
    dsimp only
    have j := hx.clear i hi
    have e : ktx (-(nu * (firstTwo (x i) - (x i).I))) ((x i).2.2 - footP (x i))=
      cov (x i).2.2 (energy (x i)) - cov (footP (x i)) (nu * (x i).I) := by
        ext b
        refine Fin.cases ?_ ?_ b
        · change -(nu * _) = -(nu * _) - -(nu * _); karith
        · intro c; simp only [ktx, cov, Pi.sub_apply, Fin.cons_succ]
    rw [e, ← lower j, ← beam_lower j.crown, Matrix.sub_mulVec, sub_sub_sub_cancel_left,
      ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hx.screen_coat.healthy i hi).det_neg.ne),
        Matrix.one_mulVec]
  dsimp only
  swing [hx.firstTwo_sub, hx.footP_diff, t, hx.path_swing, hx.screen_coat.inv_swing, nu_exact]

end Sway

variable [Aurora] [Aurora.Sound] [Silo.Warden.LowTheory]

def stream (z : TS K) : KV 4 := ray (sky (here z)) z.2.2

def nilK (z : TS K) : K := root (sky (here z)) z.2.2 / nu

def bill (z : TS K) : K := -(9 * (beam z ⬝ᵥ stain (here z) *ᵥ beam z) / (2 * z.I))

open Trial

namespace Sway
variable (hx : Sway k x) (m : MapsTo (fun i => here (x i)) delta yard)
include hx m

omit [Silo.Warden.LowTheory] in
private theorem tank_for : ∃ p, Tank k p (fun i => here (x i)) := by
  obtain ⟨p, l⟩ := depth_exists (yard_lat (m zero_mem_delta))
  exact ⟨p, hx.via_here (m zero_mem_delta) l⟩

omit [Silo.Warden.LowTheory] in
theorem stain : Swing k (2 * H) (fun i => Orb.stain (here (x i))) :=
  (hx.tank_for m).choose_spec.stain_swing m

omit [Silo.Warden.LowTheory] in
theorem bill : Swing k (2 * H) (fun i => Orb.bill (x i)) := by
  unfold Orb.bill; swing [hx.beam_swing, hx.stain m, hx.I, hx.crown.I_exact]

theorem coat : Coat k (fun i => sky (here (x i))) (fun i => (x i).2.2) :=
  ⟨(hx.tank_for m).choose_spec.sky_swing m, hx.p_swing,
    fun i hi => healthy_sky (m hi) (hx.throughout i hi).cos_low, hx.p_low⟩

theorem stream_swing : Swing k 0 (fun i => stream (x i)) := (hx.coat m).ray_swing

theorem stream_leading : Swing k S (fun i => stream (x i) - beam (x i)) := by
  apply (hx.screen_coat.ray_diff (by price []) (hx.coat m)
    ((hx.tank_for m).choose_spec.sub_swing m) hx.footP_diff).congr
  intro i hi
  exact congrArg (_-·) (beam_ray (hx.throughout i hi))

end Sway

def clockPair (z : TS K) : K := stream z 0 + path z 0

def clockLead (z : TS K) : K := 6 * nu * z.I

omit [ArcTheory] [ElemTheory] [Aurora.Sound] in
private theorem residual_algebra {z : TS K} (h : Clear z) (g : Healthy (sky (here z))) :
    (nilK z - firstTwo z - bill z) * (nu * clockPair z)=
    defect z -
    ((stream z - beam z) ⬝ᵥ stain (here z) *ᵥ path z) -
    (beam z ⬝ᵥ stain (here z) *ᵥ (path z - beam z)) -
    bill z * nu * (clockPair z - clockLead z) := by
  have r : nu * nilK z = root (sky (here z)) z.2.2 := mul_div_cancel₀ _ nu_pos.ne'
  have c : (nu * nilK z - nu * firstTwo z) * clockPair z=
    defect z - stream z ⬝ᵥ stain (here z) *ᵥ path z := by
    change _ = defect z - stream z ⬝ᵥ (sky (here z) - metal z) *ᵥ path z
    rw [Matrix.sub_mulVec, lower h, r]
    exact cross g z.2.2 (energy z) (path z)
  have v : bill z * (2 * z.I) = -(9 * (beam z ⬝ᵥ stain (here z) *ᵥ beam z)) := by
    rw [bill, neg_mul, div_mul_cancel₀ _ (by zprice [h.crown.I_exact])]
  rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, clockLead]
  karith [c, v, nu_sq * (bill z*z.I)]

omit [ElemTheory] [Aurora] [Aurora.Sound] [Silo.Warden.LowTheory] in
theorem Swing.cancel {p : ℝ} {f g : K → K} (b : Swing k 0 g) (l : Low 0 (g 0))
    (a : Swing k p (fun i => f i * g i)) : Swing k p f :=
  ((a.div b l).mono (by price [])).congr
    (fun i hi => mul_div_cancel_right₀ _ (by zprice [l, b.moves i hi]))

theorem Sway.residual (hx : Sway k x) (m : MapsTo (fun i => here (x i)) delta yard) :
    Swing k (3 * S) (fun i => nilK (x i) - firstTwo (x i) - Orb.bill (x i)) := by
  have b := hx.stream_leading m
  have c : Swing k S (fun i => clockPair (x i) - clockLead (x i)) := by
    apply ((b.apply 0).add (hx.path_leading.apply 0)).congr
    intro i _
    change stream (x i) 0 - 3 * nu * (x i).I + (path (x i) 0 - 3 * nu * (x i).I)=
      stream (x i) 0 + path (x i) 0 - 6 * nu * (x i).I
    karith
  apply Swing.cancel (g := fun i => nu * clockPair (x i))
  · unfold clockPair; swing [nu_exact, hx.stream_swing m, hx.path_swing]
  · have l : Low 0 (clockLead (x 0)) := by unfold clockLead; zprice [nu_exact, hx.crown.I_exact]
    zprice [l, c.front, nu_exact]
  · refine Swing.congr ?_
      (fun i hi => (residual_algebra (hx.clear i hi) ((hx.coat m).healthy i hi)).symm)
    swing [hx.defect_swing, b, c, hx.path_swing, hx.beam_swing,
      hx.path_leading, hx.stain m, hx.bill m, nu_exact]

end

/-! ## Extracting the leading singular term -/

def spark (z : TS K) : KV 4 := (9 / z.I) • beam z

theorem price_light : Price 0 light := by
  apply price_pi_iff.mpr
  intro i
  fin_cases i
  · change Price _ (K.sqrt 27); zprice []
  · change Price _ (-1 : K); zprice []
  · exact .zero
  · exact .zero

theorem bonus_mono : Monotone bonus := by
  intro p q e
  unfold bonus; split <;>split<;>rename_i f g<;> price [e, f, g]

theorem bonus_le (x : ℝ) (h : 0 ≤ x) : bonus x ≤ x ∧ bonus x ≤ s 280 := by
  unfold bonus; split <;>rename_i e<;> price [h, e]

variable [Aurora] [Aurora.Sound]

def weight : K := rayWeight magnet / 18

def ledge : K := 3 + spin - core

def pit (t : K) : K := 3 * ledge ^ 2 + 9 * t ^ 2

theorem weight_pos : 0 < weight := div_pos core_ok.pos (by norm_num)

theorem weight_exact : ExactPrice 0 weight := by
  have a : Price 0 (rayWeight magnet) := by unfold rayWeight; zprice [price_light, core_ok.coeff]
  unfold weight; zprice [a, core_ok.low]

theorem ledge_prop : ExactPrice S ledge ∧ 0 < ledge := by
  obtain ⟨a, b⟩ := abs_le.mp core_ok.center
  have r : 0.976 * spin ≤ ledge := by unfold ledge; karith [b]
  have t : ledge ≤ 1.024 * spin := by unfold ledge; karith [a]
  zprice +sign [r, t, mon_pos S]

theorem pit_prop {t : K} {p : ℝ} (h : Depth p t) : ExactPrice (2 * p) (pit t) ∧ 0 < pit t := by
  unfold pit; zprice +sign [h.le, h.price, h.low, ledge_prop]

/-- Matching an orbit with a model latitude sine. The parameter b is
a *price* for the oscillation amplitude scaled to be dimensionless;
p is the depth in the logarithmic layer. -/
structure Lock (k : Tempo) (b p : ℝ) (x : K → TS K) (t : K → K) : Prop where
  sway : Sway k x
  depth : Depth p (t 0)
  sine : Swing k p t
  nonneg : 0 ≤ b
  le : b ≤ p
  v0 : Price b (x 0).v
  slip : Swing k (S + s 280) (fun i => (x i).u - t i)
  rad : Swing k (S + s 280) (fun i => radial (x i) - 3)

variable [ArcTheory] [ElemTheory] {k : Tempo} {b p : ℝ} {x : K → TS K} {t : K → K}

omit [Aurora] [Aurora.Sound] in
theorem Swing.sin_err (a : Swing k p t) (e : 0 ≤ p) : Swing k
    (2 * p) (fun i => t i - K.sin (t i)) := by
  rcases e.eq_or_lt with rfl|h
  · swing [a]
  have u : Air 0 k 0 (fun _ => 0) K.sin := Air.of_disc
    (by simpa using (Swing.zero (k := k) (p := 0) (A := K))) (hol_sin _) (fun _ _ => Price.sin _)
  have d := (u.taylor (y := t) (by simpa using a) h).neg
  have r (v : K) : difZ K.sin 0 v = v := by simpa using (hasDifZ_sin 0 v).difZ
  simpa only [sub_zero, zero_add, K.sin_zero, r, neg_sub] using d

namespace Lock
variable (a : Lock k b p x t)
include a

section

omit [Aurora] [Aurora.Sound]

omit [ArcTheory] [ElemTheory] in
theorem depth_u : Depth p (x 0).u := a.depth.near (by zprice [a.slip.front, a.depth.le])

omit [ArcTheory] [ElemTheory] in
theorem base : bonus b ≤ b ∧ bonus b ≤ s 280 ∧ b ≤ p ∧ p ≤ S ∧ 0 ≤ b :=
  ⟨(bonus_le b a.nonneg).1, (bonus_le b a.nonneg).2, a.le, a.depth.le, a.nonneg⟩

theorem y : Swing k p (fun i => lat (x i)) := a.sway.angle a.depth.small a.depth.le a.depth_u.price

theorem y_err : Swing k (p + bonus b) (fun i => lat (x i) - t i) :=
  (((show Swing k (2 * p) (fun i => lat (x i) - (x i).u) from a.y.sin_err a.depth.small).mono
    (by price [a.base])).add (a.slip.mono (by price [a.base]))).congr
      (fun _ _ => sub_add_sub_cancel ..)

theorem depth_y : Depth p (lat (x 0)) := by
  refine ⟨a.depth.small, a.depth.le, a.y.front, fun e h => ?_⟩
  apply a.depth_u.low e
  change High p (K.sin _)
  obtain ⟨q, hq, u⟩ := h
  refine ⟨q, hq, ?_⟩
  simpa using (show Price q (lat (x 0) - 0) from by simpa using u).sin_sub

theorem u : Swing k b (fun i => (x i).u) := (a.y.sin a.depth.small).mono a.le

omit [ArcTheory] [ElemTheory] in
theorem v : Swing k b (fun i => (x i).v) := by
  simpa using a.sway.align Price.zero Price.one (a.le.trans a.depth.le) (by simpa using a.v0)

theorem c_err : Swing k (2 * b) (fun i => (x i).c - 1) := by
  apply Swing.cancel (g := fun i => (x i).c + 1)
  · swing [a.sway.c]
  · zprice +sign[a.sway.crown.c_pos]
  · suffices Swing k (2 * b) (fun i => -((x i).u ^ 2 + (x i).v ^ 2)) by
      apply this.congr; intro i hi; dsimp only; linear_combination -(a.sway.throughout i hi).circle
    swing [a.u, a.v]

omit a [ArcTheory] [ElemTheory] in
private theorem spark_formula {z : TS K} (h : z.Crown) :
    spark z - light = vec4 0 (-((z.c - 1) + z.u ^ 2) / azK z) 0 (z.v / K.cos (lat z)) := by
  have az : azK z + z.u ^ 2 = 1 := by rw [add_comm]; exact K.sin_sq_add_cos_sq _
  have an : azK z ≠ 0 := by zprice [Trial.az_exact h]
  have cn : K.cos (lat z) ≠ 0 := by zprice [h.cos_low]
  have n := h.I_pos.ne'
  ext i; fin_cases i
  · change 9 / z.I * (3 * nu * z.I) - K.sqrt 27 = 0
    unfold nu; field_simp [show K.sqrt 27 ≠ 0 by zprice []]; rw [K.sq_sqrt (by norm_num)]; norm_num
  · change 9 / z.I * (pφ z / (9 * azK z)) - (-1) = -((z.c - 1) + z.u ^ 2) / azK z
    unfold TS.c; field_simp; linear_combination z.I * az
  · change 9 / z.I * 0 - 0 = 0; simp
  · change 9 / z.I * (py z / 9) - 0 = z.v / K.cos (lat z)
    unfold TS.v; field_simp; simp

theorem spark_err : Swing k (bonus b) (fun i => spark (x i) - light) := by
  refine Swing.congr ?_ (fun i hi => (spark_formula (a.sway.throughout i hi)).symm)
  swing [a.c_err, a.u, a.v, a.sway.az, a.sway.y, a.sway.crown.cos_low,
    Trial.az_exact a.sway.crown, a.base]

theorem sparks : Swing k 0 (fun i => spark (x i)) :=
  by unfold spark; swing [a.sway.I, a.sway.crown.I_exact, a.sway.beam_swing]
end

theorem offset_err : Swing k (S + bonus b) (fun i => BL (x i) - core - ledge) := by
  have e (z : TS K) : BL z - core - ledge =
    (radial z - 3) + spin * (z.c - 1) := by unfold BL ledge; karith
  simp only[e]; swing [a.rad, a.c_err, a.base, spin_exact]

theorem offset : Swing k S (fun i => BL (x i) - core) :=
  ((a.offset_err.mono (by price [bonus_nonneg (p := b)])).add (.const ledge_prop.1.price)).congr
    (fun _ _ => sub_add_cancel ..)

omit [ElemTheory] in
theorem pit_swing : Swing k (2 * p) (fun i => pit (t i)) := by
  unfold pit; swing [a.sine, a.base, ledge_prop.1]

theorem well_err : Swing k (2 * p + bonus b) (fun i => well (here (x i)) - pit (t i)) := by
  have e (z : TS K) (u : K) : well (here z) - pit u=
    3 * (BL z - core + ledge) * (BL z - core - ledge) + 9 * (lat z + u) * (lat z - u) := by
      change 3 * (BL z - core) ^ 2 + 9 * lat z ^ 2 - pit u = _
      unfold pit; karith
  simp only[e]; swing [a.offset_err, a.offset, a.y_err, a.y, a.sine, a.base, ledge_prop.1]

variable (m : MapsTo (fun i => here (x i)) delta yard)
include m

theorem tank : Tank k p (fun i => here (x i)) := a.sway.via_here (m zero_mem_delta) a.depth_y

theorem log_err : Swing k (bonus b) (fun i => K.log (well (here (x i))) - K.log (pit (t i))) := by
  have l : Low (2 * p) (pit (t 0)) := (pit_prop a.depth).1.low
  rcases (bonus_nonneg (p := b)).eq_or_lt with e|e
  · rw [← e]; exact (a.tank m).log_swing.sub (a.pit_swing.log l)
  have u := Air.of_disc (a.pit_swing.sub (.const a.pit_swing.front))
    (hol_log l) (fun _ _ => Price.log _)
  exact (u.diff a.well_err (by price [e])).mono (by price [])

end Lock

/-! ## Frequency and radial source estimates -/

def shock (v : KV 4) (M : KMat 4 4) : K := -(v ⬝ᵥ M *ᵥ v) / 18

omit [ArcTheory] [ElemTheory] [Aurora.Sound] in
theorem bill_eq (z : TS K) : bill z / z.I = shock (spark z) (stain (here z)) := by
  rw [bill, shock, spark, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]; karith

omit [ArcTheory] [ElemTheory] in
private theorem shock_eval (r : K) (M : KMat 4 4) :
    shock light (M - (T.hZ ^ 2 * r) • magnet) = shock light M + weight * T.hZ ^ 2 * r := by
  simp only[shock, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, weight, rayWeight]
  karith

omit [ArcTheory] [ElemTheory] [Aurora] [Aurora.Sound] in
theorem shock_dif {X : Type} [Add X] [SMul K X] {x y : X}
    (v : KV 4) {M : X → KMat 4 4} {D : KMat 4 4} (a : HasDifZ M x y D) :
    HasDifZ (fun i => shock v (M i)) x y (shock v D) := by
  simpa [shock, div_eq_mul_inv] using
    (((HasDifZ.const v).dotZ (a.mulVecZ (.const v))).neg.mul (.const (18 : K)⁻¹))

omit [ElemTheory] [Aurora] [Aurora.Sound] in
theorem shock_light {q : ℝ} {M : K → KMat 4 4} (a : Swing k q M) :
    Swing k q (fun i => shock light (M i)) := by
  unfold shock; swing [a, price_light]

private theorem Lock.hit (a : Lock k b p x t) {q : ℝ} {F G : K → K} {M : K → KMat 4 4}
    (u : Swing k (2 * H + q) M) (v : Swing k q F)
      (e : Swing k (q + bonus b) (fun i => F i - G i)) :
    Swing k (2 * H + q + bonus b) (fun i => shock (spark (x i))
      (M i - (T.hZ ^ 2 * F i) • magnet) - weight * T.hZ ^ 2 * G i - shock light (M i)) := by
  let N (i) := M i - (T.hZ ^ 2 * F i) • magnet
  have h : Price H T.hZ := by zprice []
  have n : Swing k (2 * H + q) N := by unfold N; swing [u, v, h, core_ok.coeff]
  suffices Swing k (2 * H + q + bonus b) (fun i => weight * T.hZ ^ 2 * (F i - G i) -
    ((spark (x i) - light) ⬝ᵥ N i *ᵥ spark (x i) + light ⬝ᵥ N i *ᵥ (spark (x i) - light)) / 18) by
    apply this.congr
    intro i _
    have l := shock_eval (F i) (M i)
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, shock] at *
    linear_combination -l
  swing [a.spark_err, a.sparks, n, e, h, price_light, weight_exact]

def Tempo.save (k : Tempo) (b : ℝ) : Tempo :=
  ⟨k.one + bonus b, k.two, by price [k.le, bonus_nonneg (p := b)]⟩

omit [ArcTheory] [ElemTheory] [Aurora] [Aurora.Sound] in
theorem Swing.save {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    {f : K → A} {q : ℝ} (a : Swing k (q + bonus b) f) : Swing (k.save b) q f := by
  have v := a.mono (q := q) (by price [bonus_nonneg (p := b)])
  exact ⟨v.arc, v.bound, a.one.mono (by change q + (k.one + bonus b) ≤ _; price []), v.two⟩

theorem Lock.frequency (a : Lock k b p x t) (m : MapsTo (fun i => here (x i)) delta yard) :
    Swing (k.save b) (2 * H)
      (fun i => bill (x i) / (x i).I - weight * T.hZ ^ 2 * (K.log (pit (t i)) / 2)) := by
  have n := a.tank m
  have r : Swing (k.save b) (2 * H) (fun i => rest (here (x i))) := by
    have u := n.rest_swing m
    exact ⟨u.arc, u.bound, (n.d1_rest (m zero_mem_delta)).mono (by
      change 2 * H + (k.one + bonus b) ≤ _; price [bonus_mono a.le]), u.two⟩
  simp only [bill_eq, stain_eq]
  have u : Swing k 0 (fun i => K.log (well (here (x i))) / 2) := by swing [n.log_swing]
  have w := a.hit ((n.rest_swing m).mono (by price [])) u (G := fun i => K.log (pit (t i)) / 2)
    (by simp only[← sub_div]; swing [a.log_err m])
  rw [add_zero] at w
  simpa only [sub_add_cancel] using w.save.add (shock_light r)

private def outR : KV 4 := vec4 0 0 1 0

private def bar (x : KV 4) : K := 3 * (x 2 - core) / well x

private def force (x : KV 4) : KMat 4 4 := difZ rest x outR - (T.hZ ^ 2 * bar x) • magnet

private theorem force_dif {z : KV 4} (h : z ∈ yard) : HasDifZ stain z outR (force z) := by
  obtain ⟨p, e⟩ := depth_exists (yard_lat h)
  have a := spot h e
  have u := ((hol_rest a h).at_disc mem_disc_self).hasDifZ outR
  have j := HasDifZ.id (x := z) (v := outR)
  have w : HasDifZ well z outR (6 * (z 2 - core)) := by
    refine Eq.mp (congrArg (HasDifZ well z outR) ?_)
      (((HasDifZ.const 3).mul (((j.apply 2).sub (.const core)).pow 2)).add
        ((HasDifZ.const 9).mul ((j.apply 3).pow 2)))
    rw [show outR 2 = 1 by rfl, show outR 3 = 0 by rfl]; ring
  have v := (((HasDifZ.const (T.hZ ^ 2)).mul
    ((w.log a.well_exact.2.ne').mul (.const (2 : K)⁻¹))).smul (.const magnet))
  rw [funext stain_eq]; simp only [div_eq_mul_inv]
  refine Eq.mp (congrArg (HasDifZ _ z outR) ?_) (u.sub v)
  simp only [force, zero_mul, mul_zero, add_zero, zero_add, smul_zero]
  apply congrArg (fun t : K => difZ rest z outR - t • magnet)
  unfold bar; karith

section

omit [ArcTheory] [ElemTheory] [Aurora] [Aurora.Sound]

theorem radial_plus (z : TS K) (q : K) : radial (z + q • ex 1) = radial z + q := by simp [ex]

@[local simp] theorem lat_plus (z : TS K) (q : K) : lat (z + q • ex 1) = lat z := by simp [ex]

@[local simp] theorem p_plus (z : TS K) (q : K) : (z + q • ex 1).2.2 = z.2.2 := by simp [ex]

theorem I_plus (z : TS K) (q : K) : (z + q • ex 1).I = z.I := by simp only [TS.I, p_plus, lat_plus]

theorem c_plus (z : TS K) (q : K) : (z + q • ex 1).c = z.c := by simp only [TS.c, p_plus, I_plus]

theorem spark_plus (z : TS K) (q : K) : spark (z + q • ex 1) = spark z := by
  simp only [spark, beam, p_plus, I_plus, azK, lat_plus]

private theorem here_plus (z : TS K) (q : K) : here (z + q • ex 1) = here z + q • outR := by
  simp only [here, radial_plus, c_plus, lat_plus]
  ext i; fin_cases i
  · change 0 = 0 + q * 0; simp
  · change 0 = 0 + q * 0; simp
  · change _ + q + spin * z.c = radial z + spin * z.c + q * 1; karith
  · change lat z = lat z + q * 0; simp

end

private theorem bill_out {z : TS K} (h : here z ∈ yard) (c : z.Crown) :
    difZ bill z (ex 1) / z.I = shock (spark z) (force (here z)) := by
  rw [div_eq_iff c.I_pos.ne']
  apply HasDifZ.difZ
  have d := (shock_dif (spark z) (force_dif h)).mul (.const z.I)
  rw [mul_zero, add_zero] at d
  apply d.congr_line
  filter_upwards with t
  rw [← here_plus, ← spark_plus z t, ← bill_eq, I_plus, div_mul_cancel₀ _ c.I_pos.ne']

def modelR (t : K) : K := 3 * ledge / pit t

theorem Lock.force (a : Lock k b p x t) (m : MapsTo (fun i => here (x i)) delta yard)
    (e : k.two ≤ 0) :
    Swing k (2 * H - p + bonus b)
      (fun i => difZ bill (x i) (ex 1) / (x i).I - weight * T.hZ ^ 2 * modelR (t i)) := by
  have n := a.tank m
  have w := n.spot.well_exact.1
  have l := (pit_prop a.depth).1
  have v : Swing k (-p) (fun i => bar (here (x i))) := by
    change Swing k (-p) (fun i => 3 * (BL (x i) - core) / well (here (x i)))
    swing [a.offset, n.well_swing, w, a.base]
  have d : Swing k (-p + bonus b) (fun i => bar (here (x i)) - modelR (t i)) := by
    suffices Swing k (-p + bonus b)
      (fun i => (3 * (BL (x i) - core - ledge) -
        (3 * ledge / pit (t i)) * (well (here (x i)) - pit (t i))) / well (here (x i))) by
        apply this.congr; intro i hi
        have r : well (here (x i)) ≠ 0 := by zprice [w, n.well_swing.moves i hi]
        have s : pit (t i) ≠ 0 := by zprice [l, a.pit_swing.moves i hi]
        change _ = 3 * (BL (x i) - core) / well (here (x i)) - modelR (t i)
        unfold modelR; field_simp; karith
    swing [a.offset_err, a.well_err, a.pit_swing, n.well_swing, w, l, a.base, ledge_prop.1]
  have ur := n.dif_rest_swing m e outR (price_pi_iff.mpr (fun i => by
    fin_cases i; exact .zero; exact .zero; exact .one; exact .zero))
  have g := a.hit (ur.mono (by price [bonus_nonneg (p := p)])) v d
  rw [← sub_eq_add_neg] at g
  apply (g.add (shock_light (ur.mono (by price [bonus_mono a.le])))).congr
  intro i hi; dsimp only
  rw [sub_add_cancel, bill_out (m hi) (a.sway.throughout i hi)]
  rfl

/-! ## Normal components of the Hamilton flow -/

variable [Silo.Warden.LowTheory]

omit [ElemTheory] [Aurora.Sound] in
private theorem speed_eq {z : TS K} (h : Trial.Clear z)
    (g : Healthy (sky (here z))) (l : ExactPrice 0 z.2.2) :
    (difZ nilK z (ep 1) - 3 * pr₁ z / z.I) * (nu * stream z 0 * sigmaK z)=
    (deltaK z - 3) * pr₁ z - deltaK z * (stain (here z) *ᵥ stream z) 2 -
    (3 * pr₁ z / z.I) * nu * ((stream z - beam z) 0 * sigmaK z + beam z 0 * (sigmaK z - 9)) := by
  have d : difZ nilK z (ep 1) = difZ (root (sky (here z))) z.2.2 (Pi.single 1 1) / nu := by
    apply HasDifZ.difZ
    rw [div_eq_mul_inv]
    have u := (((hol_constant g l).1.at_disc mem_disc_self).hasDifZ (Pi.single 1 1)).mul
      (.const nu⁻¹)
    rw [mul_zero, add_zero] at u
    apply u.congr_line
    filter_upwards with q
    simp [nilK, ep, here, TS.c, TS.I, div_eq_mul_inv]
  have v : difZ nilK z (ep 1) * (nu * stream z 0) = stream z 2 := by
    rw [d, ← mul_assoc, div_mul_cancel₀ _ nu_pos.ne', stream,
      velocity g l, dotProduct, Fin.sum_univ_four]
    change 0 * _ + 0 * _ + 1 * _ + 0 * _ = _
    karith
  have e : (stain (here z) *ᵥ stream z) 2 = pr₁ z - sigmaK z / deltaK z * stream z 2 := by
    rw [stain, Matrix.sub_mulVec, stream, ray_lower g, Pi.sub_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change pr₁ z - (0 * _ + 0 * _ + sigmaK z / deltaK z * _ + 0 * _) = _
    karith
  have w : nu * beam z 0 * 9 = z.I := by
    change nu * (3 * nu * z.I) * 9 = z.I
    linear_combination 27 * z.I * nu_sq
  rw [e, Pi.sub_apply, mul_sub (deltaK z), ← mul_assoc (deltaK z), mul_div_cancel₀ _ h.delta]
  karith [v * sigmaK z, w * (pr₁ z/z.I), div_mul_cancel₀ (3 * pr₁ z) h.crown.I_pos.ne']

theorem Sway.speed (h : Sway k x) (m : MapsTo (fun i => here (x i)) delta yard)
    (p : Swing k (S + s 297) (fun i => pr₁ (x i))) :
    Swing k (2 * S + s 297) (fun i => difZ nilK (x i) (ep 1) - 3 * pr₁ (x i) / (x i).I) := by
  have c := h.coat m
  have u := h.stream_swing m
  apply Swing.cancel (g := fun i => nu * stream (x i) 0 * sigmaK (x i))
  · swing [u, h.sigma_swing, nu_exact]
  · have e : ExactPrice 0 (stream (x 0) 0) :=
      (c.healthy _ zero_mem_delta).root_transverse_exact (c.exact_momentum _ zero_mem_delta)
    zprice [nu_exact, e, h.sigma_low]
  · refine Swing.congr ?_
      (fun i hi => (speed_eq (h.clear i hi) (c.healthy i hi) (c.exact_momentum i hi)).symm)
    swing [p, h.delta_sub, h.delta_swing, h.stain m, u, h.I, h.crown.I_exact, h.sigma_swing,
      h.sigma_sub, h.stream_leading m, h.beam_swing, nu_exact]

omit [ArcTheory] [ElemTheory] [Aurora] [Aurora.Sound] [Silo.Warden.LowTheory] in
theorem dr_firstTwo (z : TS K) : difZ firstTwo z (ex 1) = -(z.I * (radial z - 3) / 3) := by
  apply HasDifZ.difZ
  let r := radial z
  have e := (((HasDifZ.const r).add (HasDifZ.id (x := (0 : K)) (v := 1))).sub (.const 3)).pow 2
  have f := (HasDifZ.const (firstTwo z + z.I * (r - 3) ^ 2 / 6)).sub
    (((HasDifZ.const z.I).mul e).mul (.const (6 : K)⁻¹))
  refine Eq.mp (congrArg (HasDifZ firstTwo z (ex 1)) ?_) (f.congr_line ?_)
  · unfold r; ring
  filter_upwards with q
  unfold r
  simp only [smul_eq_mul, mul_one, zero_add, firstTwo, second, drag, ripple, normalQ, spinUp,
    TS.u, TS.v, p_plus, lat_plus, I_plus, c_plus, radial_plus]
  karith

structure Vista (D : Set (TS K)) : Prop extends Region D where
  yard : MapsTo here D Aurora.yard

namespace Vista
variable {D : Set (TS K)} (r : Vista D) (sharp : Bool)
include r

omit [Silo.Warden.LowTheory] in
theorem keen_bill : Keen D sharp (2 * H) bill :=
  fun _ _ _ e h => h.bill (r.yard.comp (r.toRegion.along e h))

theorem residual : Keen D sharp (3 * S) (fun z => nilK z - firstTwo z - bill z) :=
  fun _ _ _ e h => h.residual (r.yard.comp (r.toRegion.along e h))

theorem keen_nilK : Keen D sharp 0 nilK :=
  fun _ _ _ e h =>
    ((h.coat (r.yard.comp (r.toRegion.along e h))).root_swing.div
      (.const nu_exact.price) nu_exact.low).mono (by price [])

theorem acc : Keen D sharp (3 * S - W)
    (fun z => difZ nilK z (ex 1) + z.I * (radial z - 3) / 3 - difZ bill z (ex 1)) := by
  intro k t x e h
  have a : Keen D sharp 0 firstTwo := fun _ _ _ _ u => u.firstTwo_swing
  have z : Price 0 (ex 1) := by
    have y : Price 0 (Pi.single 1 (1 : K) : KV 3) := price_pi_iff.mpr
      (fun i => by rw [Pi.single_apply]; split; exact .one; exact .zero)
    unfold ex; zprice [y]
  apply ((((r.residual sharp).air r.toRegion t e h).dif (.const z)).mono (by price [])).congr
  intro i hi
  have g := r.toRegion.along e h hi
  have u := ((r.keen_nilK sharp).hol r.toRegion g).at_disc mem_disc_self
  have v := (a.hol r.toRegion g).at_disc mem_disc_self
  have w := ((r.keen_bill sharp).hol r.toRegion g).at_disc mem_disc_self
  dsimp only; rw [(u.sub v).difZ_sub w, u.difZ_sub v, dr_firstTwo, sub_neg_eq_add]

end Vista

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb
