module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Ingot

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.ChartProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Logarithmic signature on the continuation yard

Measure in standard polar coordinates on a band outside the equatorial
ring cluster. Prove the sharp weighted derivative estimates of
`G.Aurora.Log`: on near-equatorial paths the metric differs from Kerr,
at order $h^2$, by a constant tensor plus the log term to high accuracy,
even after differentiating on the scale of distance. Here several
nearby parallel log axes have coalesced. Importantly the combined
coefficient couples positively to the chosen retrograde photon
direction.

These hold not only before later surgeries, but also for very nearby
metrics holomorphic on much smaller discs (and not necessarily
stationary).

This will be used in studying glancing near photon trapping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Ell hiding radius
open ZoomCalc G.Aurora
open scoped Matrix

variable [Request] [Design] [Block]

namespace Yard
open scoped KArith

/-! ## Measuring depth -/

variable {x y : KV 4} {p : ℝ}

def origin : KV 2 := vec2 Atlas.rad 0
def loc2 (x : KV 4) : KV 2 := bot2 x - origin

structure Here (p : ℝ) (x : KV 4) : Prop where
  nonneg : 0 ≤ p
  top : p ≤ sVal
  depth : ExactPrice p (loc2 x)
  radius : Shadows (x 2) 3
  lat : ∃ b : ℝ, Shadows (x 3) b ∧ |b| ≤ 1.55

lemma loc2_zero : loc2 x 0 = x 2 - Atlas.rad := rfl
lemma loc2_one : loc2 x 1 = x 3 := sub_zero _

lemma center : |Atlas.rad - 3| ≤ 0.024 * sZ := by
  rw [Atlas.rad, add_sub_cancel_left, abs_mul, abs_of_pos (mon_pos _), mul_comm,
    ← real_decimal]
  apply mul_le_mul_of_nonneg_right _ (mon_pos _).le
  rw [abs_of_pos ((Shadows.real ridgeR).pos (by norm_num [ridgeR]))]
  exact K.real_strictMono.monotone (by norm_num [ridgeR])

lemma yard_here (hx : x ∈ yard) :
    ∃ p, Here p x ∧ (Price (s 350) (x 3) → (s 350 : ℝ) ≤ p) := by
  obtain ⟨⟨l, u⟩, v⟩ := hx
  rw [← real_decimal] at l u v
  obtain ⟨b, hb⟩ := Limited.of_bound v
  obtain ⟨a, ha⟩ := (Limited.real _).squeeze (.real _) l u
  have ar : a - ridgeR ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le (by norm_num [ridgeR]) ((Shadows.real _).le ha l)))
  have r : ExactPrice sVal (loc2 x 0) := by
    rw [loc2_zero, Atlas.rad, ← sub_sub, mul_comm sZ]
    simpa only [sub_mul, div_mul_cancel₀ _ (mon_pos _).ne', zero_add] using
      ((ha.sub (.real _)).exactPrice ar).mul (ExactPrice.mon sVal)
  have rad : Shadows (x 2) 3 := by
    simpa [loc2_zero] using (r.price.high (by price [])).shadows.add Atlas.rad_sh
  have pr {q} (w : q ≤ sVal) (j : Price q (x 3)) : Price q (loc2 x) := by
    rw [price_pi_iff, Fin.forall_fin_two, loc2_one]
    exact ⟨r.price.mono w, j⟩
  have low : Low sVal (loc2 x) := fun h => r.low (h.apply 0)
  obtain ⟨p, d⟩ := exists_exact low.ne_zero
  exact ⟨p, ⟨(pr (by price []) hb.price).le d.low, d.price.le low, d, rad, b, hb,
    hb.abs.le (.real _) v⟩, fun j => (pr (by price []) j).le d.low⟩

def sqDist (x : KV 4) := 3 * (x 2 - Atlas.rad)^2 + 9 * x 3 ^ 2

lemma square : distTo Atlas.rad x ^ 2 = sqDist x := K.sq_sqrt (by positivity)

namespace Here
variable (h : Here p x)
include h

lemma on_disc (hy : y ∈ disc p x) : Here p y := by
  have e := mem_disc.mp hy
  have d : High p (loc2 y - loc2 x) := by
    rw [high_pi_iff, Fin.forall_fin_two]
    simpa [loc2_zero, loc2_one] using And.intro (e.apply 2) (e.apply 3)
  obtain ⟨b, hb, bh⟩ := h.lat
  exact ⟨h.nonneg, h.top, by simpa using h.depth.add d,
    h.radius.on_disc ((e.apply 2).mono h.nonneg), b, hb.on_disc ((e.apply 3).mono h.nonneg), bh⟩

lemma polar_dom : x ∈ AxK.polarDom :=
  let ⟨b, hb, bh⟩ := h.lat
  ⟨h.radius.pos (by norm_num), hb.abs.lt
    (Shadows.pi_const.div (.ofNat 2) two_ne_zero) (by
      change |b| < Real.pi / 2
      exact bh.trans_lt ((lt_div_iff₀ zero_lt_two).mpr
        (lt_trans (by norm_num) Real.pi_gt_d2)))⟩

lemma belt [AxK.Theory] : AxK.polar x ∈ kBelt := by
  left
  rw [AxK.srad_polar h.polar_dom, ← real_decimal]
  exact ⟨((Shadows.real _).lt h.radius (by norm_num)).le,
    (h.radius.lt (.ofNat 5) (by norm_num)).le⟩

lemma sep : ExactPrice (p+p) (sqDist x) := by
  have c := h.depth
  rw [sqDist, ← loc2_zero, ← loc2_one (x := x)]
  refine ⟨by zprice [c], (low_dot c.low).of_abs_le ?_⟩
  rw [dotProduct, Fin.sum_univ_two, ← sq, ← sq, abs_of_nonneg (by positivity)]
  exact le_trans (by karith [sq_nonneg (loc2 x 0), sq_nonneg (loc2 x 1)]) (le_abs_self _)

lemma dist : ExactPrice p (distTo Atlas.rad x) := by
  change ExactPrice p (sqDist x).sqrt
  simpa only [add_self_div_two] using h.sep.sqrt (by unfold sqDist; positivity)

lemma sub : p < rVal := by price [h.top]

lemma safe [AxK.Theory] [Ridge] [Atlas.Geometry] : Safe p (AxK.polar x) := by
  intro j
  rw [low_polar h.polar_dom (h.radius.exactPrice (by norm_num))]
  have d := Atlas.Geometry.mer_disc h.nonneg (show 0 ∈ Mer.thin from Shadows.zero)
  have e : loc j ∈ disc p 0 := by
    rw [mem_disc, sub_zero]
    zprice [h.top, loc_price j]
  simpa only [loc2, origin, Atlas.mer_zero, sub_sub_sub_cancel_right] using
    h.depth.low.sub (mem_disc.mp (d.mapsTo e))

end Here

/-! ## Coalescence of the logarithms -/

def wave (x : KV 4) := -(sqDist x).log

lemma wave_price : Price 0 (wave x) := (Price.log _).neg

lemma wave_distance : wave x = K.log ((distTo Atlas.rad x)⁻¹) * 2 := by
  rw [wave, ← square, K.log_pow, K.log_inv]; push_cast; karith

lemma hol_wave [ElemTheory] (h : Here p x) : Hol wave (disc p x) := by
  intro f af d
  have arc : Arc fun t => sqDist (f t) :=
    ((Arc.const _).mul (((af.apply 2).sub (Arc.const _)).pow 2)).add
      ((Arc.const _).mul ((af.apply 3).pow 2))
  have e := (h.on_disc (d zero_mem_delta)).sep
  exact (arc.log e.low (fun _ ht => (h.on_disc (d ht)).sep.price.sub e.price)).neg

section
open Atlas
local notation "R" => Atlas.rad

lemma rad_diff : Price sVal (Atlas.rad - 3) := by
  rw [Atlas.rad, add_sub_cancel_left]
  zprice []

lemma slope_sq : Price sVal (3 * scaleR 0 ^ 2 - 1) := by
  rw [scaleR, radius_zero, div_pow, K.sq_sqrt (delta_pos rad_sh).le,
    ← mul_div_assoc, Atlas.delta, KerrK.delta, div_sub_one (pow_ne_zero _ rad_pos.ne')]
  have hr := rad_sh.exactPrice (by norm_num)
  have hs : Price sVal spin := by unfold spin; zprice []
  rw [show 3 * (R^2 - 2*R + spin^2) - R^2 = 2*R*(R-3) + 3*spin^2 by karith]
  zprice [rad_diff, hr, hs]

variable [ArcTheory] [ElemTheory]

lemma radius_linear {z : K} (hp : 0 < p) (hz : Price p z) :
    Price (2*p) (radius z - Atlas.rad - scaleR 0 * z) := by
  have d : disc 0 (0 : K) ⊆ {x | Shadows x 0} := fun _ => Shadows.zero.on_disc
  have t := (radius_hol.mono d).price_sub_difZ_disc (fun _ hw => (radius_sh (d hw)).price)
    (show z ∈ disc 0 0 by simpa [disc] using hz.high hp)
    (show Price p (z - 0) by simpa)
  have r : HasDifZ radius 0 z (scaleR 0 * z) := radius_chain .id .zero
  rwa [sub_zero, zero_add, radius_zero, sub_zero, r.difZ] at t

lemma Here.enter (h : Here p x) (hp : 0 < p) :
    ∃ P : KV 4, Atlas.polar P = x ∧ Price p (bot2 P) := by
  have sh := mer_sh Shadows.zero
  rw [mer_zero] at sh
  have d : disc 0 origin ⊆ {x | Shadows x (vec2 3 0)} := fun _ => sh.on_disc
  have m : bot2 x ∈ disc 0 origin := h.depth.price.high hp
  refine ⟨_, polar_unpolar (d m), ?_⟩
  have t := (unmer_hol.mono d).price_sub_disc (fun _ a => (unmer_sh (d a)).price)
    m mem_disc_self h.depth.price
  have e : unmer origin = 0 := by rw [origin, ← mer_zero, unmer_mer Shadows.zero]
  rw [unpolar, bot2_stack2]
  simpa only [e, sub_zero, zero_add] using t

variable {P : KV 4}

lemma lateral (h : Here p (Atlas.polar P)) (hp : εVal ≤ p) (hz : Price p (bot2 P)) :
    Price (p+p+εVal) (sqDist (Atlas.polar P) - (bot2 P ⬝ᵥ bot2 P)) := by
  let u := bot2 P 0
  let v := bot2 P 1
  let a := Atlas.polar P 2 - R
  let b := Atlas.polar P 3
  let c := scaleR 0
  have pa : Price p a := h.depth.price.apply 0
  have pb : Price p b := by simpa only [b, loc2_one] using h.depth.price.apply 1
  have pu : Price p u := hz.apply 0
  have err : Price (2*p) (a - c*u) := radius_linear (by price [hp]) pu
  have vert : R*b = v := mul_div_cancel₀ _ rad_pos.ne'
  have r := rad_sh.price
  have pc : Price 0 c := (scaleR_sh Shadows.zero).price
  have slope : Price sVal (3*c^2 - 1) := slope_sq
  rw [dotProduct, Fin.sum_univ_two]
  change Price _ (3*a^2 + 9*b^2 - (u*u + v*v))
  rw [← vert]
  convert show Price (p+p+εVal)
      (3*(a-c*u)*(a+c*u) + (3*c^2 - 1)*u^2 - (R-3)*(R+3)*b^2) by
        zprice [err, pa, pc, pu, pb, r, slope, hp, rad_diff] using 1
  karith

variable [Ridge]

lemma coalesce (h : Here p (Atlas.polar P)) (hp : εVal ≤ p) (hz : Price p (bot2 P)) (j) :
    Price εVal (Soft.pointLog (bot2 P - loc j) - wave (Atlas.polar P)) := by
  let x := bot2 P
  let u := (x - loc j) ⬝ᵥ (x - loc j)
  let r := sqDist (Atlas.polar P)
  have m : Price (p+p+εVal) (u - x ⬝ᵥ x) := by
    have hx : Price p x := hz
    dsimp only [u]
    rw [sub_dotProduct, dotProduct_sub, sub_right_comm, sub_right_comm (x ⬝ᵥ x),
      sub_self]
    zprice [loc_price j, h.top, hx]
  have d : Price (p+p+εVal) (u - r) := by
    simpa only [x, r, sub_sub_sub_cancel_right] using m.sub (lateral h hp hz)
  have ud : u ∈ disc (p+p) r := d.high (by price [])
  have k := (hol_log h.sep.low).price_sub_disc
    (fun _ _ => Price.log _) ud mem_disc_self d
  rw [zero_add, add_sub_cancel_left] at k
  exact (neg_sub_neg (K.log u) (K.log r)).symm ▸ k.sub_symm

end

/-! ## Regularity -/

section
variable [AxK.Theory]

def fog (g : KFieldM) (x : KV 4) :=
  drag (AxK.polarJac x) (stain g (AxK.polar x))

omit [AxK.Theory] in
lemma Here.fog_matrix (h : Here p x) : Price 0 (AxK.polarJac x) :=
  (Atlas.axJac_limited h.radius.limited).price

lemma error_fog [KerrK.Theory] (h : Here p x) (g : KFieldM) (A : KMat 4 4) :
    error (polar g) Atlas.rad ((2 : K) • A) x =
      (hZ^2) • (fog g x - wave x • A) := by
  have m : KerrK.rplus Atlas.spin < x 2 :=
    (KerrK.rplus_le _).trans_lt ((Shadows.ofNat _).lt h.radius (by norm_num))
  have k := KerrK.polar_bl (spin_half.trans_lt (by norm_num)) h.polar_dom m
  have e : blackSpin = Atlas.spin := by
    rw [blackSpin, Atlas.spin, ← K.sqrt_real, map_ofNat]
  rw [error, e, fog, wave_distance, stain, Mer.refG, smul_sub, map_smul, map_sub,
    drag_apply, drag_apply, k, polar, AxK.jac_polar]
  rw [smul_inv_smul₀ (pow_ne_zero _ (mon_pos hVal).ne'), smul_smul, smul_smul, mul_assoc (hZ^2)]

lemma polar_hol {q} (hp : 0 ≤ q) {g} [ArcTheory]
    (h : Here p x) (a : Hol g (disc q (AxK.polar x))) :
    Hol (polar g) (disc q x) := by
  have j := (AxK.hol_polarJac x).mono (disc_anti hp)
  have b := a.comp ((AxK.hol_polar x).mono (disc_anti hp))
    (Atlas.ax_maps hp h.radius.limited)
  exact ((j.transposeZ.mul b).mul j).congr (by intro _ _; simp [polar, AxK.jac_polar])

lemma error_hol [ArcTheory] [ElemTheory] [KerrK.Theory] {g : KFieldM}
    (h : Here p x) (a : Hol g (disc p (AxK.polar x))) (A : KMat 4 4) :
    Hol (error (polar g) Atlas.rad ((2 : K) • A)) (disc p x) := by
  have r : Hol (stain g) (disc p (AxK.polar x)) :=
    (Hol.const _).smul (a.sub ((hol_ref h.belt).mono (disc_anti h.nonneg)))
  have f : Hol (fog g) (disc p x) :=
    (polar_hol h.nonneg h r).congr (by intro _ _; rw [polar, AxK.jac_polar]; rfl)
  exact ((Hol.const _).smul (f.sub ((hol_wave h).smul (Hol.const _)))).congr
    fun _ hy => (error_fog (h.on_disc hy) g A).symm

variable [Ridge] {θ g}

lemma fog_price (a : Ingot θ g) (h : Here p x) : Price 0 (fog g x) :=
  drag_price h.fog_matrix (a.stain_price h.belt)

end

/-! ## Coefficient -/

def J := Atlas.polarJac 0

def load (M : Center → Hand → K) := ∑ j, M j

def coeff (M : Center → Hand → K) := drag J⁻¹ (Soft.duo (load M))

lemma origin_domain : (0 : KV 4) ∈ Atlas.domain := by
  rw [Atlas.domain, Set.mem_ofPred, show bot2 (0 : KV 4) = 0 from ext2 rfl rfl]
  exact Shadows.zero

lemma j_det : Low 0 J.det :=
  let ⟨_, sh, n⟩ := Atlas.polarJac_det_shadow origin_domain
  sh.low n

lemma j_price : Price 0 J := (Atlas.polarJac_limited origin_domain).price

lemma j_inverse : Price 0 J⁻¹ := by simpa using j_price.matrix_invZ j_det

lemma coeff_price {M} (h : Price 0 M) : Price 0 (coeff M) :=
  drag_price j_inverse (Soft.duo_price (Price.sum fun j _ => h.apply j))

lemma coeff_symm (M) : (coeff M).IsSymm := by
  rw [coeff, drag_apply, Soft.duo_diag]
  simp [Matrix.IsSymm, mul_assoc]

lemma ray_weight {M} (h : ∀ i, 0 < load M i ∧ Low 0 (load M i)) :
    0 < rayWeight (coeff M) ∧ Low 0 (rayWeight (coeff M)) := by
  let w := J⁻¹ *ᵥ light
  have low : Low 0 (top2 w) := by
    have e : J *ᵥ w = light :=
      by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr j_det.ne_zero), Matrix.one_mulVec]
    rw [J, Atlas.polarJac, diag2_mulVec] at e
    have r : (Atlas.frame *ᵥ top2 w) 1 = -1 := congrFun e 1
    intro t
    have u : High 0 (Atlas.frame *ᵥ top2 w) := by zprice [t, Atlas.frame_limited.price]
    exact (show Low 0 _ from by rw [r]; zprice []) (u.apply 1)
  rw [rayWeight, coeff, drag_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Soft.duo_diag]
  have e : w ⬝ᵥ Matrix.diagonal (vec4 (load M 0) (load M 1) 0 0) *ᵥ w =
      load M 0 * w 0 ^ 2 + load M 1 * w 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]; karith
  rw [e]
  have u := mul_nonneg (h 0).1.le (sq_nonneg (w 0))
  have v := mul_nonneg (h 1).1.le (sq_nonneg (w 1))
  refine (fun l => ⟨lt_of_le_of_ne (add_nonneg u v) (Low.ne_zero l).symm, l⟩) ?_
  have wgt (i) (a : Low 0 ((top2 w) i)) : Low 0 (load M i * (top2 w) i ^ 2) := by
    zprice [(h i).2, a]
  rw [← abs_of_nonneg u, ← abs_of_nonneg v, low_abs_sum]
  exact ((low_two _).mp low).imp (wgt 0) (wgt 1)

/-! ## Sharp value comparison -/

variable [ArcTheory] [ElemTheory] [Atlas.Geometry]

lemma jac_move {P : KV 4} (d : Price εVal (bot2 P)) :
    Price εVal (J - Atlas.polarJac P) := by
  let c := Mer.atX (bot2 P)
  have t : Price εVal c := by
    rw [price_pi_iff]
    intro i
    fin_cases i
    · exact Price.zero
    · exact Price.zero
    · exact d.apply 0
    · exact d.apply 1
  have m : c ∈ disc 0 0 := by rw [mem_disc, sub_zero]; exact t.high (by price [])
  have u := Atlas.Geometry.domain_open origin_domain
  rw [show Atlas.polarJac P = Atlas.polarJac c by
    rw [Atlas.polarJac, Atlas.polarJac, show bot2 c = bot2 P from bot2_stack2 ..]]
  have e := (Atlas.polarJac_hol.mono u).price_sub_disc
    (fun _ h => (Atlas.polarJac_limited (u h)).price) mem_disc_self m
    (show Price εVal (0 - c) by simpa using t.neg)
  simpa only [zero_add, sub_zero, J] using e

variable [AxK.Theory] [Ridge] [Ridge.Valid] [TransferTheory]
variable {θ : KV 2} {g : KFieldM} {M : Center → Hand → K} {C : KMat 4 4}

lemma fog_close (a : Ink θ g M C) (h : Here p x) (hp : εVal ≤ p) :
    Price εVal (fog g x - wave x • coeff M - drag J⁻¹ C) := by
  obtain ⟨P, rfl, hz⟩ := h.enter (by price [hp])
  let x := Atlas.polar P
  let z := bot2 P
  have d := hz.mono hp
  have t : P ∈ Atlas.domain := (d.high (by price [])).shadows
  have safe : Safe DVal (Atlas.chart P) := h.safe.mono (by price [h.top])
  have e := a.chart_price d ((safe_chart (by price []) t).mp safe)
  rw [Atlas.chartJac, ← drag_drag] at e
  change Price εVal (drag (Atlas.polarJac P) (fog g x) - (C + Soft.logModel M z)) at e
  have r := drag_price_sub j_price (Atlas.polarJac_limited t).price (fog_price a.toIngot h)
    (jac_move d)
  have m : Price εVal (Soft.logModel M z - wave x • Soft.duo (load M)) := by
    rw [Soft.logModel, load, ← Soft.duoMap_apply, map_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Price.sum fun j _ => ?_
    rw [Soft.duoMap_apply, ← sub_smul]
    simpa using (coalesce h hp hz j).smul (Soft.duo_price (a.shadow.price.apply j))
  rw [sub_right_comm, sub_sub, coeff, ← map_smul, ← map_add]
  apply drag_recover j_price j_det
  refine r.sub_trans (e.sub_trans ?_)
  simpa using m

/-! ## Finishing the estimates, including the small-width tolerance -/

variable [KerrK.Theory]

theorem nearby (a : Ingot θ g) (g' : KFieldM)
    (close : ∀ X ∈ kBelt, Price (s 410) (g' X - g X))
    (hol : ∀ x ∈ yard, Hol g' (disc (s 405) (AxK.polar x))) :
    Log (polar g') := by
  obtain ⟨M, C, ink⟩ := a.ink
  let A := coeff M
  let L := (2 : K) • A
  let f := error (polar g) Atlas.rad L
  let f' := error (polar g') Atlas.rad L
  have pa : Price 0 A := coeff_price ink.shadow.price
  have fh {x p} (h : Here p x) : Hol f (disc p x) :=
    error_hol h (a.far h.belt h.nonneg h.sub h.safe) A
  have pass {x p} (h : Here p x) (hx : x ∈ yard)
      {q : ℝ} (hq : q ≤ 2*hVal + s 280)
      {j} (hj : j ≤ 2) {v : Fin j → KV 4} (hv : Price 0 v)
      (s0 : Price (q + j*(0-p)) (iterZ j f x v)) :
      Price q ((distTo Atlas.rad x)^j • iterZ j f' x v) := by
    let b (y) := polar g' y - polar g y
    have add : f' = fun y => b y + f y := by
      funext y; simp only [b, f, f', error]; abel
    have sub : disc (s 405) x ⊆ disc p x := disc_anti (by price [h.top])
    have m := a.far h.belt h.nonneg h.sub h.safe
    have bh : Hol b (disc (s 405) x) :=
      (polar_hol (by price []) h (hol x hx)).sub ((polar_hol h.nonneg h m).mono sub)
    have peak (y) (hy : y ∈ disc (s 405) x) : Price (s 410) (b y) := by
      have s := h.on_disc (sub hy)
      simpa only [b, polar, AxK.jac_polar, map_sub, drag_apply] using
        drag_price s.fog_matrix (close _ s.belt)
    have jcost : -(2 * (s 405 : ℝ)) ≤ j * (0 - (s 405 : ℝ)) := by
      rw [zero_sub, mul_neg, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by price [])
    have jp : (0:ℝ) ≤ j * p := mul_nonneg (Nat.cast_nonneg _) h.nonneg
    have fa : HolAt f x := ⟨_, fh h⟩
    have ba : HolAt b x := ⟨_, bh⟩
    have s1 := bh.price_iterZ_disc' peak mem_disc_self j hv
    rw [add, ba.iterZ_add fa]
    refine ((h.dist.price.pow j).smul ((s1.mono ?_).add s0)).mono ?_
    · price [hq, jcost, jp]
    · price []
  have wt : 0 < rayWeight L ∧ Low 0 (rayWeight L) := by
    have u (i) : 0 < load M i ∧ Low 0 (load M i) := by
      rw [load, Finset.sum_apply]
      have sh := Shadows.sum (s := Finset.univ) (fun j _ => (ink.shadow.apply j).apply i)
      have t := Finset.sum_pos (fun j _ => Ridge.Valid.power_pos j i) Finset.univ_nonempty
      exact ⟨sh.pos t, sh.low t.ne'⟩
    obtain ⟨r, l⟩ := ray_weight u
    have eq : rayWeight L = 2 * rayWeight (coeff M) := by
      simp [rayWeight, L, A, Matrix.smul_mulVec]
    rw [eq]
    exact ⟨mul_pos zero_lt_two r, by zprice [l]⟩
  refine ⟨_, L, center, (coeff_symm _).smul _, by unfold L; zprice [pa], wt.1, wt.2, ?_, ?_⟩
  · intro x hx j hj v hv
    obtain ⟨p, h, _⟩ := yard_here hx
    apply pass h hx (by price []) hj hv
    refine (fh h).price_iterZ_disc' ?_ mem_disc_self j hv
    intro y hy
    have m := h.on_disc hy
    rw [show f y = _ from error_fog m g A]
    zprice [pa, fog_price a m, wave_price (x := y)]
  · rintro x hx d (_ | j) hj jp v hv
    · omega
    obtain ⟨p, h, s⟩ := yard_here hx
    apply pass h hx le_rfl hj hv
    let D := (hZ^2) • drag J⁻¹ C
    have fa : HolAt f x := ⟨_, fh h⟩
    rw [← sub_zero (iterZ _ f x v), ← iterZ_const_succ j D x v,
      ← fa.iterZ_sub (HolAt.const D)]
    refine ((fh h).sub (.const _)).price_iterZ_disc' ?_ mem_disc_self _ hv
    intro y hy
    have m := h.on_disc hy
    change Price _ (f y - (hZ^2) • drag J⁻¹ C)
    rw [show f y = _ from error_fog m g (coeff M), ← smul_sub]
    zprice [fog_close ink m (by price [s d])]

end Yard

public theorem makeSilver [Ridge] [Radii.Spec] [RawFamily] [KRespond]
    [Ridge.Valid] [TransferTheory] [ArcTheory] [ElemTheory]
    [Cal.ZoomTheory] [Atlas.Geometry] [AxK.Theory] [KerrK.Theory]
    [RawVac.Theory] [Soft.World] [LightTheory] [SlideTheory] : Silver where
  valid := valid
  close h _ := (ingot h).close
  hol h _ hx := ((ingot h).hol hx).mono (disc_anti (by unfold cleanWidth; price []))
  clear h _ hx := ((ingot h).hol hx).mono (disc_anti (by unfold cleanWidth; price []))
  far h _ hp hq _ hx := (ingot h).far hx hp hq
  log h := Yard.nearby (ingot h) _ (fun _ _ => by rw [sub_self]; exact Price.zero)
    (fun _ hx => ((ingot h).hol (Yard.yard_here hx).choose_spec.1.belt).mono
      (disc_anti (by unfold cleanWidth; price [])))
  logNearby h := Yard.nearby (ingot h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Round.makeSilver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
