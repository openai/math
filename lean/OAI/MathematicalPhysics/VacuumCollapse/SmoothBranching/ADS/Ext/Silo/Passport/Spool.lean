module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Cheap winding coordinates

The activation planner wants coordinate functions invariant in certain
spatial angles, compatible also with time translation and nonsingular
on the region of interest. In the main lane we can simply take the
Cartesian coordinates. On disk lanes use a transverse power map,
sending longitude to a (zoom) integer multiple. Besides quantitative
holomorphic bounds we check lifting, for which we use a finite patch cover.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false

noncomputable section
open Ultra ZoomCalc Rotate AxK

variable [Zoom]

namespace Spool

/- Cut the transverse radius away from the region of interest, to
get global estimates even at infinity. -/

def core (r : K) : K :=
  K.smoothTransition (10 * r - 5) * K.smoothTransition (7 - r) * r

theorem dark {r : K} (h : 10 * r ≤ 5) : core r = 0 := by
  rw [core, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul, zero_mul]

theorem bright {r : K} (h : 6 ≤ 10 * r) (g : r ≤ 6) : core r = r := by
  rw [core, K.smoothTransition.one_of_one_le (by linarith only [h] : 1 ≤ 10*r - 5),
    K.smoothTransition.one_of_one_le (by linarith only [g] : 1 ≤ 7-r), one_mul, one_mul]

open Classical in
def azimuth (x : K4) : K :=
  if h : ∃ q ∈ polarDom, polar q = x then h.choose 1 else 0

def send (x : K4) (a : K) : K4 :=
  ![x 0, core (cylrad x) * a.cos, core (cylrad x) * a.sin, x 3]

def wind (m : K) (x : K4) : K4 := send x (m * azimuth x)

theorem night (m : K) {x : K4} (h : 10 * cylrad x ≤ 5) :
    wind m x = ![x 0, 0, 0, x 3] := by
  rw [wind, send, dark h, zero_mul, zero_mul]

theorem send_same (x : K4) {a b : K} (h : IntK ((a - b) / (2 * K.pi))) :
    send x a = send x b := by
  rw [sub_div, ← KC.wave_eq_wave_iff, KC.wave, KC.wave] at h
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero),
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at h
  rw [send, send, ← KC.phase_re a, ← KC.phase_re b,
    ← KC.phase_im a, ← KC.phase_im b, h]

variable {m : K} {q : K4}

theorem view [AxK.Theory] (hm : IntK m) (hq : q ∈ polarDom) :
    wind m (polar q) = send (polar q) (m * q 1) := by
  apply send_same
  have he : ∃ p ∈ polarDom, polar p = polar q := ⟨q,hq,rfl⟩
  obtain ⟨k,hk,e⟩ := (polar_eq_polar_iff hq he.choose_spec.1).mp he.choose_spec.2.symm
  rw [azimuth, dite_eq_left he, e]
  change IntK ((m * (q 1 + k * (2 * K.pi)) - _) / _)
  rw [mul_add, add_sub_cancel_left, ← mul_assoc,
      mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)]
  exact hm.mul hk

theorem sight [AxK.Theory] (hm : IntK m) {x : K4} {z : K} (hx : x ∈ polarTarget z) :
    wind m x = send x (m * longitude z x) := by
  have H := view hm (polarInv_maps hx).1
  rw [polar_polarInv hx] at H
  exact H

theorem turn [AxK.Theory] (hm : IntK m) {t z : K} (h : IntK (m*z/(2*K.pi))) (x : K4) :
    wind m ((Iso.az t z).pos x) = wind m x + ![t,0,0,0] := by
  have e : (Iso.az t z).pos x = shiftT t (rot z x) := by
    rw [Iso.pos_az]
    funext i
    fin_cases i <;> rfl
  rw [e]
  rcases le_or_gt (cylrad x) 0 with hx | hx
  · have h' : 10 * cylrad x ≤ 5 := by linarith only [hx]
    rw [night m h', night m (by rwa [cylrad_shiftT, cylrad_rot])]
    change ![x 0 + t, 0, 0, x 3] = _
    simp
  obtain ⟨q,hq,rfl⟩ := exists_polar hx
  have h' : shiftT t (shiftZ z q) ∈ polarDom :=
    (polarDom_shiftT _).mpr ((polarDom_shiftZ _).mpr hq)
  rw [← polar_shiftZ, ← polar_shiftT, view hm h', view hm hq, polar_shiftT, polar_shiftZ]
  change send _ (m * (q 1 + z)) = _
  rw [send_same _ (b := m * q 1) (by rwa [mul_add, add_sub_cancel_left]), send, send,
    cylrad_shiftT, cylrad_rot]
  change ![polar q 0 + t, _, _, polar q 3] = _
  simp

section
open Set
variable [AxK.Theory]

theorem day_lifts (hm : IntK m) (z : K) :
    LiftsOn (wind m) (polarTarget z) := by
  have lon : LiftsOn (longitude z) (polarTarget z) :=
    LiftsOn.comp (p := Function.uncurry longitude) (f := fun x => (z, x))
          ⟨_, model_longitude⟩ ((LiftsOn.const z).pair .id) fun _ h => h
  have r : LiftsOn cylrad (polarTarget z) := ⟨_, model_cylrad.mono (subset_univ _)⟩
  have c : LiftsOn (fun x => core (cylrad x)) (polarTarget z) :=
    ((((LiftsOn.const 10).mul r).sub (.const 5)).smoothTransition.mul
      (((LiftsOn.const 7).sub r).smoothTransition)).mul r
  refine LiftsOn.congr (f := fun x => send x (m * longitude z x)) (LiftsOn.pi ?_)
      (fun _ hx => (sight hm hx).symm)
  intro i
  fin_cases i
  · exact LiftsOn.id.apply 0
  · exact c.mul ((LiftsOn.const m).mul lon).cos
  · exact c.mul ((LiftsOn.const m).mul lon).sin
  · exact LiftsOn.id.apply 3

theorem lifts (hm : IntK m) : Lifts (wind m) := by
  let Z : Set K := {0, K.pi/2, K.pi, -(K.pi/2)}
  have : Finite Z := (show Z.Finite by simp [Z]).to_subtype
  let patch (i : Option Z) : K4 → Prop :=
    match i with
    | some z => (· ∈ polarTarget z.val)
    | none => fun x => 10 * cylrad x < 5
  apply LiftsOn.glue patch
  · rintro (_|z)
    · exact .lt ((LiftsOn.const 10).mul ⟨_,model_cylrad⟩) (.const 5)
    · have h : Lifts (rot (-z.val)) :=
        LiftsOn.comp (p := Function.uncurry rot) (f := fun x => (-z.val, x))
          ⟨_, model_rot⟩ ((LiftsOn.const (-z.val)).pair .id)
          (mapsTo_univ _ _)
      exact .lt (.const 0) (h.apply 1)
  · intro x _
    rcases le_or_gt (cylrad x) 0 with hx | hx
    · exact ⟨none, show 10 * cylrad x < 5 by linarith only [hx]⟩
    obtain ⟨z,hz,h⟩ := exists_target hx
    exact ⟨some ⟨z,hz⟩,h⟩
  · rintro (_|z)
    · refine LiftsOn.congr (f := fun x : K4 => ![x 0,0,0,x 3]) (LiftsOn.pi ?_)
        (fun _ hx => (night m (le_of_lt hx.2)).symm)
      intro i
      fin_cases i
      · exact LiftsOn.id.apply 0
      · exact LiftsOn.const 0
      · exact LiftsOn.const 0
      · exact LiftsOn.id.apply 3
    · exact (day_lifts hm z.val).mono fun _ h => h.2

end

section

variable {x y : K4}

theorem scale {u : K} (h : High 0 u) : High 0 (10 * u) := by
  simpa using (Price.ofNat 10).mul_high h

theorem tiny {u : K} (h : High 0 u) : -(1:K) < 10 * u ∧ 10 * u < 1 :=
  abs_lt.mp (by simpa only [abs_one] using (scale h).abs_lt ExactPrice.one.low)

variable [AxK.Theory]

theorem high_cyl (hy : y ∈ disc 0 x) : High 0 (cylrad y - cylrad x) :=
  let ⟨q,hq,h⟩ := mem_disc.mp hy
  ⟨q,hq,price_cylrad_sub h⟩

/-- Pick the patch with best margin: align the transverse position. -/
theorem central (hx : 0 < cylrad x) : ∃ z, rot (-z) x 1 = cylrad x := by
  obtain ⟨q,hq,rfl⟩ := exists_polar hx
  refine ⟨q 1, ?_⟩
  rw [← polar_shiftZ, cylrad_polar hq, polar_eq]
  change q 2 * ((q 3).cos * (q 1 + -q 1).cos) = _
  rw [add_neg_cancel, K.cos_zero, mul_one]

variable {z : K}

theorem disk (hx : 4 < 10 * rot (-z) x 1) : disc 0 x ⊆ polarTarget z := by
  intro y hy
  have h : High 0 (rot (-z) y - rot (-z) x) := by
    obtain ⟨q,hq,h⟩ := mem_disc.mp hy
    refine ⟨q,hq,?_⟩
    rw [← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub, rotM_mulVec]
    exact price_rot _ h
  have hl : -1 < 10 * (rot (-z) y 1 - rot (-z) x 1) := (tiny (h.apply 1)).1
  show 0 < rot (-z) y 1
  linarith only [hx, hl]

/-- Pay for the oscillation by narrowing the disc. -/
theorem interval [ArcTheory] {w : ℝ} (hw : 0 ≤ w) (hp : Price (-w) m)
    (hx : 4 < 10 * rot (-z) x 1) (hl : Hol (longitude z) (disc 0 x)) :
    Set.MapsTo (fun y => m * longitude z y) (disc w x) (disc 0 (m * longitude z x)) := by
  have h : ∀ y ∈ disc 0 x, Price 0 (longitude z y - z) := by
    intro y hy
    have b : |longitude z y - z| < K.pi / 2 := (polarInv_maps (disk hx hy)).2
    exact (Price.real Real.pi).of_abs_le (b.le.trans
      ((half_le_self K.pi_pos.le).trans (le_abs_self _)))
  intro y hy
  have g := (hl.sub (Hol.const z)).high_sub_disc h
    (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)
  rw [sub_sub_sub_cancel_right, sub_zero, zero_add] at g
  simpa only [mem_disc, ← mul_sub, neg_add_cancel] using hp.mul_high g

variable [ElemTheory]

theorem core_hol (hx : Low 0 (cylrad x)) :
    Hol (fun y => core (cylrad y)) (disc 0 x) := by
  have r := hol_cylrad hx
  refine Hol.mul (Hol.mul ?_ ?_) r
  · refine (hol_smoothTransition (10 * cylrad x - 5)).comp
      (((Hol.const 10).mul r).sub (.const 5)) ?_
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_right, ← mul_sub]
    exact scale (high_cyl hy)
  · refine (hol_smoothTransition (7 - cylrad x)).comp ((Hol.const 7).sub r) ?_
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_left, ← neg_sub]
    exact (high_cyl hy).neg

theorem entire [ArcTheory] {w : ℝ} (hw : 0 ≤ w) (hp : Price (-w) m) (hm : IntK m)
    (x : K4) : Hol (wind m) (disc w x) := by
  rcases le_or_gt (10 * cylrad x) 4 with hx | hx
  · refine Hol.congr (f := fun y : K4 => ![y 0,0,0,y 3]) (hol_pi_iff.mpr ?_) ?_
    · intro i
      fin_cases i
      · exact Hol.id.apply 0
      · exact Hol.const 0
      · exact Hol.const 0
      · exact Hol.id.apply 3
    intro y hy
    exact (night m (by
      linarith only [hx, (tiny (high_cyl (disc_anti hw hy))).2])).symm
  obtain ⟨z,e⟩ := central (by linarith only [hx] : 0 < cylrad x)
  have hx' : 4 < 10 * rot (-z) x 1 := e.symm ▸ hx
  have d : Low 0 (cylrad x) := by
    intro h
    linarith only [hx,(tiny h).2]
  have l := hol_longitude (by rwa [e] : Low 0 (rot (-z) x 1))
  have c := (core_hol d).mono (disc_anti hw)
  have b := interval hw hp hx' l
  have a := (Hol.const m).mul (l.mono (disc_anti hw))
  refine Hol.congr (f := fun y => send y (m * longitude z y)) (hol_pi_iff.mpr ?_)
      (fun _ hy => (sight hm (disk hx' (disc_anti hw hy))).symm)
  intro i
  fin_cases i
  · exact Hol.id.apply 0
  · exact c.mul ((hol_cos _).comp a b)
  · exact c.mul ((hol_sin _).comp a b)
  · exact Hol.id.apply 3

end

theorem core_price {r : K} (hr : 0 ≤ r) : Price 0 (core r) := by
  rcases le_total r 7 with h | h
  · unfold core
    simpa only [zero_add] using
      ((Price.smoothTransition (10*r - 5)).mul (Price.smoothTransition (7-r))).mul
      ((Price.ofNat 7).of_le hr h)
  rw [core, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), mul_zero, zero_mul]
  exact .zero

private theorem pm {a b : K} (ha : Price 0 a) (hb : Price 0 b) : Price 0 (a*b) := by
  simpa using ha.mul hb

theorem spread [AxK.Theory] (m : K) {x y : K4} (h : Price 0 (y-x)) :
    Price 0 (wind m y - wind m x) := by
  have cx := core_price (cylrad_nonneg x)
  have cy := core_price (cylrad_nonneg y)
  apply price_pi_iff.mpr
  intro i
  fin_cases i
  · exact h.apply 0
  · exact (pm cy (Price.cos (m * azimuth y))).sub (pm cx (Price.cos (m * azimuth x)))
  · exact (pm cy (Price.sin (m * azimuth y))).sub (pm cx (Price.sin (m * azimuth x)))
  · exact h.apply 3

theorem fee [ArcTheory] [AxK.Theory] {w : ℝ} (hw : 0 ≤ w) {x u : K4}
    (h : Hol (wind m) (disc w x)) (hu : Price 0 u) :
    Price (-w) (difZ (wind m) x u) := by
  have hx : HolAt (wind m) x := ⟨_,h⟩
  have H := (h.sub (Hol.const (wind m x))).price_difZ_disc
    (fun _ hy => spread m ((mem_disc.mp hy).price.mono hw)) mem_disc_self hu
  rwa [hx.difZ_sub (.const _), difZ_const, sub_zero, zero_add, zero_sub] at H

/-! ## Local degree and regularity on the target annulus -/

open Cal Filter

def coeff (m : K) : K4 := ![1,m,1,1]

def dil (m : K) (q : K4) : K4 := fun i => coeff m i * q i

theorem dil0 (m : K) (q : K4) : dil m q 0 = q 0 := one_mul _
theorem dil2 (m : K) (q : K4) : dil m q 2 = q 2 := one_mul _
theorem dil3 (m : K) (q : K4) : dil m q 3 = q 3 := one_mul _

variable [Cal.ZoomTheory]

theorem dil_nice (m : K) (q : K4) : niceV (dil m) q :=
  fun i => (nice_const (coeff m i)).mul (nice_proj i)

theorem dil_det (m : K) (q : K4) : (Jac (dil m) q).det = m := by
  have e : Jac (dil m) q = Matrix.diagonal (coeff m) := by
    ext i j
    change Cal.D j (fun y => coeff m i * y i) q = _
    rw [D_const_mul _ (nice_proj i), D_proj, Matrix.diagonal_apply]
    simp [eq_comm]
  rw [e, Matrix.det_diagonal, Fin.prod_univ_four]
  change 1*m*1*1 = _
  simp

theorem dom_near (hq : q ∈ polarDom) : ∀ᶠ p in hood q, p ∈ polarDom := by
  have h₂ := City.eventually_pos (nice_proj 2) hq.1
  have h₃ := City.eventually_pos ((nice_proj 3).sub (nice_const _))
    (sub_pos.mpr (abs_lt.mp hq.2).1)
  have h₄ := City.eventually_pos ((nice_const _).sub (nice_proj 3))
    (sub_pos.mpr (abs_lt.mp hq.2).2)
  filter_upwards [h₂,h₃,h₄] with p hp a b
  exact ⟨hp,abs_lt.mpr ⟨sub_pos.mp a, sub_pos.mp b⟩⟩

variable [AxK.Theory] [ArcTheory]

theorem local_dil (hm : IntK m) (hq : q ∈ polarDom)
    (h : cylrad (polar q) ∈ Set.Icc 1 5) :
    ∀ᶠ p in nhdsZ q, wind m (polar p) = polar (dil m p) := by
  have hq' : HolAt polar q := ⟨_,hol_polar _⟩
  filter_upwards [show ∀ᶠ p in nhdsZ q, p ∈ polarDom from dom_near hq,
    hq'.contAtZ.tendsto.eventually (eventually_high_nhdsZ 0)] with p hp d
  obtain ⟨l,r⟩ := tiny (high_cyl (mem_disc.mpr d))
  have e := bright (r := cylrad (polar p))
    (by linarith only [l,h.1]) (by linarith only [r,h.2])
  rw [view hm hp, send, e, cylrad_polar hp, polar_eq, polar_eq, dil0, dil2, dil3,
    mul_assoc, mul_assoc]
  funext i
  fin_cases i <;> rfl

/-- Evaluate Jacobian in polar coordinates (the two polar factors
have the same determinant). -/
theorem wind_det (hm : IntK m) {x : K4} (h : cylrad x ∈ Set.Icc 1 5)
    (f : HolAt (wind m) x) : (jac (wind m) x).det = m := by
  obtain ⟨q,hq,rfl⟩ := exists_polar (zero_lt_one.trans_le h.1)
  have g := niceV_zoom.mpr f
  have j : jac (wind m) (polar q) = Jac (wind m) (polar q) := by
    ext i j
    exact g.difZ_D j i
  have e : Jac (fun p => wind m (polar p)) q =
      Jac (fun p => polar (dil m p)) q := by
    ext i j
    exact difZ_congr (f := fun p => wind m (polar p) i)
      (g := fun p => polar (dil m p) i)
      ((local_dil hm hq h).mono fun _ ep => congrFun ep i) (Pi.single j 1)
  have nice (p) : niceV polar p := niceV_zoom.mpr ⟨_,hol_polar _⟩
  rw [Jac_comp (g := polar) g (nice q), Jac_comp (nice _) (dil_nice m q)] at e
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, dil_det, jac_polar, jac_polar,
      det_polarJac, det_polarJac, dil2, dil3] at d
  have ne := (mul_pos (pow_pos hq.1 2) (cos_pos hq)).ne'
  rw [j]
  exact mul_right_cancel₀ (neg_ne_zero.mpr ne) (d.trans (mul_comm _ m))

end Spool

variable [Request] [Design] [Forecast]

public theorem wraps_main [ArcTheory] {b : Brochure}
    (hw : 0 ≤ mapWidth b) (hm : b.hall.mz = 1) :
    ∃ ψ, Wraps b ψ := by
  refine ⟨fun x => x, ⟨.id, fun _ => .id⟩, ?_, ?_, ?_⟩
  · intro x u hu
    rw [difZ_id]
    exact hu.mono (neg_nonpos.mpr hw)
  · intro t z hz x
    rw [hm, one_mul] at hz
    have e := hz.wave_eq_one
    rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at e
    rw [Iso.pos_az, ← KC.phase_re, ← KC.phase_im, e]
    funext i
    fin_cases i <;> simp
  · intro x _
    have j : jac (fun x => x) x = 1 := by
      ext i j
      simp [jac,difZ_id,Pi.single_apply,Matrix.one_apply]
    rw [j,Matrix.det_one,inv_one]
    refine ⟨one_ne_zero,(price_matrix_iff.mpr ?_).mono (neg_nonpos.mpr hw)⟩
    intro i j
    rw [Matrix.one_apply]
    split
    · exact .one
    · exact .zero

open Spool

public theorem wraps_disk [ArcTheory] [ElemTheory] [AxK.Theory] [Cal.ZoomTheory]
    {b : Brochure} (hw : 0 ≤ mapWidth b) (hl : b.hall.lane ≠ .main)
    (band : ∀ x, 0 < b.hall.level x → cylrad x ∈ Set.Icc 1 5)
    (hm : IntK b.hall.mz) (lo : Low 0 b.hall.mz)
    (hp : Price (-(mapWidth b / 4)) b.hall.mz) :
    ∃ ψ, Wraps b ψ := by
  have h : 0 ≤ mapWidth b / 4 := by linarith only [hw]
  have hs : mapWidth b / 4 ≤ mapWidth b := by linarith only [hw]
  have f := entire h hp hm
  refine ⟨Spool.wind b.hall.mz,
    ⟨lifts hm, fun _ => (f _).mono (disc_anti hs)⟩,
    fun x _ hu => (fee h (f x) hu).mono (neg_le_neg hs), fun hz => turn hm hz, ?_⟩
  intro x hx
  have r : cylrad x ∈ Set.Icc 1 5 := by
    rcases hx.resolve_left hl with h|⟨l,r⟩
    · exact band x h
    rw [← cylrad_sq] at l r
    constructor <;> nlinarith only [l,r,cylrad_nonneg x]
  have e := wind_det hm r ⟨_,f x⟩
  have j : Price (-(mapWidth b / 4)) (jac (Spool.wind b.hall.mz) x) := by
    apply price_matrix_iff.mpr
    intro i k
    have hk : Price 0 (Pi.single k 1 : K4) := by
      apply price_pi_iff.mpr
      intro m
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    exact (fee h (f x) hk).apply i
  refine ⟨fun d => lo (by rw [← e,d]; exact .zero),
    (j.matrix_invZ (q := 0) (by rwa [e])).mono ?_⟩
  rw [Fintype.card_fin]
  norm_num
  linarith only [hw]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
