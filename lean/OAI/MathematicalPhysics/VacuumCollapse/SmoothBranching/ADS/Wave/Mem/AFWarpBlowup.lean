module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Post.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWarpEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Centered estimate and regularity

Toward `Mem.WarpTheory`: around a patch position, recover the shot
as an exactly banded blowup and estimate the difference with
the leading symplectic model. Price, motion, lifting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section
open scoped RealLinear

/-!
## Local polar inverse estimates

Price calculus for polar coordinates. The formula for longitude
through second order keeps track of the phase curvature. This gives
an exact, support-friendly expression for the packet with manifest
regularity and approximation.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable {p : Post} {ℓ : K} {x : Sp} {r m : ℝ}

/-- Region around a post in centered coordinates. -/
structure Near (r m : ℝ) (ℓ : K) (p : Post) (x : Sp) : Prop where
  hr : WarpPitch r m ℓ
  hp : p.Mild m
  px : Price (-10*m) x

/-! ## Taylor control -/

theorem atan_tame {t : K} (ht : Price r t) : Price r (K.arctan t) :=
  ht.of_abs_le (K.abs_arctan_le_abs t)

theorem atan_err {t : K} (ht : Price r t) :
    Price (3*r) (K.arctan t - t) := by
  let a := K.arctan t
  have ha : Price r a := atan_tame ht
  have hc : Price (2*r) (K.cos a - 1) := by
    have e := K.cos_two_mul' (a/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at e
    rw [e, sub_sub_cancel_left]
    have h : Price r (a/2) := by zprice [ha]
    have hs : Price r (K.sin (a/2)) := by
      simpa using (show Price r (a/2 - 0) by simpa).sin_sub
    zprice [hs]
  rw [← sub_add_sub_cancel _ (K.sin a) t]
  refine ha.sub_sin.add ?_
  rw [show K.sin a = _ from K.sin_arctan' t, ← mul_sub_one]
  exact (ht.mul hc).mono (by linarith)

namespace Near

variable (h : Near r m ℓ p x)
include h

theorem nn : 0 ≤ m := h.hr.nonneg
theorem room : 1000*m < r := by linarith [h.nn, h.hr.room]
theorem hl : ExactPrice r ℓ := h.hr.price
theorem pu : Price (-10*m) (axes p x) := (orth p).price_iff.mpr h.px

theorem perg : Price (-20*m) (erg x) := by
  rw [erg_eq]
  zprice [h.px.pairZ h.px]

theorem e₀ : Price (-11*m) (p.energy x) := by
  rw [e_eq]
  zprice [h.pu, C_price h.hp, h.nn]

theorem ene_price : Price (-11*m) (ene p ℓ x) := by
  unfold ene
  zprice [h.nn, h.room, h.e₀, h.hl, h.perg]

theorem df : Price (r-11*m) (freq p ℓ x - p.f) := by
  rw [freq, F, add_sub_cancel_left]
  zprice [h.hl, h.ene_price]

theorem freq_ok : Freq m (freq p ℓ x) := by
  constructor
  · zprice +sign [h.nn, h.room, h.hp.freq.pos, h.hp.freq.low, h.df]
  · zprice [h.nn, h.room, h.hp.freq.price, h.df]
  · zprice [h.nn, h.room, h.hp.freq.low, h.df]

section

variable {s : K} (hs : s = 1 ∨ s = -1)
include hs

theorem pa : Price (-10*m) (rwA p x s) := by unfold rwA; zprice [h.pu, hs]

theorem pb : Price (-10*m) (rwB p x s) := by unfold rwB; zprice [h.pu, hs]

theorem dp : 0 < denom p ℓ x s := by
  unfold denom
  zprice +sign [h.pa hs, h.hl, h.nn, h.room, C_low h.hp, C_pos h.hp]

theorem dl : Low (m/2) (denom p ℓ x s) := by
  unfold denom
  zprice [h.pa hs, h.hl, h.nn, h.room, C_low h.hp]

theorem pt : Price (r-11*m) (tang p ℓ x s) := by
  unfold tang
  zprice [h.hl, h.pb hs, h.dl hs, h.nn]

theorem pp : Price (-11*m) (phi p ℓ x s) := by
  unfold phi
  zprice [h.hl, atan_tame (h.pt hs)]

theorem ep : Price (2*r-40*m)
    (phi p ℓ x s - (rwB p x s/C p - ℓ*rwA p x s*rwB p x s/p.f)) := by
  have h₁ : Price (2*r-40*m) (phi p ℓ x s - tang p ℓ x s / ℓ) := by
    rw [phi, ← sub_div]
    zprice [atan_err (h.pt hs), h.nn, h.hl]
  rw [← sub_add_sub_cancel _ (tang p ℓ x s / ℓ)]
  refine h₁.add ?_
  have e : tang p ℓ x s / ℓ - (rwB p x s/C p - ℓ*rwA p x s*rwB p x s/p.f) =
      (ℓ*rwA p x s)^2 * rwB p x s / (p.f * denom p ℓ x s) := by
    have hc := C_ne h.hp
    have hl := h.hl.ne_zero
    have hd := (h.dp hs).ne'
    rw [tang, ← C_sq h.hp]
    field_simp
    unfold denom
    ring
  rw [e]
  zprice [h.nn, h.hl, h.pa hs, h.pb hs, h.dl hs, h.hp.freq.low]

theorem ep₀ : Price (r-22*m) (phi p ℓ x s - rwB p x s/C p) := by
  have a := h.ep hs
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at a
  zprice [h.nn, h.room, h.hl, h.pa hs, h.pb hs, h.hp.freq.low, a]

end

theorem lng_price : Price (-11*m) (lng p ℓ x) :=
  (h.pp (.inl rfl)).sub (h.pp (.inr rfl))

theorem rollIn_price : Price (-11*m) (rollIn p ℓ x) := by
  unfold rollIn
  zprice [h.pp (.inl rfl), h.pp (.inr rfl)]

theorem ds : Price (r-22*m) (rollIn p ℓ x - p.roll x) := by
  have k := (h.ep₀ (.inl rfl)).add (h.ep₀ (.inr rfl))
  rw [show (_ - _) + (_ - _) = 2*(rollIn p ℓ x - p.roll x) from ?_] at k
  · zprice [k]
  · rw [rollIn, s_eq]; unfold rwB; ring

theorem dd : Price (r-22*m) (lng p ℓ x - p.azimuth x) := by
  convert (h.ep₀ (.inl rfl)).sub (h.ep₀ (.inr rfl)) using 1
  rw [lng, d_eq]
  unfold rwB
  ring

theorem de : Price (r-20*m) (ene p ℓ x - p.energy x) := by
  rw [ene, add_sub_cancel_left]
  zprice [h.hl, h.perg]

theorem b₀ : Price (-11*m) (p.slope x) := by
  rw [b_eq]
  zprice [h.nn, h.pu, C_low h.hp]

theorem db : Price (r-24*m) (lat p ℓ x - p.slope x) := by
  have hf := h.freq_ok.pos.ne'
  have e : C p * axes p x 3 = p.slope x * p.f := by
    have := C_ne h.hp
    rw [b_eq, ← C_sq h.hp]
    field_simp
  rw [lat, cross, e, div_sub' hf, mul_comm (freq p ℓ x), add_sub_right_comm, ← mul_sub,
    ← neg_sub (freq p ℓ x)]
  zprice [h.nn, h.b₀, h.pu, h.df, h.hl, h.freq_ok.low]

theorem lat_price : Price (-11*m) (lat p ℓ x) := by zprice [h.nn, h.room, h.db, h.b₀]

end Near

def ph (p : Post) (ℓ : K) (x : Sp) : K :=
  p.L.τ * erg x + p.g * (lng p ℓ x - p.azimuth x) / ℓ

namespace Near

variable (h : Near r m ℓ p x)
include h

theorem dh : Price (r-41*m) (ph p ℓ x - H p x) := by
  let slip := (axes p x 2 * axes p x 3 - axes p x 0 * axes p x 1)/2
  have q : Price (2*r-40*m) (lng p ℓ x - p.azimuth x - ℓ*slip/p.f) := by
    convert (h.ep (.inl rfl)).sub (h.ep (.inr rfl)) using 1
    rw [lng, d_eq]
    unfold slip rwA rwB
    ring
  have e : ph p ℓ x - H p x =
      (lng p ℓ x - p.azimuth x - ℓ*slip/p.f) * (p.L.β*p.f/ℓ) := by
    have := h.hp.freq.pos.ne'
    have := h.hl.ne_zero
    dsimp only [ph,H,g,slip]
    field_simp
    ring
  rw [e]
  zprice [h.hp.valid.radius, h.hp.freq.price, h.hl, q]

theorem ph_eq : flag p ℓ (lng p ℓ x) (ene p ℓ x) -
    (p.L.τ*p.f/ℓ^2 + pairZ p.ζ x / ℓ) = ph p ℓ x := by
  have hl := h.hl.ne_zero
  have hc := C_ne h.hp
  rw [pair_axes p, axes_ζ, flag, Ery, F, ene, ph, d_eq, e_eq, g, ← C_sq h.hp]
  simp
  field_simp
  ring

theorem roll_pi : |ℓ * rollIn p ℓ x| < K.pi :=
  tiny_pi (by zprice [h.nn, h.room, h.hl, h.rollIn_price])

theorem lng_pi : |ℓ * lng p ℓ x| < K.pi :=
  tiny_pi (by zprice [h.nn, h.room, h.hl, h.lng_price])

theorem lat_one : |ℓ * lat p ℓ x| < 1 :=
  tiny_one (by zprice [h.nn, h.room, h.hl, h.lat_price])

variable [PolarTheory]

theorem point : origin p ℓ x =
    pointOn p ℓ (lng p ℓ x) (ene p ℓ x) (lat p ℓ x) (ℓ * rollIn p ℓ x) :=
  invert h.hp h.hr.pos x h.freq_ok.pos h.lat_one (fun _ => h.dp)

theorem eye : wrapAngle (eyeAngle p.L.frm p.α (origin p ℓ x)) = ℓ * rollIn p ℓ x := by
  rw [h.point, pointOn]
  obtain ⟨k,hk,e⟩ := eye_cone p.L.frm (α:=p.α) (φ:=p.α+ℓ * lng p ℓ x)
    (Ery_pos h.hr.pos (e:=ene p ℓ x) h.freq_ok.pos)
    (by simpa using h.lng_pi) h.lat_one (ℓ * rollIn p ℓ x)
  rw [e, periodicAngle_wrapAngle _ hk, wrapAngle_eq_of_abs_lt h.roll_pi]

end Near

/-! ## Blow-up formula -/

def stroke (p : Post) (ℓ : K) (x : Sp) : Flute :=
  peg p (lng p ℓ x) (ene p ℓ x) (lat p ℓ x)

def mainStroke (p : Post) (x : Sp) : Flute :=
  peg p (p.azimuth x) (p.energy x) (p.slope x)

def core (p : Post) (ℓ : K) (v : Taper) (u : Tile) (x : Sp) : KC :=
  (amp p (freq p ℓ x) : KC) * KC.phase (ph p ℓ x) *
    v (rollIn p ℓ x) * flute p u (stroke p ℓ x)

theorem emit_formula (hp : p.Mild m) (v : Taper) (u : Tile) (x : Sp) :
    p.emit v u x =
    (amp p p.f : KC) * KC.phase (H p x) * v (p.roll x) * flute p u (mainStroke p x) := by
  dsimp only [emit]
  rw [phase_arg hp, KC.smul_def, mul_assoc, mul_assoc]
  simp only [mul_assoc]
  rfl

def twist (p : Post) (ℓ : K) (x : Sp) (j : Fin 2) : KC :=
  KC.phase (winding j * (ℓ * rollIn p ℓ x))

theorem Near.blow [PolarTheory] [IntegrationTheory] [KIPTheory]
    (h : Near r m ℓ p x) (j : Fin 2) (v : Taper) {u : Tile} (hu : Band m u) :
    p.blowup ℓ j v u x = twist p ℓ x j * core p ℓ v u x := by
  rw [blowup, ← origin, h.point]
  have hf : 0 < F p ℓ (ene p ℓ x) := h.freq_ok.pos
  rw [cap h.hr.toPitch h.hp hu _ _ _ h.lng_pi.le hf, sub_zero,
    wrapAngle_eq_of_abs_lt h.roll_pi, mul_div_cancel_left₀ _ h.hl.ne_zero,
    formula h.hr.toPitch h.hp hu j h.lng_pi.le hf,
    mul_smul_comm, mul_smul_comm (ratio ℓ), smul_smul]

  have inv : 2*K.pi/ℓ^2 * ratio ℓ = 1 := by
    have := h.hr.pos
    have := K.pi_pos
    unfold ratio
    field_simp
  rw [inv, one_smul, KC.smul_def, KC.phase_add, twist, core, stroke, flute_peg, freq,
    ← h.ph_eq, sub_eq_add_neg, KC.phase_add]
  ring

theorem Near.stroke_err (h : Near r m ℓ p x) :
    Price (r-24*m) (stroke p ℓ x - mainStroke p x) := by
  unfold stroke mainStroke peg
  refine ⟨⟨h.dd.mono (by linarith [h.nn]), h.db⟩, ?_⟩
  simp only [Prod.snd_sub, ← mul_sub]
  zprice [h.de, R_exact h.hp, h.nn]

end Post.Warp
end

/-!
## Comparison of blown and model packets

Support localization and price estimates, including the improved
helicity-odd difference.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable {p : Post} {ℓ : K} {x : Sp} {r m a b : ℝ}

/-! ## Comparing expressions -/

/-- Two values, second used as model, whose difference has a price
gain `r` relative to an overall price `a`. -/
structure Track (r a : ℝ) (x y : KC) : Prop where
  lead : Price a y
  err : Price (a+r) (x-y)

namespace Track

variable {y z y' z' : KC}

theorem mono (h : Track r a y z) (hb : b ≤ a) : Track r b y z :=
  ⟨h.lead.mono hb, h.err.mono (by gcongr)⟩

theorem full (h : Track r a y z) (_hr : 0 ≤ r) : Price a y := by
  zprice [h.lead, h.err, _hr]

theorem mul (h : Track r a y z) (k : Track r b y' z') (hr : 0 ≤ r) :
    Track r (a+b) (y*y') (z*z') := by
  refine ⟨h.lead.mul k.lead, ?_⟩
  rw [← sub_add_sub_cancel _ (y*z'), ← mul_sub, ← sub_mul]
  zprice [h.full hr, k.err, h.err, k.lead]

end Track

theorem F_ok (hr : Pitch r m ℓ) (hp : p.Mild m) {e : K} (he : Price (-m) e) :
    Freq m (F p ℓ e) := by
  unfold F
  constructor
  · zprice +sign [hr.price, hr.nonneg, hr.small, hp.freq.low, hp.freq.pos, he]
  · zprice [hr.price, hr.nonneg, hr.small, hp.freq.price, he]
  · zprice [hr.price, hr.nonneg, hr.small, hp.freq.low, he]

theorem root_dif {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Low a y) (hd : Price b (x-y)) : Price (b-a/2) (K.sqrt x - K.sqrt y) := by
  have lo : Low (a/2) (K.sqrt x + K.sqrt y) := by zprice +sign [hx, hy, h]
  rw [← mul_div_cancel_right₀ (K.sqrt x - _) lo.ne_zero,
    mul_comm, ← sq_sub_sq, K.sq_sqrt hx, K.sq_sqrt hy]
  exact hd.div lo

/-! ## Support -/

variable [PolarTheory]

theorem pointOn_close (hr : Pitch r m ℓ) (hp : p.Mild m)
    {d e b χ : K} (hd : Price (-m) d) (he : Price (-m) e) (hb : Price (-m) b)
    (hχ : Price (-m) (wrapAngle χ / ℓ)) :
    Price (r-2*m) (ℓ • pointOn p ℓ d e b χ - p.Z) := by
  let y := lonSp (ℓ*d) (ℓ*b)
  let n := lonSp 0 0
  let q := K.sqrt (F p ℓ e)
  have hm := hr.nonneg
  have fq := F_ok hr hp he
  have pq : Price (-m/2) q := fq.price.sqrt
  have pc : Price (r-m-m/2) (q-C p) :=
    root_dif fq.pos.le hp.freq.pos.le hp.freq.low (by
      rw [F, add_sub_cancel_left]; zprice [hr.price, he])
  have py : Price (r-m) (y-n) := by
    apply price_sub_lonSp (tiny_one (little hr hb))
    · zprice [little hr hb]
    · zprice [hr.price, hd]
    · zprice [hr.price, hb]
  have ne : n = arr4 1 0 0 0 := by norm_num [n, lonSp]
  have pn : Price 0 n := by
    rw [ne]
    intro i; fin_cases i <;> simp [Price.one]
  have mz : axes p p.Z = (2*C p) • n := by rw [Z, map_smul, axes_V, ne]; rfl
  have dχ : Price (r-m) (KC.phase χ - 1) := by
    rw [← phase_wrapAngle χ, ← KC.phase_zero]
    exact Price.phase_sub (by zprice [hχ, hr.price])
  have p0 : Price 0 y := by zprice [hm, hr.small, py, pn]
  have dp : Price (r-m) (KSpin.phase χ y - n) := by
    rw [← one_spC n]
    exact free_spC.price_sub Price.one p0 dχ py (by linarith) (by linarith)
  rw [← (orth p).price_iff, map_sub, map_smul, mz, axes_pointOn,
    (kOrth_phase χ).linear.map_smul, smul_smul, mul_left_comm ℓ 2, sqrt_Ery hr.pos]
  change Price _ ((2*q) • KSpin.phase χ y - _)
  rw [← sub_add_sub_cancel _ ((2*q) • n), ← smul_sub, ← sub_smul, ← mul_sub]
  zprice [dp, pc, pn, pq, hm]

variable [KIPTheory] [IntegrationTheory]

variable {v : Taper} {u : Tile} (hr : WarpPitch r m ℓ) (hp : p.Mild m)
  (hv : Band m v) (hu : Band m u)
include hr hp hv hu

theorem support_blow {j : Fin 2} (hx : p.blowup ℓ j v u x ≠ 0) : Price (-2*m) x := by
  rw [blowup, ← origin] at hx
  have hs : p.shot ℓ j 0 v u (origin p ℓ x) ≠ 0 := by intro h; simp [h] at hx
  have hz : origin p ℓ x ≠ 0 := by intro h; rw [h, shot_at_zero] at hs; contradiction
  obtain ⟨d,e,b,χ,hd,he,eq⟩ := cover (p:=p) hr.pos hz
  rw [eq, cap hr.toPitch hp hu _ _ _ hd he, sub_zero,
    formula hr.toPitch hp hu j hd he] at hs
  have h : p.spect u d e b ≠ 0 := by intro h; simp [h] at hs
  obtain ⟨pd,pe,pb⟩ := spect_support hp hu h
  have near := pointOn_close hr.toPitch hp pd pe pb (hv.support _ (left_ne_zero_of_mul hs))
  rw [← eq, origin, smul_add, smul_inv_smul₀ hr.pos.ne', add_sub_cancel_left] at near
  zprice [near, hr.price]

theorem support_emit (hx : p.emit v u x ≠ 0) : Price (-2*m) x := by
  have ps : Price (-m) (p.roll x) := hv.support _ (by intro h; simp [emit,h] at hx)
  have k : p.spect u (p.azimuth x) (p.energy x) (p.slope x) ≠ 0 := by
    intro h; simp [emit,h] at hx
  obtain ⟨pd,pe,pb⟩ := spect_support hp hu k
  rw [← point_project hp x, ← (orth p).price_iff, axes_point]
  intro i
  fin_cases i <;> simp <;> zprice [ps, pd, pe, pb, C_price hp, C_low hp, hr.nonneg]

theorem off_near (hx : ¬ Near r m ℓ p x) :
    p.emit v u x = 0 ∧ ∀ j, p.blowup ℓ j v u x = 0 :=
  let h : -10*m ≤ -2*m := by linarith [hr.nonneg]
  ⟨by_contra fun hn => hx ⟨hr,hp,(support_emit hr hp hv hu hn).mono h⟩,
   fun _ => by_contra fun hn => hx ⟨hr,hp,(support_blow hr hp hv hu hn).mono h⟩⟩

omit hr hp hv hu

/-! ## Leading price -/

theorem amp_price (hp : p.Mild m) {x : K} (hx : Freq m x) :
    Price (-m/2) (amp p x) := by
  unfold amp
  zprice [R_exact hp, hx.low]

variable [FourierTheory]

include hr hp hu

theorem price_emit (ha : Price a v) (hb : Price b u) : Price (a+b-2*m) (p.emit v u) :=
  fun x => by
    rw [emit_formula hp]
    zprice [ha, flute_price hp hu hb, amp_price hp hp.freq, hr.nonneg]

theorem price_ray (ha : Price a u) (j : Fin 2) : Price (a+2*r-2*m) (p.ray ℓ j u) := by
  intro z
  by_cases h : z = 0
  · simp [h, ray_at_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos h
  rw [formula hr.toPitch hp hu j hd he]
  by_cases k : p.spect u d e b = 0
  · simp [k]
  have fq := F_ok hr.toPitch hp (spect_support hp hu k).2.1
  rw [ratio, ← flute_peg]
  zprice [amp_price hp fq, flute_price hp hu ha, hr.price, hr.nonneg]

omit hr hp hu

theorem Near.amp_err (h : Near r m ℓ p x) :
    Price (r-14*m) (amp p (freq p ℓ x) - amp p p.f) := by
  have pf := h.hp.freq
  have q := h.freq_ok
  have hp := pf.pos
  have hq := q.pos
  have := R_pos h.hp
  unfold amp
  refine (root_dif (a:=m) (b:=r-13*m) (by positivity) (by positivity) ?_ ?_).mono
    (by linarith [h.nn])
  · zprice [pf.price, pf.low, R_exact h.hp]
  rw [show R p / (2 * freq p ℓ x) - R p / (2 * p.f) =
    -(R p * (freq p ℓ x - p.f)) / (2 * freq p ℓ x * p.f) by field_simp; ring]
  zprice [R_exact h.hp, pf.low, q.low, h.df]

variable [ArcTheory]

include hv hu

theorem Near.core_track (h : Near r m ℓ p x) (ha : Price a v) (hb : Price b u) :
    Track (r-50*m) (a+b-2*m) (core p ℓ v u x) (p.emit v u x) := by
  have n := h.nn
  have nr : 0 ≤ r-50*m := by linarith [h.room]
  rw [core, emit_formula h.hp]
  have ta : Track (r-50*m) (-m/2) (amp p (freq p ℓ x)) (amp p p.f) := by
    constructor
    · zprice [amp_price h.hp h.hp.freq]
    · rw [← KC.ofK_sub]
      zprice [h.amp_err, n]
  have tp : Track (r-50*m) 0 (KC.phase (ph p ℓ x)) (KC.phase (H p x)) :=
    ⟨.phase _, h.dh.phase_sub.mono (by linarith)⟩
  have tv : Track (r-50*m) a (v (rollIn p ℓ x)) (v (p.roll x)) :=
    ⟨ha _, (hv.price_sub ha h.ds).mono (by linarith)⟩
  have k := flute_price h.hp hu hb
  have tu : Track (r-50*m) (b-m) (flute p u (stroke p ℓ x)) (flute p u (mainStroke p x)) :=
    ⟨k _, ((flute_band h.hp hu).price_sub k h.stroke_err).mono (by linarith)⟩
  exact (((ta.mul tp nr).mul tv nr).mul tu nr).mono (by linarith)

omit hv hu

theorem Near.twist_track (h : Near r m ℓ p x) (j : Fin 2) :
    Track (r-50*m) 0 (twist p ℓ x j) 1 := by
  refine ⟨.one, ?_⟩
  rw [← KC.phase_zero]
  exact Price.phase_sub (by zprice [h.nn,h.hl,h.rollIn_price,price_w j])

theorem phase_err {t : K} (hr : 0 ≤ r) (ht : Price r t) :
    Price (2*r) (KC.phase t - 1 - t • KC.I) := by
  constructor
  · simp
    have e := K.cos_two_mul' (t/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at e
    rw [e, sub_sub_cancel_left]
    have hs : Price r (K.sin (t/2)) := by
      simpa using (show Price r (t/2 - 0) by zprice [ht]).sin_sub
    zprice [hs]
  · simp
    rw [← neg_sub t]
    exact ht.sub_sin.neg.mono (by linarith)

theorem Near.twist_first (h : Near r m ℓ p x) (j : Fin 2) :
    Track (r-50*m) (r-11*m) (twist p ℓ x j - 1)
      ((winding j * (ℓ*p.roll x)) • KC.I) := by
  have s : Price (-11*m) (p.roll x) := by zprice [h.rollIn_price,h.ds,h.nn,h.room]
  constructor
  · zprice [s,h.hl,price_w j]
  rw [← sub_add_sub_cancel _ ((winding j * (ℓ * rollIn p ℓ x)) • KC.I)]
  have hn := h.nn
  apply Price.add
  · exact (phase_err (r:=r-11*m) (by linarith [h.room])
      (by zprice [h.hl,h.rollIn_price,price_w j])).mono (by linarith)
  · rw [← sub_smul, ← mul_sub, ← mul_sub]
    zprice [hn,h.hl,h.ds,price_w j]

include hr hp hv hu

theorem approx (ha : Price a v) (hb : Price b u) (j : Fin 2) :
    Price (a+b+r-52*m) (p.blowup ℓ j v u - p.emit v u) := by
  intro x
  rw [Pi.sub_apply]
  by_cases h : Near r m ℓ p x
  · rw [h.blow j v hu]
    have t := (h.twist_track j).mul (Near.core_track hv hu h ha hb) (by linarith [h.nn, h.room])
    rw [one_mul] at t
    exact t.err.mono (by linarith)
  obtain ⟨e,f⟩ := off_near hr hp hv hu h
  simp [e, f]

theorem odd (ha : Price a v) (hb : Price b u) (j i : Fin 2) :
    Price (a+b+2*r-63*m)
      (p.blowup ℓ j v u - p.blowup ℓ i v u -
        (ℓ * (winding j - winding i)) • KC.I • p.oddEmit v u) := by
  intro x
  simp only [Pi.sub_apply, Pi.smul_apply, oddEmit]
  by_cases h : Near r m ℓ p x
  · have T k := ((h.twist_first k).mul (Near.core_track hv hu h ha hb)
      (by linarith [h.nn,h.room])).err
    rw [h.blow j v hu, h.blow i v hu]
    convert (((T j).sub (T i)).mono (show a+b+2*r-63*m ≤ _ by linarith)) using 1
    simp only [smul_eq_mul, KC.smul_def, KC.ofK_mul, KC.ofK_sub]
    ring
  obtain ⟨e,f⟩ := off_near hr hp hv hu h
  simp [e, f]

end Post.Warp
end

/-!
## More relative precision calculus
-/

section
namespace Breeze

open Pack ZoomCalc

variable [Zoom] {r p q : ℝ}

section

variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {x : K → A} {y : K → B}

/-- Lax precision loss: fit two summands to a common budget. -/
theorem add' {z : K → A} {a : ℝ} (hx : Breeze r p x) (hz : Breeze r q z)
    (h : a ≤ p ∧ a ≤ q) : Breeze r a (fun i => x i + z i) :=
  (hx.mono h.1).add (hz.mono h.2)

theorem sub' {z : K → A} {a : ℝ} (hx : Breeze r p x) (hz : Breeze r q z)
    (h : a ≤ p ∧ a ≤ q) : Breeze r a (fun i => x i - z i) :=
  (hx.mono h.1).sub (hz.mono h.2)

theorem lin {f : A → B} (hx : Breeze r p x) (hf : FreeLin f) :
    Breeze r p (fun i => f (x i)) :=
  ⟨hf.arc hx.arc, fun _ hi => hf.price (hx.price _ hi), fun i hi => by
    rw [← hf.sub]
    obtain ⟨_,e,h⟩ := hx.step i hi
    exact (hf.price h).high e⟩

theorem bil {f : A → B → C} (hx : Breeze r p x) (hy : Breeze r q y) (hf : FreeBil f) :
    Breeze r (p+q) (fun i => f (x i) (y i)) :=
  ⟨hf.arc hx.arc hy.arc, fun _ hi => hf.price (hx.price _ hi) (hy.price _ hi), fun i hi => by
    obtain ⟨a,ea,ha⟩ := hx.step i hi
    obtain ⟨b,eb,hb⟩ := hy.step i hi
    exact (hf.price_sub hx.center (hy.price i hi) ha hb
      (min_le_left ..) (min_le_right ..)).high (by rlinear [ea,eb])⟩

theorem pairing {y : K → A} (hx : Breeze r p x) (hy : Breeze r q y) :
    Breeze r (p+q) (fun i => pairZ (x i) (y i)) :=
  hx.bil hy
    { add_left := pairZ_add_left
      add_right := pairZ_add_right
      smul_left := pairZ_smul_left
      smul_right t x y := pairZ_smul_right x t y
      price := fun hx hy => hx.pairZ hy }

omit [Module K A] [Cart A] [Module K B] [Cart B] in
theorem pair (hx : Breeze r p x) (hy : Breeze r p y) : Breeze r p (fun i => (x i,y i)) :=
  ⟨hx.arc.pair hy.arc, fun _ hi => ⟨hx.price _ hi, hy.price _ hi⟩,
    fun _ hi => (hx.step _ hi).pair (hy.step _ hi)⟩

end

theorem coord {x : K → Sp} (h : Breeze r p x) (i : Fin 4) :
    Breeze r p (fun t => x t i) :=
  h.lin ⟨fun _ _ => rfl, fun _ _ => rfl, fun hx => hx i⟩

theorem snap {x : K → K} (h : Breeze r p x)
    (a : ℝ) (ha : ExactPrice a (x 0)) (hra : a ≤ r+p) :
    Breeze (r+p-a) a x := by
  exact ⟨h.arc, fun i hi => by zprice [ha,h.step i hi,hra],
    fun i hi => (h.step i hi).mono (by rlinear [])⟩

theorem tune {x : K → K} {a : ℝ} (h : Breeze r p x) (hq : q ≤ p ∧ a+q ≤ r+p) :
    Breeze a q x :=
  ⟨h.arc, (h.mono hq.1).price, fun i hi => (h.step i hi).mono hq.2⟩

theorem inv_loss [ArcTheory] {x : K → K} (h : Breeze r p x)
    (lo : Low q (x 0)) (hr : q ≤ r+p) :
    Breeze r (p-2*q) (fun i => (x i)⁻¹) := by
  obtain ⟨a,ha⟩ := exists_exact lo.ne_zero
  have pa := ha.price_iff.mp h.center
  have aq := ha.low_iff.mp lo
  have k := h.snap a ha (aq.trans hr)
  refine (k.inv (fun i hi => ?_)).tune (by rlinear [pa,aq])
  zprice [ha,aq,hr,h.step i hi]

theorem sqrt_loss [ElemTheory] {x : K → K} (h : Breeze r p x)
    (lo : Low q (x 0)) (hr : q ≤ r+p)
    (hn : ∀ i ∈ delta, 0 ≤ x i) :
    Breeze r (p-q/2) (fun i => K.sqrt (x i)) := by
  obtain ⟨a,ha⟩ := exists_exact lo.ne_zero
  have aq := ha.low_iff.mp lo
  exact ((h.snap a ha (aq.trans hr)).sqrt ha.low hn).tune
    (by rlinear [ha.price_iff.mp h.center,aq])

theorem div_loss [ArcTheory] {x y : K → K} {a : ℝ} (hx : Breeze r p x)
    (hy : Breeze r q y) (lo : Low a (y 0)) (hr : a ≤ r+q) :
    Breeze r (p+(q-2*a)) (fun i => x i / y i) := by
  simp only [div_eq_mul_inv]
  exact hx.mul (hy.inv_loss lo hr)

theorem half {x : K → K} (h : Breeze r p x) :
    Breeze r p (fun i => x i/2) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (.const (p:=0) (by zprice []))).mono (by rlinear [])

theorem az [ElemTheory] {φ : K → K} (ha : Arc φ)
    (hf : ∀ i ∈ delta, High r (φ i - φ 0)) (_hr : 0 ≤ r) :
    Breeze r 0 (fun i => (KS3.az (φ i)).1) := by
  refine ⟨KS3.arc_az ha (fun i hi => ((hf i hi).mono _hr).price), fun i _ => KSph.price_zero _,
    fun i hi => ?_⟩
  obtain ⟨a,e,h⟩ := hf i hi
  exact (KS3.price_sub_az h).high (by rlinear [e])

theorem free_conjQ : FreeLin kconjQ :=
  KOrth.free (fun x y => by
    have h : pairZ = (fun x y : Sp => x ⬝ᵥ y) := by funext; simp [pairZ_pi, dotProduct]
    rw [h]
    exact dot_kconjQ ..)

theorem spin {f : K → KS3} {x : K → Sp} (hf : Breeze r 0 (fun i => (f i).1))
    (hx : Breeze r p x) : Breeze r p (fun i => Pack.spin (f i) (x i)) :=
  ((hf.lin free_qmat).bil hx free_spMat).mono (by rlinear [])

theorem spin_inv {f : K → KS3} {x : K → Sp} (hf : Breeze r 0 (fun i => (f i).1))
    (hx : Breeze r p x) : Breeze r p (fun i => Pack.spin (f i)⁻¹ (x i)) :=
  spin (f:=fun i => (f i)⁻¹) (hf.lin free_conjQ) hx

end Breeze
end

/-!
## Patch motions

Arc calculus for the local formulas. The quotients and square roots in
the polar change of variables have ample room. For the phase argument,
the second-order local estimate makes it cheap to track increments.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [ArcTheory] [ElemTheory]

theorem atan_br {r a : ℝ} {x : K → K} (h : Breeze r a x) (hn : 0 ≤ r+a) :
    Breeze r a (fun i => K.arctan (x i)) where
  arc := h.arc.arctan (fun i hi => ((h.step i hi).mono hn).price)
  price i hi := atan_tame (h.price i hi)
  step i hi := by
    obtain ⟨_,e,d⟩ := h.step i hi
    exact d.arctan_sub.high e

variable {r m k : ℝ} {ℓ : K}

structure Float (k m : ℝ) (p : K → Post) : Prop where
  nn : 0 ≤ m
  room : 5*m ≤ k
  motion : Move p k
  mild : ∀ i ∈ delta, (p i).Mild m

variable {p : K → Post} {x : K → Sp}

namespace Float

variable (g : Float k m p)
include g

theorem nk : 0 ≤ k := by rlinear [g.nn, g.room]

theorem frm : Breeze k 0 (fun i => (p i).L.frm.val) :=
  ⟨g.motion.arc.1.1, fun _ _ => KSph.price_zero _, by rw [add_zero]; exact g.motion.frm⟩

theorem az : Breeze k 0 (fun i => (KS3.az (p i).α).val) :=
  Breeze.az g.motion.arc.2.1 g.motion.angle g.nk

theorem time : Breeze k 0 (fun i => (p i).L.τ) :=
  ⟨g.motion.arc.1.2.1, fun _ hi => (g.mild _ hi).valid.time,
    by rw [add_zero]; exact g.motion.time⟩

theorem beta : Breeze k 0 (fun i => (p i).L.β) :=
  ⟨g.motion.arc.1.2.2, fun _ hi => (g.mild _ hi).valid.radius.price,
    by rw [add_zero]; exact g.motion.radius⟩

theorem absB : Breeze k 0 (fun i => R (p i)) :=
  g.beta.abs (g.mild _ zero_mem_delta).valid.radius.low

theorem freq0 : Freq m (p 0).f := (g.mild _ zero_mem_delta).freq

theorem freqB : Breeze k (-m) (fun i => (p i).f) :=
  ⟨g.motion.arc.2.2, fun _ hi => (g.mild _ hi).freq.price,
    fun _ hi => (g.motion.freq _ hi).mono (by rlinear [g.nn])⟩

theorem cB : Breeze k (-2*m) (fun i => C (p i)) :=
  (g.freqB.sqrt_loss g.freq0.low (by rlinear [g.nn,g.room])
    (fun _ hi => (g.mild _ hi).freq.pos.le)).mono (by rlinear [g.nn])

theorem ciB : Breeze k (-3*m) (fun i => (C (p i))⁻¹) :=
  (g.cB.inv_loss (C_low (g.mild _ zero_mem_delta))
    (by rlinear [g.nn,g.room])).mono (by rlinear [])

theorem ax {a : ℝ} (hx : Breeze k a x) : Breeze k a (fun i => axes (p i) (x i)) := by
  simp only [axes_eq, frame, mul_inv_rev, spin_mul]
  exact g.az.spin_inv (g.frm.spin_inv hx)

theorem frame_ax {a : ℝ} (hx : Breeze k a x) :
    Breeze k a (fun i => spin (frame (p i)) (x i)) := by
  simp only [frame, spin_mul]
  exact g.frm.spin (g.az.spin hx)

end Float

structure Sail (r m : ℝ) (ℓ : K) (p : K → Post) (x : K → Sp) : Prop where
  base : Float (500*m) m p
  hr : WarpPitch r m ℓ
  near : Breeze (500*m) (-10*m) x

namespace Sail

variable (h : Sail r m ℓ p x)
include h

theorem n : 0 ≤ m := h.base.nn

theorem room : 1000*m < r := by rlinear [h.n,h.hr.room]

theorem local_at (i : K) (hi : i ∈ delta) : Near r m ℓ (p i) (x i) :=
  ⟨h.hr,h.base.mild i hi,h.near.price i hi⟩

theorem center : Near r m ℓ (p 0) (x 0) := h.local_at _ zero_mem_delta

theorem u (j : Fin 4) : Breeze (500*m) (-10*m) (fun i => axes (p i) (x i) j) :=
  (h.base.ax h.near).coord j

theorem e : Breeze (500*m) (-12*m) (fun i => (p i).energy (x i)) := by
  simp only [e_eq]
  exact ((h.u 0).mul h.base.cB).mono (by rlinear [])

theorem d : Breeze (500*m) (-13*m) (fun i => (p i).azimuth (x i)) := by
  simp only [d_eq, div_eq_mul_inv]
  exact ((h.u 1).mul h.base.ciB).mono (by rlinear [])

theorem b : Breeze (500*m) (-13*m) (fun i => (p i).slope (x i)) := by
  simp only [b_eq, div_eq_mul_inv]
  exact ((h.u 3).mul h.base.ciB).mono (by rlinear [])

theorem s : Breeze (500*m) (-13*m) (fun i => (p i).roll (x i)) := by
  have eq (i) : (p i).roll (x i) = axes (p i) (x i) 2 * (C (p i))⁻¹ / 2 := by rw [s_eq]; ring
  simp only [eq]
  exact ((h.u 2).mul h.base.ciB).half.mono (by rlinear [])

theorem quad : Breeze (500*m) (-20*m) (fun i => erg (x i)) := by
  simp only [erg_eq, div_eq_mul_inv]
  exact ((h.near.pairing h.near).mul (.const (p:=0) (by zprice []))).mono (by rlinear [])

theorem phase : Breeze (500*m) (-20*m) (fun i => H (p i) (x i)) :=
  (h.base.time.mul h.quad).add'
    (h.base.beta.half.mul (((h.u 2).mul (h.u 3)).sub ((h.u 0).mul (h.u 1))))
    (by rlinear [])

theorem pitch : Breeze (500*m) r (fun _ => ℓ) := .const h.hr.price.price

theorem energy : Breeze (500*m) (-12*m) (fun i => ene (p i) ℓ (x i)) :=
  h.e.add' (h.pitch.mul h.quad) (by rlinear [h.n,h.room])

theorem freqB : Breeze (500*m) (-m) (fun i => freq (p i) ℓ (x i)) :=
  h.base.freqB.add' (h.pitch.mul h.energy) (by rlinear [h.n,h.room])

theorem crossB : Breeze (500*m) (-12*m) (fun i => cross (p i) ℓ (x i)) :=
  (h.base.cB.mul (h.u 3)).add'
    (h.pitch.half.mul (((h.u 0).mul (h.u 3)).sub ((h.u 1).mul (h.u 2))))
    (by rlinear [h.n,h.room])

theorem latB : Breeze (500*m) (-15*m) (fun i => lat (p i) ℓ (x i)) :=
  (h.crossB.div_loss h.freqB h.center.freq_ok.low (by rlinear [h.n])).mono (by rlinear [])

theorem phiB {v : K} (hv : v = 1 ∨ v = -1) :
    Breeze (500*m) (-13*m) (fun i => phi (p i) ℓ (x i) v) := by
  have hv' : Breeze (500*m) 0 (fun _ => v) := .const (by zprice [hv])
  have a : Breeze (500*m) (-10*m) (fun i => rwA (p i) (x i) v) :=
    ((h.u 0).sub' (hv'.mul (h.u 3)) (by rlinear [])).half
  have b : Breeze (500*m) (-10*m) (fun i => rwB (p i) (x i) v) :=
    ((h.u 2).add' (hv'.mul (h.u 1)) (by rlinear [])).half
  have den : Breeze (500*m) (-2*m) (fun i => denom (p i) ℓ (x i) v) :=
    h.base.cB.add' (h.pitch.mul a) (by rlinear [h.n,h.room])
  have t := (h.pitch.mul b).div_loss den (h.center.dl hv) (by rlinear [h.n])
  exact ((atan_br t (by rlinear [h.n,h.room])).div h.pitch (fun _ _ => h.hr.price.low)).mono
    (by rlinear [])

theorem lngB : Breeze (500*m) (-13*m) (fun i => lng (p i) ℓ (x i)) :=
  (h.phiB (.inl rfl)).sub (h.phiB (.inr rfl))

theorem rollInB : Breeze (500*m) (-13*m) (fun i => rollIn (p i) ℓ (x i)) :=
  ((h.phiB (.inl rfl)).add (h.phiB (.inr rfl))).half

theorem strokeB : Breeze (500*m) (-15*m) (fun i => stroke (p i) ℓ (x i)) :=
  ((h.lngB.mono (by rlinear [h.n])).pair h.latB).pair
    ((h.base.absB.mul h.energy).mono (by rlinear [h.n]))

theorem mainB : Breeze (500*m) (-13*m) (fun i => mainStroke (p i) (x i)) :=
  (h.d.pair h.b).pair ((h.base.absB.mul h.e).mono (by rlinear [h.n]))

theorem arc_phase : Arc (fun i => KC.phase (ph (p i) ℓ (x i))) := by
  have a : Arc (fun i => ph (p i) ℓ (x i)) := by
    unfold ph
    simp only [div_eq_mul_inv]
    exact (h.base.time.arc.mul h.quad.arc).add
      (((h.base.beta.arc.mul h.base.freqB.arc).mul (h.lngB.arc.sub h.d.arc)).mul (.const _))
  refine a.phase (fun i hi => ?_)
  have d := (h.local_at i hi).dh.mono (show 0 ≤ _ by rlinear [h.n,h.room])
  have e := h.center.dh.mono (show 0 ≤ _ by rlinear [h.n,h.room])
  exact d.sub_trans (((h.phase.step i hi).price.mono (by rlinear [h.n])).sub_trans e.sub_symm)

theorem arc_twist (j : Fin 2) : Arc (fun i => twist (p i) ℓ (x i) j) :=
  let k := (Breeze.const (price_w j)).mul (h.pitch.mul h.rollInB)
  k.arc.phase (fun i hi => (k.step i hi).price.mono (by rlinear [h.n,h.room]))

theorem arc_amp {s : K → K} (hb : Breeze (500*m) (-m) s)
    (hs : ∀ i ∈ delta, Freq m (s i)) :
    Arc (fun i => (amp (p i) (s i) : KC)) := by
  have lo : Low m (2*s 0) := by zprice [(hs 0 zero_mem_delta).low]
  have lo' : Low m (R (p 0)/(2*s 0)) := by
    zprice [lo,hb.center,R_exact h.center.hp]
  have t := h.base.absB.div_loss ((Breeze.const (p:=0) (by zprice [])).mul hb) lo
    (by rlinear [h.n])
  exact (t.sqrt_loss lo' (by rlinear [h.n]) (fun i hi => by
    have := (hs i hi).pos
    have := R_pos (h.base.mild i hi)
    positivity)).arc.ofK

end Sail

/-! ## Arc evaluation -/

theorem eval {A R : Type} [Reps A R] [Sub A] [Prices A] [Arcs A]
    {f : K → A → KC} (hf : ∀ i ∈ delta, Band m (f i)) (af : Arc f)
    {x : K → A} (ax : Arc x) (dx : ∀ i ∈ delta, High m (x i - x 0)) :
    Arc (fun i => f i (x i)) :=
  arc_diag (fun t i => f t (x i))
    (fun t ht => (hf t ht).hol (x 0) ax (fun _ hi => dx _ hi))
    (fun _ _ => af.apply _)

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]

variable (hr : WarpPitch r m ℓ) (hp : Move p (500*m))
  (hp' : ∀ i ∈ delta, (p i).Mild m)
  {v : K → Taper} (hv : ∀ i ∈ delta, Band m (v i)) (av : Arc v)
  {u : K → Tile} (hu : ∀ i ∈ delta, Band m (u i)) (au : Arc u)
include hr hp hp' hv av hu au

theorem float_win (j : Fin 2) (ax : Arc x)
    (dx : ∀ i ∈ delta, High (500*m) (x i - x 0)) :
    Arc (fun i => (p i).blowup ℓ j (v i) (u i) (x i)) ∧
    Arc (fun i => (p i).emit (v i) (u i) (x i)) := by
  have n := hr.nonneg
  by_cases hx : Price (-10*m) (x 0)
  · have h : Sail r m ℓ p x :=
      ⟨⟨n, by rlinear [n], hp, hp'⟩, hr,
        ⟨ax, fun i hi => by zprice [n, hx, dx i hi],
         fun i hi => (dx i hi).mono (by rlinear [n])⟩⟩
    have af := arc_flute hp' (fun i hi => (hp.radius i hi).mono (by rlinear [n])) hu au
    have bf i hi := flute_band (hp' i hi) (hu i hi)
    constructor
    · have a := h.arc_amp h.freqB (fun i hi => (h.local_at i hi).freq_ok)
      have k := eval hv av h.rollInB.arc (fun i hi => (h.rollInB.step i hi).mono (by rlinear [n]))
      have l := eval bf af h.strokeB.arc (fun i hi => (h.strokeB.step i hi).mono (by rlinear [n]))
      refine ((h.arc_twist j).mul (((a.mul h.arc_phase).mul k).mul l)).congr fun i hi => ?_
      exact ((h.local_at i hi).blow _ _ (hu i hi)).symm
    · have a := h.arc_amp h.base.freqB (fun i hi => (hp' i hi).freq)
      have b := h.phase.arc.phase (fun i hi => (h.phase.step i hi).price.mono (by rlinear [n]))
      have k := eval hv av h.s.arc (fun i hi => (h.s.step i hi).mono (by rlinear [n]))
      have l := eval bf af h.mainB.arc (fun i hi => (h.mainB.step i hi).mono (by rlinear [n]))
      exact (((a.mul b).mul k).mul l).congr fun i hi => (emit_formula (hp' i hi) ..).symm
  have off i hi : ¬ Near r m ℓ (p i) (x i) :=
    fun h => hx (by zprice [n, h.px, dx i hi])
  have z i hi := off_near hr (hp' i hi) (hv i hi) (hu i hi) (off i hi)
  exact ⟨(Arc.const 0).congr (fun i hi => ((z i hi).2 j).symm),
         (Arc.const 0).congr (fun i hi => (z i hi).1.symm)⟩

omit hr hp hp' hv av hu au

theorem move_const (p : Post) (c : ℝ) : Move (fun _ => p) c := by
  constructor
  · exact ⟨⟨Arc.const _, Arc.const _, Arc.const _⟩, Arc.const _, Arc.const _⟩
  all_goals simp

theorem move_mono (hp : Move p k) {a} (h : a ≤ k) : Move p a :=
  ⟨hp.arc, fun i hi => (hp.frm i hi).mono h, fun i hi => (hp.time i hi).mono h,
    fun i hi => (hp.radius i hi).mono h, fun i hi => (hp.angle i hi).mono h,
    fun i hi => (hp.freq i hi).mono h⟩

include hr

theorem model_hol {p : Post} (hp : p.Mild m)
    {v : Taper} (hv : Band m v) {u : Tile} (hu : Band m u) (j : Fin 2) (y : Sp) :
    Hol (p.blowup ℓ j v u) (disc (500*m) y) ∧ Hol (p.emit v u) (disc (500*m) y) := by
  have k {x} := float_win (x:=x) hr (move_const p _) (fun _ _ => hp)
    (fun _ _ => hv) (fun _ => .const _) (fun _ _ => hu) (fun _ => .const _) j
  constructor
  · exact fun _ a d => (k a (fun _ hi =>
      High.sub_trans (d hi) (High.sub_symm (d zero_mem_delta)))).1
  · exact fun _ a d => (k a (fun _ hi =>
      High.sub_trans (d hi) (High.sub_symm (d zero_mem_delta)))).2

end Post.Warp
end

/-!
## Liftability in families
-/

namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

open Set

section

variable {A S : Type} [Reps A S]

/-- Family of posts. -/
structure Mast (s : Set A) (m : ℝ) (p : A → Post) : Prop where
  lifts : LiftsOn p s
  mild : ∀ i ∈ s, (p i).Mild m

variable {X T : Type} [Reps X T] [Prices X] [Arcs X] [Sub X]

/-- Jointly lifting family of envelopes. -/
structure Cargo (s : Set A) (m : ℝ) (u : A → X → KC) : Prop where
  lifts : LiftsOn (Function.uncurry u) (s ×ˢ univ)
  band : ∀ i ∈ s, Band m (u i)

variable {s : Set A} {p : A → Post} {u : A → X → KC} {m : ℝ}
  {B V : Type} [Reps B V] {t : Set B}

theorem Mast.comp (hp : Mast s m p) {f : B → A} (hf : LiftsOn f t) (hm : MapsTo f t s) :
    Mast t m (fun i => p (f i)) := ⟨hp.lifts.comp hf hm, fun _ hi => hp.mild _ (hm hi)⟩

theorem Cargo.comp (hu : Cargo s m u) {f : B → A} (hf : LiftsOn f t) (hm : MapsTo f t s) :
    Cargo t m (fun i => u (f i)) :=
  ⟨hu.lifts.comp ((hf.comp (.fst .id) (fun _ hi => hi.1)).pair (.snd .id))
    (fun _ hi => ⟨hm hi.1, trivial⟩), fun _ hi => hu.band _ (hm hi)⟩

theorem Mast.mono (hp : Mast s m p) {t} (ht : t ⊆ s) : Mast t m p :=
  ⟨hp.lifts.mono ht, fun i hi => hp.mild i (ht hi)⟩

theorem Cargo.mono (hu : Cargo s m u) {t} (ht : t ⊆ s) : Cargo t m u :=
  ⟨hu.lifts.mono (fun _ hi => ⟨ht hi.1, trivial⟩), fun i hi => hu.band i (ht hi)⟩

theorem Mast.const {p : Post} (hp : p.Mild m) : Mast s m (fun _ => p) :=
  ⟨.const _, fun _ _ => hp⟩

theorem Cargo.const {u : X → KC} (hu : Band m u) : Cargo s m (fun _ => u) :=
  ⟨show LiftsOn (fun z : A × X => u z.2) _ from .post (.snd .id) hu.lifts, fun _ _ => hu⟩

theorem Cargo.eval (hu : Cargo s m u) {x : A → X} (hx : LiftsOn x s) :
    LiftsOn (fun i => u i (x i)) s :=
  hu.lifts.comp (.pair .id hx) (fun _ hi => ⟨hi,trivial⟩)

end

variable {A S : Type} [Reps A S] {s : Set A}
  {x : A → Sp} {p : A → Post} {m : ℝ}

theorem lift_spin {r : A → KS3} (hr : LiftsOn (fun i => (r i).1) s) (hx : LiftsOn x s) :
    LiftsOn (fun i => spin (r i) (x i)) s :=
  free_spMat.lifts (free_qmat.lifts hr) hx

theorem lift_phase {θ : A → K} (ht : LiftsOn θ s) (hx : LiftsOn x s) :
    LiftsOn (fun i => KSpin.phase (θ i) (x i)) s :=
  free_spC.lifts ht.phase hx

theorem lift_erg (hx : LiftsOn x s) : LiftsOn (fun i => erg (x i)) s := by
  simp only [erg_eq, div_eq_mul_inv]
  exact (hx.pairZ hx).mul (.const _)

namespace Mast

variable (hp : Mast s m p)
include hp

theorem frm : LiftsOn (fun i => (p i).L.frm) s :=
  (liftsOn_line_iff.mp (liftsOn_post_iff.mp hp.lifts).1).1

theorem time : LiftsOn (fun i => (p i).L.τ) s :=
  (liftsOn_line_iff.mp (liftsOn_post_iff.mp hp.lifts).1).2.1

theorem beta : LiftsOn (fun i => (p i).L.β) s :=
  (liftsOn_line_iff.mp (liftsOn_post_iff.mp hp.lifts).1).2.2

theorem freqL : LiftsOn (fun i => (p i).f) s :=
  (liftsOn_post_iff.mp hp.lifts).2.2

theorem cL : LiftsOn (fun i => C (p i)) s := hp.freqL.sqrt

theorem absB : LiftsOn (fun i => R (p i)) s := hp.beta.abs

theorem sig : LiftsOn (fun i => (p i).L.σ) s :=
  hp.beta.div hp.absB (fun _ hi => R_ne (hp.mild _ hi))

theorem frameL : LiftsOn (fun i => frame (p i)) s :=
  hp.frm.mul ((liftsOn_post_iff.mp hp.lifts).2.1.post KS3.lifts_az)

theorem ax (hx : LiftsOn x s) : LiftsOn (fun i => axes (p i) (x i)) s :=
  lift_spin (r:=fun i => (frame (p i))⁻¹)
    (Breeze.free_conjQ.lifts hp.frameL.ksph_val) hx

theorem e (hx : LiftsOn x s) : LiftsOn (fun i => (p i).energy (x i)) s := by
  simp only [e_eq]
  exact ((hp.ax hx).apply 0).mul hp.cL

theorem d (hx : LiftsOn x s) : LiftsOn (fun i => (p i).azimuth (x i)) s := by
  simp only [d_eq]
  exact ((hp.ax hx).apply 1).div hp.cL (fun _ hi => C_ne (hp.mild _ hi))

theorem b (hx : LiftsOn x s) : LiftsOn (fun i => (p i).slope (x i)) s := by
  simp only [b_eq]
  exact ((hp.ax hx).apply 3).div hp.cL (fun _ hi => C_ne (hp.mild _ hi))

theorem rr (hx : LiftsOn x s) : LiftsOn (fun i => (p i).roll (x i)) s := by
  simp only [s_eq]
  exact ((hp.ax hx).apply 2).div ((LiftsOn.const _).mul hp.cL)
    (fun _ hi => mul_ne_zero two_ne_zero (C_ne (hp.mild _ hi)))

theorem ampL {y : A → K} (hy : LiftsOn y s) (ny : ∀ i ∈ s, y i ≠ 0) :
    LiftsOn (fun i => amp (p i) (y i)) s :=
  (hp.absB.div ((LiftsOn.const _).mul hy)
    (fun _ hi => mul_ne_zero two_ne_zero (ny _ hi))).sqrt

theorem from_ax {y : A → Sp} (hy : LiftsOn (fun i => axes (p i) (y i)) s) :
    LiftsOn y s :=
  (lift_spin hp.frameL.ksph_val hy).congr (fun _ _ => spin_spin_inv ..)

theorem pos : LiftsOn (fun i => (p i).Z) s := by
  apply hp.from_ax
  simp only [axes_Z]
  apply LiftsOn.pi
  intro j
  fin_cases j
  · exact (LiftsOn.const _).mul hp.cL
  all_goals exact LiftsOn.const 0

theorem mom : LiftsOn (fun i => (p i).ζ) s := by
  apply hp.from_ax
  simp only [axes_ζ]
  apply LiftsOn.pi
  intro j
  fin_cases j
  · exact hp.time.mul hp.cL
  · exact hp.beta.mul hp.cL
  all_goals exact LiftsOn.const 0

variable [FourierTheory] {u : A → Tile} {v : A → Taper}

theorem fluteL (hu : Cargo s m u) {q : A → Flute} (hq : LiftsOn q s) :
    LiftsOn (fun i => flute (p i) (u i) (q i)) s :=
  lifts_flute hp.mild hp.sig hu.band hu.lifts hq

theorem emitL (hv : Cargo s m v) (hu : Cargo s m u) (hx : LiftsOn x s) :
    LiftsOn (fun i => (p i).emit (v i) (u i) (x i)) s := by
  have q := hp.ax hx
  have hh : LiftsOn (fun i => H (p i) (x i)) s :=
    (hp.time.mul (lift_erg hx)).add
      ((hp.beta.div (.const _) (fun _ _ => two_ne_zero)).mul
        (((q.apply 2).mul (q.apply 3)).sub ((q.apply 0).mul (q.apply 1))))
  have a := hp.ampL hp.freqL (fun i hi => (hp.mild i hi).freq.pos.ne')
  have f := hp.fluteL hu (((hp.d hx).pair (hp.b hx)).pair (hp.absB.mul (hp.e hx)))
  exact (((a.ofK.mul hh.phase).mul (hv.eval (hp.rr hx))).mul f).congr
    (fun _ hi => (emit_formula (hp.mild _ hi) ..).symm)

variable [IntegrationTheory] [PolarTheory] [KIPTheory]
variable {ℓ : K} {r : ℝ}

theorem blow_local (hx : LiftsOn x s)
    (near : ∀ i ∈ s, Near r m ℓ (p i) (x i))
    (hv : Cargo s m v) (hu : Cargo s m u) (j : Fin 2) :
    LiftsOn (fun i => (p i).blowup ℓ j (v i) (u i) (x i)) s := by
  have y := hp.ax hx
  have e : LiftsOn (fun i => ene (p i) ℓ (x i)) s :=
    (hp.e hx).add ((LiftsOn.const _).mul (lift_erg hx))
  have f : LiftsOn (fun i => freq (p i) ℓ (x i)) s :=
    hp.freqL.add ((LiftsOn.const _).mul e)
  have nz i hi := (near i hi).freq_ok.pos.ne'
  have la : LiftsOn (fun i => lat (p i) ℓ (x i)) s :=
    ((hp.cL.mul (y.apply 3)).add
      ((LiftsOn.const _).mul (((y.apply 0).mul (y.apply 3)).sub
        ((y.apply 1).mul (y.apply 2))))).div f nz
  have two : ∀ _i ∈ s, (2:K) ≠ 0 := fun _ _ => two_ne_zero
  have nzl i hi := (near i hi).hl.ne_zero
  have φ {t} (ht : t = 1 ∨ t = -1) : LiftsOn (fun i => phi (p i) ℓ (x i) t) s := by
    have a := ((y.apply 0).sub ((LiftsOn.const t).mul (y.apply 3))).div (.const _) two
    have b := ((y.apply 2).add ((LiftsOn.const t).mul (y.apply 1))).div (.const _) two
    have dn := hp.cL.add ((LiftsOn.const ℓ).mul a)
    exact (((LiftsOn.const _).mul b).div dn (fun _ hi => ((near _ hi).dp ht).ne')).arctan.div
      (.const _) nzl
  have lngL := (φ (.inl rfl)).sub (φ (.inr rfl))
  have sL := ((φ (.inl rfl)).add (φ (.inr rfl))).div (.const _) two
  have phL : LiftsOn (fun i => ph (p i) ℓ (x i)) s :=
    (hp.time.mul (lift_erg hx)).add
      (((hp.beta.mul hp.freqL).mul (lngL.sub (hp.d hx))).div (.const _) nzl)
  have st := hp.fluteL hu ((lngL.pair la).pair (hp.absB.mul e))
  have c := ((((hp.ampL f nz).ofK.mul phL.phase).mul (hv.eval sL)).mul st)
  have tw := ((LiftsOn.const (winding j)).mul ((LiftsOn.const ℓ).mul sL)).phase
  exact (tw.mul c).congr (fun i hi => ((near i hi).blow _ _ (hu.band i hi)).symm)

theorem blowL (hr : WarpPitch r m ℓ) (hv : Cargo s m v) (hu : Cargo s m u)
    (hx : LiftsOn x s) (j : Fin 2) :
    LiftsOn (fun i => (p i).blowup ℓ j (v i) (u i) (x i)) s := by
  obtain ⟨n,mn,en⟩ := exists_between (show m < r/10^6 by rlinear [hr.room])
  have h : WarpPitch r n ℓ :=
    ⟨⟨hr.pos,hr.price,by rlinear [mn,hr.nonneg], by rlinear [mn,en,hr.nonneg]⟩,
      by rlinear [en]⟩
  refine LiftsOn.glue₂ (.high hx (-10*n)) (.not_price hx (-2*m)) ?_ ?_ ?_
  · intro i _
    by_cases q : Price (-2*m) (x i)
    · exact .inl (q.high (by rlinear [mn,hr.nonneg]))
    · exact .inr q
  · let t := {i ∈ s | High (-10*n) (x i)}
    have ts : t ⊆ s := fun _ hi => hi.1
    have g : Mast t n p :=
      ⟨hp.lifts.mono ts, fun i hi => (hp.mild i (ts hi)).mono mn.le⟩
    exact g.blow_local (hx.mono ts) (fun _ hi => ⟨h,g.mild _ hi,hi.2.price⟩)
      ⟨(hv.mono ts).lifts, fun i hi => (hv.band i (ts hi)).mono mn.le mn.le⟩
      ⟨(hu.mono ts).lifts, fun i hi => (hu.band i (ts hi)).mono mn.le mn.le⟩ j
  · refine (LiftsOn.const 0).congr fun i hi => ?_
    exact (by_contra fun hn => hi.2 (support_blow hr (hp.mild i hi.1)
      (hv.band i hi.1) (hu.band i hi.1) hn)).symm

end Mast

theorem Cargo.relax {X T : Type} [Reps X T] [Prices X] [Arcs X] [Sub X] {u : A → X → KC}
    (hu : Cargo s m u) {n} (h : m ≤ n) : Cargo s n u :=
  ⟨hu.lifts, fun i hi => (hu.band i hi).mono h h⟩

theorem Mast.relax (hp : Mast s m p) {n} (h : m ≤ n) : Mast s n p :=
  ⟨hp.lifts, fun i hi => (hp.mild i hi).mono h⟩

end Post.Warp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
