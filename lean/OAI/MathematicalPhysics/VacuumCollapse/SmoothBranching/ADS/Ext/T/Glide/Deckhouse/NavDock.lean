module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse.NavTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Global meridian localization

For taking the pitch of an arbitrary Cartesian point, we localize
first by spherical radius and altitude; in particular we can stay
away from the axis. This avoids cuts in the definition, since a
canonical point with given (clipped) radius and altitude can always
be constructed. If it turns out to yield small meridian coordinates,
we are in the belt and this localization had no effect.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith

section

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Swift

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

local notation "Z" => KV 2
local notation "X" => KV 4

open AxK

/-- Canonical point with controlled radius and altitude. -/
def patchR (r t : ℝ) : V 4 :=
  let s := 3+stop (1/20) (r-3)
  let b := stop (1/20) t
  vec4 0 (Real.sqrt (s^2 - b^2)) 0 b

def patch [Zoom] (r t : K) : X :=
  let s := 3+stop (1/20) (r-3)
  let b := stop (1/20) t
  vec4 0 (K.sqrt (s^2 - b^2)) 0 b

lemma patchR_cont : Continuous (uncurry patchR) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [uncurry, patchR, stop] <;> fun_prop

lemma patchR_rad (r t) : Ax.srad (patchR r t) = 3+stop (1/20) (r-3) := by
  have a := (abs_le.mp (stop_bound (h:=(1:ℝ)/20) (by karith) (r-3))).1
  have b := stop_bound (h:=(1:ℝ)/20) (by karith) t
  have k : 0 ≤ 3+stop (1/20) (r-3) := by linarith
  rw [← sq_eq_sq₀ (Ax.srad_nonneg _) k, Ax.srad_sq]
  simp only [patchR]
  change Real.sqrt _ ^ 2 + 0^2 + _ = _
  rw [Real.sq_sqrt]
  · simp
  exact sub_nonneg.mpr (sq_le_sq' (by linarith [(abs_le.mp b).1]) (by linarith [(abs_le.mp b).2]))

lemma patchR_cyl (r t) : 0 < Ax.cylrad (patchR r t) := by
  have k := Ax.srad_sq' (patchR r t)
  rw [patchR_rad] at k
  have h : |patchR r t 3| < 3+stop (1/20) (r-3) :=
    (stop_bound (by karith) t).trans_lt (by
      linarith [(abs_le.mp (stop_bound (h:=(1:ℝ)/20) (by karith) (r-3))).1])
  have e := sq_lt_sq.mpr (h.trans_le (le_abs_self _))
  exact (sq_pos_iff.mp (by linarith) : Ax.cylrad (patchR r t) ≠ 0).symm.lt_of_le
    (Ax.cylrad_nonneg _)

private lemma odd_abs {f : ℝ → ℝ} (h : Monotone f) (k : ∀ x, f (-x) = -f x)
    {t u} (e : |t| ≤ |u|) : |f t| ≤ |f u| := by
  have s (x) : f |x| = |f x| := by simp only [abs_eq_max_neg, h.map_max, k]
  rw [← s, ← s]
  exact h e

lemma patchR_lat (r) {t u} (e : |t| ≤ |u|) :
    |Ax.latitude (patchR r t)| ≤ |Ax.latitude (patchR r u)| := by
  have alt : |patchR r t 3| ≤ |patchR r u 3| :=
    odd_abs (stop_mono _) (stop_neg (by karith)) e
  have k (v) := Ax.srad_sq' (patchR r v)
  simp only [patchR_rad] at k
  have a := patchR_cyl r t
  have b := patchR_cyl r u
  unfold Ax.latitude
  apply odd_abs Real.arctan_mono Real.arctan_neg
  rw [abs_div, abs_div, abs_of_pos a, abs_of_pos b]
  refine div_le_div₀ (abs_nonneg _) alt b ((sq_le_sq₀ b.le a.le).mp ?_)
  karith [k t, k u, sq_le_sq.mpr alt]

lemma patchR_neg (r t) :
    Ax.latitude (patchR r (-t)) = -Ax.latitude (patchR r t) := by
  have a : patchR r (-t) 3 = -patchR r t 3 := stop_neg (by karith) _
  have e : Ax.cylrad (patchR r (-t)) = Ax.cylrad (patchR r t) := by
    simp [Ax.cylrad, patchR, stop_neg (by karith : (0:ℝ) ≤ 1/20), -one_div]
  rw [Ax.latitude, a, e, neg_div, Real.arctan_neg]
  rfl

lemma sradR_lip (x y) : |Ax.srad x - Ax.srad y| ≤ 2*‖x-y‖ :=
  (abs_rad_sub_rad_le ..).trans ((rad_le _).trans (mul_le_mul
    (Real.sqrt_le_iff.mpr (by norm_num)) (norm_sp_le (x-y)) (norm_nonneg _) (by norm_num)))

def collarR (x) := |Ax.srad x - 3| ≤ 1/20 ∧ |x 3| ≤ 1/20

section

variable [Request] [Design] [Block] [Ridge] [Loop] (a : BeltR)

def safeR (x) := a.find (patchR (Ax.srad x) (x 3))

lemma safeR_eq {x} (h : collarR x) : safeR a x = a.find x := by
  let y := patchR (Ax.srad x) (x 3)
  have s : Ax.srad y = Ax.srad x := by rw [patchR_rad, stop_eq h.1, add_sub_cancel]
  have t : y 3 = x 3 := stop_eq h.2
  have k : Ax.cylrad y = Ax.cylrad x := by
    rw [← sq_eq_sq₀ (Ax.cylrad_nonneg _) (Ax.cylrad_nonneg _)]
    have e := Ax.srad_sq' y
    rw [t, s, Ax.srad_sq'] at e
    exact (add_right_cancel e).symm
  change a.find y = _
  rw [BeltR.find, BeltR.find, s, Ax.latitude, Ax.latitude, k, t]

lemma findR_zero (r t) : a.find (patchR r t) 0 =
    a.len⁻¹ * (Atlas.Raw.distance a.spin a.rad (3+stop (1/20) (r-3)) - a.origin 0) := by
  rw [BeltR.find, patchR_rad]; rfl

lemma findR_one (r t) : a.find (patchR r t) 1 =
    a.len⁻¹ * (a.rad * Ax.latitude (patchR r t)) := by
  change _ * (a.rad * Ax.latitude (patchR r t) - 0) = _
  rw [sub_zero]

lemma findR_order (r) {t u} (e : |t| ≤ |u|) :
    |a.find (patchR r t) 1| ≤ |a.find (patchR r u) 1| := by
  rw [findR_one, findR_one]
  simp only [abs_mul]
  gcongr 2
  exact patchR_lat r e

lemma safeR_rev (x) : safeR a (Ax.rev x) = revZ (safeR a x) := by
  rw [safeR, safeR, Ax.srad_rev, show Ax.rev x 3 = -x 3 from rfl]
  ext i
  fin_cases i
  · change a.find _ 0 = a.find _ 0
    rw [findR_zero, findR_zero]
  change a.find _ 1 = -a.find _ 1
  rw [findR_one, findR_one, patchR_neg, mul_neg, mul_neg]

end

variable [Zoom]

private lemma fraction : Reads ((1:K)/20) ((1:ℝ)/20) := Reads.one.div (.ofNat 20) (by karith)

lemma read_patch {r t : K} {s u : Hy ℝ} (hr : Reads r s) (ht : Reads t u) :
    Reads (patch r t) (patchR s u) := by
  intro i
  have a := (Reads.ofNat 3).add (read_stop fraction (hr.sub (.ofNat 3)))
  have b := read_stop fraction ht
  fin_cases i
  · exact Reads.zero (A:=K)
  · exact ((a.pow 2).sub (b.pow 2)).sqrt
  · exact Reads.zero (A:=K)
  exact b

def Collar (x) := |srad x - 3| ≤ 1/20 ∧ |x 3| ≤ 1/20
def Deep (x) := |srad x - 3| ≤ 0.000001 ∧ |x 3| ≤ 0.000001

variable [AxK.Theory]

lemma patch_rad (r t) : srad (patch r t) = 3+stop (1/20) (r-3) :=
  (model_srad trivial (read_patch (.rep r) (.rep t))).eq
    ((Reads.ofNat 3).add (read_stop fraction ((Reads.rep r).sub (.ofNat 3))))
    (.of_forall (patchR_rad ..))

lemma patch_collar (r t) : Collar (patch r t) :=
  have k := stop_bound (by karith : (0:K) ≤ 1/20)
  ⟨by rw [patch_rad, add_sub_cancel_left]; exact k _, k _⟩

lemma srad_lip (x y) : |srad x - srad y| ≤ 2*size (x-y) :=
  ((model_srad trivial (.rep x)).sub (model_srad trivial (.rep y))).abs.le
    ((Reads.ofNat 2).mul (read_size ((Reads.rep x).sub (.rep y))))
    (.of_forall (sradR_lip ..))

lemma deep_near {x y} (hx : Deep x) (hy : size (y-x) ≤ 1/100) :
    |srad y - 3| < 1/20 ∧ |y 3| < 1/20 := by
  constructor
  · apply (abs_sub_le _ (srad x) _).trans_lt
    karith [srad_lip y x, hy, hx.1]
  have e : |y 3 - x 3| ≤ 1/100 := (entry _ _).trans hy
  karith [abs_sub_abs_le_abs_sub (y 3) (x 3), e, hx.2]

lemma deep_patch {x : X} (h : Deep (patch (srad x) (x 3))) : Collar x := by
  have k {t} (e : |stop ((1:K)/20) t| ≤ 0.000001) : |t| ≤ 1/20 := by
    have u := e.trans_lt (by karith : (0.000001:K)<1/20)
    rw [← stop_lose u]; exact u.le
  obtain ⟨a, b⟩ := h
  rw [patch_rad, add_sub_cancel_left] at a
  exact ⟨k a, k b⟩

omit [AxK.Theory] in
lemma Deep.collar {x} (h : Deep x) : Collar x :=
  let k : (0.000001:K) ≤ 1/20 := by karith
  ⟨h.1.trans k, h.2.trans k⟩

omit [AxK.Theory] in
lemma small_size {n} {v : KV n} (h : High 0 v) : size v ≤ 1/100 := by
  obtain ⟨_, p, q⟩ := h
  have k := ((price_size.mp q).high p).abs_lt
    ((Shadows.one.div (.ofNat 100) (by norm_num)).low (by norm_num))
  rw [abs_of_pos (by norm_num : (0:K)<1/100)] at k
  exact le_trans (le_abs_self _) k.le

variable [Request] [Design] [Block] [Ridge] [Loop]

def safe (a : Belt) (x) := a.find (patch (srad x) (x 3))

lemma safe_eq (a) {x} (h : Collar x) : safe a x = a.find x := by
  let y := patch (srad x) (x 3)
  have s : srad y = srad x := by rw [patch_rad, stop_eq h.1, add_sub_cancel]
  have t : y 3 = x 3 := stop_eq h.2
  have k : cylrad y = cylrad x := by
    rw [← sq_eq_sq₀ (cylrad_nonneg _) (cylrad_nonneg _)]
    have e := srad_sq' y
    rw [t, s, srad_sq'] at e
    exact (add_right_cancel e).symm
  change a.find y = _
  rw [Belt.find, Belt.find, s, latitude, latitude, k, t]

/-- Scope of the regularity assumptions on the belt, and raw coherence. -/
structure Port (a : Belt) (b : Hy BeltR) (u : ℝ) : Prop where
  reg : a.Regular u
  link : a.Link b

namespace Port
variable {a : Belt} {b : Hy BeltR} {u : ℝ} (p : Port a b u)

include p

omit [AxK.Theory] in
lemma transfer : a.Transfer b := p.reg.transfer p.link

omit [AxK.Theory] in
lemma room {x} (hx : Collar x) : x ∈ Belt.room :=
  let k : (1:K)/20 ≤ 0.05 := by karith
  p.reg.room_of_near (hx.1.trans k) (hx.2.trans k)

lemma canon {r t : K} {s v : Hy ℝ} (hr : Reads r s) (ht : Reads t v) :
    Reads (a.find (patch r t)) (b.find (patchR s v)) :=
  p.transfer.find (p.room (patch_collar ..)) (read_patch hr ht)

lemma reads {x} {y : Hy (V 4)} (h : Reads x y) : Reads (safe a x) (safeR b y) :=
  p.canon (model_srad trivial h) (h 3)

lemma vertical {x y} (e : srad x = srad y) (h : |x 3| ≤ |y 3|) :
    safe a x 0 = safe a y 0 ∧ |safe a x 1| ≤ |safe a y 1| := by
  have t : ∃ v : Hy ℝ, Reads (x 3) v ∧ Ev (|v| ≤ |rep (y 3)|) := by
    rcases h.eq_or_lt with h|h
    · rcases abs_eq_abs.mp h with k|k
      · rw [k]; exact ⟨_, .rep _, .of_forall le_rfl⟩
      rw [k]; exact ⟨_, (Reads.rep _).neg, .of_forall (abs_neg _).le⟩
    exact ⟨_, .rep _, ((Reads.rep _).abs.ev_lt (Reads.rep _).abs h).mono le_of_lt⟩
  obtain ⟨v, t, hv⟩ := t
  unfold safe
  rw [e]
  have l := p.canon (.rep (srad y)) t
  have r := p.canon (.rep (srad y)) (.rep (y 3))
  exact ⟨(l 0).eq (r 0) (.of_forall (by intro; dsimp only; rw [findR_zero, findR_zero])),
    (l 1).abs.le (r 1).abs (hv.mono (findR_order b _))⟩

lemma continuous : Ev (Continuous (safeR b)) := by
  have cont : Ev (∀ r t, ContinuousAt b.find (patchR r t)) := by
    refine ev_forall.mpr fun r => ev_forall.mpr fun t => ?_
    -- Clip the inputs before representing them as symbols.
    obtain ⟨k, hk⟩ := Nav.bounded_reads (A:=K)
      (.of_forall (stop_bound (by karith : (0:ℝ) ≤ 1/20) (r-3)))
    obtain ⟨l, hl⟩ := Nav.bounded_reads (A:=K)
      (.of_forall (stop_bound (by karith : (0:ℝ) ≤ 1/20) t))
    have s := read_patch ((Reads.ofNat 3).add hk) hl
    have hr : Reads (patch (3+k) l) (patchR r t) := by
      refine s.congr (.of_forall ?_)
      intro
      unfold patchR
      dsimp only
      have h := stop_bound (by karith : (0:ℝ) ≤ 1/20)
      rw [add_sub_cancel_left, stop_eq (h (r-3)), stop_eq (h t)]
    exact (p.transfer.find_tame (p.room (patch_collar ..)) hr 0).1.mono fun h => h.continuousAt
  refine cont.mono fun h => continuous_iff_continuousAt.mpr fun x => ?_
  exact (h _ _).comp (f:=fun x => patchR (Ax.srad x) (x 3)) ((patchR_cont.comp
    (Ax.continuous_srad.prodMk (continuous_apply _))).continuousAt (x:=x))

variable {x : X} {z : Z}

omit [AxK.Theory] in
lemma send (t y) (hz : size z ≤ 20) : Deep (a.send t y z) :=
  ⟨(p.reg.send_near t y hz).1, (p.reg.send_near t y hz).2.2⟩

lemma safe_send (t y) (hz : size z ≤ 20) : safe a (a.send t y z) = z :=
  (safe_eq a (p.send t y hz).collar).trans (p.reg.find_send _ _ hz)

omit [AxK.Theory] in
lemma hit (h : Collar x) : ∃ t y, a.send t y (a.find x) = x :=
  p.reg.send_find (p.room h).1 (lt_of_lt_of_le (by karith) (p.room h).2)

lemma recover (h : size (safe a x) ≤ 20) :
    safe a x = a.find x ∧ ∃ t y, a.send t y (safe a x) = x := by
  obtain ⟨t, y, e⟩ := p.hit (patch_collar (srad x) (x 3))
  have hx : Collar x := deep_patch (by rw [← e]; exact p.send t y h)
  rw [safe_eq a hx]
  exact ⟨rfl, p.hit hx⟩

lemma deep (h : size (safe a x) ≤ 20) : Deep x := by
  obtain ⟨t, y, e⟩ := (p.recover h).2
  rw [← e]; exact p.send _ _ h

lemma pass [ArcTheory] (h : Deep x) :
    Pass (2*u) (safe a) (safeR b) x := by
  have hu := p.reg.w_nonneg
  have n : 0 ≤ 2*u := by positivity
  have l {y} (hy : y ∈ disc (2*u) x) :=
    deep_near h (small_size (mem_disc.mp (disc_anti n hy)))
  have c {y} (hy : y ∈ disc (2*u) x) : Collar y := ⟨(l hy).1.le, (l hy).2.le⟩
  have k := Pass.of_shift (p.reg.find_rate.shift hu) n
    p.transfer.find p.transfer.find_tame (fun _ hy => p.room (c hy))
  refine (k.congr (fun _ hy => (safe_eq a (c hy)).symm)).raw fun y hy v hv => ?_
  exact ((((model_srad trivial hv).sub (.ofNat 3)).abs.ev_lt fraction (l hy).1).and
    ((hv 3).abs.ev_lt fraction (l hy).2)).mono fun e => safeR_eq _ ⟨e.1.le, e.2.le⟩

omit [AxK.Theory] in
lemma passSend {x} (h : size (bot2 x) ≤ 2) : Pass 0 a.send4 b.send4 x := by
  refine Pass.of_shift p.reg.send_rate le_rfl p.transfer.send p.transfer.send_tame ?_
  intro y hy
  have k : size (bot2 y - bot2 x) ≤ 1/100 := by
    apply size_bound
    intro i
    fin_cases i
    · exact (entry (y-x) 2).trans (small_size (mem_disc.mp hy))
    exact (entry (y-x) 3).trans (small_size (mem_disc.mp hy))
  have r := size_add (bot2 y-bot2 x) (bot2 x)
  rw [sub_add_cancel] at r
  show size (bot2 y) ≤ 20
  karith [r, k, h]

omit p [Request] [Design] [Block] [Ridge] [Loop] [AxK.Theory] in
lemma gold (y v) : size (Belt.gold y v) ≤ 4*size v := by
  apply size_bound
  intro i
  fin_cases i
  · have k (j l) : |circle y j * v l| ≤ size v := by
      rw [abs_mul]
      exact (mul_le_mul ((entry _ j).trans (circle_bound y)) (entry _ l)
        (abs_nonneg _) (by karith)).trans (one_mul _).le
    change |K.real (√3)*(circle y 0*v 1 + circle y 1*v 2)| ≤ _
    have b : |K.real (√3)| ≤ 2 :=
      ((Shadows.real (√3)).abs.lt (.ofNat 2) (by
        rw [abs_of_nonneg (by positivity)]
        exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num))).le
    rw [abs_mul]
    refine (mul_le_mul b ((abs_add_le ..).trans (add_le_add (k 0 1) (k 1 2)))
      (abs_nonneg _) (by karith)).trans ?_
    exact le_of_eq (by karith)
  exact (entry v 3).trans (le_mul_of_one_le_left (size_pos _) (by karith))

lemma lip {y} (hx : size (safe a x) ≤ 20) (h : size (y-x) ≤ a.len) :
    size (safe a y - safe a x) ≤ 5*(size (y-x) / a.len) := by
  obtain ⟨t, s, e⟩ := (p.recover hx).2
  have len := p.reg.len_pos
  have k := deep_near (p.deep hx) (h.trans (p.reg.len_le.trans (by karith)))
  have d := p.reg.find_est t s hx
    (h.trans (le_mul_of_one_le_left len.le (by karith)))
  rw [e, add_sub_cancel, ← safe_eq a ⟨k.1.le, k.2.le⟩] at d
  rw [← mul_div_assoc, le_div_iff₀ len]
  have l := size_add (a.len • (safe a y - safe a x) - Belt.gold s (y-x)) (Belt.gold s (y-x))
  rw [sub_add_cancel, size_scale, abs_of_pos len] at l
  karith [gold s (y-x), d, l, size_pos (y-x)]

end Port

def middle {R : Type} (x : Fin 4 → R) := vec2 (x 1) (x 2)

omit [Request] [Design] [Block] [Ridge] [Loop] [AxK.Theory] in
lemma middle_lip (x y : X) : size (middle x - middle y) ≤ size (x-y) := by
  apply size_bound
  intro i; fin_cases i
  · exact entry (x-y) 1
  exact entry (x-y) 2

omit [Request] [Design] [Block] [Ridge] [Loop] [AxK.Theory] in
lemma ray_equal {r : K} (h : 0 < 1+r) {s t} (e : ray r s = ray r t) : Turn (s-t) :=
  (circle_equal ..).mp (smul_right_injective _ h.ne' e)

namespace Port
variable {a : Belt} {b : Hy BeltR} {u} (p : Port a b u) {z : Z}
include p

lemma longitude (t y) (hz : size z ≤ 20) :
    middle (a.send t y z) = ray (cylrad (a.send t y z)-1) y := by
  have h := p.reg.polar_mem t y hz
  rw [Belt.send, ray, add_sub_cancel, cylrad_polar h, polar_eq]
  ext i
  fin_cases i
  · exact (mul_assoc _ _ (K.cos y)).symm
  exact (mul_assoc _ _ (K.sin y)).symm

omit p in
lemma spin (a : Belt) (t z) {s y} (h : circle s = circle y) :
    a.send t s z = a.send t y z := by
  have hc : K.cos s = K.cos y := congrFun h 0
  have hs : K.sin s = K.sin y := congrFun h 1
  simp [Belt.send, polar_eq, Belt.polar, stack2, hc, hs]

end Port

/-! ## Raw fields for the final recipe -/

section
variable (u : Pin) (o : ℝ) (a : BeltR) (d : Roll ℝ)

def chartR (q : V 4) := a.send (q 0) (q 1) (d.z (q 2) 0 (q 3))
def pitchR (x) := dialR u o d (safeR a x)
def branchR (v : (ℝ × ℝ) × V 4) :=
  vec4 (v.2 0) (yawR v.1.1 (middle v.2)) (pitchR u o a d v.2)
    (yawR v.1.2 (baseR u o d (safeR a v.2)))

def maps (b : Boost ℝ) : Board.Maps where
  chart := chartR a d
  pitch := pitchR u o a d
  unchart := branchR u o a d
  gauss := outR u o d b
  ungauss := backR u o d b

omit [Zoom] [AxK.Theory] in
lemma plain (safe : Continuous (safeR a))
    (base : Continuous (fun z => radius (baseR u o d z))) :
    PlainPitch (pitchR u o a d) where
  continuous :=
    let k := base.comp safe
    continuous_const.sub (continuous_const.mul
      (continuous_const.min (continuous_const.max (k.sub continuous_const))))
  time t x := by rw [pitchR, pitchR, safeR, safeR, Ax.srad_shiftT]; rfl
  rot z x := by rw [pitchR, pitchR, safeR, safeR, Ax.srad_rot]; rfl
  rev x := by
    have e (z) : baseR u o d (revZ z) = revZ (baseR u o d z) := Lens.map_rev z
    rw [pitchR, pitchR, safeR_rev, dialR, e, Lens.Fit.radius_rev]; rfl

end

end

/-!
# Putting coordinates aboard

We fit the two meridian lenses to the physical chart and assemble
`Board.Theory`.

* The loop chart measures pitch exactly since the loop warp sends
  the pitch-angle pairs to rays.
* When the clipped pitch indicates proximity, meridian coordinates
  suffice globally (by the localization lemmas). They recover the
  physical point and the loop exactly modulo angle.
* Branch inversions resolve angles by `yaw`; hence cost and invertibility
  both follow.

-/

section

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Swift

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

section
variable [Zoom]

local notation "Z" => KV 2
local notation "X" => KV 4

open AxK

namespace Pilot

variable [Request] [Design] [Block] [Ridge] [Loop] (c : Pilot)
local notation "P" => c.u.ref
local notation "W" => c.u.wide
local notation "O" => c.b.orient
local notation "S" => K.real (rim c.u)
local notation "B" => Board.cost c.w

structure Trip (m : Hy Board.Maps) where
  tape : Hy BeltR
  fee : ℝ
  cheap : fee ≤ c.w
  port : Port c.a tape fee
  read : Board.Read c.b m
  boost : Hy (Boost ℝ)
  link : c.b.boost.Link boost
  recipe : Ev ((m : Board.Maps) = maps c.u c.o tape c.raw boost)

def chart (q : X) := c.a.send (q 0) (q 1) (c.r.z (q 2) 0 (q 3))

-- The local verification is uniformly under the assumptions of Board.

set_option linter.unusedSectionVars false

lemma cost : 0 ≤ B := by unfold Board.cost; exact mul_nonneg (by karith) c.nn

lemma loopRoom {p} (hp : c.u.Range p) : c.Room p 0 := c.plainRoom (c.band_inner hp)

lemma box {p} (hp : c.u.Range p) (s) : c.r.z p 0 s ∈ c.a.box :=
  c.follows.box s (c.full (c.loopRoom hp))

lemma high_range {p p'} (hp : c.b.Wide p) (h : High 0 (p'-p)) : c.u.Range p' := by
  unfold Spine.Wide at hp
  unfold Pin.Range
  karith [hp, c.rig.center, c.rig.wide, abs_sub_le p' p P,
    abs_sub_le p c.b.p₀ P, c.quiet h, c.positive]

variable [ArcTheory] [TransferTheory] [AxK.Theory]

def branch (v : (K × K) × X) :=
  vec4 (v.2 0) (yaw v.1.1 (middle v.2)) (c.dial (safe c.a v.2))
    (yaw v.1.2 (c.base (safe c.a v.2)))

namespace Trip

variable {c} {m : Hy Board.Maps} (t : c.Trip m)
variable {x y q : X} {p : K}
include t

lemma loaded : c.Loaded m :=
  ⟨t.read, t.boost, t.link, t.recipe.mono fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩

lemma two (hp : c.u.Range p) (s) : size (c.r.z p 0 s) ≤ 2 :=
  (t.port.reg.box_small (c.box hp s)).le

lemma twenty (hp : c.u.Range p) (s) : size (c.r.z p 0 s) ≤ 20 :=
  (t.two hp s).trans (by karith)

/-! ## Chart cost and formulas -/

lemma chart_ok (hq : c.u.Range (q 2)) :
    Pass B c.b.chart m.chart q ∧ c.b.chart q = c.chart q := by
  have I := Pass.id q le_rfl
  have z := ((I.apply 2).pair ((Pass.const le_rfl (.zero (A:=K))).pair (I.apply 3))).pre
    (c.path (c.loopRoom hq) (q 3))
  have j := I.mono c.cost2
  have a := Pass.v4 (j.apply 0) (j.apply 1) (z.apply 0) (z.apply 1)
  have k : Pass (2*c.w) c.chart (chartR t.tape c.raw) q := by
    have f := a.post (t.port.passSend (by exact t.two hq _))
    exact f
  have l := k.mono (v:=B) (by unfold Board.cost; karith [c.nn])
  exact l.replace (t.recipe.mono fun e => by rw [e]; rfl) t.read.chart

lemma chart_eq (hq : c.u.Range (q 2)) :
    c.b.chart q = c.a.send (q 0) (q 1) (c.r.z (q 2) 0 (q 3)) :=
  (t.chart_ok hq).2

lemma meridian (hq : c.u.Range (q 2)) :
    safe c.a (c.b.chart q) = c.r.z (q 2) 0 (q 3) := by
  rw [t.chart_eq hq]
  exact t.port.safe_send _ _ (t.twenty hq _)

lemma pose (hp : c.u.Range p) (s) : c.b.pose c.a p s = c.r.z p 0 s := by
  rw [Spine.pose, t.chart_eq (q:=vec4 0 0 p s) hp]
  exact t.port.reg.find_send _ _ (t.twenty hp s)

lemma time (hq : c.u.Range (q 2)) : c.b.chart q 0 = q 0 := by rw [t.chart_eq hq]; rfl

lemma longitude (hq : c.u.Range (q 2)) :
    middle (c.b.chart q) = ray (cylrad (c.b.chart q)-1) (q 1) := by
  rw [t.chart_eq hq]
  exact t.port.longitude _ _ (t.twenty hq _)

lemma locus (hq : c.u.Range (q 2)) :
    |cylrad (c.b.chart q)-3| < 1/100 ∧ |c.b.chart q 3| < 1/100 := by
  rw [t.chart_eq hq]
  have k := t.port.reg.send_near (q 0) (q 1) (t.twenty hq (q 3))
  exact ⟨k.2.1.trans_lt (by karith), k.2.2.trans_lt (by karith)⟩

lemma slide_eq (hq : c.u.Range (q 2)) (a b) :
    c.b.chart (slide a b q) = shiftT a (rot b (c.b.chart q)) := by
  have h : c.u.Range (slide a b q 2) := by simpa [slide]
  rw [t.chart_eq h, t.chart_eq hq, ← rot_shiftT]
  simpa [slide] using t.port.reg.send_shift a b (q 0) (q 1) (c.r.z (q 2) 0 (q 3))

lemma flip_eq (hq : c.u.Range (q 2)) :
    c.b.chart (Glide.flip q) = AxK.rev (c.b.chart q) := by
  rw [t.chart_eq (q:=Glide.flip q) hq, t.chart_eq hq]
  change c.a.send (-(q 0)) (-(q 1)) (c.r.z (q 2) 0 (-q 3)) = _
  rw [c.reverse (c.loopRoom hq)]
  exact t.port.reg.send_rev ..

/-! ## Pitch -/

lemma pitch_model (x : X) {v : Hy (V 4)} (h : Reads x v) :
    Reads (c.dial (safe c.a x)) (m.pitch v) := by
  exact (c.read_dial (t.port.reads h)).congr (t.recipe.mono fun e => by rw [e]; rfl)

lemma pitch (x) : c.b.pitch x = c.dial (safe c.a x) := by
  rw [t.read.pitch]
  exact readExt_eq (t.pitch_model x (.rep x))

lemma pitch_reads {v : Hy (V 4)} (h : Reads x v) : Reads (c.b.pitch x) (m.pitch v) := by
  rw [t.pitch]; exact t.pitch_model x h

lemma plain : Ev (PlainPitch m.pitch) := by
  let l := c.warp .plain
  filter_upwards [t.port.continuous, t.recipe, l.family] with i h e f
  rw [e]
  exact Deckhouse.plain _ _ _ _ h ((f.fit (p:=0) (by simpa using l.positive.le)).around)

lemma pitch_time (s x) : c.b.pitch (shiftT s x) = c.b.pitch x :=
  (t.pitch_reads (model_shiftT trivial ((Reads.rep s).pair (.rep x)))).eq
    (t.pitch_reads (.rep x)) (t.plain.mono fun h => h.time ..)

lemma pitch_rot (z x) : c.b.pitch (rot z x) = c.b.pitch x :=
  (t.pitch_reads (model_rot trivial ((Reads.rep z).pair (.rep x)))).eq
    (t.pitch_reads (.rep x)) (t.plain.mono fun h => h.rot ..)

lemma pitch_rev (x) : c.b.pitch (rev x) = c.b.pitch x :=
  (t.pitch_reads (model_rev trivial (.rep x))).eq
    (t.pitch_reads (.rep x)) (t.plain.mono fun h => h.rev ..)

lemma pitch_range (x) : |c.b.pitch x - c.b.p₀| ≤ 2*c.b.wide := by
  rw [t.pitch]; exact c.dial_range _

lemma pitch_chart (hq : c.u.Range (q 2)) : c.b.pitch (c.b.chart q) = q 2 := by
  rw [t.pitch, t.meridian hq]
  exact c.on_path hq _

lemma budget : 2*t.fee + 2*(2*c.w) ≤ B := by
  unfold Board.cost
  karith [t.cheap, c.nn]

lemma inside_small (h : c.Inside (safe c.a x)) : size (safe c.a x) ≤ 20 :=
  (c.short h).trans (by karith)

lemma pitch_ok (h : c.u.Range (c.b.pitch x)) : Pass B c.b.pitch m.pitch x := by
  rw [t.pitch] at h
  have s := t.port.pass (t.port.deep (t.inside_small (c.marked h).1))
  exact (((s.via (c.passDial h).1).mono t.budget).replace
    (t.recipe.mono fun e => by rw [e]; rfl) t.read.pitch).1

lemma pitch_price (x) : Price 0 (c.b.pitch x) := by rw [t.pitch]; exact c.dial_price _

lemma pitch_rate : Rate B (c.u.tube c.b) c.b.pitch where
  toAdapted := (Pass.gather (fun _ h => t.pitch_ok h)).toAdapted
  val _ _ _ _ := (t.pitch_price _).mono (neg_nonpos.mpr c.cost)

lemma pitch_raw : c.b.PitchRaw B m.pitch where
  plain := t.plain
  model _ _ _ := t.pitch_reads
  rate _ hx _ hv := (((t.pitch_ok (c.bandwidth _ hx)).rateZ (t.pitch_price _)).weaken
    (neg_nonpos.mpr c.cost) le_rfl) mem_disc_self hv

lemma pitch_step {r} (h : c.clip (safe c.a x) ≤ c.clip (safe c.a y))
    (hr : size (y-x) ≤ r) : |c.b.pitch x - c.b.pitch y| ≤ 100*(r/c.a.len) := by
  have len := t.port.reg.len_pos
  have hr0 := (size_pos _).trans hr
  by_cases e : r ≤ c.a.len
  · rw [t.pitch, t.pitch]
    rcases h.eq_or_lt with h|h
    · rw [c.dial_gap, h, sub_self, abs_zero]; positivity
    have k : c.Inside (safe c.a x) := h.trans_le (abs_le.mp (c.clip_pos _)).2
    rw [abs_sub_comm]
    apply (c.dial_lip _ _).trans
    have l := t.port.lip (t.inside_small k) (hr.trans e)
    karith [l, div_le_div_of_nonneg_right hr len.le,
      div_nonneg hr0 len.le]
  apply (abs_sub_le _ c.b.p₀ _).trans
  rw [abs_sub_comm c.b.p₀]
  have q : 1 ≤ r/c.a.len := (one_le_div len).mpr (le_of_not_ge e)
  karith [t.pitch_range x, t.pitch_range y, c.rig.sizes.wide_small, q]

lemma pitch_lip {r} (hr : size (y-x) ≤ r) :
    |c.b.pitch x - c.b.pitch y| ≤ 100*(r/c.a.len) :=
  (le_total (c.clip (safe c.a x)) (c.clip (safe c.a y))).elim (fun h => t.pitch_step h hr)
    fun h => by
      rw [abs_sub_comm]
      rw [size_rev] at hr; exact t.pitch_step h hr

/-! ## Angle anchors and branch inverses -/

lemma lon_lo (hq : c.u.Range (q 2)) : 2 ≤ 1+(cylrad (c.b.chart q)-1) := by
  karith [(abs_lt.mp (t.locus hq).1).1]

lemma lon_hi (hq : c.u.Range (q 2)) : 1+(cylrad (c.b.chart q)-1) ≤ 5 := by
  karith [(abs_lt.mp (t.locus hq).1).2]

lemma spoke (hq : c.u.Range (q 2)) :
    c.base (safe c.a (c.b.chart q)) = ray (c.baseDepth (q 2)) (q 3) := by
  rw [t.meridian hq]
  exact c.base_action (c.band_inner hq) _

lemma unchart_ok (hq : c.u.Range (q 2)) {a : K × K}
    (h : |q 1 - a.1| ≤ 2) (g : |q 3 - a.2| ≤ 2) :
    Pass B (uncurry c.b.unchart) m.unchart (a, c.b.chart q) ∧
    c.b.unchart a (c.b.chart q) = q := by
  have lo : 1/2 ≤ 1+(cylrad (c.b.chart q)-1) := (by karith : (1:K)/2 ≤ 2).trans (t.lon_lo hq)
  have hi := t.lon_hi hq
  have b := c.band_inner hq
  have d : c.dial (safe c.a (c.b.chart q)) = q 2 := by rw [← t.pitch, t.pitch_chart hq]
  have eq : c.branch (a, c.b.chart q) = q := by
    unfold branch; dsimp only
    rw [t.longitude hq, t.spoke hq, yaw_eq lo hi h, yaw_eq b.half b.hi g, d, t.time hq]
    exact tear q
  have hp : c.u.Range (c.dial (safe c.a (c.b.chart q))) := by rwa [d]
  have i := Pass.id (a, c.b.chart q) le_rfl
  have s := i.snd.pre (t.port.pass (t.port.deep (t.inside_small (c.marked hp).1)))
  have z := (s.via (c.passBase (c.err_inner hp))).mono t.budget
  have pitch := (s.via (c.passDial hp).1).mono t.budget
  have y₁ : Pass 0 (uncurry yaw) (uncurry yawR) (a.1, middle (c.b.chart q)) := by
    rw [t.longitude hq]; exact pass_yaw lo hi h
  have y₂ : Pass 0 (uncurry yaw) (uncurry yawR) (a.2, c.base (safe c.a (c.b.chart q))) := by
    rw [t.spoke hq]; exact pass_yaw b.half b.hi g
  have j := i.mono c.cost
  have l := (j.fst.fst.pair (Pass.v2 (j.snd.apply 1) (j.snd.apply 2))).post y₁
  have k : Pass B c.branch (branchR c.u c.o t.tape c.raw) (a, c.b.chart q) :=
    Pass.v4 (j.snd.apply 0) l pitch ((j.fst.snd.pair z).post y₂)
  obtain ⟨k', e⟩ := k.replace (t.recipe.mono fun e => by rw [e]; rfl) t.read.unchart
  exact ⟨k', e.trans eq⟩

lemma passBranch {v} (h : v ∈ c.b.branches) :
    Pass B (uncurry c.b.unchart) m.unchart v := by
  obtain ⟨a, x⟩ := v
  obtain ⟨q, hq, h, g, e⟩ := h
  change _ = x at e
  rw [← e]
  exact (t.unchart_ok (c.bandwidth _ hq) (a:=a) h.le g.le).1

lemma det (hq : q ∈ c.b.band) : (jac c.b.chart q).det ≠ 0 := by
  have h := c.bandwidth _ hq
  let a := (q 1, q 3)
  have k : HolAt (uncurry c.b.unchart) (a, c.b.chart q) :=
    ⟨_, (t.unchart_ok h (a:=a) (by simp [a]) (by simp [a])).1.hol⟩
  refine det_left (g:=c.b.unchart a) ⟨_, (t.chart_ok h).1.hol⟩
    (k.comp ((HolAt.const a).pair HolAt.id)) ?_
  refine (eventually_high_nhdsZ 0).mono fun x hx => ?_
  have d (i) := (c.quiet (hx.apply i)).le.trans
    (show W/10 ≤ 2 by karith [c.tiny])
  exact (t.unchart_ok (c.high_range hq (hx.apply 2)) (a:=a) (d 1) (d 3)).2

lemma deck {v : X} (hq : c.u.Range (q 2)) (hv : c.u.Range (v 2)) :
    c.b.chart q = c.b.chart v ↔ Deck (q-v) := by
  constructor
  · intro e
    have time : q 0 = v 0 := by rw [← t.time hq, e, t.time hv]
    have p : q 2 = v 2 := by rw [← t.pitch_chart hq, e, t.pitch_chart hv]
    refine ⟨sub_eq_zero.mpr time, ray_equal ((by karith : (0:K)<2).trans_le (t.lon_lo hq)) ?_,
      sub_eq_zero.mpr p, ray_equal (c.band_inner hq).pos ?_⟩
    · rw [← t.longitude hq, e, t.longitude hv]
    rw [← t.spoke hq, e, t.spoke hv, p]
  rintro ⟨h₀, h₁, h₂, h₃⟩
  have time : q 0 = v 0 := sub_eq_zero.mp h₀
  have p : q 2 = v 2 := sub_eq_zero.mp h₂
  have turn : Turn (q 3-v 3) := h₃
  have s := c.turn_z (c.loopRoom hv) (v 3) turn
  rw [add_sub_cancel] at s
  rw [t.chart_eq hq, t.chart_eq hv, time, p, s]
  exact Port.spin _ _ _ ((circle_equal ..).mpr h₁)

lemma onto (hx : x ∈ c.b.tube) : ∃ q ∈ c.b.band, c.b.chart q = x := by
  have h := c.bandwidth _ hx
  have hp := h
  rw [t.pitch] at h
  obtain ⟨i, r, _⟩ := c.marked h
  obtain ⟨τ, y, e⟩ := (t.port.recover (t.inside_small i)).2
  obtain ⟨s, k⟩ := ray_exists (c.base (safe c.a x))
  let p := c.b.pitch x
  have z : c.r.z p 0 s = safe c.a x := by
    apply (c.warp .plain).injective c.zero.lt
    change c.base _ = c.base _
    rw [c.base_action (c.band_inner hp)]
    rw [← t.pitch] at r
    exact (congrArg (ray · s) r.symm).trans k
  let q := vec4 τ y p s
  refine ⟨q, hx, (t.chart_eq (q:=q) hp).trans ?_⟩
  exact (congrArg (c.a.send τ y) z).trans e

lemma branch_near (hq : c.u.Range (q 2)) (hy : y ∈ c.b.tube)
    {r} (h : size (y-c.b.chart q) ≤ r) (small : 100*r < c.a.len) :
    ∃ v ∈ c.b.band, c.b.chart v = y ∧ ∀ i, |v i-q i| ≤ 100*(r/c.a.len) := by
  obtain ⟨n, mn, rfl⟩ := t.onto hy
  have hn := c.bandwidth _ mn
  have len := t.port.reg.len_pos
  have r0 := (size_pos _).trans h
  have rr : r ≤ r/c.a.len :=
    (le_div_iff₀ len).mpr (mul_le_of_le_one_right r0
      (t.port.reg.len_le.trans (by karith)))
  obtain ⟨z, ez, hz⟩ := ray_close (a:=q 1) (s:=n 1)
    ((by karith : (0.99:K) ≤ 2).trans (t.lon_lo hq))
    ((by karith : (0:K)<2).trans_le (t.lon_lo hn))
  rw [← t.longitude hq, ← t.longitude hn] at hz
  obtain ⟨s, es, hs⟩ := ray_close (a:=q 3) (s:=n 3)
    (c.band_inner hq).lo (c.band_inner hn).pos
  rw [← t.spoke hq, ← t.spoke hn] at hs
  let v := vec4 (n 0) z (n 2) s
  refine ⟨v, mn, (t.deck (q:=v) hn hn).mpr
    ⟨sub_self _, (circle_equal ..).mp ez, sub_self _, (circle_equal ..).mp es⟩, ?_⟩
  intro i
  fin_cases i
  · have k := (entry _ 0).trans h
    rw [Pi.sub_apply, t.time hq, t.time hn] at k
    exact k.trans (by karith [rr, r0])
  · refine hz.trans ?_
    karith [(middle_lip ..).trans h, rr, r0]
  · have k := t.pitch_lip h
    rw [t.pitch_chart hq, t.pitch_chart hn, abs_sub_comm] at k
    exact k
  refine hs.trans ?_
  have x : size (safe c.a (c.b.chart q)) ≤ 20 := by
    rw [t.meridian hq]; exact t.twenty hq _
  have l := t.port.lip x (h.trans (by karith [small, r0]))
  unfold base
  karith [(c.warp .plain).lip c.zero.lt
    (safe c.a (c.b.chart n)) (safe c.a (c.b.chart q)),
    l, div_le_div_of_nonneg_right h len.le, rr, r0]

/-! ## Chart size and derivative -/

lemma mer_gap (hq : c.u.Range (q 2)) (hy : c.u.Range (y 2)) :
    size (c.r.z (q 2) 0 (q 3) - c.r.z (y 2) 0 (y 3)) ≤
      1.1 * (|q 3-y 3| + |q 2-y 2|) := by
  have r := c.band_inner hq
  apply ((c.warp .plain).inverse c.zero.lt ..).trans
  change 1.001*size (c.base _ - c.base _) ≤ _
  rw [c.base_action r, c.base_action (c.band_inner hy)]
  let a := c.baseDepth (q 2)
  have j : size (ray a (q 3) - ray a (y 3)) ≤ 1.01*|q 3-y 3| := by
    rw [ray, ray, ← smul_sub, size_scale]
    refine mul_le_mul ?_ (circle_lip ..) (size_pos _) (by karith)
    exact (abs_add_le ..).trans ((add_le_add abs_one.le r.small).trans (by karith))
  have l := (size_tri _ _ _).trans (add_le_add j
    (ray_gap a (c.baseDepth (y 2)) (y 3)))
  unfold a at l
  rw [c.base_gap, abs_sub_comm (y 2)] at l
  karith [l, abs_nonneg (q 2-y 2), abs_nonneg (q 3-y 3)]

lemma gap (hq : c.u.Range (q 2)) (hy : c.u.Range (y 2)) :
    size (c.b.chart q - c.b.chart y) ≤ 5*max |q 0-y 0| |q 1-y 1| +
      3*c.a.len*(|q 3-y 3| + |q 2-y 2|) := by
  rw [t.chart_eq hq, t.chart_eq hy]
  apply (t.port.reg.send_lip _ _ _ _ (t.twenty hq _) (t.twenty hy _)).trans
  have pos := t.port.reg.len_pos
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (t.mer_gap hq hy) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by karith [pos]) (by positivity)

lemma chart_lip (hq : c.u.Range (q 2)) (hy : c.u.Range (y 2))
    {r} (k : ∀ i, |q i-y i| ≤ r) (i) : |c.b.chart q i - c.b.chart y i| ≤ 100*r := by
  apply ((entry _ i).trans (t.gap hq hy)).trans
  have h := mul_le_mul (show 3*c.a.len ≤ 1 by karith [t.port.reg.len_le])
    (add_le_add (k 3) (k 2)) (by positivity) (by karith)
  karith [h, max_le (k 0) (k 1), (abs_nonneg _).trans (k 0)]

lemma jac_small (hq : q ∈ c.b.band) (i j) (hj : 2 ≤ j) :
    |jac c.b.chart q i j| ≤ 3*c.a.len := by
  have h := c.bandwidth _ hq
  have k : HolAt (fun x => c.b.chart x i) q := ⟨_, ((t.chart_ok h).1.apply i).hol⟩
  refine deriv_bound (k.hasDifZ (Pi.single j 1)) ?_
  refine (eventually_high_nhdsZ 0).mono fun s hs => ?_
  let v : X := q+s • Pi.single j 1
  have e (l) : v l-q l = if l=j then s else 0 := by
    simp [v, Pi.single_apply]
  have hv : c.u.Range (v 2) := by
    by_cases a : 2=j
    · apply c.high_range hq
      rw [e, ite_eq_left a]
      simpa using hs
    rw [sub_eq_zero.mp ((e 2).trans (ite_eq_right a))]
    exact h
  apply ((entry _ i).trans (t.gap hv h)).trans
  simp only [e]
  fin_cases j <;> simp +decide at hj ⊢

lemma charted : c.b.Charted B where
  pitch_chart h := t.pitch_chart (c.bandwidth _ h)
  onto := t.onto
  chart_eq h k := t.deck (c.bandwidth _ h) (c.bandwidth _ k)
  unchart_chart h e f := (t.unchart_ok (c.bandwidth _ h) e.le f.le).2
  time h := t.time (c.bandwidth _ h)
  longitude h :=
    have e := t.longitude (c.bandwidth _ h)
    by
      rw [ray, add_sub_cancel] at e
      exact ⟨congrFun e 0, congrFun e 1⟩
  locus h := by
    obtain ⟨_, k, rfl⟩ := t.onto h
    exact t.locus (c.bandwidth _ k)
  chart_slide h := t.slide_eq (c.bandwidth _ h)
  chart_flip h := t.flip_eq (c.bandwidth _ h)
  pitch_time := t.pitch_time
  pitch_rot := t.pitch_rot
  pitch_rev := t.pitch_rev
  pitch_range := t.pitch_range
  pitch_lip x y r h := by
    rw [c.rig.len, mul_div_assoc, abs_sub_comm]
    exact t.pitch_lip (size_bound h)
  branch_near r h k l := by
    rw [c.rig.len, mul_div_assoc]
    exact t.branch_near (c.bandwidth _ h) k (size_bound l)
  chart_reg := Pass.gather fun _ h => (t.chart_ok (c.bandwidth _ h)).1
  unchart_reg := Pass.gather fun _ => t.passBranch
  pitch_lifts := ⟨_, t.pitch_raw.model⟩
  pitch_reg := t.pitch_rate.restrict (fun _ h => c.bandwidth _ h)
  chart_lip d h k := t.chart_lip (c.bandwidth _ h) (c.bandwidth _ k)
  chart_det := t.det

/-! ## Position and assembly -/

lemma pitch_send (a b) {z} (h : size z ≤ 20) :
    c.b.pitch (c.a.send a b z) = c.dial z := by rw [t.pitch, t.port.safe_send a b h]

lemma position : c.b.Position c.a where
  len := c.rig.len
  orient := c.rig.orient
  depth := c.rig.depth
  near := c.rig.near
  chart h := by
    have k := c.bandwidth _ h
    rw [t.chart_eq k, t.pose k]
  jac h i j k := by rw [c.rig.len]; exact t.jac_small h i j k
  box s h := by rw [t.pose (c.bandwidth _ h)]; exact c.box (c.bandwidth _ h) s
  pose s h := by
    have k := c.bandwidth _ h
    rw [t.pose k]
    exact (c.follows.pos s (c.full (c.loopRoom k))).trans (by karith)
  poseP {p} s h := by
    have e : (c.b.pose c.a · s) =ᶠ[nhdsZ p] (c.r.z · 0 s) :=
      (eventually_high_nhdsZ 0).mono fun _ hv => t.pose (c.high_range h hv) s
    rw [Spine.poseP, difZ_congr e]
    exact (c.follows.posP s (c.full (c.loopRoom (c.bandwidth _ h)))).trans (by karith)
  poseT s h := by
    have k := c.bandwidth _ h
    rw [Spine.poseT, funext (t.pose k)]
    exact (c.follows.posT s (c.full (c.loopRoom k))).trans (by karith)
  center a b _ hz := by
    rw [t.pitch_send a b ((size_length _).trans (hz.trans (by karith)))]
    exact c.center hz
  exterior h := by
    rw [t.pitch] at h
    have i := c.inside h
    obtain ⟨e, k⟩ := t.port.recover (t.inside_small i)
    rw [← e]
    exact ⟨c.inside_length i, k, c.horizontal i⟩
  vertical h _ _ e k := by
    rw [t.pitch, t.pitch]
    obtain ⟨m, n⟩ := t.port.vertical e.symm k
    exact c.vertical h m n
  radius {a b z} hz h := by
    have k := c.bandwidth _ h
    rw [t.pitch_send _ _ (hz.trans (by karith))] at k
    exact c.radius_est k
  gradient {a b z} hz h i := by
    have k := c.bandwidth _ h
    rw [t.pitch_send _ _ (hz.trans (by karith))] at k
    have e : c.b.pitch ∘ c.a.send a b =ᶠ[nhdsZ z] c.dial := by
      refine (eventually_high_nhdsZ 0).mono fun v hv => t.pitch_send a b ?_
      have l := size_add (v-z) z
      rw [sub_add_cancel] at l
      karith [l, hz, small_size hv]
    rw [difZ_congr e]
    exact c.gradient k i

lemma housing : Housing c.u c.a c.b c.r B where
  position := t.position
  charted := t.charted
  normal := t.loaded.normal
  chart := t.chart_eq
  pose s h := t.pose h s
  pitch_chart := t.pitch_chart
  into := t.loaded.into
  fiber := t.loaded.fiber
  position_g h := (t.loaded.outward (c.cabin h)).1.pos
  chart_ext := Pass.gather fun _ h => (t.chart_ok h).1
  pitch_ext := t.pitch_rate
  gauss_ext := Pass.gather fun _ => t.loaded.passOut

lemma fits : Board.Fits c.b m c.u B where
  chart _ h _ hv := (t.chart_ok h).1.reads hv
  pitch := t.pitch_raw
  unchart _ h _ hv := (t.passBranch h).reads hv
  gauss _ h _ hv := (t.loaded.passOut h).reads hv
  ungauss _ h _ hv := (t.loaded.passBack h).reads hv
  pitch_tame := tameZ_of_drawsAt fun _ h => (t.pitch_ok h).draw
  chart_tame := tameZ_of_drawsAt fun _ h => (t.chart_ok h).1.draw
  gauss_tame := tameZ_of_drawsAt fun _ h => (t.loaded.passOut h).draw

end Trip

end Pilot

end

variable [Request] [Design] [Block] [Ridge] [Loop]

def program (δ : ℝ) : Board.Protocol where
  δ := δ
  make u a b r := maps u (orientation a.lane) a r b

def Fee (δ : ℝ) := ∀ [Zoom] (a : Belt) (w), a.mag.Valid w →
  a.mag.pow 1 < K.real δ → a.Regular (w*DVal)

lemma extract {δ} (g : Fee δ) [Zoom] {u a b r w m}
    (h : Board.Applied (program δ) u a b r w m) :
    ∃ (c : Pilot), c.u = u ∧ c.a = a ∧ c.b = b ∧ c.r = r ∧ c.w = w ∧ Nonempty (c.Trip m) := by
  obtain ⟨v, hv, cheap⟩ := h.rig.prices
  obtain ⟨ar, br, rr, ha, hb, hr, e⟩ := h.recipe
  let c : Pilot := ⟨u, a, b, w, h.rig, r, rr, hr, h.follows⟩
  refine ⟨c, rfl, rfl, rfl, rfl, rfl, ⟨ar, _, cheap, ⟨g _ _ hv h.small, ha⟩, h.read, br, hb, ?_⟩⟩
  filter_upwards [ha.lane, e] with i t k
  rw [k]; change maps u (orientation ar.lane) ar rr br = _
  rw [t]

lemma tinyFee [Belt.Geometry] : ∃ δ, 0 < δ ∧ Fee δ := by
  obtain ⟨d, hd, g⟩ := Belt.Geometry.small
  obtain ⟨n, hn⟩ := exists_nat_gt (1/εVal)
  refine ⟨d^n, pow_pos hd n, ?_⟩
  intro _ a w h k
  apply g a w h
  have pow (k : ℕ) : a.mag.ε^k = a.mag.pow (k*εVal) := by
    induction k with
    | zero => simp [h.zero]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, h.add]
  by_contra! bad
  have low : K.real (d^n) = K.real d ^n :=
    (Reads.real _).eq ((Reads.real d).pow n) (.of_forall rfl)
  have l := pow_le_pow_left₀ ((Shadows.real _).pos hd).le bad.le n
  rw [← low, pow] at l
  exact (h.anti ((div_lt_iff₀ εVal_pos).mp hn)).not_ge (k.le.trans l)

variable [Belt.Geometry] [ArcTheory] [TransferTheory] [AxK.Theory]

@[instance_reducible] def theory : Board.Theory where
  protocol := program tinyFee.choose
  pos := tinyFee.choose_spec.1
  works h := by
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl, ⟨t⟩⟩ := extract tinyFee.choose_spec.2 h
    exact ⟨t.housing, t.fits⟩
  compare h k f e x := by
    obtain ⟨c, rfl, rfl, rfl, rfl, rfl, ⟨t⟩⟩ := extract tinyFee.choose_spec.2 h
    obtain ⟨d, u, a, rfl, rfl, rfl, ⟨s⟩⟩ := extract tinyFee.choose_spec.2 k
    rw [t.pitch, s.pitch, a]
    exact c.compare d u.symm a.symm e _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Deckhouse.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse
