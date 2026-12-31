module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.ActionSpec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action.Tuning
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action

open Ul
open scoped Gauge Pair Close

section

/-!
# The half-link at final parameters

We restrict to a fixed spin and recenter the gradients; we verify
`Half.Valid`. In the remaining calculations at these fixed parameters
we can simply use `cut Gs`, etc.
-/

variable [World] [Context]

local notation "q★" => anchor setting

/-- Exterior patch based at final biases. -/
def exterior (x : Ul Patch) := q★ + pair 0 x

/-- Recentered slice. -/
def cut (f : Ul Window → Ul ℝ) (x : Ul Patch) := f (exterior x) - f q★

def half : Half where
  u := spin τ⟦setting⟧
  Z := Lz
  J := Lj
  act := Lf
  short := ⟨final.short.choose, β⟦setting⟧⟩
  long := ⟨final.long.choose, γ⟦setting⟧⟩
  y x := Ly * Y (exterior x)
  i x := c.i + Li * R (exterior x)

section
variable {x : Ul Patch}

theorem points (x : Ul Patch) :
    half.back x = back (full (exterior x)) ∧ half.fwd x = fwd (full (exterior x)) := by
  pgrade [] unfolding [Half.back, Half.fwd, Half.base, Half.tick, flect,
    back, fwd, mark, full, half, exterior, anchor, spin]

theorem exterior_zero : exterior 0 = q★ := by pgrade [] unfolding [exterior]

theorem cut_zero (f : Ul Window → Ul ℝ) : cut f 0 = 0 := by
  rw [cut, exterior_zero, sub_self]

theorem spin_coord (x : Ul Patch) :
    H⟦(full (exterior x)).fst⟧ = H⟦(full q★).fst⟧ := by
  pgrade [] unfolding [full, exterior]

theorem half_Gs : half.Gs c = cut Gs := by
  funext x
  rw [Half.Gs, (points x).1, (points 0).1, exterior_zero,
    cut, Gs, Gs, Ps, Ps, spin_coord x, ← mul_sub, sub_sub_sub_cancel_right]
  rfl

theorem half_Gl : half.Gl c = cut Gl := by
  funext x
  rw [Half.Gl, (points x).1, (points 0).1, exterior_zero,
    cut, Gl, Gl, Pl, Pl, ← mul_sub, sub_sub_sub_cancel_right]
  rfl

theorem half_Gu : half.Gu c = cut Gu := by
  funext x
  rw [Half.Gu, (points x).2, (points 0).2, exterior_zero,
    cut, Gu, Gu, Pu, Pu, spin_coord x, ← mul_sub, sub_sub_sub_cancel_right]
  rfl

theorem half_Gm : half.Gm c = cut Gm := by
  funext x
  rw [Half.Gm, (points x).2, (points 0).2, exterior_zero,
    cut, Gm, Gm, Pm, Pm, ← mul_sub, sub_sub_sub_cancel_right]
  rfl

theorem exterior_good : Good ⊥ ⊤ exterior 0 1 := by
  unfold exterior
  ujet
  all_goals trop [final.here.bound]

theorem exterior_close (hx : x ≈⟦⊥⟧ 0) : exterior x ≈⟦⊥⟧ q★ := by
  rw [← exterior_zero]
  exact exterior_good.vcont hx

theorem exterior_near (hx : un x ≺' 1) : Near (exterior x) :=
  final.here.shift (exterior_close (by rw [sub_zero]; exact hx.mono bot_le))

theorem ud_exterior (x v : Ul Patch) : ud exterior x v = pair 0 v := by
  unfold exterior
  udiff
  rw [zero_add]

section
variable {f : Ul Window → Ul ℝ} (hf : Good ⊥ ⊤ f q★ 1)
include hf

theorem cut_natural : Good ⊥ ⊤ (cut f) 0 1 :=
  (exterior_good.post (by rw [exterior_zero]; exact hf) le_top).sub
    ((Good.const _).mono hf.val)

theorem cut_good : Good c.g ⊤ (cut f) 0 1 := (cut_natural hf).gauge bot_le

theorem cut_ud' (hx : x ≈⟦⊥⟧ 0) (v : Ul Patch) :
    ud (cut f) x v = ud f (exterior x) (pair 0 v) := by
  unfold cut
  udiff [exterior_good.shift hx, hf.shift (exterior_close hx)]
  rw [ud_exterior, sub_zero]

theorem cut_ud (v : Ul Patch) : ud (cut f) 0 v = ud f q★ (pair 0 v) := by
  rw [cut_ud' hf Gauge.LT.nrefl, exterior_zero]

theorem cut_ud2 (v w : Ul Patch) :
    ud (fun x => ud (cut f) x v) 0 w = ud2 f q★ (pair 0 v) (pair 0 w) := by
  have h₁ := ((cut_natural hf).ud (m := ⊤) le_top v).internal
  have h₂ := (hf.ud (m := ⊤) le_top (pair 0 v)).ucont.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top)
  rw [← exterior_zero] at h₂
  have h := exterior_good.ucont.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top)
  rw [ud_eq_of_monad nat_small h₁ (h.post h₂).internal (fun _ hx => cut_ud' hf hx v),
    ud_post h h₂, exterior_zero, ud_exterior]
  rfl

end

/-! ## Joining -/

theorem join (hx : un x ≺' 1) :
    -c.Wy (half.back x) + c.Wy (half.fwd x) = 0 ∧
    c.Wi (half.back x) + c.Wi (half.fwd x) + c.turn c.k (half.i x) = 0 := by
  have hy : Ly / Lf ≠ 0 := by grade tiny [units]
  have hi : Li / Lf ≠ 0 := by grade tiny [units]
  obtain ⟨h₁, h₂⟩ := critical (exterior_near hx)
  rw [Ey, mul_eq_zero, or_iff_right hy] at h₁
  rw [Ei, mul_eq_zero, or_iff_right hi, sub_add_eq_add_sub, add_sub_assoc, inWind_eq] at h₂
  rw [(points x).1, (points x).2]
  refine ⟨h₁, ?_⟩
  simp only [full, snd_pair] at h₂
  exact h₂

theorem winds :
    2 * c.Wj (half.back 0) + c.turn half.short.k (half.J * half.short.b) = 0 ∧
    2 * c.Wj (half.fwd 0) + c.turn half.long.k (half.J * half.long.b) = 0 := by
  have hw : ∀ v, c.Wj c.base + Lf / Lj * (Lj / Lf * (v - c.Wj c.base)) = v := by
    intro v
    grade tiny [units]
  have hs : phS setting = turns half.short.k := final.short.choose_spec
  have hl : phL setting = turns half.long.k := final.long.choose_spec
  rw [phS, Gl, Pl, phase, hw] at hs
  rw [phL, Gm, Pm, phase, hw] at hl
  rw [(points 0).1, (points 0).2, exterior_zero]
  constructor
  · rw [Cal.turn, ← add_sub_assoc, sub_eq_zero]
    exact hs
  · rw [Cal.turn, ← add_sub_assoc, sub_eq_zero]
    exact hl

theorem y_good : Good c.g ⊤ half.y 0 (δ 1) := by
  change Good _ _ (fun x => Ly * Y (exterior x)) _ _
  ujet [exterior_good.gauge (show ⊥ ≤ c.g from bot_le),
    (Y_good final.here).gauge (show ⊥ ≤ c.g from bot_le)]
  · rw [exterior_zero, sub_self]
    trop
  · trop [Ly_unit]

theorem i_good : Good c.g ⊤ (fun x => half.i x - c.i) 0 (δ 2) := by
  simp only [half, add_sub_cancel_left]
  ujet [exterior_good.gauge (show ⊥ ≤ c.g from bot_le), R_precise final.here]
  · rw [exterior_zero, sub_self]
    trop
  · trop [tiny, Li_unit]

theorem ys_size : ud half.y 0 Patch.es ≍' δ 1 := by
  change ud (fun x => Ly * Y (exterior x)) 0 Patch.es ≍' _
  udiff [exterior_good, Y_good final.here]
  · rw [exterior_zero, ud_exterior, zero_mul, zero_add]
    change Ly * ud Y q★ es ≍' _
    trop [Ly_unit, Ys final.here]
  · rw [exterior_zero, sub_self]
    trop

theorem spin_shift : half.u - c.u ≼' δ 2 := by
  have h : un q★ ≼' 1 := final.here.bound.mono bot_le
  pgrade tiny [h, Lu_unit] unfolding [half, spin, anchor]

theorem cuts : Good c.g ⊤ (cut Gs) 0 1 := cut_good (Gs_good final.here)
theorem cutl : Good c.g ⊤ (cut Gl) 0 1 := cut_good (Gl_good final.here)
theorem cutu : Good c.g ⊤ (cut Gu) 0 1 := cut_good (Gu_good final.here)
theorem cutm : Good c.g ⊤ (cut Gm) 0 1 := cut_good (Gm_good final.here)

theorem half_valid : half.Valid c := by
  have hs := Gs_good final.here
  have hl := Gl_good final.here
  have hu := Gu_good final.here
  have hm := Gm_good final.here
  exact {
    u := spin_shift
    rat := final.rational
    Z := Lz_unit
    J_pos := Lj_pos
    J := Lj_unit
    act_pos := Lf_pos
    act := Lf_unit
    short_pos := final.beta_pos
    short := final.beta
    long_pos := final.gamma_pos
    long := final.gamma
    y := y_good
    i := i_good
    ys := ys_size
    joinY := fun hx => (join hx).1
    joinI := fun hx => (join hx).2
    windShort := winds.1
    windLong := winds.2
    Gs := by rw [half_Gs]; exact cuts
    Gl := by rw [half_Gl]; exact cutl
    Gu := by rw [half_Gu]; exact cutu
    Gm := by rw [half_Gm]; exact cutm
    ss := by rw [half_Gs, cut_ud hs]; exact final.a_size
    su := by rw [half_Gs, cut_ud hs]; exact final.g_unit
    sm := by rw [half_Gs, cut_ud hs]; exact final.k_unit
    lu := by rw [half_Gl, cut_ud hl]; exact final.v_unit
    ssu := by rw [half_Gs, cut_ud2 hs]; exact final.h_unit
    suu := by rw [half_Gs, cut_ud2 hs]; exact Gsuu_size final.here final.g_small
    us := by
      rw [half_Gu, cut_ud hu]
      change ud Gu q★ es ≍' _
      rw [Gus_eq final.here]; exact final.g_unit
    ul := by
      rw [half_Gu, cut_ud hu]
      change ud Gu q★ el ≍' _
      rw [Gul_eq final.here]; exact final.v_unit
    ms := by
      rw [half_Gm, cut_ud hm]
      change ud Gm q★ es ≍' _
      rw [Gms_eq final.here]; exact final.k_unit
    uss := by
      rw [half_Gu, cut_ud2 hu]
      change ud2 Gu q★ es es ≍' _
      rw [Guss_eq final.here]; exact final.h_unit
  }

end

/-!
# Elimination of the long station

Long binding scaled by `t`, as in the paper; the equations then have
identity vertical derivative at the origin.
-/

-- Coefficients at the final setting
local notation "a★" => a⟦setting⟧
local notation "g★" => g⟦setting⟧
local notation "k★" => k⟦setting⟧
local notation "v★" => v⟦setting⟧
local notation "h★" => h⟦setting⟧
local notation "β★" => β⟦setting⟧
local notation "γ★" => γ⟦setting⟧
local notation "i★" => i setting
local notation "t★" => t setting
local notation "T★" => T setting
local notation "P★" => P setting
local notation "Q★" => Q setting
local notation "Z★" => Z setting
local notation "N★" => N setting
local notation "D★" => D setting
local notation "S★" => S setting
local notation "α★" => alpha setting
local notation "A★" => amp setting

/-- Centered dimensionless wind (as in `Half.wind`, parameterized just by the
bias binding). -/
def wind (b l : Ul ℝ) :=
  Lj / Lf * (c.wind (Lj * (b + l)) - c.wind (Lj * b))

theorem wind_zero (b : Ul ℝ) : wind b 0 = 0 := by
  rw [wind, add_zero, sub_self, mul_zero]

theorem wind_est {b l : Ul ℝ} (hp : 0 < b) (hb : b ≼' 1) (hl : l ≺' b) :
    wind b l - stiffness b * l ≼' stiffness b * l² / b := by
  have he : Lj * b ≺' 1 := by grade tiny [Lj_unit, hb]
  have h : Lj * l ≺' Lj * b := by trop [hl, Lj_pos]
  have hd := wind_rem (mul_pos Lj_pos hp) he (e' := Lj * (b+l))
    (by rw [mul_add, add_sub_cancel_left]; exact h)
  rw [show Lj * (b+l) - Lj * b = Lj * l by rw [mul_add, add_sub_cancel_left],
    ← sub_sub, ← mul_assoc, mul_comm _ Lj] at hd
  rw [wind, stiffness, rate, mul_assoc (Lj / Lf) _ l, ← mul_sub]
  trop [hd]

theorem wind_short {l : Ul ℝ} (hl : l ≺' β★) :
    wind β★ l - stiffness β★ * l ≼' stiffness β★ * l² / β★ :=
  wind_est final.beta_pos final.beta.1 hl

theorem wind_long {m : Ul ℝ} (hm : m ≺' γ★) :
    wind γ★ m - stiffness γ★ * m ≼' stiffness γ★ * m² / γ★ :=
  wind_est final.gamma_pos final.gamma_le hm

def pump (m : Ul ℝ) := wind γ★ (t★ * m)

theorem pump_eq :
    pump = fun m => Lj / Lf *
      (c.profile (Lj * γ★) ((t★ / γ★) * m) - c.profile (Lj * γ★) 0) := by
  funext m
  rw [pump, wind, profile_zero, Cal.profile, mul_assoc Lj γ★, mul_add γ★, mul_one,
    ← mul_assoc γ★, mul_div_cancel₀ _ final.gamma_pos.ne']

theorem pump_profile :
    Good c.g ⊤ (c.profile (Lj * γ★)) 0 (δ (-20)) := by
  have he : Lj * γ★ ≺' 1 := by grade tiny [Lj_unit, final.gamma]
  have hp := mul_pos Lj_pos final.gamma_pos
  exact (profile_good hp he).mono (by trop [hp, dw_rel hp he, tiny, Lj_unit, final.gamma])

theorem pump_good : Good c.g ⊤ pump 0 1 := by
  have htm : t★ / γ★ ≼' 1 := by grade tiny [final.t_unit, final.gamma]
  have h : Good c.g ⊤ pump 0 (δ (-24)) := by
    rw [pump_eq]
    ujet [pump_profile]
    all_goals trop [tiny, htm, value pump_profile, units]
  conv_rhs => rw [← c.s.zero]
  refine h.improve_scale valid.small ?_
  intro m hm
  rw [sub_zero] at hm
  have hb : m ≼' 1 := hm.nreal.le
  have hv : t★ * m ≺' γ★ := by grade tiny [final.t_unit, final.gamma, hb]
  pgrade tiny [wind_long hv, hb, final.gamma, final.t_unit, final.long_unit]
    unfolding [pump]

theorem pump_ud (m : Ul ℝ) : ud pump 0 m = stiffness γ★ * t★ * m := by
  rw [pump_eq]
  udiff [pump_profile]
  · rw [mul_zero (t★ / _), ud_profile (mul_pos Lj_pos final.gamma_pos).ne']
    grade tiny [units, final.gamma] unfolding [stiffness, rate]
  · rw [mul_zero, sub_self]
    trop

/-! ## Stationarity system -/

abbrev Domain := Patch × Bed

def actual (y : Ul Bed) := pair y.fst (t★ * y.snd)
def one (x : Ul Domain) := pair x.fst.fst (actual x.snd)
def two (x : Ul Domain) := pair (flect x.fst.snd) (flect (actual x.snd))

def system (x : Ul Domain) : Ul Bed :=
  pair (α★ * (cut Gu (one x) - cut Gu (two x)))
    (cut Gm (one x) + cut Gm (two x) + pump x.snd.snd)

theorem one_zero : one 0 = 0 := by pgrade [] unfolding [one, actual]
theorem two_zero : two 0 = 0 := by pgrade [] unfolding [two, actual, flect]

theorem system_zero : system 0 = 0 := by
  simp only [system, one_zero, two_zero, cut_zero, pump, usnd_zero,
    mul_zero, wind_zero]
  pgrade []

theorem one_good : Good c.g ⊤ one 0 1 := by
  have ht : t★ ≼' 1 := by grade tiny [final.t_unit]
  unfold one actual
  ujet
  all_goals trop [ht]

theorem two_good : Good c.g ⊤ two 0 1 := by
  have ht : t★ ≼' 1 := by grade tiny [final.t_unit]
  unfold two actual flect
  ujet
  all_goals trop [ht]

theorem pump_close :
    un ((0 : Ul Domain).snd.snd - 0) ≺' 1 := by pgrade []

theorem system_good : Good c.g ⊤ system 0 1 := by
  unfold system
  ujet [one_good, two_good, cutu, cutm, pump_good]
  · rw [one_zero, sub_self]; trop
  · rw [two_zero, sub_self]; trop
  · exact pump_close
  · trop [final.alpha_unit]

theorem one_ud (v : Ul Domain) : ud one 0 v = one v := by
  unfold one actual
  udiff
  rw [zero_mul, zero_add]

theorem two_ud (v : Ul Domain) : ud two 0 v = two v := by
  unfold two actual flect
  udiff
  simp only [fst_pair, snd_pair, zero_mul, zero_add]

theorem system_ud (v : Ul Domain) :
    ud system 0 v =
      pair (α★ * ud Gu q★ (pair 0 (one v - two v)))
        (ud Gm q★ (pair 0 (one v + two v)) + stiffness γ★ * t★ * v.snd.snd) := by
  rw [← cut_ud (Gu_good final.here), ← cut_ud (Gm_good final.here)]
  unfold system
  udiff [one_good, two_good, cutu, cutm, pump_good]
  · rw [one_zero, two_zero, one_ud, two_ud, ud_sub_input, ud_add_input,
      zero_mul, zero_add, usnd_zero, usnd_zero, pump_ud]
  · rw [one_zero, sub_self]; trop
  · rw [two_zero, sub_self]; trop
  · exact pump_close

theorem vertical (w : Ul Bed) : ud system 0 (pair 0 w) = w := by
  have hu : pair 0 (one (pair 0 w) - two (pair 0 w)) = (2 * w.fst) • eu := by
    pgrade [] unfolding [one, two, actual, flect, eu, Patch.eu]
  have hm : pair 0 (one (pair 0 w) + two (pair 0 w)) = (2 * t★ * w.snd) • em := by
    pgrade [] unfolding [one, two, actual, flect, em, Patch.em]
  rw [system_ud, hu, hm, ud_smul_input, ud_smul_input, snd_pair, smul_eq_mul, smul_eq_mul]
  change pair (α★ * (2 * w.fst * Guu q★))
      (2 * t★ * w.snd * Gmm q★ + stiffness γ★ * t★ * w.snd) = w
  have ha : Guu q★ ≍' 1 := by trop [Guu_close final.here]
  pgrade tiny [ha, final.long_unit, value ((Gmm_good final.here).gauge
    (show ⊥ ≤ c.g from bot_le))] unfolding [alpha, t]

omit [Context] in
theorem pair00 : pair (0 : Ul Patch) (0 : Ul Bed) = (0 : Ul Domain) := by pgrade []

theorem exists_long : ∃ s, UImplicit c.g ⊤ system 0 0 s := by
  apply Good.implicit_id _ gsmall le_top
  · trop
  · rw [pair00, system_zero]; trop
  · intro v _
    rw [pair00, vertical, sub_self]
    trop
  · rw [pair00]; exact system_good

/-- Solution with long binding still scaled by t. -/
def longRoot : Ul Patch → Ul Bed := exists_long.choose

theorem solved : UImplicit c.g ⊤ system 0 0 longRoot := exists_long.choose_spec

theorem longRoot_zero : longRoot 0 = 0 :=
  (solved.unique Gauge.LT.nrefl Gauge.LT.nrefl (by rw [pair00, system_zero])).symm

theorem longRoot_good : Good c.g ⊤ longRoot 0 1 := solved.good

def longU (x : Ul Patch) := (longRoot x).fst
def longM (x : Ul Patch) := t★ * (longRoot x).snd
def longStation (x : Ul Patch) := pair (longU x) (longM x)

theorem longU_good : Good c.g ⊤ longU 0 1 := longRoot_good.fst

theorem longM_good : Good c.g ⊤ longM 0 (δ Exp.n) :=
  ((Good.const t★).mul longRoot_good.snd).mono (by trop [final.t_unit])

theorem longU_zero : longU 0 = 0 := by
  rw [longU, longRoot_zero, ufst_zero]

theorem longM_zero : longM 0 = 0 := by
  rw [longM, longRoot_zero, usnd_zero, mul_zero]

theorem long_zero : longStation 0 = 0 := by
  pgrade [longU_zero, longM_zero] unfolding [longStation]

section
variable {x : Ul Patch}

theorem long_eq (hx : un x ≺' 1) :
    let a := pair x.fst (longStation x)
    let b := pair (flect x.snd) (flect (longStation x))
    cut Gu a - cut Gu b = 0 ∧ cut Gm a + cut Gm b + wind γ★ (longM x) = 0 := by
  have h := solved.eqn (z := x) (by rwa [sub_zero])
  rw [system, upair_eq, fst_pair, snd_pair, ufst_zero,
    usnd_zero, mul_eq_zero, or_iff_right final.alpha_pos.ne',
    one, two, fst_pair, snd_pair] at h
  exact h

def rev (x : Ul Patch) := pair (flect x.snd) (flect x.fst)

theorem flip (x : Ul Patch) (y : Ul Bed) :
    system (pair (rev x) (flect y)) = flect (system (pair x y)) := by
  have h :
      one (pair (rev x) (flect y)) = two (pair x y) ∧
      two (pair (rev x) (flect y)) = one (pair x y) := by
    pgrade [] unfolding [one, two, rev, actual, flect]
  rw [system, system, h.1, h.2]
  pgrade [] unfolding [flect]

theorem long_flect (hx : un x ≺' 1) :
    longStation (pair (flect x.snd) (flect x.fst)) = flect (longStation x) := by
  have hx0 : x ≈⟦c.g⟧ 0 := by rwa [sub_zero]
  have h : flect (longRoot x) = longRoot (rev x) := solved.unique
    (by pgrade [hx] unfolding [rev, flect])
    (by pgrade [solved.near hx0] unfolding [flect])
    (by rw [flip, solved.eqn hx0]; pgrade [] unfolding [flect])
  pgrade [h.symm] unfolding [longStation, longU, longM, rev, flect]

/-! ## Linear response -/

theorem response (v : Ul Patch) :
    ud longRoot 0 v + ud system 0 (pair v 0) = 0 := by
  have hc : UCont 1 (fun x => system (pair x (longRoot x))) 0 := by
    ujet [system_good, longRoot_good]
    rw [longRoot_zero, pair00, sub_self]
    trop
  have h := ud_eq_of_monad gsmall hc.internal
    (UCont.const (x := (0 : Ul Patch)) (k := 1) 0).internal (fun _ hz => solved.eqn hz) v
  udiff [longRoot_good, system_good] at h
  · have he : pair v (ud longRoot 0 v) = pair 0 (ud longRoot 0 v) + pair v 0 := by pgrade []
    rwa [longRoot_zero, pair00, he, ud_add_input, vertical] at h
  · rw [longRoot_zero, pair00, sub_self]
    trop

theorem center_response (v : Ul Patch)
    (h : one (pair v 0) - two (pair v 0) = Patch.es) :
    ud longU 0 v = -(α★ * g★) := by
  unfold longU
  rw [ud_fst (longRoot_good.ucont.of_le le_top), eq_neg_of_add_eq_zero_left (response v),
    ufst_neg, system_ud, fst_pair, h, ← Gus_eq final.here]
  rfl

theorem long_response :
    ud longU 0 Patch.es = -(α★ * g★) ∧ ud longU 0 Patch.eu = -(α★ * g★) := by
  rw [center_response, center_response]
  · exact ⟨rfl, rfl⟩
  · pgrade [] unfolding [one, two, actual, flect, Patch.es, Patch.eu]
  · pgrade [] unfolding [one, two, actual, flect, Patch.es]

end

/-!
# Link expansion

Raw gradients at a pair of short sites joined through the long station.
This is a pointwise calculation: expand the half-link gradients at zero,
substitute in stationarity to refine our estimates of the long station,
substitute into the *short* gradients of the first half-link, rescale.

The last part does the final gauge choice, comparison with the target
strong/weak edge model, and wraps up the tuning proof.
-/

namespace Raw

/-! ## Scale factors and some more coefficients -/

def X := 2 * N★ / (α★ * g★ * h★)
def Y := T★ * Z★ * X
def E := N★ * X²

-- For some additional derivatives of the gradients at q★:
local notation "sl★" => ud Gs q★ el
local notation "ssm★" => ud2 Gs q★ es em
local notation "mss★" => ud2 Gm q★ es es
local notation "lm★" => ud Gl q★ em
local notation "lss★" => ud2 Gl q★ es es

def C := Gsss q★ * X / (2 * N★) - 3
def J := 1 + sl★ / Z★

def spanA := (X * A★)²
def c₀ := -t★ * k★ * (mss★ + 2 * ssm★) * spanA
def f₀ := -(lss★ * spanA) / (Z★ * X)
def biasL := (J - 1) * A★ - 2 * lm★ * t★ * k★ * A★ / Z★

theorem X_unit : X ≍' δ (Exp.n / 2 + Exp.p) := by
  grade tiny [final.N_unit, final.alpha_unit, final.g_unit, final.h_unit] unfolding [X]

theorem Y_unit : Y ≍' δ (Exp.n + 2 * Exp.p - 1) := by
  grade tiny [X_unit, final.Z_unit, final.T_unit] unfolding [Y]

theorem E_unit : E ≍' δ (2 * Exp.n + 3 * Exp.p) := by
  grade tiny [final.N_unit, X_unit] unfolding [E]

theorem E_pos : 0 < E :=
  mul_pos final.N_pos (sq_pos_of_ne_zero (by grade tiny [X_unit]))

theorem derivatives :
    sl★ ≼' 1 ∧ Gsss q★ ≼' 1 ∧ ud2 Gs q★ es el ≼' 1 ∧ ssm★ ≼' 1 ∧
    ud Gm q★ el ≼' 1 ∧ mss★ ≼' 1 ∧ ud Gl q★ el ≼' 1 ∧ lm★ ≼' 1 ∧ lss★ ≼' 1 := by
  have hg : ⊥ ≤ c.g := bot_le
  have hs := (Gs_good final.here).gauge hg
  have hm := (Gm_good final.here).gauge hg
  have hl := (Gl_good final.here).gauge hg
  have hss := du hs es_bound
  exact ⟨value (du hs el_bound), value (du hss es_bound),
    value (du hss el_bound), value (du hss em_bound), value (du hm el_bound),
    value (du (du hm es_bound) es_bound), value (du hl el_bound), value (du hl em_bound),
    value (du (du hl es_bound) es_bound)⟩

theorem f₀_bound : f₀ ≼' δ 1.38 := by
  grade tiny [derivatives, X_unit, final.Z_unit, final.amp_unit] unfolding [f₀, spanA]

/-! ## The polynomial for the center gradient -/

def model (ξ ω F G : Ul ℝ) :=
  (D★ / N★ + S★) * ξ + S★ * ω + J * F - G +
  (C * ξ² - 2 * ξ * ω + ω²) +
  (P★ * ξ³ - Q★ * ξ * (ξ² - ω²))

def centerResponse (s s' : Ul ℝ) :=
  -α★ * (g★ * (s + s') + h★ * (s² - s'²) / 2)

/-- Dimensionless polynomial, before rescaling. -/
def centerPoly (s s' l l' : Ul ℝ) :=
  (a★ * s - t★ * k★² * (s - s')) +
  (sl★ * l + Z★ * (l - l')) +
  Gsss q★ * s² / 2 + i★ * s³ +
  (g★ + h★ * s) * centerResponse s s'

theorem ratios :
    Y = N★ * X / Z★ ∧
    g★ = 2 * N★ / (α★ * h★ * X) ∧
    P★ = i★ * X² / N★ ∧
    Q★ = α★ * h★² * X² / (2 * N★) := by
  grade tiny [final.alpha_unit, final.T_unit, final.h_unit, final.g_unit, final.v_unit]
    unfolding [P, Q, Y, X, N, Z]

theorem center_rescale (ξ ω F G : Ul ℝ) :
    centerPoly (X * ξ) (X * ω) (Y * F) (Y * G) = N★ * X * model ξ ω F G := by
  grade tiny [X_unit, final.N_unit, final.Z_unit, final.alpha_unit, final.h_unit, ratios]
    unfolding [centerPoly, centerResponse, model, D, S, C, J]

/-! ## Inputs for pointwise estimates

We vary `r` (its *square* will bound the raw center coordinates x,y).
This single calculation covers a wide range by tracking two grades
(corresponding to the large and small endpoints). See the `varying`
form of `grade`.

Helper scale `w` is an upper bound on the dimensionless centers s,s'.
-/

class Point where
  r : Ul ℝ
  hi : r ≼' δ (-1.95)
  lo : δ (Exp.χ / 2) ≼' r
  q : Bool
  x : Ul ℝ
  y : Ul ℝ
  f : Ul ℝ
  j : Ul ℝ
  inputs : x ≼' r² ∧ y ≼' r² ∧ f ≼' r² + r ^ 4 ∧ j ≼' r² + r ^ 4

export Point (r q x y f j hi lo inputs)

section
variable [Point]

def B := signQ q * A★

def ξ := x + B
def ω := y - B
def f₁ := f + f₀
def f₂ := j + f₀
def s := X * ξ
def s' := X * ω
def l := Y * f₁
def l' := Y * f₂
def ends := pair (pair s l) (pair s' l')
def u := longU ends
def m := longM ends

theorem sign_unit : signQ q ≍' 1 := by
  cases q <;> simp only [signQ, cond] <;> grade []

theorem B_unit : B ≍' δ (-Exp.χ) := by
  grade tiny [sign_unit, final.amp_unit] unfolding [B]

theorem span_eq : spanA = (X * B)² := by
  unfold spanA B
  cases q <;> simp only [signQ, cond] <;> grade []

def w := δ ((Exp.n + Exp.p) / 2) * r

theorem endpoints :
    s ≼' w ∧ s' ≼' w ∧
    l ≼' δ 25 * r³ ∧ l' ≼' δ 25 * r³ := by
  grade tiny varying hi lo [inputs, X_unit, Y_unit, f₀_bound, B_unit]
    unfolding [w, s, s', l, l', ξ, ω, f₁, f₂]

theorem ends_bound : un ends ≼' w := by
  pgrade tiny varying hi lo [endpoints] unfolding [w, ends]

theorem ends_small : un ends ≺' 1 := by
  grade tiny varying hi lo [ends_bound] unfolding [w]

theorem m_bound : m ≼' δ Exp.n * w := by
  have h := longM_good.lip le_top (y := ends) (by rw [sub_zero]; exact ends_small)
  rw [longM_zero, sub_zero, sub_zero] at h
  exact (un_le.mp h).trans (by trop [ends_bound])

theorem u_bound : u ≼' w² := by
  have ht := longU_good.taylor_one le_top ends_small
  rw [zero_add, longU_zero, zero_add, un_le] at ht
  have hd : ud longU 0 ends ≼' w² := by
    have hb : un Patch.el ≼' 1 ∧ un Patch.em ≼' 1 := by
      pgrade [] unfolding [Patch.el, Patch.em]
    have he : ends = s • Patch.es + s' • Patch.eu + l • Patch.el + l' • Patch.em := by
      pgrade [] unfolding [ends, Patch.es, Patch.el, Patch.eu, Patch.em]
    simp only [he, ud_add_input, ud_smul_input, smul_eq_mul]
    obtain ⟨_, _, hl, hl'⟩ := endpoints
    grade tiny varying hi lo [long_response, value (du longU_good hb.1),
      value (du longU_good hb.2), hl, hl', X_unit, inputs, final.alpha_unit, final.g_unit]
      unfolding [w, s, s', ξ, ω]
  unfold u
  trop [ends_bound, ht, hd]

/-! ## Sparse Taylor

Short binding, long center, long binding all bounded by w². Thus assign
degree two to those variables and one to the short center.
-/

def Cusp (s l u m : Ul ℝ) : Prop :=
  s ≼' w ∧ l ≼' w² ∧ u ≼' w² ∧ m ≼' w²

theorem cusp₁ : Cusp s l u m := by
  grade tiny varying hi lo [endpoints, u_bound, m_bound] unfolding [w]

theorem cusp₂ : Cusp (-s') l' (-u) m := by
  grade tiny varying hi lo [endpoints, u_bound, m_bound] unfolding [w]

def site (s l u m : Ul ℝ) := pair (pair s l) (pair u m)

def jet2 (G : Ul Window → Ul ℝ) (s l u m : Ul ℝ) :=
  s * ud G q★ es + l * ud G q★ el + u * ud G q★ eu + m * ud G q★ em +
  (s² / 2) * ud2 G q★ es es

def jet3 (G : Ul Window → Ul ℝ) (s l u m : Ul ℝ) :=
  jet2 G s l u m +
  s * (l * ud2 G q★ es el + u * ud2 G q★ es eu + m * ud2 G q★ es em) +
  (s³ / 6) * ud3 G q★ es es es

section
variable {G : Ul Window → Ul ℝ} (hg : Good ⊥ ⊤ G q★ 1)
variable {s l u m : Ul ℝ}
include hg

theorem sparse3 (h : Cusp s l u m) :
    cut G (site s l u m) - jet3 G s l u m ≼' w ^ 4 := by
  let v := l • el + u • eu + m • em
  have hv : un v ≼' w² := by
    pgrade tiny varying hi lo [h] unfolding [Cusp, w, v, el, eu, em, Patch.el, Patch.eu, Patch.em]
  have hpt : exterior (site s l u m) = q★ + s • es + v := by
    pgrade [] unfolding [exterior, site, v, es, el, eu, em,
      Patch.es, Patch.el, Patch.eu, Patch.em]
  have hs : s ≺' 1 ∧ un v ≺' 1 := by grade tiny varying hi lo [h, hv] unfolding [w]
  have ht := (hg.gauge bot_le).taylor_cusp le_top es_bound hs.1 hs.2
  have htt := (un_le.mp ht).trans (show _ ≼' w ^ 4 by
    grade tiny varying hi lo [h, hv] unfolding [w])
  rw [← hpt] at htt
  simp only [v, ud2, ud_add_input, ud_smul_input, smul_eq_mul] at htt
  grade tiny varying hi lo [htt] unfolding [cut, jet3, jet2, ud2, w]

theorem sparse2 (h : Cusp s l u m) :
    cut G (site s l u m) - jet2 G s l u m ≼' w³ := by
  have hs := du (hg.gauge (show ⊥ ≤ c.g from bot_le)) es_bound
  have hb :
      ud2 G q★ es el ≼' 1 ∧ ud2 G q★ es eu ≼' 1 ∧ ud2 G q★ es em ≼' 1 ∧
      ud3 G q★ es es es ≼' 1 :=
    ⟨value (du hs el_bound), value (du hs eu_bound), value (du hs em_bound),
      value (du (du hs es_bound) es_bound)⟩
  grade tiny varying hi lo [sparse3 hg h, h, hb] unfolding [jet3, w]

end

/-! ## Expanding the long station -/

theorem equations :
    cut Gu (site s l u m) - cut Gu (site (-s') l' (-u) m) = 0 ∧
    cut Gm (site s l u m) + cut Gm (site (-s') l' (-u) m) + wind γ★ m = 0 := by
  have h := long_eq ends_small
  simp only [ends, longStation, flect, fst_pair, snd_pair] at h
  exact h

theorem expand_u :
    u - (centerResponse s s' - α★ * v★ * (l - l')) ≼' w³ := by
  let defect := cut Gu (site s l u m) - cut Gu (site (-s') l' (-u) m)
  have hd : α★ * defect = 0 := by unfold defect; rw [equations.1, mul_zero]
  rw [← sub_zero (u - _), ← hd]
  have hg := Gu_good final.here
  have hu : ud Gu q★ eu = (2 * α★)⁻¹ := by
    change Guu q★ = _
    have hb : Guu q★ ≍' 1 := by trop [Guu_close final.here]
    grade [hb] unfolding [alpha]
  grade tiny varying hi lo [sparse2 hg cusp₁, sparse2 hg cusp₂, Gus_eq final.here,
    Gul_eq final.here, Guss_eq final.here, hu, final.alpha_unit]
    unfolding [defect, centerResponse, jet2, w]

def errC := δ 0.05 * r ^ 4
def errL := δ 0.05 * δ Exp.χ * r³

theorem expand_m :
    m - (-t★ * (k★ * (s - s') + mss★ * spanA)) ≼' N★ * X * errC := by
  let defect := cut Gm (site s l u m) + cut Gm (site (-s') l' (-u) m) + wind γ★ m
  have hd : t★ * defect = 0 := by unfold defect; rw [equations.2, mul_zero]
  rw [← sub_zero (m - _), ← hd]
  have hw := wind_long (show m ≺' γ★ by
    grade tiny varying hi lo [m_bound, final.gamma] unfolding [w])
  have hg := Gm_good final.here
  have he : stiffness γ★ = t★⁻¹ - 2 * ud Gm q★ em := by
    rw [t, inv_inv, Gmm, add_sub_cancel_right]
  obtain ⟨_, _, hl, hl'⟩ := endpoints
  grade tiny varying hi lo [sparse2 hg cusp₁, sparse2 hg cusp₂, hw, he, Gms_eq final.here,
    span_eq, X_unit, final.N_unit, final.t_unit, derivatives, inputs, B_unit, hl, hl',
    m_bound, final.gamma, value (du (hg.gauge (show ⊥ ≤ c.g from bot_le)) em_bound)]
    unfolding [defect, jet2, errC, w, s, s', ξ, ω]

theorem sm :
    s * m - (-2 * t★ * k★ * spanA) ≼' N★ * X * errC := by
  grade tiny varying hi lo [expand_m, inputs, X_unit, B_unit, span_eq,
    final.t_unit, final.N_unit, final.k_unit, derivatives] unfolding [s, s', ξ, ω, errC]

/-! ## Short gradients -/

theorem center_taylor :
    cut Gs (site s l u m) -
      ((a★ * s + sl★ * l + g★ * u + k★ * m + Gsss q★ * s² / 2)
        + h★ * s * u + ssm★ * (s * m) + i★ * s³) ≼' N★ * X * errC := by
  have h : ud Gs q★ es = a★ ∧ ud Gs q★ eu = g★ ∧ ud Gs q★ em = k★ ∧
      ud2 Gs q★ es es = Gsss q★ ∧ ud2 Gs q★ es eu = h★ ∧
      ud3 Gs q★ es es es = Gssss q★ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  grade tiny varying hi lo [sparse3 (Gs_good final.here) cusp₁, h,
    endpoints, derivatives, X_unit, final.N_unit] unfolding [jet3, jet2, i, w, errC]

theorem center_dim :
    cut Gs (site s l u m) - (centerPoly s s' l l' + c₀) ≼' N★ * X * errC := by
  grade tiny varying hi lo [center_taylor, expand_u, expand_m, sm,
    X_unit, final.N_unit, final.base_rates, final.g_unit, endpoints, derivatives]
    unfolding [centerPoly, Z, c₀, w, errC]

def rawS := X / E * cut Gs (site s l u m)
def rawL := Y / E * (cut Gl (site s l u m) + wind β★ l / 2)

theorem rawS_approx :
    rawS - (model ξ ω f₁ f₂ + c₀ / (N★ * X)) ≼' errC := by
  have h : centerPoly s s' l l' = N★ * X * model ξ ω f₁ f₂ := center_rescale ..
  grade tiny varying hi lo [center_dim, h, final.N_unit, X_unit] unfolding [rawS, E, errC]

theorem binding_dim :
    cut Gl (site s l u m) -
      (sl★ * s + Z★ * (s + s') - 2 * lm★ * t★ * k★ * X * B + lss★ * spanA / 2)
      ≼' Z★ * X * errL := by
  have h : ud Gl q★ eu = v★ := rfl
  obtain ⟨_, _, hl, hl'⟩ := endpoints
  grade tiny varying hi lo [sparse2 (Gl_good final.here) cusp₁,
    expand_u, expand_m, Gls_eq final.here, h, span_eq, inputs, B_unit, hl, hl',
    X_unit, final.N_unit, final.base_rates, final.g_unit, derivatives]
    unfolding [jet2, centerResponse, Z, s, s', ξ, ω, w, errC, errL]

theorem binding_wind :
    wind β★ l - Z★ * X * f₁ ≼' Z★ * X * errL := by
  have hl : l ≺' β★ := by
    grade tiny varying hi lo [endpoints, final.beta]
  have he : stiffness β★ * l = Z★ * X * f₁ := by
    grade tiny [final.short_unit] unfolding [l, Y, T]
  grade tiny varying hi lo [wind_short hl, he, final.Z_unit, X_unit, final.beta,
    final.short_unit, endpoints] unfolding [errL]

theorem rawL_approx :
    rawL - (signQ q * biasL + J * x + y + f / 2) ≼' errL := by
  have he : Y / E = 1 / (Z★ * X) := by
    grade tiny [ratios.1, X_unit, final.Z_unit, final.N_unit] unfolding [E]
  grade tiny varying hi lo [he, binding_dim, binding_wind, final.Z_unit, X_unit]
    unfolding [rawL, s, s', ξ, ω, f₁, f₀, B, J, biasL, errL]

end

/-! # Gauge and comparison -/

/-- Self and mixed coefficients after recentering on the alternating mode,
before applying the gauge. -/
def diag (q : Bool) :=
  D★ / N★ + S★ + (2 * C + 2) * (signQ q * A★) + (3 * P★ - 2 * Q★) * A★²

def cross (q : Bool) := S★ - 4 * (signQ q * A★) - 2 * Q★ * A★²

def ρ := 2 / cross true

def biasS := (C + 3) * A★² + (J - 1) * f₀ + c₀ / (N★ * X)
def tilt := cross true - diag true

def shift : Shift where
  a := -biasS
  b := tilt
  c := -J
  d := 1 - C
  e := -biasL
  h := -(1/2)

def result : Tuned where
  toHalf := half
  v := longU
  m := longM
  X := X
  Y := Y
  E := E
  A := A★
  f := f₀
  shift := shift
  ρ := ρ

/-! ## Resonance -/

omit [Context] in
theorem signs : signQ true = 1 ∧ signQ false = -1 := ⟨rfl, rfl⟩

theorem strong : cross true - 2 * S★ ≼' 1 := by
  grade tiny [signs, final.S_unit, final.Q_unit, h_le] unfolding [cross, amp]

theorem ρ_neg : ρ < 0 := by
  have h : 1 ≺' S★ := by grade tiny [final.S_unit]
  unfold ρ
  trop [strong, h, final.S_neg]

theorem ρ_unit : ρ ≍' δ Exp.χ := by
  grade tiny [strong, final.S_unit] unfolding [ρ]

theorem ρ_close : ρ - 1 / S★ ≼' δ (2 * Exp.χ) := by
  grade tiny [strong, final.S_unit] unfolding [ρ]

theorem weak : cross false - (2 - h₀ * ρ) ≼' δ (Exp.χ + 0.2) := by
  grade tiny [signs, final.S_unit, final.Q_unit, h_le, ρ_close] unfolding [cross, amp]

theorem mode : D★ / N★ - -(P★ * A★²) ≼' δ 8 := by
  rw [sub_neg_eq_add]
  exact final.mode

theorem soft :
    diag false - (tilt + cross false + H₀ * ρ / 4) ≼' δ (Exp.χ + 0.2) := by
  have h : H₀ - P★ * S★³ ≼' δ 0.2 := by
    rw [← neg_sub]
    trop [final.soft]
  grade tiny [mode, signs, h, final.P_unit, final.S_unit, final.Q_unit, h_le, ρ_close]
    unfolding [diag, tilt, cross, amp]

theorem match_edge (q : Bool) :
    result.S h₀ q - cross q ≼' δ (Exp.χ + 0.2) ∧
    result.D H₀ h₀ q - (diag q + signQ q * tilt) ≼' δ (Exp.χ + 0.2) := by
  cases q <;> simp only [Tuned.S, Tuned.D, cond, result]
  · grade tiny [weak, soft, signs]
  · grade tiny [strong, final.S_unit, signs] unfolding [ρ, tilt]

theorem shift_ok :
    shift.a ≼' δ (-1000) ∧ shift.b ≼' δ (-1000) ∧
    shift.c ≼' δ (-1000) ∧ shift.d ≼' δ (-1000) ∧
    shift.e ≼' δ (-1000) ∧ shift.h ≼' δ (-1000) := by
  simp only [shift]
  grade tiny [X_unit, f₀_bound, derivatives, final.base_rates, final.N_unit, final.Z_unit,
    final.S_unit, final.amp_unit, mode, signs]
    unfolding [biasS, tilt, diag, cross, C, J, biasL, c₀, spanA]

/-! ## Pointwise comparison -/

section
variable [Point]

theorem recentered :
    rawS - (biasS + diag q * x + cross q * y + J * f - j + C * x² - 2 * x * y + y²)
      ≼' errC := by
  have hsq : A★² = B² := by
    unfold B
    cases q <;> grade [signs]
  have he : signQ q * A★ = B := rfl
  grade tiny varying hi lo [rawS_approx, hsq, he, mode, B_unit, inputs,
    X_unit, final.N_unit, final.P_unit, final.Q_unit]
    unfolding [model, ξ, ω, f₁, f₂, diag, cross, biasS, errC]

def gradient := result.grad c q (pair x f) (pair y j)

theorem grad_eq : gradient = pair rawS rawL + shift.val q (pair x f) := by
  have he : result.ends q (pair x f) (pair y j) = ends := by
    have hs : signQ (!q) = -signQ q := by
      cases q <;> simp only [Bool.not_false, Bool.not_true] <;> grade [signs]
    pgrade [hs] unfolding [Tuned.ends, Tuned.decode, result, ends,
      s, s', l, l', ξ, ω, f₁, f₂, B]
  simp only [gradient, Tuned.grad, he]
  simp only [result, half_Gs, half_Gl, ends, fst_pair, snd_pair]
  rfl

theorem graded :
    gradient.fst - (result.D H₀ h₀ q * x + result.S h₀ q * y + (y - x)² - j) ≼' errC ∧
    gradient.snd - (y + Tuned.wall q * f) ≼' errL := by
  have hw : Tuned.wall q = (1 - signQ q) / 2 := by
    cases q <;> simp only [Tuned.wall, cond] <;> grade [signs]
  rw [grad_eq]
  pgrade tiny varying hi lo [recentered, rawL_approx, match_edge q, hw, inputs]
    unfolding [shift, Shift.val, errC, errL]

end

theorem approx : result.Approx c H₀ h₀ := by
  intro a b hlo hhi hab q₀ z v hx hf hy hj
  let t := sqrt |a|
  have ht : t² ≍' a := by unfold t; trop
  have hb : b ≼' t² + t ^ 4 ∧ t³ ≼' b := by
    rcases hab with h | h <;> trop [ht, h]
  have hr : result.ρ ≍' δ Exp.χ := ρ_unit
  have hl : (δ (Exp.χ / 2))² ≍' δ Exp.χ := by grade tiny []
  let : Point := ⟨t, by trop [tiny, ht, hhi], by trop [hl, ht, hlo, hr],
    q₀, z.fst, v.fst, z.snd, v.snd,
    hx.trans ht.2, hy.trans ht.2, hf.trans hb.1, hj.trans hb.1⟩
  have he : gradient = result.grad c q₀ z v :=
    congrArg₂ (result.grad c q₀) (pair_fst_snd z) (pair_fst_snd v)
  obtain ⟨hc, hd⟩ := graded
  rw [he] at hc hd
  have hc' : errC ≼' δ 0.05 * a² := by
    change _ * t ^ 4 ≼' _
    trop [ht]
  have hd' :
      δ 0.05 * δ Exp.χ * t³ ≼' δ 0.05 * a ∧
      δ 0.05 * δ Exp.χ * t³ ≼' δ 0.05 * result.ρ * b := by
    trop [tiny, ht, hr, hhi, hb.2]
  exact ⟨hc.trans hc', hd.trans hd'.1, hd.trans hd'.2⟩

theorem result_valid : result.Valid c H₀ h₀ := by
  have hr :
      ud longU 0 Patch.es ≼' δ (Exp.n / 2) ∧ ud longU 0 Patch.eu ≼' δ (Exp.n / 2) := by
    grade tiny [long_response, final.alpha_unit, final.g_unit]
  have hf : f₀ ≼' 1 := by grade tiny [f₀_bound]
  exact {
    toValid := half_valid
    elim_zero := long_zero
    elim_flect := fun h => long_flect h
    long_eq := fun {x} h => by
      simp only [result, Tuned.elim, half_Gu, half_Gm, snd_pair]
      exact long_eq h
    v := longU_good
    m := longM_good
    vs := hr.1
    vu := hr.2
    X := X_unit
    Y := Y_unit
    E_pos := E_pos
    E := E_unit
    A := final.amp_unit.1
    f := hf
    shift := shift_ok
    ρ_neg := ρ_neg
    ρ := ρ_unit
    approx := approx
  }

end Raw
end

/-- Tuning theorem. -/
public theorem spec : Spec := by
  intro _ C hc H h hp hH hh
  let : Context := ⟨C, hc, H, h, hp, hH, hh⟩
  exact ⟨Raw.result, Raw.result_valid⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action
