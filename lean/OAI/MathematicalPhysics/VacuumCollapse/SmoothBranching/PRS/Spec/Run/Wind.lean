module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Chords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Drum

/-!
# Large-rate radial system

We put the packet ODE in mixed regular/Euler form, for the solver
through the horizons. Applies also outward onto the bridge.

The key is the smooth coefficients and strictly repelling indicial
operators, even after removing a large power from the tail packet.
We double this tail variable, keeping two slots for the two sides of
the horizon. Then all coefficients continue smoothly: each tail has
its own signed continuation of the ray formulas, and contributes
nothing on the opposite side (the pressure and spray operators vanish
identically there).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Wing Side
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto

namespace Ride

abbrev Reg := Drum.Reg
abbrev Sing (m : ℕ) := TF m × BandData m × BandData m
abbrev Ship (m : ℕ) := Reg m × Sing m

end Ride

namespace Allegro

/-! Additional optional shortcuts (same caveats as Tempo). -/

open Ride

variable (m : ℕ)

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Data m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Data m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Data m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Polar m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Polar m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Polar m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (State m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (State m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (State m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Source m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Source m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Source m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (BandData m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (BandData m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (BandData m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Ride.Reg m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Ride.Reg m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Ride.Reg m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Sing m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Sing m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Sing m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Ship m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Ship m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Ship m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (PacketState m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (PacketState m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (PacketState m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (PacketSource m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (PacketSource m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (PacketSource m) := by infer_instance

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup (Instrument m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ (Instrument m) := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (Instrument m) := by infer_instance

end Allegro

open scoped Allegro

section

variable {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {x : X} {n : ℕ∞ω}

abbrev oneL : E →L[ℂ] E := ContinuousLinearMap.id ℂ E
abbrev fstL : E × F →L[ℂ] E := ContinuousLinearMap.fst ℂ _ _
abbrev sndL : E × F →L[ℂ] F := ContinuousLinearMap.snd ℂ _ _

abbrev joinL (a : E →L[ℂ] F) (b : E →L[ℂ] G) := a.prod b
abbrev via (b : F →L[ℂ] G) (a : E →L[ℂ] F) := b.comp a

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem join_cd {a : X → E →L[ℂ] F} {b : X → E →L[ℂ] G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun t => joinL (a t) (b t)) x :=
  (ContinuousLinearMap.prodL (𝕜 := ℂ) (E := E) (F := F) (G := G) ℝ).contDiff.comp_contDiffAt x (ha.prodMk hb)

theorem feed_cd {a : F → G} (ha : ContDiff ℂ ω a) {b : X → F}
    (hb : ContDiffAt ℝ n b x) : ContDiffAt ℝ n (fun t => a (b t)) x :=
  ((ha.restrict_scalars ℝ).of_le le_top).comp_contDiffAt x hb

theorem via_cd {a : X → F →L[ℂ] G} {b : X → E →L[ℂ] F}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun t => via (a t) (b t)) x :=
  feed_cd (contDiff_fst.clm_comp contDiff_snd) (ha.prodMk hb)

end

namespace Ride

variable (r : Ride) {y : ℝ}

abbrev L := depth r.n
abbrev x := xc r.g
abbrev par := params r.g

def slope := Boot.ratio r.x r.c
def τ (y : ℝ) : ℂ := (r.slope y)⁻¹
def amp : ℂ := (r.p.b r.i : ℂ) * (1+r.lam)
def major : ℂ := r.amp - (r.L : ℂ)

theorem pos : 1 ≤ r.n := le_trans (by decide) r.hn
theorem pos_cast : (r.n : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt r.pos

theorem size : 4 * (r.L : ℝ) + r.n + 2 < r.amp.re := by
  have step : 4 * (r.L : ℝ) + r.n + 2 < r.p.b r.i := by
    apply lt_of_le_of_lt _ r.small
    unfold L depth
    push_cast
    linarith
  rw [amp, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
  exact step.trans_le (le_mul_of_one_le_right (by linarith only [step]) (by linarith only [r.hre]))

theorem major_large : r.n < r.major.re := by
  rw [major, Complex.sub_re, Complex.natCast_re]
  linarith only [r.size]

theorem major_ne : r.major ≠ 0 :=
  fun e => by have := r.major_large; rw [e, Complex.zero_re] at this; linarith

local notation "N" => ((r.n+1 : ℕ) : ℕ∞ω)

theorem one_less : (r.n : ℕ∞ω) ≤ N := by exact_mod_cast Nat.le_succ _

theorem cd_par (h : r.site y) : ContDiffAt ℝ N r.par y :=
  (r.rad h).params

theorem cd_x (h : r.site y) : ContDiffAt ℝ N r.x y :=
  (r.cd_par h).fst.neg

theorem dx (h : r.site y) : HasDerivAt r.x (r.par y).k y := by
  simpa only [Complex.ofReal_neg, neg_neg] using! h.dq.ofReal_comp.neg

theorem slope_c : r.slope r.c = (r.par r.c).k :=
  Boot.ratio_self.trans (r.dx r.center).deriv

theorem x_c : r.x r.c = 0 := r.xc_c

theorem slope_mul (y : ℝ) : r.slope y * ((y-r.c : ℝ) : ℂ) = r.x y := by
  rw [mul_comm, ← smul_eq_mul, Complex.coe_smul, slope, Boot.mul_ratio, r.x_c, sub_zero]

theorem slope_ne (h : r.site y) : r.slope y ≠ 0 := by
  by_cases eq : y = r.c
  · rw [eq, r.slope_c]
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mp (r.hp.κ_pos r.i).ne')
  exact left_ne_zero_of_mul (by rw [r.slope_mul]; exact (h.deck eq).xne)

theorem τ_ne (h : r.site y) : r.τ y ≠ 0 := inv_ne_zero (r.slope_ne h)

theorem τ_mul (h : r.site y) : r.τ y * r.x y = ((y-r.c : ℝ) : ℂ) := by
  rw [← r.slope_mul, τ, inv_mul_cancel_left₀ (r.slope_ne h)]

theorem τ_val : r.τ r.c = -(r.p.b r.i : ℂ) := by
  rw [τ, r.slope_c]
  simp [par, Pair.b, Pair.κ]
theorem τ_k : r.τ r.c * (r.par r.c).k = 1 := by
  rw [← r.slope_c]
  exact inv_mul_cancel₀ (r.slope_ne r.center)

theorem cd_slope (h : r.site y) : ContDiffAt ℝ N r.slope y := by
  by_cases eq : y = r.c
  · subst y
    apply Boot.cd_ratio
    exact ((cplx (r.rad h).q).neg.of_le (by norm_cast))
  refine (((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr eq)).smul
    ((r.cd_x h).sub (contDiffAt_const (c := r.x r.c)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds eq] with t ht
  exact ite_eq_right ht

theorem cd_τ (h : r.site y) : ContDiffAt ℝ N r.τ y :=
  (r.cd_slope h).inv (r.slope_ne h)

/-! ## Variables -/

variable {m : ℕ}

def eta : Side → Sing m →L[ℂ] BandData m
  | lo => via fstL sndL
  | hi => via sndL sndL

theorem pack_eta (s : Side) (f : Side → BandData m) (d : TF m) :
    eta s (d, f lo, f hi) = f s := by cases s <;> rfl

theorem sing_ext {a b : Sing m} (hd : a.1 = b.1)
    (he : ∀ s, eta s a = eta s b) : a = b :=
  Prod.ext hd (Prod.ext (he lo) (he hi))

def pol : Ship m →L[ℂ] Polar m := via fstL fstL
def ws : Ship m →L[ℂ] Data m := via fstL (via sndL fstL)
def ds : Ship m →L[ℂ] TF m := via fstL sndL
def transverse : Ship m →L[ℂ] BandData m := via sndL (via sndL fstL)

def state : Ship m →L[ℂ] State m := joinL pol (joinL ws ds)

def muted (y : ℝ) : Ship m →L[ℂ] State m :=
  joinL pol (r.x y • joinL ws ds)

theorem cd_muted (h : r.site y) :
    ContDiffAt ℝ N (r.muted (m := m)) y :=
  join_cd contDiffAt_const ((r.cd_x h).smul contDiffAt_const)

/-! ## System -/

def weight (y : ℝ) := r.x y ^ r.L
def power (y : ℝ) := r.x y ^ (r.L+8)

def tailLoad (s : Side) (y : ℝ) : Ship m →L[ℂ] Source m :=
  via (r.taInst s y).load
    (joinL (r.power y • pol) (r.weight y • via (eta s) sndL))

def press (y : ℝ) : Ship m →L[ℂ] Source m :=
  via (r.trInst y).load (joinL pol transverse) +
    via (zoom (r.x y ^ (r.L+6)) (r.x y ^ (r.L+7)) (r.power y))
      (r.tailLoad lo y + r.tailLoad hi y)

def A (y : ℝ) : Ship m →L[ℂ] Reg m :=
  joinL (via (du (r.par y).l) state) <|
    joinL (via (evolveW r.lam (r.par y)) (joinL state (r.press y)))
      (via ((r.trInst y).wheel r.lam) transverse + via (r.trInst y).spray state)

def tension (y : ℝ) : Ship m →L[ℂ] TF m :=
  r.τ y •
    (-alpha r.lam (r.par y) • ds +
      via (drive (r.par y))
        (joinL pol (joinL ws (via (via sndL sndL) (r.press y)))))

def shift (y : ℝ) := (r.L : ℂ) * (r.par y).k

def roll (s : Side) (y : ℝ) : BandData m →L[ℂ] BandData m :=
  (r.taInst s y).wheel r.lam - r.shift y • oneL

def pedal (s : Side) (y : ℝ) : Ship m →L[ℂ] BandData m :=
  r.τ y •
    (via (r.roll s y) (via (eta s) sndL) +
      r.x y^7 • via (r.taInst s y).spray (r.muted y))

def J (y : ℝ) : Ship m →L[ℂ] Sing m :=
  joinL (r.tension y) (joinL (r.pedal lo y) (r.pedal hi y))

def B (y : ℝ) : Ship m →L[ℂ] Sing m :=
  r.J y - r.amp • sndL

/-- Aperture for the large-rate solver. The unknown is
`((u, w, tr), (d, η_lo, η_hi))` with tail packet `x^L η` from the active copy.
Its derivative equals `(A, J)` plus forcing after multiplying the
singular part of the derivative by `y-c`. -/
def sys (m : ℕ) : Mixed (Reg m) (Sing m) :=
  ⟨r.c, r.amp, r.A, r.B⟩

theorem weight_ne (h : r.deck y) : r.weight y ≠ 0 := pow_ne_zero _ h.xne
theorem power_ne (h : r.deck y) : r.power y ≠ 0 := pow_ne_zero _ h.xne

theorem cd_weight (h : r.site y) : ContDiffAt ℝ N r.weight y := (r.cd_x h).pow _

theorem cd_tailLoad (h : r.site y) (s : Side) :
    ContDiffAt ℝ N (r.tailLoad (m := m) s) y :=
  via_cd (r.cd_taInst h s).fst
    (join_cd (((r.cd_x h).pow _).smul contDiffAt_const) ((r.cd_weight h).smul contDiffAt_const))

theorem cd_press (h : r.site y) :
    ContDiffAt ℝ N (r.press (m := m)) y := by
  have x := r.cd_x h
  refine ContDiffAt.add (via_cd ?_ contDiffAt_const) (via_cd ?_ ?_)
  · exact (r.cd_trInst h).fst
  · have pow : ContDiffAt ℝ N r.power y := x.pow _
    exact feed_cd cd_zoom ((x.pow _).prodMk ((x.pow _).prodMk pow))
  · exact (r.cd_tailLoad h lo).add (r.cd_tailLoad h hi)

theorem cd_evolve (h : r.site y) :
    ContDiffAt ℝ N (fun t => evolveW (m := m) r.lam (r.par t)) y :=
  feed_cd contDiff_evolveW (contDiffAt_const.prodMk (r.cd_par h))

theorem cd_A (h : r.site y) :
    ContDiffAt ℝ N (r.A (m := m)) y := by
  have t := r.cd_trInst (m := m) h
  refine join_cd ?_ (join_cd ?_ ?_)
  · exact via_cd (feed_cd contDiff_du (r.cd_par h).snd.snd.fst) contDiffAt_const
  · exact via_cd (r.cd_evolve h) (join_cd contDiffAt_const (r.cd_press h))
  · refine (via_cd ?_ contDiffAt_const).add (via_cd t.snd.fst contDiffAt_const)
    exact ((contDiffAt_const (c := 1+r.lam)).smul t.snd.snd.fst).sub t.snd.snd.snd

theorem cd_tension (h : r.site y) :
    ContDiffAt ℝ N (r.tension (m := m)) y := by
  have p := r.cd_par h
  refine (r.cd_τ h).smul (ContDiffAt.add ?_ ?_)
  · have ha : ContDiffAt ℝ N (fun t => alpha r.lam (r.par t)) y :=
      ((contDiffAt_const.add p.snd.fst).add contDiffAt_const).sub (p.fst.mul p.snd.snd.fst)
    exact ha.neg.smul contDiffAt_const
  · exact via_cd (feed_cd contDiff_drive p) (join_cd contDiffAt_const
      (join_cd contDiffAt_const (via_cd contDiffAt_const (r.cd_press h))))

theorem cd_shift (h : r.site y) : ContDiffAt ℝ N r.shift y :=
  contDiffAt_const.mul (r.cd_par h).snd.fst

theorem cd_pedal (h : r.site y) (s : Side) :
    ContDiffAt ℝ N (r.pedal (m := m) s) y := by
  have b := r.cd_taInst (m := m) h s
  refine (r.cd_τ h).smul ((via_cd ?_ contDiffAt_const).add
    (((r.cd_x h).pow _).smul (via_cd b.snd.fst (r.cd_muted h))))
  exact ((((contDiffAt_const (c := 1+r.lam)).smul b.snd.snd.fst).sub b.snd.snd.snd).sub
    ((r.cd_shift h).smul contDiffAt_const))

theorem cd_J (h : r.site y) :
    ContDiffAt ℝ N (r.J (m := m)) y :=
  join_cd (r.cd_tension h) (join_cd (r.cd_pedal h lo) (r.cd_pedal h hi))

theorem cd_B (h : r.site y) :
    ContDiffAt ℝ N (r.B (m := m)) y :=
  (r.cd_J h).sub contDiffAt_const

theorem press_eq (y : ℝ) (z : Ship m) :
    r.press y z = (r.trInst y).load (z.1.1, z.1.2.2) +
      zoom (r.x y ^ (r.L+6)) (r.x y ^ (r.L+7)) (r.power y)
        (r.tailLoad lo y z + r.tailLoad hi y z) := rfl

theorem tension_eq (y : ℝ) (z : Ship m) :
    r.tension y z = r.τ y •
      (-alpha r.lam (r.par y) • z.2.1 +
        drive (r.par y) (z.1.1, z.1.2.1, (r.press y z).2.2)) := rfl

theorem pedal_eq (s : Side) (y : ℝ) (z : Ship m) :
    r.pedal s y z = r.τ y •
      ((r.taInst s y).wheel r.lam (eta s z.2) - r.shift y • eta s z.2 +
        r.x y^7 • (r.taInst s y).spray (r.muted y z)) := rfl

theorem eta_J (s : Side) (y : ℝ) (z : Ship m) :
    eta s (r.J y z) = r.pedal s y z := pack_eta s (fun s => r.pedal s y z) _

theorem B_eq (y : ℝ) (z : Ship m) :
    r.B y z = r.J y z - r.amp • z.2 := rfl

/-! ## Center structure -/

theorem press_c (z : Ship m) :
    r.press r.c z = (r.trInst r.c).load (z.1.1, z.1.2.2) := by
  rw [press_eq, power, r.x_c, zoom_apply]
  simp

theorem press_stress (z : Ship m) :
    r.press r.c z = stress r.g r.c z.1.1 (fun t => z.1.2.2 (t/2)) := by
  rw [r.center.stress_zero (r.hp.q_c _), press_c,
    r.center.drop_tr (radial_mono (r.rad r.center) (by omega))]
  rfl

theorem tension_c (v : Sing m) :
    r.tension r.c (0, v) = (r.amp - 1) • v.1 := by
  have a : r.τ r.c * -alpha r.lam (r.par r.c) = r.amp - 1 := by
    have q : (r.par r.c).q = 0 := by simp [par, r.hp.q_c]
    rw [alpha, q, zero_mul, sub_zero, amp, ← neg_eq_iff_eq_neg.mpr r.τ_val]
    linear_combination -r.τ_k
  have p : r.press r.c (0, v) = 0 := (r.press_c _).trans (map_zero _)
  rw [tension_eq, p]
  change _ • (_ + drive _ 0) = _
  rw [map_zero, add_zero, smul_smul, a]

theorem pedal_c (s : Side) (z : Ship m) :
    r.pedal s r.c z = r.major • eta s z.2 := by
  have a : r.τ r.c * (-(1+r.lam) - r.shift r.c) = r.major := by
    rw [shift, major, amp, ← neg_eq_iff_eq_neg.mpr r.τ_val]
    linear_combination -(r.L : ℂ) * r.τ_k
  rw [pedal_eq, taInst_wheel_c, r.x_c, zero_pow (by decide), zero_smul, add_zero,
    ← sub_smul, smul_smul, a]

theorem J_c (v : Sing m) :
    r.J r.c (0, v) = ((r.amp - 1) • v.1, r.major • v.2) :=
  Prod.ext (r.tension_c v) (Prod.ext (r.pedal_c lo _) (r.pedal_c hi _))

theorem self_c (v : Sing m) :
    (r.sys m).selfCoeff r.c v = (-v.1, -(r.L : ℂ) • v.2) := by
  change r.B r.c (0, v) = _
  rw [B_eq, J_c]
  apply Prod.ext
  · dsimp only [Prod.fst_sub, Prod.smul_fst]
    rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub]
  · dsimp only [Prod.snd_sub, Prod.smul_snd]
    rw [major, sub_smul, sub_right_comm, sub_self, zero_sub, neg_smul]

theorem ready (m : ℕ) : (r.sys m).Ready := by
  constructor
  · change 1 ≤ r.amp.re
    linarith only [r.size]
  · exact r.center.eventually.mono fun _ h => (r.cd_A h).continuousAt
  · exact r.center.eventually.mono fun _ h => (r.cd_B h).continuousAt
  · have lt : (r.L : ℝ) < r.amp.re / 4 := by linarith only [r.size]
    refine ((r.sys m).selfCoeff r.c |>.opNorm_le_bound (by positivity) ?_).trans_lt lt
    intro v
    rw [r.self_c, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_neg]
      exact (norm_fst_le v).trans
        (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast depth_pos r.n))
    · rw [norm_smul, norm_neg, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity)

theorem crosses (m : ℕ) : Boot.Crosses r.n (r.sys m).indicial := by
  have e : (r.sys m).indicial =
      ((r.amp - 1) • oneL).prodMap (r.major • oneL) := by
    apply ContinuousLinearMap.ext
    intro v
    change r.amp • v + r.B r.c (0, v) = _
    rw [B_eq, add_sub_cancel, J_c]
    rfl
  rw [e]
  exact (Boot.crosses_scalar (by rw [Complex.sub_re, Complex.one_re]; linarith only [r.size])).prod
    (Boot.crosses_scalar r.major_large)

/-! ## Forcing -/

def water (y : ℝ) : Source m →L[ℂ] Reg m :=
  joinL 0 (joinL (via (evolveW r.lam (r.par y)) (joinL 0 oneL)) 0)

def source (y : ℝ) : Source m →L[ℂ] Ship m :=
  joinL (r.water y) <|
    joinL (r.τ y • via (drive (r.par y)) (joinL 0 (joinL 0 (via sndL sndL)))) 0

def gain (s : Side) (y : ℝ) : ℂ :=
  if s.Active (r.g.q y) then r.τ y / r.weight y else 0

def hiss (s : Side) (y : ℝ) : BandData m →L[ℂ] BandData m :=
  r.gain s y • (r.taInst s y).noise

def forcing (y : ℝ) : PacketSource m →L[ℂ] Ship m :=
  via (r.source y) fstL +
    joinL (joinL 0 (joinL 0 (via (r.trInst y).noise (via fstL sndL))))
      (joinL 0 (via (joinL (r.hiss lo y) (r.hiss hi y)) (via sndL sndL)))

def rain (F : Force m) (y : ℝ) : Ship m :=
  r.forcing y (packets r.g F y)

theorem cd_water (h : r.site y) :
    ContDiffAt ℝ N (r.water (m := m)) y :=
  join_cd contDiffAt_const (join_cd (via_cd (r.cd_evolve h) contDiffAt_const) contDiffAt_const)

theorem cd_source (h : r.site y) :
    ContDiffAt ℝ N (r.source (m := m)) y :=
  join_cd (r.cd_water h) (join_cd
    ((r.cd_τ h).smul (via_cd (feed_cd contDiff_drive (r.cd_par h)) contDiffAt_const)) contDiffAt_const)

theorem cd_gain (h : r.deck y) (s : Side) :
    ContDiffAt ℝ N (r.gain s) y := by
  by_cases a : s.Active (r.g.q y)
  · refine (cd_divc (r.cd_τ h.toSite) (r.cd_weight h.toSite) (r.weight_ne h)).congr_of_eventuallyEq ?_
    exact (a.eventually h.dq.continuousAt).mono fun _ ha => ite_eq_left ha
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    exact ((flip_active h.ne a).eventually h.dq.continuousAt).mono fun _ ha => ite_eq_right fun hh => hh.other ha

theorem cd_hiss (h : r.deck y) (s : Side) :
    ContDiffAt ℝ N (r.hiss (m := m) s) y :=
  (r.cd_gain h s).smul (r.cd_taInst h.toSite s).snd.snd.fst

theorem cd_forcing (h : r.deck y) :
    ContDiffAt ℝ N (r.forcing (m := m)) y := by
  refine (via_cd (r.cd_source h.toSite) contDiffAt_const).add (join_cd ?_ ?_)
  · exact join_cd contDiffAt_const (join_cd contDiffAt_const
      (via_cd (r.cd_trInst h.toSite).snd.snd.fst contDiffAt_const))
  · exact join_cd contDiffAt_const
      (via_cd (join_cd (r.cd_hiss h lo) (r.cd_hiss h hi)) contDiffAt_const)

theorem source_eq (y : ℝ) (v : Source m) :
    r.source y v = ((0, evolveW r.lam (r.par y) (0, v), 0),
      r.τ y • drive (r.par y) (0, 0, v.2.2), 0, 0) := rfl

theorem forcing_eq (y : ℝ) (f : PacketSource m) :
    r.forcing y f =
      ((0, evolveW r.lam (r.par y) (0, f.1), (r.trInst y).noise f.2.1),
        r.τ y • drive (r.par y) (0, 0, f.1.2.2), r.hiss lo y f.2.2, r.hiss hi y f.2.2) := by
  change r.source y f.1 + ((0, 0, (r.trInst y).noise f.2.1),
    0, r.hiss lo y f.2.2, r.hiss hi y f.2.2) = _
  rw [source_eq]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

variable {F : Force m}

theorem cd_rain (h : r.deck y) (hf : F.RegAt r.g r.n y) :
    ContDiffAt ℝ r.n (r.rain F) y :=
  Boot.act ((r.cd_forcing h).of_le r.one_less) (h.cd_packets hf)

/-- Dry forcing at a point. -/
def Dry (F : Force m) (y : ℝ) : Prop := ∀ z, 0 < z → F.gas y z = 0

theorem dry_pack (d : Dry F y) {w : Wing} (hw : Wide w (r.g.q y)) :
    pack w r.g F y = 0 :=
  pack_unpack (f := fun _ => 0) (fun _ hz => by rw [d _ hz, unpack, Packet.zero_apply]) hw

theorem dry_hiss (h : r.site y) (d : Dry F y) (s : Side) :
    r.hiss s y (pack ta r.g F y) = 0 := by
  by_cases a : s.Active (r.g.q y)
  · rw [r.dry_pack d ⟨h.base, fun _ => a.ne⟩, map_zero]
  · rw [hiss, gain, ite_eq_right a, zero_smul]
    rfl

theorem rain_dry (h : r.site y) (d : Dry F y) :
    r.rain F y = r.source y (F.state y) := by
  rw [rain, forcing_eq, source_eq]
  dsimp only [packets]
  rw [r.dry_pack d h.wide_tr, map_zero, r.dry_hiss h d, r.dry_hiss h d]

theorem rain_zero (h : r.site y) (d : F.IsAt y 0) : r.rain F y = 0 := by
  rw [r.rain_dry h d.gas, d.state]
  exact map_zero _

theorem cd_rain_c (hf : F.RegAt r.g r.n r.c) (d : ∀ᶠ y in 𝓝 r.c, Dry F y) :
    ContDiffAt ℝ r.n (r.rain F) r.c :=
  (Boot.act ((r.cd_source r.center).of_le r.one_less)
    hf.state).congr_of_eventuallyEq ((r.center.eventually.and d).mono fun _ h => r.rain_dry h.1 h.2)

/-! ## Conversion -/

/-- Vector field before the Euler division. -/
def beat (y : ℝ) (z : Ship m) (f : PacketSource m) : Ship m :=
  (r.A y z, r.J y z) + r.forcing y f

/-- Left side of the system. -/
def tick (y : ℝ) (v : Ship m) : Ship m :=
  (v.1, (y-r.c) • v.2)

theorem beat_reg (y : ℝ) (z : Ship m) (f : PacketSource m) :
    (r.beat y z f).1 =
      (du (r.par y).l (state z),
        evolveW r.lam (r.par y) (state z, r.press y z + f.1),
        (r.trInst y).wheel r.lam (transverse z) + (r.trInst y).spray (state z) +
          (r.trInst y).noise f.2.1) := by
  rw [beat, forcing_eq, Prod.fst_add]
  refine Prod.ext (add_zero _) (Prod.ext ?_ rfl)
  change evolveW _ _ (state z, r.press y z) + evolveW _ _ (0, f.1) = _
  rw [← map_add, Prod.mk_add_mk, add_zero]

theorem beat_d (y : ℝ) (z : Ship m) (f : PacketSource m) :
    (r.beat y z f).2.1 = r.τ y •
      (-alpha r.lam (r.par y) • z.2.1 +
        drive (r.par y) (z.1.1, z.1.2.1, (r.press y z + f.1).2.2)) := by
  rw [beat, forcing_eq]
  change r.tension y z + _ = _
  rw [tension_eq, ← smul_add, add_assoc, ← map_add, Prod.mk_add_mk, add_zero,
    Prod.mk_add_mk, add_zero]
  rfl

theorem beat_eta (s : Side) (y : ℝ) (z : Ship m) (f : PacketSource m) :
    eta s (r.beat y z f).2 = r.pedal s y z + r.hiss s y f.2.2 := by
  rw [beat, forcing_eq, Prod.snd_add, map_add, eta_J]
  cases s <;> rfl

variable {s : Side}

theorem beat_eta_zero (h : r.site y) (a : ¬s.Active (r.g.q y))
    {z : Ship m} (hz : eta s z.2 = 0) (f : PacketSource m) :
    eta s (r.beat y z f).2 = 0 := by
  rw [beat_eta, pedal_eq, hz, r.taInst_spray_zero h a, hiss, gain, ite_eq_right a]
  simp

theorem tick_eta (s : Side) (y : ℝ) (v : Ship m) :
    eta s (r.tick y v).2 = ((y-r.c : ℝ) : ℂ) • eta s v.2 := by
  change eta s ((y-r.c) • v.2) = _
  rw [← map_smul, Complex.coe_smul]

def dump (s : Side) (y : ℝ) (z : Ship m) : PacketState m :=
  (state z, transverse z, r.weight y • eta s z.2)

def dumpJet (s : Side) (y : ℝ) (z v : Ship m) : PacketState m :=
  (state v, transverse v,
    r.weight y • eta s v.2 + deriv r.weight y • eta s z.2)

theorem ta_active (a : s.Active (r.g.q y)) :
    r.taInst (m := m) s y = music (bass r.g y (r.power y)) := by
  rw [taInst, split_active a]
  rfl

theorem tailLoad_zero (h : r.site y) (a : ¬s.Active (r.g.q y)) (z : Ship m) :
    r.tailLoad s y z = 0 := by
  change (r.taInst s y).load _ = _
  rw [r.taInst_load_zero h a]
  rfl

theorem press_dump (h : r.deck y) (a : s.Active (r.g.q y)) (z : Ship m) :
    load (r.x y) (r.power y) (r.trInst y) (r.taInst s y) (r.dump s y z) = r.press y z := by
  have e : r.tailLoad lo y z + r.tailLoad hi y z = r.tailLoad s y z := by
    have k := r.tailLoad_zero h.toSite a.other z
    cases s
    · rw [show r.tailLoad hi y z = 0 from k, add_zero]
    · rw [show r.tailLoad lo y z = 0 from k, zero_add]
  have p : r.power y / r.x y ^ 2 = r.x y ^ (r.L+6) := by
    rw [div_eq_iff (pow_ne_zero _ h.xne), ← pow_add]
    rfl
  have q : r.power y / r.x y = r.x y ^ (r.L+7) := by
    rw [div_eq_iff h.xne, ← pow_succ]
    rfl
  rw [load, p, q, press_eq, e]
  rfl

theorem shift_weight (h : r.site y) :
    r.x y * deriv r.weight y = r.weight y * r.shift y := by
  have d : HasDerivAt r.weight _ y := (r.dx h).pow r.L
  rw [d.deriv, weight, shift]
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (depth_pos r.n).ne'
  change r.L = _ at e
  rw [e, Nat.succ_sub_one, pow_succ]
  ring

variable {z v : Ship m} {f : PacketSource m}

private theorem dump_ta (h : r.deck y) (a : s.Active (r.g.q y)) :
    r.x y • (r.dumpJet s y z v).2.2 =
        (r.taInst s y).wheel r.lam (r.dump s y z).2.2 +
        (r.power y / r.x y) • (r.taInst s y).spray (r.muted y z) +
        (r.taInst s y).noise f.2.2 ↔
      eta s (r.tick y v).2 = eta s (r.beat y z f).2 := by
  have sq : r.power y / r.x y = r.weight y * r.x y^7 := by
    rw [div_eq_iff h.xne, weight, ← pow_add, ← pow_succ]
    rfl
  dsimp only [dumpJet, dump]
  rw [map_smul, sq, smul_add, smul_comm (r.x y), smul_smul (r.x y), r.shift_weight h.toSite,
    mul_smul, mul_smul, ← smul_add, ← smul_add]
  have nz := r.weight_ne h
  conv_lhs => rhs; rhs; rw [← smul_inv_smul₀ nz ((r.taInst s y).noise f.2.2)]
  rw [← smul_add, smul_right_inj nz, tick_eta, beat_eta, pedal_eq, hiss, gain, ite_eq_left a,
    smul_apply, div_eq_mul_inv, mul_smul, ← smul_add, ← r.τ_mul h.toSite,
    mul_smul, smul_right_inj (r.τ_ne h.toSite), ← eq_sub_iff_add_eq, add_sub_right_comm,
    add_sub_right_comm]

private theorem dump_d (h : r.site y) :
    r.x y • v.2.1 = -alpha r.lam (r.par y) • z.2.1 +
        drive (r.par y) (z.1.1, z.1.2.1, (r.press y z + f.1).2.2) ↔
      (r.tick y v).2.1 = (r.beat y z f).2.1 := by
  rw [beat_d, ← smul_right_inj (r.τ_ne h), smul_smul, r.τ_mul h, Complex.coe_smul]
  rfl

private theorem flight_basis (a : s.Active (r.g.q y)) :
    ActualFlight (m := m) r.g r.lam y (r.power y) =
      Flight (r.x y) (r.power y) r.lam (r.par y) (r.trInst y) (r.taInst s y) := by
  rw [r.ta_active a]
  rfl

theorem toFlight (h : r.deck y) (a : s.Active (r.g.q y))
    (eq : r.tick y v = r.beat y z f) :
    ActualFlight r.g r.lam y (r.power y) (r.dump s y z) (r.dumpJet s y z v) f := by
  rw [r.flight_basis a]
  have e := congrArg Prod.fst eq
  rw [beat_reg] at e
  have e' := congrArg Prod.snd e
  refine ⟨congrArg Prod.fst e, ?_, ?_, congrArg Prod.snd e',
    (r.dump_ta h a).mpr (by rw [eq])⟩
  · rw [r.press_dump h a]
    exact congrArg Prod.fst e'
  · rw [r.press_dump h a]
    exact (r.dump_d (v := v) h.toSite).mpr (by rw [eq])

theorem ofFlight (h : r.deck y) (a : s.Active (r.g.q y))
    (hf : ActualFlight r.g r.lam y (r.power y) (r.dump s y z) (r.dumpJet s y z v) f)
    (hz : eta s.flip z.2 = 0) (hv : eta s.flip v.2 = 0) :
    r.tick y v = r.beat y z f := by
  rw [r.flight_basis a] at hf
  obtain ⟨du, dw, dd, dt, db⟩ := hf
  rw [r.press_dump h a] at dw dd
  apply Prod.ext
  · rw [beat_reg]
    exact Prod.ext du (Prod.ext dw dt)
  refine sing_ext ((r.dump_d h.toSite).mp dd) fun t => ?_
  rcases show t = s ∨ t = s.flip by cases s <;> cases t <;> decide with rfl | rfl
  · exact (r.dump_ta h a).mp db
  · rw [tick_eta, hv, smul_zero, r.beat_eta_zero h.toSite a.other hz]

/-! ## Lifting punctured profiles -/

variable {P : Profile m} {w : ℝ → Ship m}

def board (s : Side) (y : ℝ) (b : BandData m) : BandData m :=
  if s.Active (r.g.q y) then (r.weight y)⁻¹ • b else 0

def embark (P : Profile m) (y : ℝ) : Ship m :=
  let t := packets r.g P y
  ((t.1.1, t.1.2.1, t.2.1), t.1.2.2, r.board lo y t.2.2, r.board hi y t.2.2)

theorem eta_embark (s : Side) (y : ℝ) (P : Profile m) :
    eta s (r.embark P y).2 = r.board s y (pack ta r.g P y) :=
  pack_eta s (fun t => r.board t y _) _

theorem dump_embark (h : r.deck y) (a : s.Active (r.g.q y)) (P : Profile m) :
    r.dump s y (r.embark P y) = packets r.g P y := by
  rw [dump, eta_embark, board, ite_eq_left a, smul_inv_smul₀ (r.weight_ne h)]
  rfl

theorem embark_zero (h : r.deck y) (hp : P.IsAt y 0) : r.embark P y = 0 := by
  have pk (w) : pack w r.g P y = 0 :=
    pack_unpack (f := fun _ => 0) (fun _ hz => (hp.gas _ hz).trans
      (Packet.zero_apply _).symm) (h.both w)
  have st : P.state y = 0 := hp.state
  simp [embark, packets, pk, st, board]

theorem cd_board (h : r.deck y) (s : Side) {b : ℝ → BandData m} (hb : ContDiffAt ℝ r.n b y) :
    ContDiffAt ℝ r.n (fun t => r.board s t (b t)) y := by
  by_cases a : s.Active (r.g.q y)
  · refine ((((r.cd_weight h.toSite).of_le r.one_less).inv
      (r.weight_ne h)).smul hb).congr_of_eventuallyEq ?_
    exact (a.eventually h.dq.continuousAt).mono fun _ ha => ite_eq_left ha
  · refine (contDiffAt_const (c := (0 : BandData m))).congr_of_eventuallyEq ?_
    exact ((flip_active h.ne a).eventually h.dq.continuousAt).mono fun _ ha => ite_eq_right fun hh => hh.other ha

theorem cd_embark (h : r.deck y) (hp : P.RegAt r.g r.n y) :
    ContDiffAt ℝ r.n (r.embark P) y := by
  have t := h.cd_packets hp
  exact (t.fst.fst.prodMk (t.fst.snd.fst.prodMk t.snd.fst)).prodMk
    (t.fst.snd.snd.prodMk ((r.cd_board h lo t.snd.snd).prodMk (r.cd_board h hi t.snd.snd)))

theorem eta_der (hw : HasDerivAt w v y) (s : Side) :
    HasDerivAt (fun t => eta s (w t).2) (eta s v.2) y :=
  ((eta s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (deriv_snd hw)

theorem dump_der (h : r.site y) (hw : HasDerivAt w v y) (s : Side) :
    HasDerivAt (fun t => r.dump s t (w t)) (r.dumpJet s y (w y) v) y := by
  have dw := (((r.cd_weight h).of_le r.one_less).differentiableAt r.pos_cast).hasDerivAt
  exact ((state.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hw).prodMk
    (((transverse.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hw).prodMk
      (dw.smul (eta_der hw s)))

def LineAt (F : Force m) (w : ℝ → Ship m) (y : ℝ) : Prop :=
  ∃ v, HasDerivAt w v y ∧ r.tick y v = r.beat y (w y) (packets r.g F y)

/-- Lift reduced solutions. -/
theorem embark_line (h : r.deck y) (hf : F.RegAt r.g r.n y)
    (hp : ∀ᶠ t in 𝓝 y, ReducedAt r.g r.lam r.n F P t) :
    r.LineAt F (r.embark P) y := by
  obtain ⟨s, a⟩ := exists_active h.ne
  have near := a.eventually h.dq.continuousAt
  have hp' := hp.self_of_nhds
  have dw := ((r.cd_embark h hp'.reg).differentiableAt r.pos_cast).hasDerivAt
  have zero : (fun t => eta s.flip (r.embark P t).2) =ᶠ[𝓝 y] fun _ => 0 :=
    near.mono fun t ht => by dsimp only; rw [eta_embark, board, ite_eq_right ht.other]
  refine ⟨_, dw, r.ofFlight h a ?_ zero.self_of_nhds
    ((eta_der dw s.flip).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq zero))⟩
  have d : HasDerivAt (packets r.g P) _ y :=
    (r.dump_der h.toSite dw s).congr_of_eventuallyEq
      ((h.eventually.and near).mono fun t ht => (r.dump_embark ht.1 ht.2 P).symm)
  rw [r.dump_embark h a, ← d.deriv]
  exact (h.flight_iff (r.power_ne h) (hp.mono fun _ ht => ht.reg) hf r.pos).mp hp'

theorem descend (h : r.deck y) (hf : F.RegAt r.g r.n y)
    (hp : ∀ᶠ t in 𝓝 y, P.RegAt r.g r.n t)
    (hw : r.LineAt F w y) (a : s.Active (r.g.q y))
    (he : packets r.g P =ᶠ[𝓝 y] fun t => r.dump s t (w t)) :
    ReducedAt r.g r.lam r.n F P y := by
  obtain ⟨v, d, eq⟩ := hw
  have j := ((r.dump_der h.toSite d s).congr_of_eventuallyEq he).deriv
  apply (h.flight_iff (r.power_ne h) hp hf r.pos).mpr
  rw [he.self_of_nhds, j]
  exact r.toFlight h a eq

/-! ## Paths on a segment -/

/-- The locations and the forcing are admissible. -/
structure Calm (F : Force m) (I : Set ℝ) : Prop where
  at_site {y : ℝ} : y ∈ I → r.site y
  reg_near {y : ℝ} : y ∈ I → ∀ᶠ t in 𝓝 y, F.RegAt r.g r.n t
  dry : r.c ∈ I → ∀ᶠ t in 𝓝 r.c, Dry F t

/-- A continuous solution of the mixed system, on any set. -/
structure Path (F : Force m) (w : ℝ → Ship m) (I : Set ℝ) : Prop
    extends r.Calm F I where
  cont : ContinuousOn w I
  sol : (r.sys m).Sol I (r.rain F) w

variable {r} {I I' : Set ℝ}

theorem Calm.reg (h : r.Calm F I) (hy : y ∈ I) : F.RegAt r.g r.n y :=
  (h.reg_near hy).self_of_nhds

theorem Calm.mono (h : r.Calm F I) (sub : I' ⊆ I) : r.Calm F I' :=
  ⟨fun hy => h.at_site (sub hy), fun hy => h.reg_near (sub hy), fun hy => h.dry (sub hy)⟩

theorem Calm.cd_rain (h : r.Calm F I) (hy : y ∈ I) :
    ContDiffAt ℝ r.n (r.rain F) y := by
  by_cases e : y = r.c
  · subst y
    exact r.cd_rain_c (h.reg hy) (h.dry hy)
  · exact r.cd_rain ((h.at_site hy).deck e) (h.reg hy)

theorem Calm.cont_rain (h : r.Calm F I) : ContinuousOn (r.rain F) I :=
  fun _ hy => (h.cd_rain hy).continuousAt.continuousWithinAt

theorem Path.mono (h : r.Path F w I) (sub : I' ⊆ I) : r.Path F w I' :=
  ⟨h.toCalm.mono sub, h.cont.mono sub, h.sol.mono sub⟩

theorem Path.congr (h : r.Path F w I) {u} (e : EqOn u w I) : r.Path F u I :=
  ⟨h.toCalm, h.cont.congr e, h.sol.congr (fun _ _ => rfl) e.symm e.symm⟩

theorem beat_sing (r : Ride) (F : Force m) (y : ℝ) (z : Ship m) :
    (r.beat y z (packets r.g F y)).2 =
      (r.sys m).α • z.2 + ((r.sys m).B y z + (r.rain F y).2) := by
  change _ = r.amp • z.2 + (r.B y z + _)
  rw [B_eq, ← add_assoc, add_sub_cancel]
  rfl

theorem Path.reg_der (h : r.Path F w I) (hy : y ∈ I) :
    HasDerivWithinAt (fun t => (w t).1)
      (r.beat y (w y) (packets r.g F y)).1 I y :=
  h.sol.reg y hy

theorem Path.sing_der (h : r.Path F w I) (hy : y ∈ I) :
    ∃ d, (y ≠ r.c → HasDerivWithinAt (fun t => (w t).2) d I y) ∧
      (y-r.c) • d = (r.beat y (w y) (packets r.g F y)).2 := by
  rw [beat_sing]
  exact h.sol.sing y hy

theorem Path.c_eta (h : r.Path F w I) (hc : r.c ∈ I) (s : Side) :
    eta s (w r.c).2 = 0 := by
  obtain ⟨d, _, eq⟩ := h.sing_der hc
  have e := congrArg (eta s) eq.symm
  have a : ¬s.Active (r.g.q r.c) := fun a => a.ne (r.hp.q_c _)
  rw [sub_self, zero_smul, map_zero, beat_eta, r.pedal_c, hiss, gain, ite_eq_right a,
    zero_smul, zero_apply, add_zero] at e
  exact (smul_eq_zero.mp e).resolve_left r.major_ne

def TickWithin (r : Ride) (F : Force m) (w : ℝ → Ship m) (I : Set ℝ) (y : ℝ) :=
  ∃ v, HasDerivWithinAt w v I y ∧ r.tick y v = r.beat y (w y) (packets r.g F y)

theorem Path.tick (h : r.Path F w I) (hy : y ∈ I) (ne : y ≠ r.c) :
    r.TickWithin F w I y := by
  obtain ⟨_, d, eq⟩ := h.sing_der hy
  exact ⟨_, (h.reg_der hy).prodMk (d ne), Prod.ext rfl eq⟩

theorem Path.line (h : r.Path F w I) (hy : I ∈ 𝓝 y) (ne : y ≠ r.c) : r.LineAt F w y := by
  obtain ⟨_, d, eq⟩ := h.tick (mem_of_mem_nhds hy) ne
  exact ⟨_, d.hasDerivAt hy, eq⟩

theorem Calm.path (h : r.Calm F I) (eq : ∀ y ∈ I, r.TickWithin F w I y) :
    r.Path F w I := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, d, _⟩ := eq y hy
    exact d.continuousWithinAt
  · intro y hy
    obtain ⟨v, d, e⟩ := eq y hy
    have d1 : HasDerivWithinAt (fun t => (w t).1) (r.tick y v).1 I y := d.fst
    rw [e] at d1
    exact d1
  · intro y hy
    obtain ⟨v, d, e⟩ := eq y hy
    exact ⟨v.2, fun _ => d.snd, (congrArg Prod.snd e).trans (r.beat_sing ..)⟩

theorem Calm.embark (h : r.Calm F I) (ne : r.c ∉ I)
    (hp : ∀ y ∈ I, ∀ᶠ t in 𝓝 y, ReducedAt r.g r.lam r.n F P t) :
    r.Path F (r.embark P) I := by
  apply h.path
  intro y hy
  obtain ⟨_, d, e⟩ := r.embark_line ((h.at_site hy).deck (by rintro rfl; exact ne hy))
    (h.reg hy) (hp y hy)
  exact ⟨_, d.hasDerivWithinAt, e⟩

/-! ## Ordinary solution off center -/

variable (r)

def off (y : ℝ) : Ship m →L[ℂ] Ship m :=
  joinL fstL ((y-r.c)⁻¹ • sndL)

def outer (y : ℝ) : Ship m →L[ℂ] Ship m :=
  via (r.off y) (joinL (r.A y) (r.J y))

def inlet (y : ℝ) : PacketSource m →L[ℂ] Ship m :=
  via (r.off y) (r.forcing y)

def spray (F : Force m) (y : ℝ) : Ship m :=
  r.inlet y (packets r.g F y)

theorem cd_off (ne : y ≠ r.c) : ContDiffAt ℝ N (r.off (m := m)) y :=
  join_cd contDiffAt_const
    (((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr ne)).smul contDiffAt_const)

theorem cd_outer (h : r.deck y) : ContDiffAt ℝ N (r.outer (m := m)) y :=
  via_cd (r.cd_off h.ne_c) (join_cd (r.cd_A h.toSite) (r.cd_J h.toSite))

theorem cd_inlet (h : r.deck y) : ContDiffAt ℝ N (r.inlet (m := m)) y :=
  via_cd (r.cd_off h.ne_c) (r.cd_forcing h)

theorem cd_spray (h : r.deck y) (hf : F.RegAt r.g r.n y) :
    ContDiffAt ℝ r.n (r.spray F) y :=
  Boot.act ((r.cd_inlet h).of_le r.one_less) (h.cd_packets hf)

theorem spray_zero (h : r.site y) (hf : F.IsAt y 0) : r.spray F y = 0 := by
  change r.off y (r.rain F y) = _
  rw [r.rain_zero h hf, map_zero]

theorem tick_iff (ne : y ≠ r.c) :
    r.TickWithin F w I y ↔ HasDerivWithinAt w (r.outer y (w y) + r.spray F y) I y := by
  have e : _ = r.outer y (w y) + r.spray F y :=
    map_add (r.off y) (r.A y (w y), r.J y (w y)) (r.rain F y)
  rw [← e]
  change _ ↔ HasDerivWithinAt w (r.off y (r.beat y (w y) (packets r.g F y))) I y
  constructor
  · rintro ⟨v, d, e⟩
    rw [← e, show r.off y (r.tick y v) = v from
      Prod.ext rfl (inv_smul_smul₀ (sub_ne_zero.mpr ne) v.2)]
    exact d
  · exact fun d => ⟨_, d, Prod.ext rfl (smul_inv_smul₀ (sub_ne_zero.mpr ne) _)⟩

variable {r}

theorem Path.der (h : r.Path F w I) (hy : y ∈ I) (ne : y ≠ r.c) :
    HasDerivWithinAt w (r.outer y (w y) + r.spray F y) I y :=
  (r.tick_iff ne).mp (h.tick hy ne)

theorem Calm.solve (h : r.Calm F I) (conn : I.OrdConnected)
    (ne : r.c ∉ I) (hy : y ∈ I) (z : Ship m) :
    ∃ w, r.Path F w I ∧ w y = z := by
  have d t (ht : t ∈ I) := (h.at_site ht).deck (by rintro rfl; exact ne ht)
  exact ⟨Volterra.ivpOn y r.outer z (r.spray F),
    h.path fun t ht => (r.tick_iff (d t ht).ne_c).mpr
      (Volterra.ivpOn_deriv conn hy
        (fun t ht => (r.cd_outer (d t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (r.cd_spray (d t ht) (h.reg ht)).continuousAt.continuousWithinAt) z ht),
    Volterra.ivpOn_start z⟩

theorem Path.unique (h : r.Path F w I) {u} (k : r.Path F u I) (conn : I.OrdConnected)
    (ne : r.c ∉ I) (hy : y ∈ I) (e : w y = u y) : EqOn w u I :=
  h.sol.unique k.sol
    (fun _ ht => (r.cd_A (h.at_site ht)).continuousAt.continuousWithinAt)
    (fun _ ht => (r.cd_B (h.at_site ht)).continuousAt.continuousWithinAt)
    ne conn hy e

/-- Through regularity of every path. -/
theorem Path.cd (h : r.Path F w I) (hy : I ∈ 𝓝 y) : ContDiffAt ℝ r.n w y := by
  by_cases ne : y = r.c
  · subst y
    have cast : (r.n : ℕ∞ω) + 1 ≤ N := by norm_cast
    exact h.sol.cross h.cont hy
      ((r.cd_A r.center).of_le r.one_less)
      ((r.cd_B r.center).of_le cast)
      (h.toCalm.cd_rain (mem_of_mem_nhds hy)) (r.crosses m)
  have hm := mem_of_mem_nhds hy
  have d := (h.at_site hm).deck ne
  refine (Boot.ordinary ((r.cd_outer d).of_le r.one_less) (r.cd_spray d (h.reg hm)) ?_).of_le
    (le_add_of_nonneg_right (by simp))
  filter_upwards [eventually_eventually_nhds.mpr hy, eventually_ne_nhds ne] with t ht ne
  exact (h.der (mem_of_mem_nhds ht) ne).hasDerivAt ht

/-! ## One-sided paths -/

variable {u : ℝ → Ship m}

/-- Patch solutions on a neighborhood and its punctured complement. -/
theorem Calm.patch (h : r.Calm F I)
    (hc : I' ∈ 𝓝[I] r.c) (hc' : r.c ∈ I')
    (wlocal : r.Path F w I') (wrest : r.Path F w (I \ {r.c})) : r.Path F w I := by
  have loc (y : ℝ) (hy : y ∈ I) : ∃ V ∈ 𝓝[I] y, y ∈ V ∧ r.Path F w V := by
    by_cases e : y = r.c
    · subst y; exact ⟨I', hc, hc', wlocal⟩
    · exact ⟨_, inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds e)), ⟨hy, e⟩, wrest⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, v, t, l⟩ := loc y hy
    exact (l.cont _ t).mono_of_mem_nhdsWithin v
  · intro y hy
    obtain ⟨_, v, t, l⟩ := loc y hy
    exact (l.sol.reg _ t).mono_of_mem_nhdsWithin v
  · intro y hy
    obtain ⟨_, v, t, l⟩ := loc y hy
    obtain ⟨d, hd, e⟩ := l.sol.sing _ t
    exact ⟨d, fun ne => (hd ne).mono_of_mem_nhdsWithin v, e⟩

variable {b M : ℝ}

abbrev Short (r : Ride) (m : ℕ) := (r.sys m).Short

open Damping

private theorem Calm.overlap (h : r.Calm F I)
    (near : uIcc r.c b ∈ 𝓝[I] r.c)
    (hw : r.Path F w (uIcc r.c b)) (hu : r.Path F u (I \ {r.c}))
    (ew : EqOn u w (arm r.c b)) :
    ∃ v, r.Path F v I ∧ EqOn v w (uIcc r.c b) ∧ EqOn v u (I \ {r.c}) := by
  let v y := if y = r.c then w y else u y
  have ve : EqOn v w (uIcc r.c b) := by
    intro y hy
    by_cases ne : y = r.c
    · exact ite_eq_left ne
    · exact (ite_eq_right ne).trans (ew ⟨hy, ne⟩)
  have vu : EqOn v u (I \ {r.c}) := fun _ hy => ite_eq_right hy.2
  exact ⟨v, h.patch near left_mem_uIcc (hw.congr ve) (hu.congr vu), ve, vu⟩

theorem Calm.extend (h : r.Calm F I) (sh : r.Short m b M)
    (sub : uIcc r.c b ⊆ I) (near : uIcc r.c b ∈ 𝓝[I] r.c)
    (hu : r.Path F u (I \ {r.c})) : ∃ w, r.Path F w I ∧ EqOn w u (I \ {r.c}) := by
  obtain ⟨w, e, c, s⟩ := sh.extend (h.mono sub).cont_rain
    (hu.mono (sdiff_subset_sdiff_left sub)).sol
  obtain ⟨v, hv, -, k⟩ := h.overlap near ⟨h.mono sub, c, s⟩ hu e
  exact ⟨v, hv, k⟩

/-- Solve with regular data on horizon, singular data on outer collar edge.
Continue to any larger interval on the same side. -/
theorem Calm.edge (h : r.Calm F I) (sh : r.Short m b M)
    (sub : uIcc r.c b ⊆ I) (near : uIcc r.c b ∈ 𝓝[I] r.c)
    (conn : (I \ {r.c}).OrdConnected)
    (center : Reg m) (edge : Sing m) :
    ∃ w, r.Path F w I ∧ (w r.c).1 = center ∧ (w b).2 = edge := by
  obtain ⟨w, c, s, ce, se⟩ := sh.solve left_mem_uIcc (h.mono sub).cont_rain center edge
  have hw : r.Path F w (uIcc r.c b) := ⟨h.mono sub, c, s⟩
  obtain ⟨u, hu, eq⟩ := (h.mono sdiff_subset).solve conn (fun l => l.2 rfl)
    ⟨sub right_mem_uIcc, sh.ne⟩ (w b)
  obtain ⟨v, hv, k, -⟩ := h.overlap near hw hu
    ((hu.mono (sdiff_subset_sdiff_left sub)).unique (hw.mono sdiff_subset)
      arm_connected (fun l => l.2 rfl) (arm_end sh.ne) eq)
  refine ⟨v, hv, ?_, ?_⟩
  · rw [k left_mem_uIcc]; exact ce
  · rw [k right_mem_uIcc]; exact se

theorem Path.glue (h : r.Path F w I) (k : r.Path F u I')
    (hi : IsClosed I) (hi' : IsClosed I') (hc : I ∩ I' = {r.c})
    (match_reg : (w r.c).1 = (u r.c).1) :
    ∃ v, r.Path F v (I ∪ I') ∧ EqOn v w I ∧ EqOn v u I' := by
  classical
  have cen : r.c ∈ I ∩ I' := by rw [hc]; exact rfl
  have e : w r.c = u r.c :=
    (r.ready m).center_unique cen.1 cen.2 h.sol k.sol match_reg
  let v y := if y ∈ I then w y else u y
  have vw : EqOn v w I := fun _ hy => ite_eq_left hy
  have vu : EqOn v u I' := by
    intro y hy
    by_cases l : y ∈ I
    · have eq : y = r.c := hc.subset ⟨l, hy⟩
      subst y
      exact (vw l).trans e
    · exact ite_eq_right l
  have cal : r.Calm F (I ∪ I') :=
    ⟨fun hy => hy.elim h.at_site k.at_site,
      fun hy => hy.elim h.reg_near k.reg_near, fun _ => h.dry cen.1⟩
  have l := h.congr vw
  have r := k.congr vu
  exact ⟨v, ⟨cal, l.cont.union_of_isClosed r.cont hi hi',
    Mixed.Sol.glue hi hi' hc.subset l.sol r.sol⟩, vw, vu⟩

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run
