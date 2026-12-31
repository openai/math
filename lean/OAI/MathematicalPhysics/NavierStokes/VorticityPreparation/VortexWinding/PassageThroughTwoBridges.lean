module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Filet.Bread
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Lamp

/-!
# Threading through two bridges
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Filet

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## The command through both bridges -/

section

section Loop

/-- Repeat patterns on consecutive unit intervals by translating the argument. -/
def loop (f : ℤ → ℝ → ℝ) (z : ℝ) := f (round z) (z - round z)

def Ends (f : ℤ → ℝ → ℝ) := ∃ a, ∀ i z, 0.4 ≤ |z| → f i z = a

variable {f : ℤ → ℝ → ℝ}

theorem Ends.eval (hf : Ends f) {z : ℝ} {k : ℤ} (hk : |z - k| ≤ 0.6) :
    loop f z = f k (z - k) := by
  obtain ⟨a, ha⟩ := hf
  let i := round z
  have hi : |z - i| ≤ 1 / 2 := abs_sub_round z
  change f i (z - i) = _
  by_cases e : k = i
  · rw [e]
  have : (1 : ℝ) ≤ |(z - i) - (z - k)| := by
    rw [show (z - i) - (z - k) = (k : ℝ) - i by ring]
    exact_mod_cast (show (1 : ℤ) ≤ |k - i| by rw [le_abs]; omega)
  have := this.trans (abs_sub ..)
  rw [ha _ _ (by linarith), ha _ _ (by linarith)]

theorem loop_per (f : ℤ → ℝ → ℝ) (n : ℤ) (hn : ∀ i, f (i + n) = f i) :
    Function.Periodic (loop f) n := by intro z; simp [loop, hn]

theorem Ends.gev (hf : Ends f) (hg : ∀ i, LocallyGevrey (f i)) : LocallyGevrey (loop f) := by
  intro z
  let k := round z
  have hk : |z - k| ≤ 1 / 2 := abs_sub_round z
  have : ∀ᶠ x : ℝ in 𝓝 z, |x - k| < 0.6 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (hk.trans_lt (by norm_num))
  have h := hg k
  exact (show GevreyAt
    (fun x => f k (x - k)) z by fun_prop).congr (this.mono fun _ hx => hf.eval hx.le)

theorem narrow_slot {x d : ℝ} (hd : 7 ≤ d) (h : d * x ∈ Icc (-1.1) 2.1) :
    |x| ≤ 0.31 := by
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < d by linarith) <;>
    linarith [h.1, h.2]

end Loop

open Bell (sat sat_high sat_low sat_bound sat_small)

/-- Fixed transition profile in the phase of the strand. -/
def climb (r t : ℝ) := 4 - sat 2 (t / r) + sat 2 ((t - 1) / r)

/-- The actual periodic x-command for the excursion (up to small errors). -/
def cue (n : ℕ) (r : ℝ) := loop (fun _ z => climb r (n * z))

structure Setup (n : ℕ) (r : ℝ) : Prop where
  ge : 7 ≤ (n : ℝ)
  pos : 0 < r
  small : r ≤ 0.01

namespace Setup

variable {n : ℕ} {r t z : ℝ} (s : Setup n r)
include s

theorem npos : 0 < (n : ℝ) := by linarith [s.ge]

theorem high (h : 0.1 ≤ t) : sat 2 (t / r) = 2 :=
  sat_high (by norm_num) ((le_div_iff₀ s.pos).mpr (by linarith [s.small]))

theorem low (h : t ≤ -0.1) : sat 2 (t / r) = -2 :=
  sat_low ((div_le_iff₀ s.pos).mpr (by linarith [s.small]))

theorem up (h : 0.5 ≤ t) : climb r t = 2 + sat 2 ((t - 1) / r) := by
  rw [climb, s.high (by linarith)]
  ring

theorem down (h : t ≤ 0.5) : climb r t = 2 - sat 2 (t / r) := by
  rw [climb, s.low (t := t - 1) (by linarith)]
  ring

theorem range : climb r t ∈ Icc 0 4 := by
  have h v := abs_le.mp (sat_bound (t := v) (by norm_num : (1.6 : ℝ) ≤ 2))
  rcases le_total 0.5 t with ht | ht
  · rw [s.up ht]
    obtain ⟨a, b⟩ := h ((t - 1) / r)
    constructor <;> linarith
  · rw [s.down ht]
    obtain ⟨a, b⟩ := h (t / r)
    constructor <;> linarith

theorem far (h : t ≤ -0.1 ∨ 1.1 ≤ t) : climb r t = 4 := by
  rcases h with h | h
  · rw [s.down (by linarith), s.low h]; norm_num
  · rw [s.up (by linarith), s.high (by linarith)]; norm_num

theorem ends : Ends (fun _ z => climb r (n * z)) := by
  refine ⟨4, fun _ z hz => s.far ?_⟩
  rw [le_abs] at hz
  rcases hz with hz | hz
  · right; nlinarith [s.ge]
  · left; nlinarith [s.ge]

theorem command : Command n (cue n r) where
  gev := s.ends.gev (fun _ _ => by
    simp only [climb, div_eq_mul_inv]; fun_prop)
  per := by simpa [cue] using loop_per (fun _ z => climb r (n * z)) 1 (fun _ => rfl)
  range _ := s.range
  pull z h := by
    refine ⟨round z, le_of_not_gt (fun he => h.ne (s.far (.inl he.le))),
      le_of_not_gt (fun he => h.ne (s.far (.inr he.le)))⟩

theorem left (h : Spot n 0.2 0.8 z) : cue n r z = 0 := by
  obtain ⟨k, lo, hi⟩ := h
  have hz : |z - k| ≤ 0.6 :=
    (narrow_slot s.ge ⟨(by norm_num : (-1.1 : ℝ) ≤ 0.2).trans lo, hi.trans (by norm_num)⟩).trans
      (by norm_num)
  rw [cue, s.ends.eval hz, climb, s.high ((by norm_num : (0.1 : ℝ) ≤ 0.2).trans lo),
    s.low (by linarith only [hi])]
  norm_num

/-- If the commanded point is in the gap, identify the crossing: at longitudinal
phase near 0 or 1 modulo n, and x given by the exact linear bridge slope. -/
theorem crossing (h : |cue n r z - 2| < 1.3) :
    ∃ (k i : ℤ) (d : ℝ), (i = 0 ∨ i = 1) ∧ |d| < 1.3 ∧
      n * (z - k) = i + r * d ∧ cue n r z = 2 + (2 * i - 1) * d := by
  let k := round z
  let t := n * (z - k)
  change |climb r t - 2| < _ at h
  change ∃ _ _ _, _ ∧ _ ∧ _ ∧ climb r t = _
  have := s.pos.ne'
  rcases le_total 0.5 t with ht | ht
  · rw [s.up ht] at h ⊢
    rw [add_sub_cancel_left] at h
    refine ⟨k, 1, _, .inr rfl, h, ?_, by push_cast; ring⟩
    rw [sat_small (by norm_num) h]
    change t = _
    push_cast; field_simp; ring
  · rw [s.down ht] at h ⊢
    rw [sub_right_comm, sub_self, zero_sub, abs_neg] at h
    refine ⟨k, 0, _, .inl rfl, h, ?_, by push_cast; ring⟩
    rw [sat_small (by norm_num) h]
    change t = _
    push_cast; field_simp; ring

end Setup

end

/-! ## Sending the braid through the bridges -/

section

open Bell

/-- Calibration: applying the affine transformation `r*(G*y+H)` in y keeps
us comfortably inside the box, with good aim at the bridge center lines. -/
structure Cal (n : ℕ) (b : Bun) (r G H : ℝ) : Prop extends Setup n r where
  slope : 0 < G
  bound (z) : |r * (G * b.y z + H)| ≤ 0.1
  edge (i : ℤ) (hi : i = 0 ∨ i = 1) (d : ℝ) (hd : |d| ≤ 1.3) :
    |(G * b.y ((i + r * d) / n) + H) - (2 * i - 1)| ≤ 0.05

variable {n : ℕ} {b : Bun} {r G H : ℝ}

theorem Access.cal (hb : Access n b) (hn : 7 ≤ n) :
    ∀ᶠ r in 𝓝[>] 0, ∃ G H, Cal n b r G H := by
  let G := 2 / (b.y (1 / n) - b.y 0)
  have := sub_pos.mpr hb.rise
  have hG : 0 < G := by unfold G; positivity
  let H := -1 - G * b.y 0
  have he (i : ℤ) (hi : i = 0 ∨ i = 1) : G * b.y (i / n : ℝ) + H = 2 * i - 1 := by
    rcases hi with rfl | rfl
    · simp [H]
    · unfold H G; push_cast; field_simp; ring

  have hc := hb.valid.gy.continuous
  have edge (i : ℤ) (hi : i = 0 ∨ i = 1) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d ∈ Icc (-1.3) 1.3,
        |(G * b.y ((i + r * d) / n) + H) - (2 * i - 1)| ≤ 0.05 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro d _
    exact (show Continuous (fun x : ℝ × ℝ =>
      |(G * b.y ((i + x.1 * x.2) / n) + H) - (2 * i - 1)|) by fun_prop).continuousAt.eventually
        (ge_mem_nhds (by dsimp; rw [zero_mul, add_zero, he i hi]; norm_num))
  have bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (G + |H|) < 0.1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 0.01 by norm_num), bound,
    edge 0 (.inl rfl), edge 1 (.inr rfl)] with r hr h h0 h1
  refine ⟨G, H, ⟨by exact_mod_cast hn, hr.1, hr.2⟩, hG, fun z => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hr.1]
    refine le_trans (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) hr.1.le) h.le
    rw [abs_mul, abs_of_pos hG]
    gcongr
    exact mul_le_of_le_one_right hG.le (hb.y z)
  · rintro _ (rfl | rfl) d hd
    · exact h0 d (abs_le.mp hd)
    · exact h1 d (abs_le.mp hd)

variable {s : Seed} {T : TwoBridgeRealization s}

/-- Near the center line of a bridge in gap coordinates. -/
theorem at_bridge {p : R3} {d σ : ℝ} {m : ℤ} (hs : |σ| = 1) (hx : |p 0 - 2| ≤ 1)
    (hz : p 2 = T.r * d + m) (hy : |p 1 / T.r - σ| ≤ 0.1)
    (he : |p 0 - (2 + σ * d)| ≤ T.g.ε) :
    volumeCoordinates p ∈ T.home := by
  have hp := T.setup.pos
  refine .inr ⟨vec (p 0 - 2) (p 1 / T.r) d, ⟨⟨hx, ?_, ?_⟩, σ, hs, hy⟩, ?_⟩
  · change |p 1 / T.r| ≤ 2
    rw [← sub_add_cancel (p 1 / T.r) σ]
    exact (abs_add_le ..).trans (by linarith)
  · rw [Ribbon.n, vec_x, vec_y, vec_z, T.craft.angle, tilt_end hs (by
      rcases sign_cases hs with rfl | rfl <;> linarith only [(abs_le.mp hy).1, (abs_le.mp hy).2])]
    rcases sign_cases hs with rfl | rfl
    · rwa [show d - 1 * (p 0 - 2) = -(p 0 - (2 + 1 * d)) by ring, abs_neg]
    · rwa [show d - -1 * (p 0 - 2) = p 0 - (2 + -1 * d) by ring]
  · apply periodic_volumeCoordinates
    rw [rel_iff, mount]
    simp only [vec_x, vec_y, vec_z]
    exact ⟨by ring, by field_simp, m, hz⟩

/-- All target conditions per point, phrased in the input longitude `z`. -/
structure Dock (n : ℕ) (T : TwoBridgeRealization s) (z : ℝ) (p : R3) : Prop where
  home : volumeCoordinates p ∈ T.home
  x : p 0 ∈ Icc (-0.32) 4.32
  y : |p 1| ≤ 0.32
  left : Spot n 0.2 0.8 z → |p 0| ≤ 0.4
  right : ¬Spot n (-0.1) 1.1 z → |p 0 - 4| ≤ 0.4

/-- Staying close enough to the commanded (x,y) ensures docking:
either in the room or (if in the gap) near a bridge center line. -/
theorem Cal.dock (c : Cal n b T.r G H) (hb : Access n b) {z : ℝ} {p : R3}
    (hx : |p 0 - cue n T.r z| ≤ T.g.ε)
    (hy : |p 1 - T.r * (G * b.y z + H)| ≤ 0.05 * T.r)
    (hz : p 2 = n * z) : Dock n T z p := by
  have hx' := hx.trans T.craft.thin
  obtain ⟨lo, hi⟩ := c.command.range z
  have xbox : p 0 ∈ Icc (-0.32) 4.32 := by
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx'
    constructor <;> linarith only [hx₁, hx₂, lo, hi]
  have ybox : |p 1| ≤ 0.32 := by
    rw [← sub_add_cancel (p 1) (T.r * (G * b.y z + H))]
    exact (abs_add_le ..).trans ((add_le_add hy (c.bound z)).trans (by linarith only [c.small]))
  refine ⟨?_, xbox, ybox, fun h => ?_, fun h => ?_⟩
  case refine_2 =>
    rw [c.left h, sub_zero] at hx'; exact hx'.trans (by norm_num)
  case refine_3 =>
    rw [le_antisymm hi (le_of_not_gt fun he => h (c.command.pull z he))] at hx'
    exact hx'.trans (by norm_num)
  rcases le_total 1 |p 0 - 2| with hg | hg
  · refine .inl (room_loc ⟨hg, ?_⟩ ?_)
    · change |p 0 - 2| ≤ 3
      rw [abs_le]
      constructor <;> linarith only [xbox.1, xbox.2]
    · rw [level_volumeCoordinates (by linarith only [(abs_le.mp ybox).1, Real.two_le_pi])]
      exact ybox.trans (by norm_num)
  have hr : |cue n T.r z - 2| < 1.3 := by
    rw [show _ - 2 = (p 0 - 2) - (p 0 - cue n T.r z) by ring]
    exact (abs_sub ..).trans_lt ((add_le_add hg hx').trans_lt (by norm_num))
  obtain ⟨k, i, d, hi, hd, e, ex⟩ := c.crossing hr

  rw [ex] at hx
  refine at_bridge (m := n * k + i) (by rcases hi with rfl | rfl <;> norm_num) hg (by
    rw [hz]; push_cast; linear_combination e) ?_ hx
  have near := c.edge i hi d hd.le
  have key : b.y ((i + T.r * d) / n) = b.y z := by
    have := c.npos
    rw [← e, mul_div_cancel_left₀ _ this.ne']
    simpa using (hb.valid.py.int_mul k).sub_eq z
  rw [key] at near
  refine (abs_sub_le _ (G * b.y z + H) _).trans ?_
  apply (add_le_add _ near).trans (show (0.05 : ℝ) + 0.05 ≤ 0.1 by norm_num)
  have := c.pos
  rw [show p 1 / T.r - (G * b.y z + H) = (p 1 - T.r * (G * b.y z + H)) / T.r by field_simp,
    abs_div, abs_of_pos this]
  exact (div_le_iff₀ this).mpr hy

/-- Excursion braid: it winds n times and traverses both bridges. -/
structure Socket (n : ℕ) (T : TwoBridgeRealization s) where
  bun : Bun
  valid : bun.Valid
  width : ℝ
  pos : 0 < width
  grain : Grain 1 1 volumeCoordinates (volumeCoordinates ∘ bun.braid n width)
  dock : ∀ p ∈ ctube 1 1, Dock n T (p 2) (bun.braid n width p)

theorem Cal.socket (c : Cal n b T.r G H) (hb : Access n b) :
    Nonempty (Socket n T) := by
  have he := T.g.pos
  have hr := c.pos
  have hy z : -π < T.r * G * b.y z + T.r * H := by
    linarith only [(abs_le.mp (c.bound z)).1, Real.two_le_pi]
  obtain ⟨valid, w, ⟨hw, hw'⟩, grain⟩ := hb.visit_grain (by exact_mod_cast c.npos)
    c.command (show 0 < T.g.ε / 2 by positivity) (mul_pos hr c.slope) hy
    (show 0 < min (T.g.ε / 2) (0.05 * T.r) by positivity)
  refine ⟨⟨_, valid, w, hw, grain, fun p hp => c.dock hb ?_ ?_ rfl⟩⟩
  · simp only [Bun.braid, visit, vec_x]
    rw [add_left_comm, add_sub_cancel_left]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (half_pos he)]
    exact (add_le_add (mul_le_of_le_one_right hw.le hp.1)
      (mul_le_of_le_one_right (half_pos he).le (hb.x _))).trans
      (by linarith only [(le_min_iff.mp hw').1])
  · simp only [Bun.braid, visit, vec_y]
    rw [mul_add, ← mul_assoc, add_sub_cancel_right, abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le hp.2).trans (le_min_iff.mp hw').2

theorem socket (s : Seed) (hs : s.Violent) (odd : Odd n) (ge : 7 ≤ n) :
    ∃ T : TwoBridgeRealization s, Nonempty (Socket n T) := by
  obtain ⟨_, _, k⟩ := s.craft hs
  obtain ⟨b, hb⟩ := exists_access odd ge
  obtain ⟨_, ⟨T, -, rfl⟩, G, H, c⟩ := (k.realize.and (hb.cal ge)).exists
  exact ⟨T, c.socket hb⟩

end

/-! ## Addressing slots with a smooth angle -/

section

open Asymptotic.Wind (Cast)

theorem slot_iff (c : Cast) (i) (a b z) :
    Split.atSlot c i a b z ↔
    ∃ j : ℤ, c.d * (c.k * z - ((i.val + c.k * j : ℤ) : ℝ)) ∈ Icc a b := by
  unfold Split.atSlot Cast.degree
  apply exists_congr
  intro j
  apply iff_of_eq
  push_cast
  ring_nf

namespace Slots

open scoped Fin.CommRing
local instance (c : Cast) : NeZero c.k := ⟨c.k_odd.pos.ne'⟩

theorem spot_iff (c : Cast) (a b z) :
    Spot c.d a b (c.k * z) ↔ ∃ i, Split.atSlot c i a b z := by
  simp only [slot_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, n / c.k, by rwa [Fin.val_intCast, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (NeZero.ne _)), Int.emod_add_mul_ediv]⟩
  · rintro ⟨i, j, h⟩
    exact ⟨_, h⟩

def mask (x : ℝ) := 1 - step (0.31 ^ 2) (0.4 ^ 2) (x ^ 2)

def packet (c : Cast) (n : ℤ) (x : ℝ) := mask x * c.dir n
def θ (c : Cast) (z : ℝ) := loop (packet c) (c.k * z)

variable (c : Cast)

theorem ends : Ends (packet c) := by
  refine ⟨0, fun i x hx => ?_⟩
  rw [packet, mask, step_one (by norm_num) (sq_le_sq.mpr (by norm_num; linarith)),
    sub_self, zero_mul]

theorem gev : LocallyGevrey (θ c) := by
  have := (ends c).gev (fun i x => by unfold packet mask; fun_prop)
  intro z
  unfold θ
  fun_prop

theorem per : Function.Periodic (θ c) 1 := by
  have h (i : ℤ) : ((i + c.k : ℤ) : Fin c.k) = i := by simp
  intro z
  simpa [θ, mul_add] using loop_per (packet c) c.k (fun i => by unfold packet; rw [h]) (c.k * z)

theorem slot (z i) (hs : Split.atSlot c i (-1.1) 2.1 z) : θ c z = c.dir i := by
  obtain ⟨j, lo, hi⟩ := (slot_iff ..).mp hs
  let n := (i.val : ℤ) + c.k * j
  have hn : (n : Fin c.k) = i := by simp [n]
  have hd : 7 ≤ (c.d : ℝ) := by exact_mod_cast c.d_ge
  have hx : |c.k * z - n| ≤ 0.31 := narrow_slot hd ⟨lo, hi⟩
  rw [θ, (ends c).eval (hx.trans (by norm_num)), packet, hn, mask,
    step_zero (by norm_num) (sq_le_sq.mpr (by norm_num; linarith))]
  ring

end Slots

end

/-! ## A preliminary twist of the framing -/

section

open Asymptotic.Wind (Cast)

/-- Twist; parameter t turns the twist on. -/
def turn (c : Cast) (t : ℝ) (p : R3) := Coil.spinZ (t * Slots.θ c (p 2)) p

namespace Turn

open Ambient
variable (c : Cast)

theorem core_eq (t p) (hp : p ∈ ctube 0 0) : turn c t p = p := by
  obtain ⟨z, rfl⟩ := of_ctube_zero hp
  apply vec_ext <;> simp [turn, Coil.spinZ_apply, core]

theorem rel (t) {p q} (h : Rel p q) : Rel (turn c t p) (turn c t q) := by
  obtain ⟨hx, hy, k, hz⟩ := rel_iff.mp h
  have e := (Slots.per c).int_mul k (p 2)
  rw [mul_one, ← hz] at e
  simpa [rel_iff, turn, Coil.spinZ_apply, hx, hy, e] using h

theorem squeeze_eq (t a) : turn c t ∘ squeeze a = squeeze a ∘ turn c t := by
  funext p
  apply vec_ext <;> simp [turn, Coil.spinZ_apply, squeeze] <;> ring

theorem joint : LocallyGevrey (Function.uncurry (turn c)) := by
  have := Slots.gev c
  intro p
  unfold Function.uncurry turn
  simp only [Coil.spinZ_apply]
  fun_prop

theorem gev (t) : LocallyGevrey (turn c t) :=
  fun _ => (gevreyAt_const.prodMk gevreyAt_id).post (joint c (t, _))

theorem det (t p) : Ambient.detD (turn c t) p = 1 := by
  let z := t * Slots.θ c (p 2)
  have hf := gev c t p
  rw [Ambient.detD, det_horizontal _ (Coil.spinZ z) 1
    (vertical_eq hf (hasDerivAt_id' _) (fun _ => by simp [turn, Coil.spinZ_apply]))
    (fun v hv => along_affine hf (.of_forall fun t => by simp [turn, z, hv]))]
  simp [Coil.spinZ_apply, ax]
  linear_combination Real.cos_sq_add_sin_sq (2 * π * z)

theorem start :
    ∀ᶠ a in 𝓝[>] 0, Grain 1.5 1.5 volumeCoordinates (volumeCoordinates ∘ (squeeze a ∘ turn c 1)) ∧
      MapsTo (squeeze a ∘ turn c 1) (ctube 1.5 1.5) (ctube 1 1) := by
  have h := Grain.deform (a := 0) Real.pi_pos (turn c) (fun t _ _ => rel c t) (joint c)
    (by simp [det])
    (fun t _ p hp => by rw [core_eq c t p hp]; exact ctube_radius Real.pi_pos hp)
    (fun t _ p hp q hq => by rw [core_eq c t p hp, core_eq c t q hq]; exact id)
  rw [show turn c 0 = id by funext; simp [turn, Coil.spinZ_zero]] at h
  change Grain 0 0 volumeCoordinates _ at h
  filter_upwards [h.fat (show 1.5 < π by linarith only [Real.two_le_pi])
    (fun _ _ e => periodic_volumeCoordinates (rel c _ e)),
    core_squeeze (P := fun p => turn c 1 p ∈ ctube 1 1)
      (fun _ _ e => (rel c 1 e).mem_ctube) (fun p hp =>
        (gev c 1 p).continuousAt.eventually
          ((isOpen_tube.eventually_mem (by
            rw [core_eq c _ p hp]; exact ctube_subset_tube one_pos one_pos hp)).mono
            (fun _ x => tube_subset_ctube x))) 1.5] with a ha hm
  rw [← squeeze_eq]
  exact ⟨ha, fun p hp => (hm p hp).self_of_nhds⟩

end Turn

end

/-! ## Finishing the split -/

open Asymptotic.Wind (Cast)
open Bell

/-- Composite in final normal form. -/
def result (c : Cast) (b : Bun) (w : ℝ) := b.braid c.degree w ∘ turn c 1

variable {s : Seed} {T : TwoBridgeRealization s}

/-- Put it all together. First twist; then a narrow preliminary winding
of degree k (`grain_small`); then the excursion. -/
theorem socket_result (c : Cast) (g : Socket c.d T) :
    ∃ b : Bun, ∃ w > 0, b.Valid ∧ w ^ 2 * c.degree ≤ (1 : ℝ) ∧
      Grain 1.5 1.5 volumeCoordinates (volumeCoordinates ∘ result c b w) ∧
      ∀ p ∈ ctube 1.5 1.5, Dock c.d T (c.k * p 2) (result c b w p) := by
  obtain ⟨b, v, hv, hb, grain, maps⟩ := grain_small c.k_odd
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (g.width * v * a) ^ 2 * c.degree < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ContinuousAt.eventually_lt
      (by fun_prop) continuousAt_const (by norm_num))
  obtain ⟨a, ⟨⟨ha, hm⟩, e⟩, ha'⟩ := (((Turn.start c).and ev).and self_mem_nhdsWithin).exists
  refine ⟨_, _, mul_pos (mul_pos g.pos hv) ha', g.valid.join hb c.k g.width, e.le, ?_⟩
  unfold result Cast.degree
  rw [Bun.braid_squeeze, Bun.braid_join]
  constructor
  · exact ha.compose (grain.compose g.grain hb.gev.continuous maps)
      ((squeeze_gev' a).continuous.comp (Turn.gev c 1).continuous) hm
  · intro p hp
    have hd := g.dock _ (maps (hm hp))
    rwa [show (b.braid c.k v ((squeeze a ∘ turn c 1) p)) 2 = c.k * p 2 by
      simp [Bun.braid, squeeze, turn, Coil.spinZ_apply]] at hd

/-- Actual volume-preserving motion at a suitable scale. -/
theorem socket_split (c : Cast) (g : Socket c.d T)
    {u : Ward} (hu : ∀ p, volumeCoordinates p ∈ T.home → u.warm p = 1) :
    ∃ f : Split, f.Law u c := by
  obtain ⟨b, w, hw, hb, cheap, grain, dock⟩ := socket_result c g
  have hz : 0 < w ^ 2 * c.degree := mul_pos (pow_pos hw _) (by exact_mod_cast c.pos)
  let L := ((w ^ 2 * c.degree)⁻¹) ^ (1 / 3 : ℝ)
  have hL : 1 ≤ L := Real.one_le_rpow ((one_le_inv₀ hz).mpr cheap) (by norm_num)
  have he : L ^ 3 * (w ^ 2 * c.degree) = 1 := by
    unfold L
    rw [← Real.rpow_mul_natCast (inv_pos.mpr hz).le,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, inv_mul_cancel₀ hz.ne']
  obtain ⟨M, move, gev, supp, place⟩ :=
    grain.transfer (b := 1.3) (s := 1.3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [Real.two_le_pi]) (one_pos.trans_le hL) (fun p hp => by
        have hy := T.radius_home (dock p hp).home
        rw [Ambient.detD_comp (gAt_volumeCoordinates hy) ((Turn.gev c 1 p).post (hb.gev _)),
          show Ambient.detD volumeCoordinates _ = 1 from det_volumeCoordinates hy, one_mul, result,
          Ambient.detD_comp (hb.gev _) (Turn.gev c 1 p), hb.det, Turn.det, mul_one]
        exact he)
  let f : Split := ⟨L, w, Slots.θ c, fun z => vec (b.x z) (b.y z) 0, M⟩
  have eq : f.place c = result c b w := by
    funext p
    apply vec_ext <;> simp [Split.place, f, result, Bun.braid, turn, Coil.spinZ_apply]
  have hd (p) (hp : p ∈ ctube 1.3 1.3) : Dock c.d T (c.k * p 2) (f.place c p) := by
    rw [eq]; exact dock p (ctube_mono (by norm_num) (by norm_num) hp)

  refine ⟨f, hL, hw, (mul_assoc ..).trans he, Slots.gev c, ?_, Slots.per c, ?_, move, gev, supp,
    fun p hp => by rw [eq]; exact place p hp,
    fun p hp => ⟨hu _ (hd p hp).home, (hd p hp).x, (hd p hp).y⟩, ?_, ?_, Slots.slot c⟩
  · exact fun _ => gAt_vec (hb.gx _) (hb.gy _) gevreyAt_const
  · intro z; simp [f, hb.px z, hb.py z]
  · intro p hp i hi
    exact ⟨(hd p hp).left ((Slots.spot_iff ..).mpr ⟨i, hi⟩), (hd p hp).y.trans (by norm_num)⟩
  · intro p hp h
    refine ⟨(hd p hp).right ?_, ?_⟩
    · rwa [Slots.spot_iff, not_exists]
    · simpa [Twin.location] using (hd p hp).y.trans (show (0.32 : ℝ) ≤ 0.4 by norm_num)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.exists_wards
    (c : Cast) (k : ℕ) :
    ∃ (t : Twin) (w : Ward) (s : Split),
      t.Law k ∧ s.Law w c ∧ ∀ᶠ P in atTop, w.Law t P := by
  obtain ⟨s, h, hv⟩ := ready k
  obtain ⟨T, ⟨g⟩⟩ := socket s hv c.d_odd c.d_ge
  obtain ⟨_, _, ht, hw, -, hu⟩ := T.ward h
  obtain ⟨_, hs⟩ := socket_split c g hu
  exact ⟨_, _, _, ht, hs, hw⟩

end VorticityPreparation.VortexWinding.Filet

end

end OAI.MathematicalPhysics.NavierStokes
