module

public import OAI.MathematicalPhysics.NewtonianGravity.SiteDynamics
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

/-!
# Early separation from an opening

Paper I §SB. Here and below the system is viewed in rescaled units as in
the paper. Comparisons `≼⟦g⟧` are up to the ambient error gauge, `≼₀`
only up to standard factors. For instance the opening separation is
~1 on the gauge scale but large enough in ordinary terms for hyperbolic
separation.

* `Sites.Cut` and packet data (relative root coordinates, their
  velocities, and sibling velocity).
* Early separation: `SB.Short.early` is a bootstrap for segments
  short enough compared with the shortest exterior distance (gap).
  `SB.Early` has various conclusions for such a segment,
  including `SB.Early.cut`: when duration is of the same gauge
  order as the gap we have a cut as above.
* Existence of such a duration, and a whole interval of them:
  `SB.window` (provided the trajectory goes that far).

The retroprojection time τ, used to attach root position data at the cut,
is computed from the sibling state at that cut. This is harmless: it's
asymptotic to elapsed time, and eliminates any need to bound a longitudinal
log-delay with high accuracy.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Ul
open scoped Gauge RealInnerProductSpace

variable {ι κ : Type} {m : Mass ι} {d : ℕ}

/-- Relative root positions, relative root velocities, sibling velocity. -/
abbrev Packet (κ : Type) (d : ℕ) :=
  Config κ d × Config κ d × V d

namespace Sites
variable (s : Sites m κ)

/-- Time used to extrapolate back from cut data to packet positions.
The sibling residual `Y - τ • z` will be transverse to `z`. -/
def clock (q v : Config ι d) := ⟪s.Y q, s.Y v⟫ / ‖s.Y v‖^2

/-- Extrapolated root coordinates. -/
def retro (q v : Config ι d) := s.X q - s.clock q v • s.X v

def packet (q v : Config ι d) : Packet κ d := (s.retro q v, s.X v, s.Y v)

variable [World]

@[ultra] def uclock (q v : Ul (Config ι d)) :=
  inn (s.uY q) (s.uY v) / un (s.uY v)^2

@[ultra] def uretro (q v : Ul (Config ι d)) :=
  s.uX q - s.uclock q v • s.uX v

@[ultra] def upacket (q v : Ul (Config ι d)) : Ul (Packet κ d) :=
  pair (s.uretro q v) (pair (s.uX v) (s.uY v))

/-- Edge displacement extrapolation error comes from the sibling residual. -/
theorem retro_eq (q v : Ul (Config ι d)) (i j) :
    s.uedge i j q - (uredge i j (s.uretro q v) + s.uclock q v • s.uedge i j v) =
      std (s.coeff j - s.coeff i) • (s.uY q - s.uclock q v • s.uY v) := by
  rw [s.uedge_lift, s.uedge_lift]
  have e : uredge i j (s.uretro q v) =
      uredge i j (s.uX q) - s.uclock q v • uredge i j (s.uX v) := by
    transfer
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]
  rw [e, uliftEdge, uliftEdge, smul_add, ← add_assoc, sub_add_cancel,
    add_sub_add_left_eq_sub, smul_comm (s.uclock q v), ← smul_sub]

variable (g : Gauge (Ul ℝ))

/-- Cut conditions shared by SC and SD. Note there is no requirement
that all retroprojected roots be far apart (indeed CD may not be in SD). -/
structure Cut (q v : Ul (Config ι d)) : Prop where
  clock_pos : 0 < s.uclock q v
  speed : un (s.uY v) ≍⟦g⟧ 1
  align : un (s.uY q - s.uclock q v • s.uY v) ≼⟦g⟧ 1
  binary : un (s.ux q) ≼⟦g⟧ 1
  vel : ∀ i, un (s.upos i v) ≼⟦g⟧ 1
  far : ∀ ⦃i j⦄, i ≠ j → 1 ≺⟦g⟧ un (s.uedge i j q)
  anchor : ∃ i j : Site κ, i.root ≠ j.root ∧
    un (uredge i j (s.uretro q v)) ≍⟦g⟧ s.uclock q v

variable [Fintype κ] [Nonempty κ]

private theorem exists_gap (q : Ul (Config ι d)) :
    ∃ h, (∃ i j : Site κ, i.root ≠ j.root ∧ h = un (s.uedge i j q)) ∧
      ∀ i j : Site κ, i.root ≠ j.root → h ≤ un (s.uedge i j q) := by
  let I := {ij : Site κ × Site κ // ij.1.root ≠ ij.2.root}
  have : Nonempty I := ⟨⟨(Site.A, Site.out Classical.ofNonempty), nofun⟩⟩
  obtain ⟨⟨⟨i,j⟩, h⟩, b⟩ := Finite.exists_min (fun p : I => un (s.uedge p.1.1 p.1.2 q))
  exact ⟨_, ⟨i, j, h, rfl⟩, fun k l h => b ⟨(k,l), h⟩⟩

/-- Shortest non-sibling site distance. -/
@[no_expose] def gap (q : Ul (Config ι d)) := (exists_gap s q).choose

theorem gap_eq (q : Ul (Config ι d)) :
    ∃ i j : Site κ, i.root ≠ j.root ∧ s.gap q = un (s.uedge i j q) :=
  (exists_gap s q).choose_spec.1

theorem gap_le (q : Ul (Config ι d)) {i j : Site κ} (h : i.root ≠ j.root) :
    s.gap q ≤ un (s.uedge i j q) :=
  (exists_gap s q).choose_spec.2 _ _ h

theorem gap_bound (q : Ul (Config ι d)) {i j : Site κ} (h : i.root ≠ j.root) :
    s.gap q ≼₀ un (s.uedge i j q) := by
  obtain ⟨_, _, _, e⟩ := s.gap_eq q
  trop [e, s.gap_le q h]

variable {s g} in
theorem Opening.large {q v : Ul (Config ι d)} (h : s.Opening g q v) : 1 ≺⟦g⟧ s.gap q := by
  obtain ⟨_, _, hn, he⟩ := s.gap_eq q
  rw [he]
  exact h.far hn

variable {s g} in
theorem Opening.gap_pos {q v : Ul (Config ι d)} (h : s.Opening g q v) : 0 < s.gap q := by
  obtain ⟨_, _, _, e⟩ := s.gap_eq q
  refine lt_of_le_of_ne (by rw [e]; exact un_nonneg _) (Ne.symm ?_)
  exact h.large.ne_zero

/-- An early cut. In particular the retroprojected exterior edges are
still comparable with the initial ones. -/
structure EarlyCut (q₀ : Ul (Config ι d)) (u : Ul ℝ) (q v : Ul (Config ι d)) : Prop
    extends s.Cut g q v where
  clock : s.uclock q v - u ≺₀ u
  small : ∀ i, s.uclock q v * un (s.upos i v) ≺₀ s.gap q₀
  retro : ∀ {i j : Site κ}, i.root ≠ j.root →
    un (uredge i j (s.uretro q v)) ≍₀ un (s.uedge i j q₀)

end Sites

namespace SB

open Set Site Sites
variable [World] {s : Sites m κ} {g : Gauge (Ul ℝ)}

/-! ## Persistence bootstrap -/

variable [Fintype κ] [Nonempty κ]
variable [Fintype ι]

/-- The short segment on which to run the bootstrap. -/
structure Short (s : Sites m κ) (g : Gauge (Ul ℝ)) (T : UArc m d) (a b) : Prop where
  left : a ∈ T.I
  right : b ∈ T.I
  ab : a ≤ b
  start : s.Opening g (T.q a) (T.v a)
  energy : T.energy ≺₀ un (s.uY (T.v a)) ^ 2
  short (i) : (b - a) * un (s.upos i (T.v a)) ≺₀ s.gap (T.q a)

/-- Validity of the bootstrap inequalities.
Keep all edges above the threshold `r` (a small constant times the
initial sibling separation); keep binary size below `r/4`. So the
velocity variation bound with this `r` comes out little-oh of sibling
speed by the opening hypothesis. -/
structure Early (s : Sites m κ) (g : Gauge (Ul ℝ)) (T : UArc m d) (a b) : Prop
    extends Short s g T a b where
  safe : ∀ t ∈ Icc a b, s.Margin (un (s.uY (T.q a)) / 32) (T.q t) (· ≤ ·)

variable {T : UArc m d} {a b t : Ul ℝ}

namespace Short
variable (h : Short s g T a b)
include h

theorem dt : 0 ≤ b - a := sub_nonneg.mpr h.ab

private theorem mem : Icc a b ⊆ T.I :=
  Icc_subset_Icc h.left.1 h.right.2

private theorem sub (ht : t ∈ Icc a b) : Short s g T a t where
  left := h.left
  right := h.mem ht
  ab := ht.1
  start := h.start
  energy := h.energy
  short i := by trop [h.short i, sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a]

private theorem initial : s.Margin (un (s.uY (T.q a)) / 32) (T.q a) (· ≤ ·) := by
  refine ⟨by trop [h.start.binary], fun i j hij => ?_⟩
  by_cases hr : i.root = j.root
  · trop [s.un_sib (T.q a) hij hr]
  · trop [h.start.sep, h.start.far hr]

end Short

namespace Early
variable (h : Early s g T a b)
include h

private theorem shorter (ht : t ∈ Icc a b) : Early s g T a t :=
  ⟨h.sub ht, fun _ hi => h.safe _ (Icc_subset_Icc le_rfl ht.2 hi)⟩

private theorem clear : s.Clear (T.q b) :=
  (h.safe b (right_mem_Icc.mpr h.ab)).clear T h.right

theorem vel (i) : un (s.upos i (T.v b) - s.upos i (T.v a)) ≺₀ un (s.uY (T.v a)) := by
  have pp : 0 < un (s.uY (T.q a)) / 32 := by trop [h.start.fast]
  have hs := h.safe
  rw [← uIcc_of_le h.ab] at hs
  trop [h.start.fast, s.variation T h.left h.right pp hs i]

private theorem yvel : un (s.uY (T.v b) - s.uY (T.v a)) ≺₀ un (s.uY (T.v a)) := by
  vtrop <uY, uedge> [h.vel A, h.vel B]

private theorem shortY : (b - a) * un (s.uY (T.v a)) ≺₀ s.gap (T.q a) := by
  utrop <uY, uedge> [h.short A, h.short B]

theorem binary : un (s.ux (T.q b)) * un (s.uY (T.v a)) ^ 2 ≼₀ 1 := by
  utrop [h.yvel, h.energy, h.clear.speed_arc T h.right, s.uY_bound (T.v b)]

private theorem line :
    ∃ e : Ul ℝ, e ≺₀ un (s.uY (T.v a)) ∧
      un (s.uY (T.q b) - (s.uY (T.q a) + (b - a) • s.uY (T.v a))) ≤ (b - a) * e := by
  obtain ⟨t, ht, hv⟩ := umvt_sub (fun t => s.uY (T.q t)) (s.uY (T.v a)) h.ab
  have hm := hv ((T.deriv_q (h.mem ht)).uY s)
  rw [sub_sub] at hm
  exact ⟨_, (h.shorter ht).yvel, hm⟩

private theorem move (i) : un (s.upos i (T.q b) - s.upos i (T.q a)) ≺₀ s.gap (T.q a) := by
  obtain ⟨t, ht, hv⟩ := umvt_id (fun t => s.upos i (T.q t)) h.ab
  trop [hv ((T.deriv_q (h.mem ht)).upos s i), (h.shorter ht).vel i, h.short i, h.shortY]

theorem persists {i j : Site κ} (hr : i.root ≠ j.root) :
    un (s.uedge i j (T.q b)) ≍₀ un (s.uedge i j (T.q a)) := by
  vtrop <uedge> [h.move i, h.move j, s.gap_bound (T.q a) hr]

private theorem exterior {i j : Site κ} (hr : i.root ≠ j.root) :
    s.gap (T.q a) ≼₀ un (s.uedge i j (T.q b)) := by
  exact (s.gap_bound (T.q a) hr).trans (h.persists hr).2

/-- Compare to the straight sibling ray: error is little-oh of duration
times speed; initial radial sign is good. -/
theorem separation :
    un (s.uY (T.q b)) ≍₀ un (s.uY (T.q a)) + (b - a) * un (s.uY (T.v a)) ∧
    un (s.uY (T.q a)) / 32 < un (s.uY (T.q b)) := by
  obtain ⟨e, he, hm⟩ := h.line
  have free (x y : Ul (V d)) (r : Ul ℝ) : un (x + r • y) ^ 2 =
      un x ^ 2 + 2 * (r * inn x y) + un (r • y) ^ 2 := by
    transfer
    rw [norm_add_sq_real, real_inner_smul_right]
  trop [hm, he, h.dt, h.start.outward, h.start.binary,
    free (s.uY (T.q a)) (s.uY (T.v a)) (b - a)]

private theorem improve : s.Margin (un (s.uY (T.q a)) / 32) (T.q b) (· < ·) := by
  constructor
  · trop [h.binary, h.start.fast]
  intro i j hij
  by_cases hr : i.root = j.root
  · rw [s.un_sib _ hij hr]
    exact h.separation.2
  trop [h.start.sep, h.start.large, h.exterior hr]

end Early

theorem Short.early (h : Short s g T a b) : Early s g T a b :=
  ⟨h, (s.fence T h.mem _).bootstrap h.initial fun _ ht hp => Early.improve (g := g) ⟨h.sub ht, hp⟩⟩

/-! ## Exterior corrections -/

namespace Early
variable (h : Early s g T a b)
include h

private theorem torque : un (s.torque A B (T.q b)) ≼₀ 1 / s.gap (T.q a) := by
  obtain ⟨i, j, hi, hA, hB, hb⟩ := h.clear.torque_bound A_ne_B
  have hr : i.root ≠ j.root := by
    cases j using Site.cases
    · exact absurd rfl hA
    · exact absurd rfl hB
    · rcases hi with rfl | rfl <;> exact nofun
  have sep : un (s.uY (T.q b)) ≼₀ s.gap (T.q a) := by
    trop [h.separation.1, h.shortY, h.start.large, h.start.sep]
  utrop <uY> [sep, hb, h.exterior hr, h.start.gap_pos]

/-- Binary spin costs bounded angular error (even if binary is very small:
its speed only grows like inverse square root of its size). -/
private theorem correction :
    un (s.moment A B (T.z b) - uwedge (s.uY (T.q b)) (s.uY (T.v b))) ≼⟦g⟧ 1 := by
  utrop <uY, UArc.q, UArc.v> [s.moment_sub A_ne_B (T.z b), h.binary, h.start.speed,
    h.energy, h.clear.speed_arc T h.right, s.ux_bound (T.v b)]

/-- Account angular momentum with spin included; torque only has to charge
exterior forces. -/
private theorem wedge : un (uwedge (s.uY (T.q b)) (s.uY (T.v b))) ≼⟦g⟧ 1 := by
  obtain ⟨t, ht, he⟩ := umvt_id (fun t => s.moment A B (T.z t)) h.ab
  trop [h.correction, (h.shorter (left_mem_Icc.mpr h.ab)).correction,
    he (s.deriv_moment T (h.mem ht) A B), (h.shorter ht).torque,
    h.shortY, h.start.speed, h.start.sep]

private theorem out_speed (k) :
    un (s.upos (out k) (T.v b) - s.upos (out k) (T.v a)) ≼₀
      (b - a) / s.gap (T.q a)^2 := by
  obtain ⟨t, ht, he⟩ := umvt_id (fun t => s.upos (out k) (T.v t)) h.ab
  specialize he ((T.deriv_v (h.mem ht)).upos s _)
  obtain ⟨i, hi, hb⟩ := (h.shorter ht).clear.acc (out k)
  have hr : (out k).root ≠ i.root := by
    intro he; rcases sib_cases hi he with h | h
    · exact out_ne_A h.1
    · exact out_ne_B h.1
  trop [he, hb, (h.shorter ht).exterior hr, h.start.large]

theorem out_vel (k) :
    un (s.upos (out k) (T.v b) - s.upos (out k) (T.v a)) ≺⟦g⟧ 1 := by
  trop [h.out_speed k, h.start.large, h.shortY, h.start.speed]

theorem out_line (k) :
    un (s.upos (out k) (T.q b) - s.upos (out k) (T.q a) -
      (b - a) • s.upos (out k) (T.v a)) ≼⟦g⟧ 1 := by
  obtain ⟨t, ht, he⟩ := umvt_sub (fun t => s.upos (out k) (T.q t))
    (s.upos (out k) (T.v a)) h.ab
  trop [he ((T.deriv_q (h.mem ht)).upos s _), (h.shorter ht).out_speed k,
    h.shortY, (h.shorter ht).shortY, h.start.speed]

end Early

/-! ## The cutting window -/

theorem proj_bound (x y : Ul (V d)) :
    un y * un (x - (inn x y / un y ^ 2) • y) ≤ un (uwedge x y) := by
  transfer
  rename_i k
  by_cases hy : ‖y.rep k‖ = 0
  · rw [hy, zero_mul]
    exact norm_nonneg _
  rw [← mul_le_mul_iff_of_pos_left ((norm_nonneg _).lt_of_ne (Ne.symm hy)),
    ← mul_assoc, ← pow_two, ← norm_smul_of_nonneg (sq_nonneg _)]
  have h := norm_spin_le (wedge (x.rep k) (y.rep k)) (y.rep k)
  rw [spin_wedge, real_inner_self_eq_norm_sq] at h
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ hy), norm_sub_rev]
  exact h.trans_eq (mul_comm ..)

section
local notation "q" => T.q b
local notation "v" => T.v b
local notation "q₀" => T.q a
local notation "v₀" => T.v a
local notation "u" => (b - a)

theorem Early.cut (h : Early s g T a b) (hd : b - a ≍⟦g⟧ s.gap (T.q a)) :
    s.EarlyCut g (T.q a) (b - a) (T.q b) (T.v b) := by
  -- Obtain alignment from the angular bound: our clock removes any
  -- longitudinal error. Then compare with the coarse straight estimate
  -- for a relative error bound on the clock itself.
  have hu : 0 < u := by trop [hd, h.start.large, h.dt]
  have speed : un (s.uY v) ≍⟦g⟧ 1 := by trop [h.yvel, h.start.speed]
  have align : un (s.uY q - s.uclock q v • s.uY v) ≼⟦g⟧ 1 := by
    utrop <uclock> [speed, h.wedge, proj_bound (s.uY q) (s.uY v)]
  have long : 1 ≺⟦g⟧ u * un (s.uY v₀) := by trop [h.start.large, hd, h.start.speed]
  have ahead : un (s.uY q - u • s.uY v₀) ≺₀ u * un (s.uY v₀) := by
    obtain ⟨_, he, hm⟩ := h.line
    vtrop [hm, he, h.start.sep, long]
  have clock : s.uclock q v - u ≺₀ u := by
    vtrop [align, ahead, h.yvel, long]
      via [u • (s.uY v - s.uY v₀), (s.uclock q v - u) • s.uY v]
  have small (i) : s.uclock q v * un (s.upos i v) ≺₀ s.gap q₀ := by
    trop [h.shortY, h.short i, h.vel i, clock]
  have retro (i j) : un (uredge i j (s.uretro q v) - s.uedge i j q₀) ≺₀ s.gap q₀ := by
    have hv : un (s.uclock q v • s.uedge i j v) ≺₀ s.gap q₀ := by
      utrop <uedge> [small i, small j]
    vtrop <uedge> [h.move i, h.move j, hv, align, h.start.large, s.retro_eq q v i j]
      via [std (s.coeff j - s.coeff i) • (s.uY q - s.uclock q v • s.uY v)]
  refine ⟨⟨by trop [clock, hu], speed, align, by trop [h.binary, h.start.speed],
    fun i => by trop [h.vel i, h.start.vel i, h.start.speed], ?_, ?_⟩, clock, small, ?_⟩
  · intro i j hij
    by_cases hr : i.root = j.root
    · trop [s.un_sib q hij hr, h.separation.1, hu, long]
    trop [h.start.far hr, h.persists hr]
  · obtain ⟨i, j, hn, e⟩ := s.gap_eq q₀
    exact ⟨i, j, hn, by trop [hd, clock, e, retro i j]⟩
  · intro i j hr
    trop [retro i j, s.gap_bound q₀ hr]
end

/-- Given a horizon, either reach it early or have a whole early cut window. -/
theorem window (T : UArc m d) {a b} (ha : a ∈ T.I) (hb : b ∈ T.I) (hab : a ≤ b)
    (ho : s.Opening g (T.q a) (T.v a))
    (he : T.energy ≺₀ un (s.uY (T.v a))^2) :
    Early s g T a b ∨
      ∃ x y, x < y ∧ y ≤ b ∧ Icc x y ⊆ T.I ∧ y - x ≍⟦g⟧ s.gap (T.q a) ∧
        ∀ c ∈ Icc x y, Early s g T a c ∧ c - a ≍⟦g⟧ s.gap (T.q a) := by
  -- Choose window time U using a unit-scale infinite factor B.
  let B := un (s.uY (T.q a)) * un (s.uY (T.v a)) ^ 2
  have bp : (1 : Ul ℝ) ≺₀ B := ho.fast
  have bc : B ≼⟦g⟧ 1 := by utrop [ho.sep, ho.speed]
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => un (s.upos i (T.v a))
  let U := s.gap (T.q a) / B / (1 + un (s.upos j (T.v a)))
  have comp : U ≍⟦g⟧ s.gap (T.q a) := by utrop [bp, bc, ho.vel j]
  have pos : 0 < U := by utrop [bp, ho.gap_pos]
  have early {t} (ht : t ∈ T.I) (hat : a ≤ t) (hU : t - a ≤ U) : Early s g T a t :=
    Short.early ⟨ha, ht, hat, ho, he, fun i => by
      utrop [bp, sub_nonneg.mpr hat, hU, hj i, ho.large]⟩
  rcases le_total (b-a) U with h | h
  · exact .inl (early hb hab h)
  right
  have ax : a ≤ a+U/8 := le_add_of_nonneg_right (by trop [pos])
  have yb := add_le_of_le_sub_left h
  have sub := Icc_subset_Icc (ha.1.trans ax) (yb.trans hb.2)
  refine ⟨_, _, add_lt_add_right (by trop [pos]) _, yb, sub, ?_, ?_⟩
  · rw [add_sub_add_left_eq_sub]; trop [comp]
  intro c hc
  have hi := sub_le_iff_le_add'.mpr hc.2
  exact ⟨early (sub hc) (ax.trans hc.1) hi, by trop [hi, le_sub_iff_add_le'.mpr hc.1, pos, comp]⟩

end SB
end OAI.MathematicalPhysics.NewtonianGravity.One
