module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Interior launch: concrete backend kinematics

Cf. Ca2, Vu3. We work in the phase-local frame of `Plant` and
coordinate it with the absolute background and its feedback. Here we
treat in particular rolling scale readings, and the cosmological term
and scale drift.

The console is stationary. Its period T has positive lower bound
in terms of the reserved margin o, itself much smaller than the short
Ha cell. A camera includes also the absolute-time prototype U and
the bias track δ. We study readings b on cycles (with local deviations
w from U) and their accumulations given a whole trajectory p.
The trajectory is indexed by cycles relative to launch. Its
itinerary n records which absolute cycle each chart uses. This can
be arbitrary (one can even build a loop using two nearly coincident
prototype seam states); in the moving calendar application it is
simply a shift.
The potential is the rolling cosmological parameter within each cycle.
As required by the plant it has a delay and matches across seams
with the stated gain as update. The drift is precisely what is
needed so that λ scaled to local units agrees with potential (pot_lift).

This file also provides some general jet estimates and the glue
and continuity principles used in decoding: one can argue in each
cycle separately, using the plant seam guarantee just at the
overlaps (no uniform overlap width required).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

section Estimates

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {K : Set F} {Φ : F → G}

theorem jet_bound (hK : IsCompact K) (hΦ : ∀ x ∈ K, ContDiffAt ℝ k Φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, jnorm k Φ x ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (fun x hx =>
    (hΦ x hx).continuousAt_jnorm.continuousWithinAt)
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun x hx => (le_abs_self _).trans ((hC x hx).trans (le_max_right ..))⟩

theorem jet_comp (hK : IsCompact K) (hΦ : ∀ x ∈ K, ContDiffAt ℝ k Φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → F} {x}, ContDiffAt ℝ k u x → u x ∈ K →
      ∀ {D : ℝ}, 1 ≤ D → jnorm k u x ≤ D →
        jnorm k (Φ ∘ u) x ≤ C * D ^ k := by
  obtain ⟨C, hC, hh⟩ := jet_bound hK hΦ
  refine ⟨_, mul_pos (Nat.cast_pos.mpr k.factorial_pos) hC,
    fun {u x} hu hx {D} hD ub => (jnorm_comp (hΦ _ hx) hu).trans ?_⟩
  gcongr
  · exact hh _ hx
  · exact max_le hD ub

theorem jet_lip [FiniteDimensional ℝ F] [CompleteSpace G]
    (hK : IsCompact K) (hΦ : ∀ x ∈ K, ContDiffAt ℝ (k + 1) Φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : E → F} {x}, ContDiffAt ℝ k u x → ContDiffAt ℝ k v x →
      u x ∈ K → v x ∈ K → ∀ {D : ℝ}, 1 ≤ D → jnorm k u x ≤ D → jnorm k v x ≤ D →
        jnorm k (Φ ∘ u - Φ ∘ v) x ≤ C * D ^ k * jnorm k (u - v) x := by
  let U := {x | ContDiffAt ℝ (k + 1) Φ x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x (hx : ContDiffAt ℝ _ Φ x) =>
    hx.eventually (by simp)
  obtain ⟨L, hL, kl, lu⟩ := exists_compact_between hK hU (show K ⊆ U from fun x => hΦ x)
  obtain ⟨S, hs, sec, -⟩ := PDE.exists_secant k hL (fun _ hx => lu hx)
  obtain ⟨C, hC, hb⟩ := jet_comp (E := E) (hK.prod hK) (fun _ _ => hs.contDiffAt)
  refine ⟨2 ^ k * C, by positivity, ?_⟩
  intro u v x hu hv uk vk D hd ub vb
  let p := fun y => (u y, v y)
  have e : Φ ∘ u - Φ ∘ v =ᶠ[𝓝 x] fun y => (S ∘ p) y ((u - v) y) :=
    (hu.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (kl uk))).mp
      ((hv.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (kl vk))).mono
      fun _ b a => sec _ a _ b)
  rw [jnorm_congr e, mul_assoc _ C]
  have hp : ContDiffAt ℝ k p x := hu.prodMk hv
  refine (jnorm_clm_apply (hs.contDiffAt.comp x hp) (hu.sub hv)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb hp ⟨uk, vk⟩ hd ?_)
      (by positivity)) (jnorm_nonneg ..))
  exact (jnorm_prodMk hu hv).trans_le (max_le ub vb)

end Estimates

/-! ## Camera and its stationary console -/

open PDE

local notation "X" => V 4
local notation "Z" => V 10

structure Console where
  setup : Ha.Setup
  T : ℝ
  o : ℝ

structure Camera extends Console where
  U : X → Z
  δ : ℤ → ℝ

namespace Console

variable (d : Console)

def roll : Ha.Roll := d.setup.roll d.T

/-- Origin of cycle i. -/
def zv (i : ℕ) : X := tx (i * d.T) 0

def I : Set ℝ := Ioo (-2 * d.o) (d.T + 2 * d.o)

def J : Set ℝ := Icc (-d.o) (d.T + d.o)

/-- The region in cycle-local variables where we use prototype jets. -/
def region : Set X := {x | x 0 ∈ d.I ∧ rad (sp x) ≤ 0.132}

/-- Cosmological multiplier kernel: input (cycle time, scale reading, incoming lam). -/
def ker (z : ℝ × ℝ × ℝ) : ℝ :=
  z.2.2 * Real.exp (2 * (-z.1 + d.roll.rise z.1 * z.2.1))

structure Timing : Prop where
  per : d.setup.Periodic d.T
  pos : 0 < d.o
  size : 32 * d.o < d.setup.span
  setup : d.setup.Timed (4 * d.o)

lemma zv_time (i : ℕ) : d.zv i 0 = i * d.T := rfl

lemma sp_zv (i : ℕ) : sp (d.zv i) = 0 := rfl

lemma zv_add (n k : ℕ) : d.zv (n + k) = d.zv n + d.zv k := by
  simp only [zv, Nat.cast_add, add_mul, ← tx_add, add_zero]

lemma zv_succ (i : ℕ) : d.zv (i + 1) = tx d.T 0 + d.zv i := by
  rw [zv_add, add_comm, zv, Nat.cast_one, one_mul]

lemma ker_cd : ContDiff ℝ ∞ d.ker :=
  contDiff_snd.snd.mul ((contDiff_const.mul (contDiff_fst.neg.add
    ((d.roll.smooth_rise.comp contDiff_fst).mul contDiff_snd.fst))).exp)

namespace Timing
variable {d : Console} (h : d.Timing)
include h

lemma valid : d.roll.Valid := h.per.roll_valid

lemma span : d.roll.span = d.setup.span := h.per.roll_span

lemma size' : 32 * d.o < d.roll.span := h.span.symm ▸ h.size

lemma period : 4 * d.o < d.T := by
  change _ < d.roll.T
  rarith [h.size', h.valid.span_le, h.pos]

lemma sub : d.J ⊆ d.I := by
  rintro t ⟨u, v⟩
  exact ⟨by rarith [h.pos, u], by rarith [h.pos, v]⟩

lemma within {t} (a : 0 ≤ t) (b : t ≤ d.T) : t ∈ interior d.J := by
  rw [J, interior_Icc]
  exact ⟨by rarith [a, h.pos], by rarith [b, h.pos]⟩

lemma eighth_one : 0 < d.roll.eighth 1 := by
  unfold Ha.Roll.eighth
  rarith [h.valid.span_le, h.valid.span_pos]

lemma eighth_gap : d.roll.eighth 3 + 3 * d.o < d.roll.eighth 5 := by
  unfold Ha.Roll.eighth
  rarith [h.size', h.pos]

lemma eighth_end : d.roll.eighth 7 < d.T - d.o := by
  change _ < d.roll.T - d.o
  unfold Ha.Roll.eighth
  rarith [h.size', h.pos]

lemma port {i : ℕ} {x : X} (hx : x ∈ d.roll.port i) :
    0 < (x - d.zv i) 0 ∧ (x - d.zv i) 0 ≤ d.roll.eighth 3 := by
  simpa only [Int.cast_natCast] using! And.intro (h.eighth_one.trans_le hx.1.1) hx.1.2

lemma port_inner {i : ℕ} {x : X} (hx : x ∈ d.roll.port i) :
    (x - d.zv i) 0 ∈ interior d.J :=
  h.within (h.port hx).1.le (by
    rarith [(h.port hx).2, h.eighth_gap, h.valid.rise_gap, h.eighth_end, h.pos])

lemma port_region {i : ℕ} {x : X} (hx : x ∈ d.roll.port i) :
    x - d.zv i ∈ d.region := by
  refine ⟨h.sub (interior_subset (h.port_inner hx)), ?_⟩
  rw [sp_sub, sp_zv, sub_zero]
  exact hx.2.trans (by norm_num)

lemma rise_zero {t : ℝ} (ht : t ≤ d.o) : d.roll.rise t = 0 :=
  h.valid.rise_zero (by rarith [ht, h.eighth_one, h.valid.hear_gap, h.eighth_gap, h.pos])

end Timing
end Console

namespace Camera

open Console

variable (c : Camera)

def scene : Ha.Scene := c.roll.scene c.setup c.δ

/-- Absolute trial field for a local deviation w in cycle i. -/
def Vabs (i : ℕ) (w : X → Z) (x : X) : Z :=
  c.U x + w (x - c.zv i)

def b (i : ℕ) (w : X → Z) : ℝ :=
  c.roll.listen (Ground.curry (c.Vabs i w)) i - c.δ i

def gain (i : ℕ) (w : X → Z) : ℝ := c.ker (c.T, c.b i w, 1)

def pot (i : ℕ) (l : ℝ) (w : X → Z) (t : ℝ) : ℝ :=
  c.ker (t, c.b i w, l)

/-- Smooth prototype in region of interest. -/
def Warm (i : ℕ) : Prop :=
  ∀ x ∈ c.region, ContDiffAt ℝ ∞ c.U (x + c.zv i)

lemma vabs_zero (i : ℕ) : c.Vabs i 0 = c.U :=
  funext fun _ => add_zero _

lemma vabs_local (i : ℕ) (w : X → Z) (x : X) :
    c.Vabs i w (x + c.zv i) = c.U (x + c.zv i) + w x := by
  rw [Vabs, add_sub_cancel_right]

lemma pot_cd (i l w) : ContDiff ℝ ∞ (c.pot i l w) :=
  c.ker_cd.comp (contDiff_id.prodMk contDiff_const)

lemma pot_zero (i w) : c.pot i 0 w = 0 :=
  funext fun _ => zero_mul _

variable {c : Camera} {i : ℕ} {w w' : X → Z}

lemma Warm.vabs (h : c.Warm i) (hw : Regular c.I w)
    {x : X} (hx : x - c.zv i ∈ c.region) : ContDiffAt ℝ ∞ (c.Vabs i w) x := by
  have op : IsOpen (slab c.I) := isOpen_Ioo.preimage (continuous_apply _)
  have hc := h _ hx
  rw [sub_add_cancel] at hc
  exact hc.add
    ((hw.smooth.contDiffAt (op.mem_nhds hx.1)).comp x (contDiffAt_id.sub contDiffAt_const))

lemma reg_zero (I : Set ℝ) : Regular I (0 : X → Z) :=
  ⟨PerOn.mk (fun _ _ _ => rfl), contDiffOn_const⟩

variable (h : c.Timing)
include h

lemma gain_eq : c.gain i w = Real.exp (2 * (-c.T + c.b i w)) := by
  simp only [gain, Console.ker, one_mul]
  rw [h.valid.rise_one (by rarith [h.pos, h.eighth_end]), one_mul]

lemma pot_seam_at (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (-c.o) c.o) (l : ℝ) :
    c.pot i l w (t + c.T) = c.pot j (l * c.gain i w) w' t := by
  simp only [pot, Console.ker, gain_eq h, h.rise_zero ht.2.le, zero_mul, add_zero]
  rw [h.valid.rise_one (by rarith [ht.1, h.eighth_end]), one_mul, mul_assoc, ← Real.exp_add]
  exact congrArg (fun y => l * Real.exp y) (by rarith)

lemma pot_seam {t : ℝ} (ht : t ∈ Ioo (-c.o) c.o) (l : ℝ) :
    c.pot i l w (t + c.T) = c.pot (i + 1) (l * c.gain i w) w' t :=
  pot_seam_at h _ ht l

lemma scene_timed : c.scene.Timed (4 * c.o) :=
  h.valid.timed h.span.symm h.setup (by rarith [h.size']) _

lemma audible (hu : c.Warm i) (hw : Regular c.I w) :
    c.roll.Audible (Ground.curry (c.Vabs i w)) i := by
  intro x hx
  rw [Ground.uncurry_curry]
  exact (hu.vabs hw (h.port_region hx)).continuousAt

lemma b_sub (hu : c.Warm i) (hw : Regular c.I w) (hw' : Regular c.I w')
    {D : ℝ} (hD : ∀ x ∈ c.roll.port i, ‖(w - w') (x - c.zv i)‖ ≤ D) :
    |c.b i w - c.b i w'| ≤ D := by
  rw [b, b, sub_sub_sub_cancel_right]
  apply h.valid.listen_sub_bound (audible h hu hw) (audible h hu hw')
  intro x hx
  rw [Ground.uncurry_curry, Ground.uncurry_curry, Vabs, Vabs, add_sub_add_left_eq_sub]
  exact hD x hx

lemma b_bound (hu : c.Warm i) (hw : Regular c.I w)
    {D : ℝ} (hD : ∀ x ∈ slab c.J, ‖w x‖ ≤ D) :
    |c.b i w| ≤ D + |c.b i 0| := by
  rw [← sub_add_cancel (c.b i w) (c.b i 0)]
  refine (abs_add_le ..).trans (add_le_add_left (b_sub h hu hw (reg_zero _) ?_) _)
  intro x hx
  simpa only [sub_zero] using hD _ (show _ ∈ c.J from interior_subset (h.port_inner hx))

lemma gain_decay (hu : c.Warm i) (hw : Regular c.I w)
    (hb : |c.b i 0| ≤ c.T / 4) (hD : ∀ x ∈ slab c.J, ‖w x‖ ≤ c.T / 4) :
    |c.gain i w| ≤ Real.exp (-c.T) := by
  rw [gain_eq h, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  rarith [(le_abs_self _).trans (b_bound h hu hw hD), hb]

end Camera

namespace Console

/-- Kernel estimate, uniform over cameras with the same console. -/
def PotControl (d : Console) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (t : ℝ), t ∈ d.I →
  ∀ (v z : ℝ × ℝ), ‖v‖ ≤ 1 → ‖z‖ ≤ 1 →
  ∀ δ, ‖v - z‖ ≤ δ →
    jnorm k (fun s => d.ker (s, v) - d.ker (s, z)) t ≤ C * δ

lemma pot_control (d : Console) (k : ℕ) : ∃ C > 0, d.PotControl k C := by
  let L := Icc (-2 * d.o) (d.T + 2 * d.o)
  have hL : IsCompact L := isCompact_Icc
  obtain ⟨C, hC, h⟩ := jet_lip (Φ := d.ker) (E := ℝ) (k := k)
    (hL.prod (isCompact_closedBall 0 1)) (fun _ _ =>
      d.ker_cd.contDiffAt.of_le (show (k : ℕ∞ω) + 1 ≤ ∞ from
        WithTop.coe_le_coe.mpr (show _ ≤ (⊤ : ℕ∞) from le_top)))
  obtain ⟨D, hD, hb⟩ := jet_bound (k := k) hL (fun _ _ => contDiffAt_id)
  refine ⟨C * (max 1 D) ^ k, by positivity, ?_⟩
  intro t ht v z hv hz δ e
  let u (v : ℝ × ℝ) (s : ℝ) := (id s, v)
  have tL : t ∈ L := ⟨ht.1.le, ht.2.le⟩
  have hu v : ContDiffAt ℝ k (u v) t := contDiffAt_id.prodMk contDiffAt_const
  have bu v (ev : ‖v‖ ≤ 1) : jnorm k (u v) t ≤ max 1 D := by
    unfold u
    rw [jnorm_prodMk contDiffAt_id contDiffAt_const, jnorm_const]
    exact max_le ((hb _ tL).trans (le_max_right ..)) (ev.trans (le_max_left ..))
  refine (h (hu v) (hu z) ⟨tL, mem_closedBall_zero_iff.mpr hv⟩
    ⟨tL, mem_closedBall_zero_iff.mpr hz⟩ (le_max_left ..) (bu _ hv) (bu _ hz)).trans ?_
  rw [show u v - u z = fun _ => (0, v - z) from funext fun s => Prod.ext (sub_self _) rfl,
      jnorm_const, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left e (by positivity)

end Console

namespace Camera

variable {c : Camera} (h : c.Timing)
include h

lemma pot_delay {i : ℕ} {w w' : X → Z} {k : ℕ} {C s l l' D : ℝ}
    (hc : c.PotControl k C) (hu : c.Warm i) (hw : Regular c.I w) (hw' : Regular c.I w')
    (hb : |c.b i w| ≤ 1) (hb' : |c.b i w'| ≤ 1)
    (hl : |l| ≤ 1) (hl' : |l'| ≤ 1) (hd : |l - l'| ≤ D)
    (he : ∀ x ∈ slab (Ioo 0 s), ‖(w - w') x‖ ≤ D) :
    (∀ t ∈ c.I, t < s + 3 * c.o →
      jnorm k (c.pot i l w - c.pot i l' w') t ≤ C * D) ∧
    (s = c.T → |c.gain i w - c.gain i w'| ≤ C * D) := by
  have zero (a : ℝ) : |a - a| ≤ D := by
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans hd
  have early (hs : c.roll.eighth 3 < s) :
      |c.b i w - c.b i w'| ≤ D :=
    b_sub h hu hw hw' (fun x hx => he _ ⟨(h.port hx).1, (h.port hx).2.trans_lt hs⟩)
  constructor
  · intro t ht et
    by_cases hs : c.roll.eighth 3 < s
    · exact hc t ht (_, l) (_, l') (max_le hb hl) (max_le hb' hl') _ (max_le (early hs) hd)
    have ht' : t < c.roll.eighth 5 := by rarith [le_of_not_gt hs, h.eighth_gap, et]
    have e : c.pot i l' w' =ᶠ[𝓝 t] c.pot i l' w := by
      filter_upwards [gt_mem_nhds ht'] with y hy
      simp only [pot, Console.ker, h.valid.rise_zero hy.le, zero_mul]
    rw [jnorm_congr ((EventuallyEq.refl _ (c.pot i l w)).sub e)]
    exact hc t ht (_, l) (_, l') (max_le hb hl) (max_le hb hl') _
      (max_le (zero _) hd)
  · intro es; subst s
    have bd := early (by rarith [h.eighth_gap, h.valid.rise_gap, h.eighth_end, h.pos])
    exact (norm_le_jnorm k _ _).trans (hc _ (h.sub (interior_subset
      (h.within h.per.pos.le le_rfl))) (_, 1) (_, 1)
      (max_le hb abs_one.le) (max_le hb' abs_one.le) _
      (max_le bd (zero _)))

lemma b_tendsto {i : ℕ} {ι : Type} {l : Filter ι} {w : ι → X → Z} {w₀ : X → Z} {k : ℕ∞ω}
    (hu : c.Warm i) (hw : ∀ᶠ j in l, Regular c.I (w j)) (hw₀ : Regular c.I w₀)
    (ht : TendsCOn k l w w₀ (slab (interior c.J))) :
    Tendsto (fun j => c.b i (w j)) l (𝓝 (c.b i w₀)) := by
  have hk := (c.roll.isCompact_port i).image (continuous_id.sub (continuous_const (y := c.zv i)))
  have u := (ht.mono (image_subset_iff.mpr (fun _ hx => h.port_inner hx))).tendstoUniformlyOn hk
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw, Metric.tendstoUniformlyOn_iff.mp u _ (half_pos hε)] with j hj uj
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [Real.dist_eq]
  apply b_sub h hu hj hw₀
  intro x hx
  rw [Pi.sub_apply, ← dist_eq_norm_sub, dist_comm]
  exact (uj _ (mem_image_of_mem _ hx)).le

end Camera

/-! ## Reading a multi-cycle trajectory -/

namespace Camera

open Plant (Path)

variable (c : Camera)

/-- Accumulation through k cycles (at start of relative cycle k). -/
def accum (n : ℕ → ℕ) (p : Path) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, c.b (n j) (p.w j)

/-- Scale drift, relative to launch. Its derivatives stay small on
each cycle, even in cases of unbounded total drift. -/
def drift (n : ℕ → ℕ) (p : Path) : ℝ → ℝ :=
  c.roll.trail fun j => c.accum n p (j + 1).toNat

lemma accum_zero (n p) : c.accum n p 0 = 0 := by
  simp [accum]

lemma accum_succ (n p k) : c.accum n p (k + 1) = c.accum n p k + c.b (n k) (p.w k) :=
  Finset.sum_range_succ _ _

variable {c : Camera} (h : c.Timing)
include h

lemma drift_cd (n p) : ContDiff ℝ ∞ (c.drift n p) :=
  h.valid.smooth_trail _

private lemma collar {t} (ht : t ∈ c.I) :
    t ∈ Ioo (-(c.roll.span / 8)) (c.T + c.roll.span / 8) :=
  ⟨by rarith [ht.1, h.pos, h.size'], by rarith [ht.2, h.pos, h.size']⟩

lemma drift_cycle (n p) (k : ℕ) {t} (ht : t ∈ c.I) :
    c.drift n p (t + k * c.T) = c.accum n p k + c.roll.rise t * c.b (n k) (p.w k) := by
  rw [add_comm t, drift, ← Int.cast_natCast (R := ℝ) k]
  refine (h.valid.trail_eq _ _ (collar h ht)).trans ?_
  rw [sub_add_cancel, Int.toNat_natCast, ← Int.natCast_add_one, Int.toNat_natCast,
    accum_succ, add_sub_cancel_left]

lemma deriv_cycle (n p) (k : ℕ) {t} (ht : t ∈ c.I) :
    deriv (c.drift n p) (t + k * c.T) = deriv c.roll.rise t * c.b (n k) (p.w k) := by
  rw [← deriv_comp_add_const]
  refine (EventuallyEq.deriv_eq (show (fun x => c.drift n p (x + k * c.T)) =ᶠ[𝓝 t]
    fun x => c.accum n p k + c.roll.rise x * _ from
    (isOpen_Ioo.eventually_mem ht).mono fun _ => drift_cycle h _ _ _)).trans ?_
  exact (((c.roll.smooth_rise.differentiable (by simp) t).hasDerivAt.mul_const _).const_add _).deriv

lemma rate_cycle (i : ℕ) {t} (ht : t ∈ c.I) :
    c.roll.rate (t + i * c.T) = deriv c.roll.rise t := by
  rw [add_comm t, ← Int.cast_natCast (R := ℝ) i]
  exact h.valid.rate_eq _ (collar h ht)

lemma drift_zero (n p) {t} (ht : t < c.o) : c.drift n p t = 0 := by
  rcases lt_or_ge t 0 with hlt | hge
  · have hi : SmoothBranching.cycle c.roll.T t < 0 := Int.floor_lt.mpr (by
      rw [Int.cast_zero]
      exact div_neg_of_neg_of_pos hlt h.per.pos)
    unfold drift Ha.Roll.trail cycleGlue
    dsimp only
    rw [sub_add_cancel, Int.toNat_of_nonpos hi.le,
      Int.toNat_of_nonpos (show SmoothBranching.cycle c.roll.T t + 1 ≤ (0 : ℤ) by omega),
      accum_zero, sub_zero, mul_zero, add_zero]
  · have e := drift_cycle h n p 0 (t := t)
      ⟨by rarith [h.pos, hge], by rarith [ht, h.pos, h.per.pos]⟩
    simpa only [Nat.cast_zero, zero_mul, add_zero, h.rise_zero ht.le, accum_zero] using e

lemma pot_lift (n : ℕ → ℕ) (p : Path)
    (upd : ∀ i, p.lam (i + 1) = p.lam i * c.gain (n i) (p.w i))
    (k : ℕ) {t} (ht : t ∈ c.I) :
    c.pot (n k) (p.lam k) (p.w k) t =
    p.lam 0 * Real.exp (2 * (-(t + k * c.T) + c.drift n p (t + k * c.T))) := by
  have eq (j : ℕ) : p.lam j = p.lam 0 * Real.exp (2 * (-(j * c.T) + c.accum n p j)) := by
    induction j with
    | zero => simp [accum_zero]
    | succ j ih =>
      rw [upd _, ih, gain_eq h, mul_assoc, ← Real.exp_add,
        Nat.cast_add, Nat.cast_one, accum_succ]
      exact congrArg (fun y => p.lam 0 * Real.exp y) (by rarith)
  simp only [pot, Console.ker, eq k, drift_cycle h _ _ _ ht]
  rw [mul_assoc, ← Real.exp_add]
  exact congrArg (fun y => p.lam 0 * Real.exp y) (by rarith)

omit h in
lemma drift_jet {d : Console} (hd : d.Timing) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Camera), c.toConsole = d →
    ∀ n p (k : ℕ) t, t ∈ c.I →
    jnorm m (deriv (c.drift n p)) (t + k * c.T) ≤ C * |c.b (n k) (p.w k)| := by
  have cd : ContDiff ℝ m (deriv d.roll.rise) :=
    ContDiff.deriv' (d.roll.smooth_rise.of_le (show (m : ℕ∞ω) + 1 ≤ ∞ from
      WithTop.coe_le_coe.mpr (show _ ≤ (⊤ : ℕ∞) from le_top)))
  obtain ⟨C, hC, u⟩ := jet_bound (isCompact_Icc (a := -2 * d.o) (b := d.T + 2 * d.o))
    (fun _ _ => cd.contDiffAt)
  refine ⟨C, hC, ?_⟩
  rintro c rfl n p k t ht
  have e : (fun x => deriv (c.drift n p) (x + k * c.T)) =ᶠ[𝓝 t]
      fun x => c.b (n k) (p.w k) • deriv c.roll.rise x :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hx => (deriv_cycle hd _ _ _ hx).trans (mul_comm ..)
  rw [← jnorm_comp_add_right, jnorm_congr e, mul_comm C]
  exact (jnorm_const_smul _ cd.contDiffAt).trans_le (mul_le_mul_of_nonneg_left
    (u _ ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _))

lemma drift_cont {n : ℕ → ℕ} {ι : Type} {l : Filter ι} {p : ι → Path} {p₀ : Path}
    (hb : ∀ i, Tendsto (fun j => c.b (n i) ((p j).w i)) l (𝓝 (c.b (n i) (p₀.w i)))) (t : ℝ) :
    TendsCAt ∞ l (fun j => c.drift n (p j)) (c.drift n p₀) t := by
  have ha (k : ℕ) : Tendsto (fun j => c.accum n (p j) k) l (𝓝 (c.accum n p₀ k)) :=
    tendsto_finsetSum _ fun i _ => hb i
  let r := c.roll
  let k := SmoothBranching.cycle r.T t
  let φ (x : ℝ) := r.rise (x - k * r.T)
  let y (p : Path) (x : ℝ) := c.accum n p (k - 1 + 1).toNat + φ x *
    (c.accum n p (k + 1).toNat - c.accum n p (k - 1 + 1).toNat)
  have cd : ContDiffAt ℝ ∞ φ t := r.smooth_rise.contDiffAt.comp t
    (contDiffAt_id.sub contDiffAt_const)
  have hy : TendsCAt ∞ l (fun i => y (p i)) (y p₀) t :=
    (tendsCAt_const (ha _)).add (cd.tendsCAt.mul (tendsCAt_const ((ha _).sub (ha _))))
  have u : Tendsto (fun x => x - k * r.T) (𝓝 t) (𝓝 (phase r.T t)) :=
    continuousAt_id.sub continuousAt_const
  have eq : ∀ᶠ x in 𝓝 t, ∀ p, y p x = c.drift n p x :=
    (u.eventually (isOpen_Ioo.eventually_mem (h.valid.phase_open t))).mono fun x hx p =>
      (h.valid.trail_eq (fun j => c.accum n p (j + 1).toNat) k hx).symm.trans
        (congrArg _ (add_sub_cancel ..))
  exact hy.congr ((tendsto_snd.eventually eq).mono fun _ e => e _) (eq.mono fun _ e => e _)

end Camera

/-! ## Gluing at the seams

Here pieces are already written in **launch** coordinates.
We only glue on the disk where the cutoff is idle. Germ equality
rather than equality of all jets at a seam is available; we use this
for simplicity. Importantly, we *don't* need a common neighborhood
as we vary the launch data.
-/

namespace Console

variable (d : Console) {E : Type}

def index (x : X) : ℕ := ⌊x 0 / d.T⌋₊

def glue (v : ℕ → X → E) (x : X) : E :=
  v (d.index x) x

def Covers (k : ℕ) (t : ℝ) : Prop :=
  (k = 0 ∨ k * d.T ≤ t) ∧ t ≤ ((k : ℝ) + 1) * d.T

structure Here (k : ℕ) (t : ℝ) : Prop where
  covers : d.Covers k t
  live : -d.o < t

def Seam (D : Set (V 3)) (v : ℕ → X → E) : Prop :=
  ∀ k : ℕ, ∀ x, sp x ∈ D → x 0 = ((k : ℝ) + 1) * d.T → v (k + 1) =ᶠ[𝓝 x] v k

namespace Timing

variable {d : Console} (h : d.Timing)
include h

lemma covers (x : X) : d.Covers (d.index x) (x 0) := by
  have e := Nat.lt_floor_add_one (x 0 / d.T)
  refine ⟨?_, ((div_lt_iff₀ h.per.pos).mp e).le⟩
  by_cases hp : 0 ≤ x 0 / d.T
  · exact Or.inr ((le_div_iff₀ h.per.pos).mp (Nat.floor_le hp))
  · exact Or.inl (Nat.floor_of_nonpos (not_le.mp hp).le)

lemma phase {k t} (a : d.Here k t) : t - k * d.T ∈ interior d.J := by
  rw [J, interior_Icc]
  refine ⟨?_, by rarith [a.covers.2, h.pos]⟩
  rcases a.covers.1 with hk | hl
  · simpa only [hk, Nat.cast_zero, zero_mul, sub_zero] using a.live
  · rarith [hl, h.pos]

lemma here_zero : d.Here 0 0 := by
  refine ⟨⟨Or.inl rfl, ?_⟩, by rarith [h.pos]⟩
  simpa only [Nat.cast_zero, zero_add, one_mul] using h.per.pos.le

lemma here_add (k : ℕ) {t} (ht : t ∈ Icc (0 : ℝ) d.T) : d.Here k (t + k * d.T) :=
  ⟨⟨Or.inr (by rarith [ht.1]), by rarith [ht.2]⟩, by
    rarith [ht.1, h.pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h.per.pos.le]⟩

private lemma by_index {ι : Type} {l : Filter ι} {x : X} {f : ι → X} (ht : Tendsto f l (𝓝 x))
    {p : ι → ℕ → Prop} (hp : ∀ k, d.Covers k (x 0) → ∀ᶠ i in l, p i k) :
    ∀ᶠ i in l, p i (d.index (f i)) := by
  have hy := (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp ht
  obtain ⟨N, hn⟩ := exists_nat_gt (x 0 / d.T)
  have bound := (div_lt_iff₀ h.per.pos).mp hn
  have a (k : ℕ) : ∀ᶠ i in l, d.Covers k (f i 0) → p i k := by
    by_cases c : d.Covers k (x 0)
    · exact (hp k c).mono fun _ e _ => e
    have closed : IsClosed {t | d.Covers k t} :=
      ((isClosed_eq continuous_const continuous_const).union isClosed_Ici).inter isClosed_Iic
    exact (hy.eventually (closed.isOpen_compl.eventually_mem c)).mono fun _ e g => (e g).elim
  have any : ∀ᶠ i in l, ∀ k ∈ Iic N, d.Covers k (f i 0) → p i k :=
    (eventually_all_finite (finite_Iic N)).mpr fun k _ => a k
  filter_upwards [hy.eventually (gt_mem_nhds bound), any] with i hi g
  refine g _ ?_ (h.covers _)
  rcases (h.covers (f i)).1 with e | e
  · rw [e]; exact Nat.zero_le N
  · exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ h.per.pos).mp (e.trans hi.le))

variable {D : Set (V 3)} {x : X}

lemma germ {v : ℕ → X → E} (sv : d.Seam D v) (hx : sp x ∈ D) {k}
    (ak : d.Covers k (x 0)) : d.glue v =ᶠ[𝓝 x] v k := by
  have step {k j} (a : d.Covers k (x 0)) (b : d.Covers j (x 0))
      (lt : k < j) : v j =ᶠ[𝓝 x] v k := by
    have s := b.1.resolve_left (by omega)
    have le := (mul_le_mul_iff_left₀ h.per.pos).mp (s.trans a.2)
    have nj : j ≤ k + 1 := by exact_mod_cast le
    obtain rfl : j = k + 1 := by omega
    push_cast at s
    exact sv k x hx (le_antisymm a.2 s)
  refine h.by_index (p := fun y j => v j y = v k y) tendsto_id fun j b => ?_
  change v j =ᶠ[𝓝 x] v k
  rcases lt_trichotomy k j with e | rfl | e
  · exact step ak b e
  · exact .rfl
  · exact (step b ak e).symm

lemma glue_cont [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {n : ℕ∞ω} {l : Filter ι} {v : ι → ℕ → X → E} {v₀ : ℕ → X → E}
    (hm : ∀ᶠ y in 𝓝 x, sp y ∈ D)
    (s₀ : d.Seam D v₀) (sv : ∀ᶠ i in l, d.Seam D (v i))
    (ht : ∀ k, d.Covers k (x 0) → TendsCAt n l (fun i => v i k) (v₀ k) x) :
    TendsCAt n l (fun i => d.glue (v i)) (d.glue v₀) x := by
  have e : ∀ᶠ z in l ×ˢ 𝓝 x, d.glue (v z.1) =ᶠ[𝓝 z.2] v z.1 (d.index z.2) :=
    ((tendsto_fst.eventually sv).and (tendsto_snd.eventually hm)).mono
      fun _ hz => h.germ hz.1 hz.2 (h.covers _)
  constructor
  · exact (ht _ (h.covers x)).contDiffAt.congr_of_eventuallyEq
      (h.germ s₀ hm.self_of_nhds (h.covers x))
  · intro m le ne
    have a := h.by_index (p := fun z k => ContDiffAt ℝ m (v z.1 k) z.2)
      tendsto_snd (fun _ hk => (ht _ hk).eventually_contDiffAt le ne)
    exact (a.and e).mono fun _ hz => hz.1.congr_of_eventuallyEq hz.2
  · intro m le
    have a : Tendsto (fun z : ι × X => iteratedFDeriv ℝ m (v z.1 (d.index z.2)) z.2)
        (l ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ m (d.glue v₀) x)) := by
      intro S hs
      refine h.by_index (p := fun z k => iteratedFDeriv ℝ m (v z.1 k) z.2 ∈ S)
        tendsto_snd (fun k hk => (ht k hk).tendsto_jet m le ?_)
      rwa [← ((h.germ s₀ hm.self_of_nhds hk).iteratedFDeriv ℝ m).eq_of_nhds]
    exact a.congr' (e.mono fun _ he => (he.symm.iteratedFDeriv ℝ m).eq_of_nhds)

end Timing
end Console

def Plant.Path.tail (p : Plant.Path) (n : ℕ) : Plant.Path :=
  ⟨fun k => p.w (n + k), fun k => p.lam (n + k)⟩

namespace Camera

open Plant (Path)

variable (c : Camera)

/-- Prototype of cycle i. -/
def plate (i : ℕ) (x : X) : Z := c.U (x + c.zv i)

/-- Chart field in cycle-local coordinates. -/
def still (i : ℕ) (w : X → Z) := c.plate i + w

lemma vabs_still (i w x) :
    c.Vabs i w (x + c.zv i) = c.still i w x :=
  c.vabs_local i w x

/-- Chart field in launch coordinates. -/
def frame (n : ℕ → ℕ) (p : Path) (k : ℕ) (x : X) : Z :=
  c.still (n k) (p.w k) (x - c.zv k)

def stitched (n : ℕ → ℕ) (p : Path) : X → Z := c.glue (c.frame n p)

lemma frame_seam {n : ℕ → ℕ} {p : Path} {D : Set (V 3)}
    (h : ∀ k, ∀ y ∈ D,
      c.still (n (k + 1)) (p.w (k + 1)) =ᶠ[𝓝 (tx 0 y)]
        fun x => c.still (n k) (p.w k) (x + tx c.T 0)) :
    c.Seam D (c.frame n p) := by
  intro k x hx e
  have e' : x - c.zv (k + 1) = tx 0 (sp x) := by
    conv_lhs => rw [← tx_sp (x - c.zv (k + 1))]
    rw [Pi.sub_apply, Console.zv_time, sp_sub, Console.sp_zv, sub_zero,
      Nat.cast_add, Nat.cast_one, ← e, sub_self]
  have g := h k _ hx
  rw [← e'] at g
  have f : ContinuousAt (fun y => y - c.zv (k + 1)) x := continuousAt_id.sub continuousAt_const
  filter_upwards [f.eventually g] with y gy
  rw [frame, frame, gy, Console.zv_succ, add_comm (tx _ _), ← sub_sub, sub_add_cancel]

lemma frame_tail_seam {n : ℕ} {p : Path} {D : Set (V 3)}
    (h : ∀ i, n ≤ i → ∀ y ∈ D,
      p.w (i + 1) =ᶠ[𝓝 (tx 0 y)] fun x => p.w i (x + tx c.T 0)) :
    c.Seam D (c.frame (n + ·) (p.tail n)) := by
  apply frame_seam
  intro k y hy
  filter_upwards [h (n + k) (by omega) y hy] with x hx
  change c.U (x + c.zv (n + k + 1)) + p.w (n + k + 1) x = _
  rw [Console.zv_succ, ← add_assoc, hx]; rfl

end Camera

namespace Console.Timing

variable {d : Console} (h : d.Timing) {k : ℕ} {x : X}
include h

lemma loc (a : d.Here k (x 0)) : x - d.zv k ∈ slab (interior d.J) :=
  h.phase a

lemma loc_region (a : d.Here k (x 0)) (hx : rad (sp x) ≤ 0.132) :
    x - d.zv k ∈ d.region := by
  refine ⟨h.sub (interior_subset (h.phase a)), ?_⟩
  rwa [sp_sub, sp_zv, sub_zero]

lemma here (hx : -d.o < x 0) : d.Here (d.index x) (x 0) :=
  ⟨h.covers _, hx⟩

end Console.Timing

namespace Console
lemma align (d : Console) (x : X) (n k : ℕ) :
    x - d.zv k + d.zv (n + k) = x + d.zv n := by
  rw [zv_add, add_comm (d.zv n), ← add_assoc, sub_add_cancel]

end Console

/-! ## The short-scale sender calendar

A sender is enabled only well inside its own period. Use an enlarged
sender window (`active`); off this window senders vanish as germs. During
this window signals depend only on `sites`, sitting strictly in the cycle
and with a gap more than adequate for the delays.
-/

namespace Console
variable (d : Console)

def cell (t : ℝ) : ℤ := Ha.slabNo d.setup.span t

def active (t : ℝ) : Prop :=
  t - d.cell t * d.setup.span ∈ Icc (d.setup.span / 2 + 3 * d.o) (d.setup.span - 3 * d.o)

/-- Sensing sites in a short cell, absolute coordinates. -/
def sites (m : ℤ) : Set X :=
  {x | x 0 - m * d.setup.span ∈ Icc (4 * d.o) (d.setup.span / 2 - 4 * d.o) ∧ rad (sp x) ≤ 0.120}

namespace Timing
variable {d : Console} (h : d.Timing)
include h

lemma cell_iff (t) (m) :
    d.cell t = m ↔ t ∈ Ico (m * d.setup.span) (m * d.setup.span + d.setup.span) :=
  cycle_eq_iff h.per.span_pos

lemma first {t} {m} (ht : t ∈ Ha.first d.setup.span m) : d.cell t = m :=
  (h.cell_iff ..).mpr ⟨ht.1, by rarith [ht.2, h.per.span_pos]⟩

lemma active_cell {t} (ha : d.active t) : d.cell =ᶠ[𝓝 t] fun _ => d.cell t := by
  have ht : t ∈ Ioo (d.cell t * d.setup.span) (d.cell t * d.setup.span + d.setup.span) :=
    ⟨by rarith [ha.1, h.pos, h.per.span_pos], by rarith [ha.2, h.pos]⟩
  exact (isOpen_Ioo.eventually_mem ht).mono fun _ hx => (h.cell_iff ..).mpr ⟨hx.1.le, hx.2⟩

lemma sender {E : Type} [Zero E] {v : Ground E} (hv : Ha.Late d.setup.span (4 * d.o) v)
    {u : ℝ} {x : V 3} (hne : v u x ≠ 0) {t : ℝ} (ht : |u - t| ≤ d.o) : d.active t := by
  have a' : u - d.cell u * d.setup.span ∈
      Icc (d.setup.span / 2 + 4 * d.o) (d.setup.span - 4 * d.o) := hv u x hne
  obtain ⟨l, r⟩ := a'
  obtain ⟨a, b⟩ := abs_le.mp ht
  have eq : d.cell t = d.cell u := (h.cell_iff ..).mpr
    ⟨by rarith [l, b, h.pos, h.per.span_pos], by rarith [r, a, h.pos]⟩
  rw [active, eq]
  exact ⟨by rarith [l, b], by rarith [r, a]⟩

lemma sites_first {m} {x} (hx : x ∈ d.sites m) : x 0 ∈ Ha.first d.setup.span m :=
  ⟨by rarith [hx.1.1, h.pos], by rarith [hx.1.2, h.pos]⟩

lemma sites_idle {m} {x} (hx : x ∈ d.sites m) : ¬d.active (x 0) := by
  rw [active, h.first (h.sites_first hx)]
  exact fun ha => by rarith [ha.1, hx.1.2, h.pos]

/-- At active times throughout the open cycle slab, the whole short cell
is in the current closed cycle. -/
lemma cell_inside (i : ℕ) {t} (ht : t ∈ d.I) (ha : d.active (t + i * d.T)) :
    let lo := d.cell (t + i * d.T) * d.setup.span
    i * d.T ≤ lo ∧ lo + d.setup.span ≤ i * d.T + d.T := by
  let m := d.cell (t + i * d.T)
  have eq (j : ℤ) : ((j * d.roll.reps : ℤ) : ℝ) * d.setup.span = j * d.T := by
    push_cast
    rw [mul_assoc, ← h.span, h.valid.reps_span]
    rfl
  have a := ha.1
  have b := ha.2
  have mono {u v : ℤ} (e : u ≤ v) : (u : ℝ) * d.setup.span ≤ v * d.setup.span :=
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr e) h.per.span_pos.le
  constructor
  · rcases lt_or_ge m ((i : ℤ) * d.roll.reps) with e | e
    · have l := mono (show m + 1 ≤ _ from e)
      rw [eq] at l; push_cast at l
      rarith [l, b, ht.1, h.pos]
    · have l := mono e
      rw [eq, Int.cast_natCast] at l
      exact l
  · rcases lt_or_ge m (((i : ℤ) + 1) * d.roll.reps) with e | e
    · have l := mono (show m + 1 ≤ _ from e)
      rw [eq] at l; push_cast at l
      rarith [l]
    · have l := mono e
      rw [eq] at l; push_cast at l
      rarith [l, a, ht.2, h.pos, h.per.span_pos]

lemma active_loc (i : ℕ) {t} (ht : t ∈ d.I) (ha : d.active (t + i * d.T)) :
    d.o < t ∧ t < d.T - d.o := by
  obtain ⟨l, r⟩ := h.cell_inside i ht ha
  exact ⟨by rarith [l, ha.1, h.pos, h.per.span_pos], by rarith [r, ha.2, h.pos]⟩

lemma idle (i : ℕ) {t} (ht : |t| ≤ d.o) : ¬d.active (t + i * d.T) := by
  obtain ⟨a, b⟩ := abs_le.mp ht
  have m : t ∈ d.I := ⟨by rarith [a, h.pos], by rarith [b, h.pos, h.per.pos]⟩
  exact fun ha => (h.active_loc i m ha).1.not_ge b

lemma cycle_loc (i : ℕ) {t} (ht : t ∈ d.I) (ha : d.active (t + i * d.T)) :
    SmoothBranching.cycle d.T (t + i * d.T) = i := by
  obtain ⟨a, b⟩ := h.active_loc i ht ha
  rw [cycle_eq_iff h.per.pos, Int.cast_natCast]
  exact ⟨by rarith [a, h.pos], by rarith [b, h.pos]⟩

lemma cell_div (i : ℕ) {t} (ht : t ∈ d.I) (ha : d.active (t + i * d.T)) :
    d.cell (t + i * d.T) / d.roll.reps = i := by
  change SmoothBranching.cycle d.setup.span _ / _ = _
  rw [← h.span, h.valid.cycle_div]
  exact h.cycle_loc i ht ha

lemma sites_loc (i : ℕ) {t} (ht : t ∈ d.I) (ha : d.active (t + i * d.T))
    {x} (hx : x ∈ d.sites (d.cell (t + i * d.T))) :
    (x - d.zv i) 0 ∈ Ioo 0 (t - 3 * d.o) ∧ x - d.zv i ∈ slab d.J ∧ x - d.zv i ∈ d.region := by
  have u := hx.1.1
  have v := hx.1.2
  obtain ⟨l, r⟩ := h.cell_inside i ht ha
  have a : (x - d.zv i) 0 ∈ Ioo 0 (t - 3 * d.o) := by
    rw [Pi.sub_apply, zv_time]
    exact ⟨by rarith [u, l, h.pos], by rarith [v, ha.1, h.pos]⟩
  have g := interior_subset (h.within a.1.le (by rarith [a.2, ht.2, h.pos]))
  refine ⟨a, g, h.sub g, ?_⟩
  rw [sp_sub, sp_zv, sub_zero]
  exact hx.2.trans (by norm_num)

end Timing
end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
