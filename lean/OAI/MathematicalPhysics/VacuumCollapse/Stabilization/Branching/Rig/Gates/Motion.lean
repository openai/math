module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# Macroscopic and microscopic ray displacements

Helpers for comparisons on short elapsed times and even shorter subsegments.
For the after-placement argument in Nc, particularly the meeting exclusions.

* `Pan`: a recentered Lite comparison.
* `Shot`: follow one ray on a header (including through the pulse regions).
  The horizon sheet serves as an inner barrier all through.
* `Sky`: metric (C⁰) and sheet-height (C¹) comparisons around *all* times.
* `Stretch`: a stretch of ray inside the barrier, on which we also have
  ray-state comparison. These comparisons are in elapsed time, with
  origins on each period of the *original* host. We show consequences
  for elapsed times (cavity no-return), chords on short segments throughout
  the stretch, late meetings near red, and logic rays with prescribed
  initial directions.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching

open SmoothBranching.Bichar SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped Topology Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Asymptotic helpers -/

section
variable {E : Type*} [SeminormedAddCommGroup E]
    {x y z : Hy E} {a : E} {r : Hy ℝ}

lemma tiny : Near (𝓝 a) x ↔ ‖x - a‖ ≺ 1 := by
  constructor
  · intro h
    rw [← little_one_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp h.tendsto ε hε] with i hi
    simpa [dist_eq_norm] using hi.le
  · intro h
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    change Ev (dist x a < ε)
    simpa [dist_eq_norm] using h.lt_mul hε

lemma tiny_real {t : Hy ℝ} {b : ℝ} : Near (𝓝 b) t ↔ t - b ≺ 1 := by
  rw [tiny]
  constructor <;> intro h <;> vgrow [h]

lemma tiny_zero : Near (𝓝 (0 : E)) x ↔ ‖x‖ ≺ 1 := by simpa using (tiny (x := x) (a := 0))

lemma also (hx : Near (𝓝 a) x) (hy : ‖y - x‖ ≺ 1) : Near (𝓝 a) y := by
  have := (tiny_zero.mpr hy).add hx
  simpa using this

lemma gap_tiny (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) : ‖x - y‖ ≺ 1 :=
  tiny_zero.mp (by simpa using hx.sub hy)

lemma finite (hx : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  vgrow! [tiny.mp hx]

lemma unit {E : Type*} [NormedAddCommGroup E] {x : Hy E} {a : E}
    (hx : Near (𝓝 a) x) (ha : a ≠ 0) : ‖x‖ ≐ 1 := by
  vgrow! [tiny.mp hx, ha]

lemma limit [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (hC.mono fun e => (le_abs_self _).trans e)

lemma limit_real (h : r ≲ 1) : ∃ t, Near (𝓝 t) r :=
  limit (by vgrow [h])

lemma limit_between {s t u : Hy ℝ} {a b : ℝ} (hs : Near (𝓝 a) s)
    (ht : Near (𝓝 b) t) (hu : Ev (u ∈ uIcc s t)) :
    ∃ c ∈ uIcc a b, Near (𝓝 c) u := by
  have hl := hs.min ht
  have hr := hs.max ht
  have el : Ev (min s t ≤ u) := hu.mono fun e => e.1
  have er : Ev (u ≤ max s t) := hu.mono fun e => e.2
  obtain ⟨c, hc⟩ := limit_real (r := u) (by vgrow [el, er, finite hl, finite hr])
  exact ⟨c, ⟨hl.le hc el, hc.le hr er⟩, hc⟩

lemma between {s t u : Hy ℝ} {a : ℝ} (hs : Near (𝓝 a) s)
    (ht : Near (𝓝 a) t) (hu : Ev (u ∈ uIcc s t)) : Near (𝓝 a) u := by
  obtain ⟨c, e, hc⟩ := limit_between hs ht hu
  simp at e
  rwa [← e]

end

lemma chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Hy ℝ} (f : Hy (ℝ → E)) {v : E}
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      ∃ w : Hy E, Ev (HasDerivAt f w u) ∧ Near (𝓝 v) w) :
    ‖f t - f s - (t-s) • v‖ ≺₀ t - s := by
  let g : Hy (ℝ → E) := fun x => f x - x • v
  intro ε hε
  have ev : Ev (∀ u ∈ uIcc s t, DifferentiableAt ℝ g u ∧ ‖deriv g u‖ ≤ ε) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨w, hw, nw⟩ := hf u hu
    filter_upwards [hw, Metric.tendsto_nhds.mp nw.tendsto ε hε] with i hw h
    have hd : HasDerivAt g (w - v) u :=
      hw.sub (by simpa using ((hasDerivAt_id' u).smul_const v))
    exact ⟨hd.differentiableAt, by rw [hd.deriv, ← dist_eq_norm]; exact h.le⟩
  filter_upwards [ev] with i ev
  have mv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u h => (ev u h).1) (fun u h => (ev u h).2) (convex_Icc _ _)
    left_mem_uIcc right_mem_uIcc
  rw [abs_norm, sub_smul, sub_sub_sub_comm]
  exact mv

/-! ## Lite comparisons, possibly recentered

We allow an arbitrary base time translation `q` for the moving metric,
with all comparisons made about the new origin `q`. -/

def speed (g : Met) (s : ℝ) (e : Phase) : V 3 := Bichar.vel (g (tx s e.1)) e.2

lemma speed_normed (g : Met) (s : ℝ) (e : Phase) : speed g s (normed e) = speed g s e :=
  vel_dir ..

lemma deriv_pRay {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
    HasDerivAt (fun t => (pRay g s e t).1) (speed g t (pRay g s e t)) t := by
  unfold pRay
  rw [speed_normed]
  exact h.deriv.fst

def PanBase (g : Hy Met) (q : Hy ℝ) (g₀ : Met) (U : Set (V 4)) : Prop :=
  BaseLimit uf (fun i => shift (@q i) (@g i)) g₀ U

def Pan (g : Hy Met) (q : Hy ℝ) (g₀ : Met) (U : Set (V 4)) : Prop :=
  Lite uf (fun i => shift (@q i) (@g i)) g₀ U

def Time (q : Hy ℝ) (s₀ : ℝ) (s : Hy ℝ) : Prop := Near (𝓝 s₀) (s - q)

variable {g : Hy Met} {q : Hy ℝ} {g₀ : Met} {U : Set (V 4)}
    {s t : Hy ℝ} {s₀ t₀ : ℝ} {e : Hy Phase} {e₀ : Phase}

lemma Pan.base (h : Pan g q g₀ U) : PanBase g q g₀ U := h.toBaseLimit

lemma PanBase.met (h : PanBase g q g₀ U)
    (hs : Time q s₀ s) {x : Hy (V 3)} {x₀ : V 3}
    (hx : Near (𝓝 x₀) x) (hz : tx s₀ x₀ ∈ U) :
    Near (𝓝 (g₀ (tx s₀ x₀))) (g (tx s x)) := by
  have k : Near (𝓝 (tx s₀ x₀)) (tx (s-q) x) :=
    (hs.prodMk hx).map_nhds (f := fun z => tx z.1 z.2)
      (continuous_fst.tx continuous_snd).continuousAt
  refine ((h.metric _ hz).near k).congr ?_
  apply Ev.of_forall
  intro i
  rw [shift_tx, sub_add_cancel]

lemma PanBase.speed (h : PanBase g q g₀ U)
    (hs : Time q s₀ s) (he : Near (𝓝 e₀) e) (hz : tx s₀ e₀.1 ∈ U) (hn : e₀.2 ≠ 0) :
    Near (𝓝 (speed g₀ s₀ e₀)) (speed g s e) :=
  ((h.met hs he.fst hz).prodMk he.snd).map_nhds
    (cd_vel (n := 0) (h.regular _ hz).sliced hn).continuousAt

lemma Time.sub (ht : Time q t₀ t) (hs : Time q s₀ s) :
    Near (𝓝 (t₀-s₀)) (t-s) := by simpa using Near.sub ht hs

lemma Time.lt (hs : Time q s₀ s) (ht : Time q t₀ t) (h : s₀ < t₀) : Ev (s < t) :=
  (hs.ev_lt ht h).mono fun e => (sub_lt_sub_iff_right _).mp e

lemma Time.bump (hs : Time q s₀ s) (ht : t - s ≺ 1) : Time q s₀ t := by
  refine also hs ?_
  simp only [sub_sub_sub_cancel_right]
  vgrow [ht]

lemma Time.center (q : Hy ℝ) (t₀ : ℝ) : Time q t₀ (t₀ + q) := by
  simpa [Time] using Near.const t₀

lemma Time.interval (hs : Time q s₀ s) (ht : Time q t₀ t)
    {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    ∃ u₀ ∈ uIcc s₀ t₀, Time q u₀ u := by
  refine limit_between hs ht ?_
  filter_upwards [hu] with i hu
  simpa [mem_uIcc] using hu

lemma Time.between (hs : Time q s₀ s) (ht : Time q s₀ t)
    {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    Time q s₀ u := by simpa using hs.interval ht hu

namespace Pan

variable (h : Pan g q g₀ U)
include h

lemma lives (hs : Time q s₀ s) (he : Near (𝓝 e₀) e) (ht : Time q t₀ t)
    (ht₀ : Through g₀ U s₀ e₀ t₀) : Ev (Lives g s e t) := by
  have k := hs.prodMk (he.prodMk ht)
  refine (k.index_pair.ev (Lite.lives h (s₀, e₀, t₀) ht₀)).mono ?_
  intro i l
  change Lives (shift q g) (s-q) e (t-q) at l
  rwa [lives_shift, sub_add_cancel, sub_add_cancel] at l

lemma ray_near (hs : Time q s₀ s) (he : Near (𝓝 e₀) e) (ht : Time q t₀ t)
    (ht₀ : Through g₀ U s₀ e₀ t₀) :
    Near (𝓝 (ray g₀ s₀ e₀ t₀)) (ray g s e t) := by
  refine ((h.flow (s₀, e₀, t₀) ht₀).near (hs.prodMk (he.prodMk ht))).congr ?_
  apply Ev.of_forall
  intro i
  change ray (shift q g) (s-q) e (t-q) = _
  rw [ray_shift, sub_add_cancel, sub_add_cancel]

lemma pRay_near (hs : Time q s₀ s) (he : Near (𝓝 e₀) e) (ht : Time q t₀ t)
    (ht₀ : Through g₀ U s₀ e₀ t₀) :
    Near (𝓝 (pRay g₀ s₀ e₀ t₀)) (pRay g s e t) :=
  (h.ray_near hs he ht ht₀).map_nhds
    (cd_normed (n := 0) ht₀.lives.finish.2).continuousAt

lemma through {V : Set (SmoothBranching.V 3)}
    (ho : IsOpen V) (sub : {z : SmoothBranching.V 4 | sp z ∈ V} ⊆ U)
    (hs : Time q s₀ s) (he : Near (𝓝 e₀) e) (ht : Time q t₀ t)
    (ht₀ : Through g₀ {z | sp z ∈ V} s₀ e₀ t₀) :
    Ev (Through g {z | sp z ∈ V} s e t) := by
  have m : Ev (∀ u ∈ uIcc s t, (ray g s e u).1 ∈ V) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨v, hv, hv'⟩ := hs.interval ht hu
    refine (h.ray_near hs he hv' ((ht₀.mono sub).sub hv)).fst.open ho ?_
    simpa using ht₀.mem v hv
  filter_upwards [m, h.lives hs he ht (ht₀.mono sub)] with i m l
  exact ⟨l, fun u hu => by simpa using m u hu⟩

lemma chord (hs : Time q s₀ s) (he : Near (𝓝 e₀) e)
    (ht : Time q t₀ t) {u : Hy ℝ} (hu : Time q t₀ u)
    (ht₀ : Through g₀ U s₀ e₀ t₀) :
    ‖(ray g s e u).1 - (ray g s e t).1 -
      (u-t) • speed g₀ t₀ (ray g₀ s₀ e₀ t₀)‖ ≺₀ u-t := by
  refine Gates.chord (fun b => (ray g s e b).1) ?_
  intro b hb
  have k := ht.between hu hb
  refine ⟨_, (h.lives hs he k ht₀).mono (fun hh => hh.deriv.fst), ?_⟩
  exact h.base.speed k (h.ray_near hs he k ht₀) ht₀.finish ht₀.lives.finish.2

end Pan

/-! ## Collisions and chords

At equal time, two paths starting from the same point, one effectively
moving only a fraction of the time, cannot meet when the other has full
null velocity unless velocities coincide.
-/

lemma vel_nonzero {G : Mat 4 4} (hg : Sliced G) (h : (Cone.ofSlice G).time (tx 1 0))
    {p : V 3} (hp : p ≠ 0) : Bichar.vel G p ≠ 0 := by
  intro he
  have hr := Bichar.tang_null hg hp
  rw [tang, he] at hr
  exact h.1.ne hr

lemma vel_overlap {G : Mat 4 4} (hg : Sliced G) (h : (Cone.ofSlice G).time (tx 1 0))
    {p q : V 3} (hp : p ≠ 0) (hq : q ≠ 0) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hv : Bichar.vel G p = c • Bichar.vel G q) :
    dir p = dir q := by
  rcases hc.2.lt_or_eq with ha|rfl
  · have ht := hg.good.causal_add_time
      ((Bichar.tang_causal hg hq).smul hc.1) (hg.good.time_smul (sub_pos.mpr ha) h)
    rw [tang, ← tx_smul, ← tx_smul, ← tx_add, smul_zero, add_zero, mul_one, mul_one,
      add_sub_cancel, ← hv] at ht
    exact False.elim (ht.1.ne (Bichar.tang_null hg hp))
  · exact (Bichar.vel_eq_iff hg hp hq).mp (by simpa using hv)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy E} {r : Hy ℝ} {v : E}

lemma slope (hx : ‖x - r • v‖ ≺ r) :
    Near (𝓝 v) (r⁻¹ • x) := by
  apply tiny.mpr
  have h : Ev (r⁻¹ • x - v = r⁻¹ • (x - r • v)) := by
    filter_upwards [hx.nz] with i hr
    rw [smul_sub, inv_smul_smul₀ hr]
  vgrow [h, hx]

lemma displacement (hx : ‖x - r • v‖ ≺₀ r) (hv : v ≠ 0) :
    ‖x‖ ≐ r := by vgrow! [hx, hv]

lemma fraction {a b : Hy ℝ} (hb : Ev (b ≠ 0)) (hab : Ev (a ∈ uIcc 0 b)) :
    ∃ c ∈ Icc (0 : ℝ) 1, Near (𝓝 c) (a/b) := by
  apply isCompact_Icc.exists_near
  filter_upwards [hb, hab] with i hb hab
  rcases hb.lt_or_gt with h|h
  · rw [uIcc_of_ge h.le] at hab
    exact ⟨div_nonneg_of_nonpos hab.2 h.le, (div_le_iff_of_neg h).mpr (by simpa using hab.1)⟩
  · rw [uIcc_of_le h.le] at hab
    exact ⟨div_nonneg hab.1 h.le, div_le_one_of_le₀ hab.2 h.le⟩

lemma slope_ratio {a : Hy ℝ} {c : ℝ} (ha : Near (𝓝 c) (a/r))
    (hx : ‖x - a • v‖ ≺ r) :
    Near (𝓝 (c • v)) (r⁻¹ • x) := by
  refine also (ha.smul (.const v)) ?_
  have h : Ev (r⁻¹ • x - (a/r) • v = r⁻¹ • (x - a • v)) :=
    .of_forall (by intro; rw [smul_sub, div_eq_inv_mul, mul_smul])
  vgrow [h, hx]

lemma stops {a : Hy ℝ} {w : E} (hv : ∀ c ∈ Icc (0 : ℝ) 1, v ≠ c • w)
    (hx : ‖x - r • v‖ ≺₀ r)
    (hy : ‖x - a • w‖ ≺₀ r) (h : Ev (a ∈ uIcc 0 r)) :
    Ev (r = 0) := by
  by_contra hn
  obtain ⟨c, hc, ha⟩ := fraction (ev_not.mpr hn) h
  exact hv c hc ((slope (hx.strict (ev_not.mpr hn))).unique
    (slope_ratio ha (hy.strict (ev_not.mpr hn))))

end

end

open SmoothBranching

open SmoothBranching.Bichar SmoothBranching.Ultra _root_.Set _root_.Filter Cal SmoothBranching.Geometry
open scoped Topology Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Maximal rays on a header -/

/-- Start a ray. -/
structure Shot where
  start : ℝ
  e : Phase

namespace Shot

variable (x : Shot) (s : Shell)

def Alive (t : ℝ) : Prop := Lives s.i x.start x.e t

def atTime (t : ℝ) := pRay s.i x.start x.e t

def pos (t : ℝ) := (x.atTime s t).1

def point (t : ℝ) := tx t (x.pos s t)

def gap (t : ℝ) := s.sheet.gap (x.point s t)

def v (t : ℝ) := speed s.i t (x.atTime s t)

/-- Alive at or inside the horizon. -/
structure In (t : ℝ) : Prop where
  alive : x.Alive s t
  le : x.gap s t ≤ 0

/-- Crossing the horizon (intended for rays coming from the interior). -/
structure Cross (t : ℝ) : Prop where
  alive : x.Alive s t
  zero : x.gap s t = 0

lemma init : x.atTime s x.start = normed x.e := pRay_self ..

lemma init_pos : x.pos s x.start = x.e.1 := by rw [pos, init]; rfl

variable {x s} {a b t u : ℝ}

lemma Cross.inside (h : x.Cross s t) : x.In s t := ⟨h.alive, h.zero.le⟩

namespace Alive

lemma lives (h : x.Alive s t) : Lives s.i x.start x.e t := h

variable (ht : x.Alive s t)
include ht

lemma init : x.Alive s x.start := ht.lives.sub left_mem_uIcc

lemma from_iff : Lives s.i t (x.atTime s t) u ↔ x.Alive s u := ht.lives.p_iff

lemma at_pRay (hu : x.Alive s u) : pRay s.i t (x.atTime s t) u = x.atTime s u :=
  ht.lives.p_comp hu

lemma ray_pos (hu : x.Alive s u) : (ray s.i t (x.atTime s t) u).1 = x.pos s u := by
  rw [← pRay_fst, ht.at_pRay hu]; rfl

lemma between (hu : x.Alive s u) (ha : a ∈ uIcc t u) : x.Alive s a :=
  ht.from_iff.mp ((ht.from_iff.mpr hu).sub ha)

lemma unit : rad (x.atTime s t).2 = 1 := ht.lives.rad_pRay

lemma ne : (x.atTime s t).2 ≠ 0 := rad_pos_iff.mp (ht.unit.symm ▸ one_pos)

lemma deriv : HasDerivAt (x.pos s) (x.v s t) t := deriv_pRay ht

lemma through {U : Set (V 4)} :
    Through s.i U t (x.atTime s t) u ↔ x.Alive s u ∧ ∀ r ∈ uIcc t u, x.point s r ∈ U := by
  constructor
  · intro h
    have hu := ht.from_iff.mp h.lives
    refine ⟨hu, fun r hr => ?_⟩
    rw [point, ← ht.ray_pos (ht.between hu hr)]
    exact h.mem r hr
  · rintro ⟨hu, m⟩
    refine ⟨ht.from_iff.mpr hu, fun r hr => ?_⟩
    rw [ht.ray_pos (ht.between hu hr)]
    exact m r hr

end Alive

section
variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} (hs : Header φ r s)
include hs

lemma small (h : rad (x.pos s t) < 0.0995) : x.gap s t < 0 := by
  rw [gap, point, Sheet.gap, RadGraph.gap_tx]
  exact sub_neg.mpr (h.trans (hs.front.band ..).1)

lemma In.vault (ht : x.In s t) : x.point s t ∈ Gates.vault :=
  inside_vault hs.front.band ht.le

section
variable [Lor.PathCalc] [Sheet.BasinAPI]

lemma In.past (ht : x.In s t) (h : u ≤ t) : x.In s u := by
  obtain ⟨h₁, h₂⟩ := past_vault hs.setting hs.front.band ht.le ht.alive.ne h
  have hu := ht.alive.from_iff.mp h₁.lives
  rw [ht.alive.ray_pos hu] at h₂
  exact ⟨hu, h₂⟩

lemma In.past_neg (ht : x.In s t) (hg : x.gap s t < 0) (h : u ≤ t) : x.gap s u < 0 :=
  (past_barrier hs.setting (ht.past hs h).alive ht.alive h).1 hg

lemma In.through (ht : x.In s t) (hu : x.In s u) :
    Through s.i Gates.vault t (x.atTime s t) u := by
  refine ht.alive.through.mpr ⟨hu.alive, fun a ha => ?_⟩
  rcases mem_uIcc.mp ha with h|h
  · exact (hu.past hs h.2).vault hs
  · exact (ht.past hs h.2).vault hs

end

lemma In.cross_or_all (ht : x.In s t) :
    (∃ u, x.Cross s u) ∨ ∀ u, x.In s u := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let U := {z : V 4 | s.sheet.gap z < 0}
  let W := {z : V 4 | 0 < s.sheet.gap z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    hs.setting.valid.radGraph_reg.eventually_neg trivial h
  have ho' : IsOpen W := isOpen_iff_mem_nhds.mpr fun _ h =>
    hs.setting.valid.radGraph_reg.eventually_pos trivial h
  have hd : Disjoint U W := disjoint_left.mpr fun z h h' => (show s.sheet.gap z < 0 from h).not_gt h'
  have hl (u) (hu : x.Alive s u) : x.gap s u ≤ 0 := by
    have c : IsPreconnected (x.point s '' uIcc t u) := isPreconnected_uIcc.image _
      (fun _ h => (ht.alive.between hu h).lives.base_deriv.continuousAt.continuousWithinAt)
    have sub : x.point s '' uIcc t u ⊆ U ∪ W := by
      rintro _ ⟨a, ha, rfl⟩
      have : x.gap s a ≠ 0 := fun h => hn ⟨_, ht.alive.between hu ha, h⟩
      exact this.lt_or_gt
    rcases c.subset_or_subset ho ho' hd sub with h|h
    · exact (show x.gap s u < 0 from h ⟨_, right_mem_uIcc, rfl⟩).le
    · exact False.elim (ht.le.not_gt (h ⟨_, left_mem_uIcc, rfl⟩))
  intro u
  have h : x.Alive s u := by
    apply ht.alive.from_iff.mp
    refine (vault_trap hs.setting hs.front.band ht.le ht.alive.ne ?_).lives
    intro a _ h
    have ha := ht.alive.from_iff.mp h.lives
    rw [ht.alive.ray_pos ha]
    exact hl _ ha
  exact ⟨h, hl _ h⟩

lemma Alive.defect (ht : x.Alive s t) (hu : x.Alive s u)
    (he : s.sheet.defect t (x.atTime s t) = 0) :
    s.sheet.defect u (x.atTime s u) = 0 := by
  rw [← ht.at_pRay hu, (hs.setting.valid.defect_eq_zero ..).mp he,
    hs.setting.valid.invariant, hs.setting.valid.defect_phase]

omit hs [SiteCore] [HeaderFace] in
lemma defect_fst (x : Shot) (s : Shell) (t : ℝ) :
    (s.sheet.defect t (x.atTime s t)).1 = x.gap s t := by
  rw [gap, point, Sheet.gap, RadGraph.gap_tx]
  rfl

lemma Cross.has_deriv (ht : x.Cross s t) :
    HasDerivAt (x.gap s)
      (fderiv ℝ s.sheet.gap (x.point s t) (tx 1 (x.v s t))) t := by
  have hv : HasDerivAt (x.point s) (tx 1 (x.v s t)) t :=
    (hasDerivAt_id' t).tx ht.alive.deriv
  exact ((hs.setting.valid.radGraph_reg.cd_gap_zero trivial ht.zero).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt _ hv

lemma Cross.deriv (ht : x.Cross s t) (ha : x.Alive s a) (h : x.gap s a ≠ 0) :
    deriv (x.gap s) t ≠ 0 := by
  have hv := hs.setting.valid
  let p := (x.atTime s t).2
  let θ := x.pos s t
  let q := s.sheet.p t θ
  let G := s.i (x.point s t)
  let v := tang G p
  have e : (s.sheet.phase t θ).1 = θ := by
    have hg := ht.zero
    rw [gap, point, Sheet.gap, RadGraph.gap_tx] at hg
    change rad θ - (s.sheet.state (t, angle θ)).1 = 0 at hg
    rw [hv.canonical] at hg
    change (s.sheet.state (t, θ)).1 • angle θ = θ
    rw [← sub_eq_zero.mp hg, rad_smul_angle]
  have hn : dir q ≠ dir p := by
    intro he
    have he' : x.atTime s t = s.sheet.phase t θ := by
      refine Prod.ext e.symm ?_
      simp only [dir, show rad q = 1 from hv.unit .., show rad p = 1 from ht.alive.unit,
        inv_one, one_smul] at he
      exact he.symm
    have d0 : s.sheet.defect t (x.atTime s t) = 0 := by rw [he', hv.defect_phase]
    exact h (by rw [← defect_fst, ht.alive.defect hs ha d0]; rfl)
  have hc := hv.conormal t θ v
  rw [Sheet.pt, Sheet.cov, cov, e] at hc
  have e' : HasDerivAt (x.gap s) (fderiv ℝ s.sheet.gap (x.point s t) v) t := ht.has_deriv hs
  change wav G q ⬝ᵥ v = _ * fderiv ℝ s.sheet.gap (x.point s t) v at hc
  have hG : Sliced G := ht.alive.lives.finish.1.sliced
  have hq : q ≠ 0 := hv.p_ne t θ
  intro hd
  rw [wav_dot hG hq, ← e'.deriv, hd, mul_zero] at hc
  exact mul_ne_zero (aff_neg hG hq).ne (tang_transverse ⟨hG, hq⟩ ⟨hG, ht.alive.ne⟩ hn) hc

section
variable [Lor.PathCalc] [Sheet.BasinAPI]

lemma Cross.not_lt (ht : x.Cross s t) (hu : x.In s u)
    (ha : x.Alive s a) (h : x.gap s a ≠ 0) : ¬ t < u := by
  intro he
  have k {b} (hb : b ∈ Ioo t u) : x.Cross s b := by
    have hi := hu.past hs hb.2.le
    refine ⟨hi.alive, hi.le.eq_or_lt.resolve_right fun hn => ?_⟩
    exact (hi.past_neg hs hn hb.1.le).ne ht.zero
  obtain ⟨b, hb⟩ := nonempty_Ioo.mpr he
  have : x.gap s =ᶠ[𝓝 b] fun _ => 0 := (isOpen_Ioo.eventually_mem hb).mono fun _ h => (k h).zero
  exact (k hb).deriv hs ha h (by rw [this.deriv_eq, deriv_const])

lemma Cross.unique (ht : x.Cross s t) (hu : x.Cross s u)
    (ha : x.Alive s a) (h : x.gap s a ≠ 0) : t = u :=
  le_antisymm (le_of_not_gt (hu.not_lt hs ht.inside ha h))
    (le_of_not_gt (ht.not_lt hs hu.inside ha h))

lemma Cross.lt (ht : x.Cross s t) (hu : x.Alive s u) (h : x.gap s u < 0) : u < t :=
  not_le.mp (fun he => (In.past_neg hs ⟨hu, h.le⟩ h he).ne ht.zero)

end

/-! ## Tails: exact fake comparisons -/

def Hall (x : Shot) (s : Shell) (t : ℝ) : Prop :=
  x.Alive s t ∧ x.point s t ∈ shell 0 Sector.R

/-- In a fixed region around the cavity, well inside. -/
def NearCenter (x : Shot) (s : Shell) (t : ℝ) : Prop :=
  x.Alive s t ∧ rad (x.pos s t) < 0.01

lemma NearCenter.inside (h : x.NearCenter s t) : x.In s t :=
  ⟨h.1, (small hs (h.2.trans (by norm_num))).le⟩

lemma In.hall (h : x.In s t) : x.Hall s t := ⟨h.alive, vault_sub (h.vault hs)⟩

def Safe (x : Shot) (s : Shell) (t : ℝ) :=
  x.Hall s t ∧ ¬x.NearCenter s t

omit [HeaderFace] in
lemma Safe.clean (h : x.Safe s t) : x.point s t ∉ s.dirty := by
  refine hs.notMem_dirty ?_
  rw [point, sp_tx]
  exact (hs.farm.rho_lt.trans (by norm_num)).le.trans
    (not_lt.mp (fun e => h.2 ⟨h.1.1, e⟩))

omit [HeaderFace] in
lemma fake (h : ∀ r ∈ uIcc t u, x.Safe s r) :
    Through s.fi (shell 0 Sector.R) t (x.atTime s t) u ∧
    (ray s.fi t (x.atTime s t) u).1 = x.pos s u := by
  have ht := (h t left_mem_uIcc).1.1
  have hu := (h u right_mem_uIcc).1.1
  have th : Through s.i (shell 0 Sector.R \ s.dirty) t (x.atTime s t) u :=
    ht.through.mpr ⟨hu, fun r hr => ⟨(h r hr).1.2, (h r hr).clean hs⟩⟩
  obtain ⟨th', e⟩ := th.congr (fun z hz =>
    (Shell.notMem_dirty_imp.mp hz.2 (hz.1.2.trans (by norm_num [Sector.R]))).symm)
  exact ⟨th'.mono sdiff_subset, (congrArg Prod.fst e).trans (ht.ray_pos hu)⟩

variable [Sheet.BasinAPI]

lemma safe_future (h : ∀ u ≥ t, x.Safe s u) : s.sheet.defect t (x.atTime s t) = 0 := by
  have ht := (h _ le_rfl).1
  have hx : rad (x.atTime s t).1 ≤ Sector.R := by simpa [point, pos] using ht.2.2
  by_contra hn
  obtain ⟨T, hT, -, -, he⟩ := hs.arena_f.escape (s := t) hx ht.1.ne (by rwa [normed_eq ht.1.unit])
  obtain ⟨u, hu⟩ := exists_gt T
  refine he u hu (fake hs ?_).1
  rw [uIcc_of_le (hT.trans hu.le)]
  exact fun b hb => h b hb.1

lemma future (he : rad x.e.2 = 1)
    (h : ∀ t ≥ x.start, Through s.i (shell 0 Sector.R) x.start x.e t)
    (hn : s.sheet.defect x.start x.e ≠ 0) :
    ∃ᶠ t in atTop, x.NearCenter s t := by
  intro ns
  obtain ⟨t, ht⟩ := eventually_atTop.mp (ns.and (eventually_ge_atTop x.start))
  have g (u) (hu : t ≤ u) := h u (ht u hu).2
  have ha : x.Alive s t := (g t le_rfl).lives
  have hz := safe_future hs (x := x) (t := t) (fun u hu =>
    ⟨⟨(g u hu).lives, (g u hu).finish⟩, (ht u hu).1⟩)
  exact hn (by simpa only [init, normed_eq he] using ha.defect hs ha.init hz)

variable [Sheet.LabelAPI]

lemma safe_past (h : ∀ u ≤ t, x.Safe s u) :
    s.sheet.Approaches s.i t (x.atTime s t) ∧
    s.sheet.label s.i t (x.atTime s t) = s.sheet.label s.fi t (x.atTime s t) := by
  have ht := (h _ le_rfl).1
  have hx : rad (x.atTime s t).1 ≤ Sector.R := by simpa [point, pos] using ht.2.2
  refine (hs.arena_f.labeling.agree (hs.setting.labeling hs.gentle) ?_
    (hs.arena_f.approaches _ hx ht.1.ne) ?_).imp_right And.left
  · intro t y
    apply hs.eq_i
    · rw [Sheet.pt, sp_tx, hs.setting.valid.rad_phase]
      exact (hs.farm.rho_lt.trans (by norm_num)).le.trans (hs.front.band ..).1.le
    · rw [Sheet.pt, sp_tx, hs.setting.valid.rad_phase]
      exact (hs.front.band ..).2.le.trans (by norm_num)
  · intro u hu
    rw [(fake hs ?_).2]
    · exact Shell.notMem_dirty_imp.mp ((h u hu).clean hs)
        ((h u hu).1.2.2.trans (by norm_num [Sector.R]))
    · rw [uIcc_of_ge hu]
      exact fun b hb => h b hb.2

lemma past (he : rad x.e.2 = 1)
    (h : ∀ t ≤ x.start, Through s.i (shell 0 Sector.R) x.start x.e t)
    (hn : ¬s.sheet.Approaches s.i x.start x.e) :
    ∃ᶠ t in atBot, x.NearCenter s t := by
  intro ns
  obtain ⟨t, ht⟩ := eventually_atBot.mp (ns.and (eventually_le_atBot x.start))
  have g (u) (hu : u ≤ t) := h u (ht u hu).2
  have ha : x.Alive s t := (g t le_rfl).lives
  have hz := (safe_past hs (x := x) (t := t) (fun u hu =>
    ⟨⟨(g u hu).lives, (g u hu).finish⟩, (ht u hu).1⟩)).1
  have l := hz.approaches_pRay (ha.from_iff.mpr ha.init)
  rw [ha.at_pRay ha.init, init, normed_eq he] at l
  exact hn l

end

def echo (x : Shot) (q : ℝ) : Shot := ⟨x.start + q, x.e⟩

section
variable (x) {q : ℝ} (h : Chorus s q)
include h

lemma echo_alive (t : ℝ) : (x.echo q).Alive s (t+q) ↔ x.Alive s t := h.actual.lives ..

lemma echo_at (t : ℝ) : (x.echo q).atTime s (t+q) = x.atTime s t := h.actual.pRay ..

lemma echo_pos (t : ℝ) : (x.echo q).pos s (t+q) = x.pos s t :=
  congrArg Prod.fst (x.echo_at h t)

lemma echo_gap (t : ℝ) : (x.echo q).gap s (t+q) = x.gap s t := by
  rw [gap, point, x.echo_pos h, h.gap]; rfl

lemma echo_cross (t : ℝ) : (x.echo q).Cross s (t+q) ↔ x.Cross s t :=
  ⟨fun e => ⟨(x.echo_alive h t).mp e.alive, (x.echo_gap h t).symm.trans e.zero⟩,
   fun e => ⟨(x.echo_alive h t).mpr e.alive, (x.echo_gap h t).trans e.zero⟩⟩

end

lemma Alive.same {y : Shot} (h : x.Alive s t) (k : y.Alive s t)
    (e : x.atTime s t = y.atTime s t) (hu : x.Alive s u) :
    y.Alive s u ∧ x.atTime s u = y.atTime s u := by
  have h' := h.from_iff.mpr hu
  rw [e] at h'
  have k' := k.from_iff.mp h'
  exact ⟨k', by rw [← h.at_pRay hu, ← k.at_pRay k', e]⟩

end Shot

/-! ## Macroscopic comparisons -/

def BaseTime (D : Reel) (q : Hy ℝ) : Prop :=
  Ev (∃ n : ℤ, q = n * D.s.P)

section
variable {D : Reel} {q r : Hy ℝ}

lemma BaseTime.zero (D : Reel) : BaseTime D 0 :=
  .of_forall ⟨0, by simp⟩

lemma BaseTime.add (hq : BaseTime D q) (hr : BaseTime D r) : BaseTime D (q+r) := by
  filter_upwards [hq, hr] with i h k
  rcases h with ⟨m, h⟩; rcases k with ⟨n, k⟩
  exact ⟨m+n, by rw [h, k, Int.cast_add, add_mul]⟩

lemma BaseTime.mul (hq : BaseTime D q) (m : Hy ℤ) : BaseTime D (m * q) := by
  filter_upwards [hq] with i h
  rcases h with ⟨n, h⟩
  exact ⟨m*n, by rw [h, Int.cast_mul, mul_assoc]⟩

variable [SiteCore] [HeaderFace] (d : D.Base)
include d

lemma baseTime (t : Hy ℝ) : ∃ q : Hy ℝ, BaseTime D q ∧ ∃ a, Time q a t := by
  let q : Hy ℝ := ⌊t / D.s.P⌋ * D.s.P
  refine ⟨q, .of_forall ⟨_, rfl⟩, ?_⟩
  have hp := d.host.setting.periodic.pos
  have h : Ev (t-q ∈ Icc 0 D.s.P) :=
    .of_forall ⟨Int.sub_floor_div_mul_nonneg _ hp, (Int.sub_floor_div_mul_lt _ hp).le⟩
  exact (isCompact_Icc.exists_near h).imp fun _ h => h.2

end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (E → F)} {f₀ : E → F} {p : E} {x y : Hy E}
  (hf : TendsCAt 1 uf @f f₀ p)
  (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y)

include hf hx hy

lemma chord_lin : ‖f x - f y - fderiv ℝ f₀ p (x-y)‖ ≺₀ ‖x-y‖ := by
  intro ε hε
  simp only [abs_norm]
  exact (hf.isLittleO hy.tendsto hx.tendsto).bound hε

lemma lip : ‖f x - f y‖ ≲ ‖x-y‖ := by
  vgrow! [chord_lin hf hx hy]

lemma chord_map {v : E} {r : Hy ℝ} (h : ‖x-y - r • v‖ ≺₀ r) :
    ‖f x - f y - r • fderiv ℝ f₀ p v‖ ≺₀ r := by
  let L := fderiv ℝ f₀ p
  have e : Ev (f x - f y - r • L v =
      (f x - f y - L (x-y)) + L (x-y - r • v)) :=
    .of_forall (by intro; rw [map_sub L (_ - _), map_smul]; abel)
  change ‖f x - f y - r • L v‖ ≺₀ r
  vgrow! [h, chord_lin hf hx hy, e]

end

structure Sky [SiteCore] (D : Reel) (r : Hy ℝ) (s : Hy Shell) : Prop where
  base : D.Base
  header : Ev (Header D.φ r s)
  pan {q : Hy ℝ} : BaseTime D q → PanBase s.i q D.g vault
  height {q : Hy ℝ} : BaseTime D q →
    TendsCOn 1 uf (fun i => ((@s i).sheet.shift (@q i)).radGraph.r) D.s.sheet.radGraph.r
      {z | rad z.2 = 1}
  red {q t : Hy ℝ} {t₀ : ℝ} : BaseTime D q → Time q t₀ t →
    Near (𝓝 (D.s.red t₀)) (s.red t)

lemma near_tx {t : Hy ℝ} {x : Hy (V 3)} {t₀ : ℝ} {x₀ : V 3}
    (ht : Near (𝓝 t₀) t) (hx : Near (𝓝 x₀) x) : Near (𝓝 (tx t₀ x₀)) (tx t x) :=
  (ht.prodMk hx).map_nhds (f := fun z => tx z.1 z.2)
    (continuous_fst.tx continuous_snd).continuousAt

lemma near_rad {x : Hy (V 3)} {x₀ : V 3} (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (rad x₀)) (rad x) := hx.map_nhds continuous_rad.continuousAt

lemma near_cavity {x : Hy (V 3)} (hx : ‖x‖ ≺ 1) : Ev (rad x < 0.01) :=
  (near_rad (tiny_zero.mpr hx)).ev (eventually_lt_nhds (by norm_num))

namespace Sky

variable [SiteCore] {D : Reel} {r : Hy ℝ} {s : Hy Shell} (h : Sky D r s)
variable {q t u : Hy ℝ} (hq : BaseTime D q)
variable {t₀ : ℝ} {x y : Hy (V 3)} {x₀ : V 3}

omit [SiteCore] in
private lemma gap_translate (sh : Sheet) (q t : ℝ) (x : V 3) :
    (sh.shift q).gap (tx (t-q) x) = sh.gap (tx t x) := by
  rw [Sheet.gap, Sheet.gap, RadGraph.gap_tx, RadGraph.gap_tx]
  simp [Sheet.shift, Sheet.radGraph, Sheet.r]

include h hq

lemma tend_gap {z : V 4} (hz : sp z ≠ 0) :
    TendsCAt 1 uf (fun i => ((@s i).sheet.shift (@q i)).gap) D.s.sheet.gap z := by
  have h₁ := (RadGraph.cd_base hz).tendsCAt.andThen
    (h.height hq (RadGraph.base z) (rad_angle _))
  exact ((((contDiffAt_rad hz).comp z contDiffAt_id.sp).tendsCAt).prodMk h₁).andThen
    (contDiffAt_fst.sub contDiffAt_snd).tendsCAt

lemma gap (ht : Time q t₀ t) (hx : Near (𝓝 x₀) x) (hn : x₀ ≠ 0) :
    Near (𝓝 (D.s.sheet.gap (tx t₀ x₀))) (s.sheet.gap (tx t x)) := by
  have hn' : sp (tx t₀ x₀) ≠ 0 := by simpa
  exact ((h.tend_gap hq hn').near (near_tx ht hx)).congr (.of_forall (gap_translate ..))

lemma gap_chord (ht : Time q t₀ t) (hu : Time q t₀ u) (hx : Near (𝓝 x₀) x)
    (hy : Near (𝓝 x₀) y) (hn : x₀ ≠ 0)
    {v : V 3} (hv : ‖y - x - (u-t) • v‖ ≺₀ (u-t)) :
    ‖s.sheet.gap (tx u y) - s.sheet.gap (tx t x) -
      (u-t) • fderiv ℝ D.s.sheet.gap (tx t₀ x₀) (tx 1 v)‖ ≺₀ (u-t) := by
  have hn' : sp (tx t₀ x₀) ≠ 0 := by simpa
  have hd : ‖tx (u-q) y - tx (t-q) x - (u-t) • tx 1 v‖ ≺₀ (u-t) := by
    simpa only [← tx_sub, ← tx_smul, sub_sub_sub_cancel_right, mul_one, sub_self, norm_tx,
      norm_zero, max_eq_right (norm_nonneg _)] using hv
  simpa only [gap_translate] using
    chord_map (h.tend_gap hq hn') (near_tx hu hy) (near_tx ht hx) hd

lemma gap_nonpos [HeaderFace] (ht : Time q t₀ t) (hx : Near (𝓝 x₀) x)
    (hg : Ev (s.sheet.gap (tx t x) ≤ 0)) : D.s.sheet.gap (tx t₀ x₀) ≤ 0 := by
  rcases eq_or_ne x₀ 0 with rfl | hn
  · exact (vertex h.base.host t₀).gap.le
  · exact (h.gap hq ht hx hn).le (.const _) hg

lemma gap_zero [HeaderFace] (ht : Time q t₀ t) (hx : Near (𝓝 x₀) x)
    (hg : Ev (s.sheet.gap (tx t x) = 0)) : D.s.sheet.gap (tx t₀ x₀) = 0 := by
  rcases eq_or_ne x₀ 0 with rfl | hn
  · exfalso
    obtain ⟨i, hr, hs, he⟩ := ((near_cavity (tiny_zero.mp hx)).and (h.header.and hg)).exists
    rw [Sheet.gap, RadGraph.gap_tx] at he
    exact (hr.trans ((show (0.01 : ℝ) < 0.0995 by norm_num).trans (hs.front.band ..).1)).ne
      (sub_eq_zero.mp he)
  · exact ((h.gap hq ht hx hn).congr hg).unique (.const _)

omit hq

lemma exists_limit [HeaderFace] {z : Hy Shot} (ht : Ev (z.In s t)) :
    ∃ e : Phase, Near (𝓝 e) (z.atTime s t) ∧ rad e.1 ≤ 0.104 ∧ rad e.2 = 1 := by
  have hev : Ev (z.atTime s t ∈ {x : V 3 | rad x ≤ 0.104} ×ˢ {p : V 3 | rad p = 1}) := by
    filter_upwards [ht, h.header] with i ht hs
    exact ⟨by simpa [Shot.point, Shot.pos] using (inside_band hs.front.band ht.le).le,
      ht.alive.unit⟩
  obtain ⟨e, he, hn⟩ := ((isCompact_rad_le _).prod (isCompact_rad_eq _)).exists_near hev
  exact ⟨e, hn, he⟩

lemma speed_bound [HeaderFace] {z : Hy Shot} (ht : Ev (z.In s t)) :
    ‖z.v s t‖ ≲ 1 := by
  obtain ⟨e, he, hx, hp⟩ := h.exists_limit ht
  obtain ⟨q, hq, b, hb⟩ := baseTime h.base t
  refine finite ((h.pan hq).speed hb he ?_ ?_)
  · simp only [vault, mem_ofPred, sp_tx]
    exact hx.trans_lt (by norm_num)
  · exact rad_pos_iff.mp (hp.symm ▸ one_pos)

variable [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]

lemma move {z : Hy Shot} (ht : Ev (z.In s t)) (hu : Ev (z.In s u)) :
    ‖z.pos s u - z.pos s t‖ ≲ u-t := by
  obtain ⟨C, hc, he⟩ := uniformizeBound (fun t => z.In s t) (fun t => ‖z.v s t‖) (fun _ => 1)
    (fun _ ht => h.speed_bound ht)
  refine ⟨C, hc, ?_⟩
  filter_upwards [ht, hu, he, h.header] with i ht hu he hs
  have l (r) (hr : r ∈ uIcc t u) : z.In s r := by
    rcases mem_uIcc.mp hr with h|h
    · exact hu.past hs h.2
    · exact ht.past hs h.2
  rw [abs_norm]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (l r hr).alive.deriv.differentiableAt) ?_ (convex_Icc _ _) left_mem_uIcc right_mem_uIcc
  intro r hr
  rw [(l r hr).alive.deriv.deriv]
  simpa using he r (l r hr)

end Sky

lemma Time.le {t u q : Hy ℝ} {t₀ u₀ : ℝ} (ht : Time q t₀ t) (hu : Time q u₀ u)
    (he : Ev (t ≤ u)) : t₀ ≤ u₀ :=
  Near.le ht hu (he.mono fun h => sub_le_sub_right h _)

lemma Time.after {t u q : Hy ℝ} {t₀ : ℝ} (ht : Time q t₀ t) (hu : u - t ≲ 1) :
    ∃ u₀, Time q u₀ u := by
  obtain ⟨b, hb⟩ := limit_real hu
  refine ⟨b+t₀, ?_⟩
  simpa [Time, ← add_sub_assoc] using hb.add ht

lemma Time.lift {t u q : Hy ℝ} {t₀ u₀ a : ℝ}
    (ht : Time q t₀ t) (hu : Time q u₀ u) (ha : a ∈ uIcc t₀ u₀) :
    ∃ v : Hy ℝ, Time q a v ∧ Ev (v ∈ uIcc t u) := by
  rcases eq_or_ne a t₀ with rfl|ha'
  · exact ⟨t, ht, .of_forall left_mem_uIcc⟩
  rcases eq_or_ne a u₀ with rfl|ha''
  · exact ⟨u, hu, .of_forall right_mem_uIcc⟩
  have hv := Time.center q a
  refine ⟨_, hv, ?_⟩
  rcases mem_uIcc.mp ha with h|h
  · filter_upwards [ht.lt hv (h.1.lt_of_ne ha'.symm), hv.lt hu (h.2.lt_of_ne ha'')] with _ x y
    exact mem_uIcc.mpr (.inl ⟨x.le, y.le⟩)
  · filter_upwards [hu.lt hv (h.1.lt_of_ne ha''.symm), hv.lt ht (h.2.lt_of_ne ha')] with _ x y
    exact mem_uIcc.mpr (.inr ⟨x.le, y.le⟩)

/-! ## Good stretches

For ray arcs inside the horizon that behave, on finite elapsed times, as
if the ray comparison holds. -/

/-- Shadow an instant of a shot by phase `e` on slice `a`. -/
structure At (z : Hy Shot) (s : Hy Shell) (t q : Hy ℝ) (a : ℝ) (e : Phase) : Prop where
  time : Time q a t
  state : Near (𝓝 e) (z.atTime s t)

lemma At.pos {z : Hy Shot} {s : Hy Shell} {t q : Hy ℝ} {a : ℝ} {e : Phase}
    (ht : At z s t q a e) : Near (𝓝 e.1) (z.pos s t) := ht.state.fst

/-- Ray comparison in both directions throughout a segment. -/
structure Stretch (D : Reel) (z : Hy Shot) (s : Hy Shell) (t u : Hy ℝ) : Prop where
  inside : Ev (∀ v ∈ uIcc t u, z.In s v)
  localRay {v w q : Hy ℝ} {a b : ℝ} {e : Phase} :
    Ev (v ∈ uIcc t u) → Ev (w ∈ uIcc t u) →
    BaseTime D q → At z s v q a e → Time q b w → Through D.g vault a e b →
    Near (𝓝 (pRay D.g a e b)) (z.atTime s w)

section

variable {D : Reel} {z : Hy Shot} {s : Hy Shell} {t u v w q : Hy ℝ} {a b : ℝ} {e : Phase}

lemma At.unit (ht : At z s t q a e) (hl : Ev (z.Alive s t)) :
    rad e.2 = 1 :=
  ((near_rad ht.state.snd).congr (hl.mono (fun h => h.unit))).unique (.const _)

namespace Stretch

variable (k : Stretch D z s t u)
include k

lemma sub (hv : Ev (v ∈ uIcc t u)) (hw : Ev (w ∈ uIcc t u)) :
    Stretch D z s v w := by
  have h : Ev (uIcc v w ⊆ uIcc t u) := (hv.and hw).mono fun ⟨x, y⟩ => uIcc_subset_uIcc x y
  have g {x : Hy ℝ} (hx : Ev (x ∈ uIcc v w)) : Ev (x ∈ uIcc t u) :=
    (h.and hx).mono fun ⟨f, a⟩ => f a
  constructor
  · filter_upwards [h, k.inside] with i h hi using fun x hx => hi x (h hx)
  · exact fun hv hw => k.localRay (g hv) (g hw)

lemma symm : Stretch D z s u t :=
  k.sub (.of_forall right_mem_uIcc) (.of_forall left_mem_uIcc)

lemma left : Ev (z.In s t) :=
  k.inside.mono fun h => h _ left_mem_uIcc

lemma right : Ev (z.In s u) := k.symm.left

lemma unit (ht : At z s t q a e) : rad e.2 = 1 :=
  ht.unit (k.left.mono (fun h => h.alive))

lemma ne (ht : At z s t q a e) : e.2 ≠ 0 :=
  rad_pos_iff.mp ((k.unit ht).symm ▸ one_pos)

variable [SiteCore] [HeaderFace] {r : Hy ℝ} (h : Sky D r s)
include h

lemma anchor : ∃ (q : Hy ℝ) (a : ℝ) (e : Phase), BaseTime D q ∧ At z s t q a e := by
  obtain ⟨e, he, -⟩ := h.exists_limit k.left
  obtain ⟨q, hq, a, ha⟩ := baseTime h.base t
  exact ⟨_, _, _, hq, ha, he⟩

variable (hq : BaseTime D q) (ht : At z s t q a e)
include hq ht

lemma gap : D.s.sheet.gap (tx a e.1) ≤ 0 :=
  h.gap_nonpos hq ht.time ht.pos (k.left.mono fun h => h.le)

lemma start : tx a e.1 ∈ vault :=
  inside_vault h.base.host.front.band (k.gap h hq ht)

lemma through (hu : Time q b u) : Through D.g vault a e b := by
  apply vault_trap h.base.host.front.setting_f h.base.host.front.band
    (k.gap h hq ht) (k.ne ht)
  intro c hc l
  obtain ⟨v, hv, hc'⟩ := ht.time.lift hu hc
  have kt := k.localRay (.of_forall left_mem_uIcc) hc' hq ht hv l
  apply h.gap_nonpos hq hv kt.fst
  filter_upwards [k.inside, hc'] with i k hc using (k _ hc).le

lemma follow (hu : Time q b u) : At z s u q b (pRay D.g a e b) :=
  ⟨hu, k.localRay (.of_forall left_mem_uIcc) (.of_forall right_mem_uIcc)
    hq ht hu (k.through h hq ht hu)⟩

lemma vel : Near (𝓝 (speed D.g a e)) (z.v s t) :=
  (h.pan hq).speed ht.time ht.state (k.start h hq ht) (k.ne ht)

lemma same (hu : Time q a u) : At z s u q a e := by
  simpa only [pRay_self, normed_eq (k.unit ht)] using k.follow h hq ht hu

lemma chord (hu : Time q a u) :
    ‖z.pos s u - z.pos s t - (u-t) • speed D.g a e‖ ≺₀ (u-t) := by
  apply Gates.chord (z.pos s)
  intro v hv
  have k' := k.sub (.of_forall left_mem_uIcc) hv
  exact ⟨_, k'.right.mono (fun h => h.alive.deriv),
    k'.symm.vel h hq (k'.same h hq ht (ht.time.between hu hv))⟩

variable [Sheet.BasinAPI]

lemma finite_after (hle : Ev (t ≤ u)) (hg : D.s.sheet.gap (tx a e.1) < 0) : u-t ≲ 1 := by
  by_contra hn
  have hl (b : ℝ) (hb : a < b) : Through D.g (shell 0 Sector.R) a e b := by
    have hv := Time.center q b
    have m : Ev (b + q ∈ uIcc t u) := by
      have hm : Ev (b + q ≤ u) := by
        by_contra! h'
        apply hn
        have he : Ev (u-t ≤ (b+q)-t) := (ev_not.mpr h').mono fun e => by gcongr; exact (not_le.mp e).le
        vgrow [hle, finite (hv.sub ht.time), he]
      exact ((ht.time.lt hv hb).and hm).mono fun ⟨ht, hu⟩ => mem_uIcc.mpr (.inl ⟨ht.le, hu⟩)
    exact ((k.sub (.of_forall left_mem_uIcc) m).through h hq ht hv).mono vault_sub
  have hx : rad e.1 ≤ Sector.R := by simpa using (vault_sub (k.start h hq ht)).2
  have hm : D.s.sheet.defect a (normed e) ≠ 0 := by
    rw [normed_eq (k.unit ht)]
    intro he
    apply hg.ne
    rw [Sheet.gap, RadGraph.gap_tx]
    exact congrArg Prod.fst he
  obtain ⟨T, hT, -, -, hℓ⟩ := h.base.host.arena_f.escape hx (k.ne ht) hm
  obtain ⟨b, hb⟩ := exists_gt T
  exact hℓ _ hb (hl _ (hT.trans_lt hb))

omit hq ht

lemma finite (hle : Ev (t ≤ u)) (hx : Ev (z.NearCenter s t)) : u-t ≲ 1 := by
  obtain ⟨q, a, e, hq, ht⟩ := k.anchor h
  refine k.finite_after h hq ht hle ?_
  have hz := (near_rad ht.pos).le (.const 0.01) (hx.mono fun e => e.2.le)
  rw [Sheet.gap, RadGraph.gap_tx]
  exact sub_neg.mpr ((hz.trans_lt (by norm_num)).trans (h.base.host.front.band ..).1)

private lemma short (hle : Ev (t ≤ u))
    (ht : ‖z.pos s t‖ ≺ 1) (hu : ‖z.pos s u‖ ≺ 1) :
    u-t ≺ 1 ∧ u-t ≐ ‖z.pos s u - z.pos s t‖ := by
  obtain ⟨q, a, ⟨x, p⟩, hq, ha⟩ := k.anchor h
  have hx := ha.pos.unique (tiny_zero.mpr ht)
  dsimp at hx
  subst x
  have hb := k.finite h hle
    ((k.left.mono fun h => h.alive).and (near_cavity ht))
  obtain ⟨b, hb'⟩ := ha.time.after hb
  have hv := vertex h.base.host a
  have e : b = a := by
    by_contra hn
    have hz := (k.follow h hq ha hb').pos.unique (tiny_zero.mpr hu)
    have hns := hv.no_self p (k.unit ha) b hn
    rw [sp_tx] at hns
    exact hns ((k.through h hq ha hb').mono vault_sub) hz
  subst b
  refine ⟨?_, (displacement (k.chord h hq ha hb') ?_).symm⟩
  · simpa using tiny_real.mp (hb'.sub ha.time)
  · exact vel_nonzero (vault_reg h.base.host (k.start h hq ha)).sliced hv.time (k.ne ha)

/-- Cavity no-return, and velocity-scale lower bound there. -/
lemma cavity (ht : ‖z.pos s t‖ ≺ 1) (hu : ‖z.pos s u‖ ≺ 1) :
    u-t ≺ 1 ∧ u-t ≐ ‖z.pos s u - z.pos s t‖ := by
  by_cases hle : Ev (t ≤ u)
  · exact k.short h hle ht hu
  · obtain ⟨h₁, h₂⟩ := k.symm.short h
      ((ev_not.mpr hle).mono fun e => (not_le.mp e).le) hu ht

    have he : Ev (‖z.pos s u - z.pos s t‖ = ‖z.pos s t - z.pos s u‖) := .of_forall (norm_sub_rev ..)
    have hx : Ev (u-t = -(t-u)) := .of_forall (by intro; rw [neg_sub])
    constructor <;> ugrow [h₁, h₂, he, hx]

end Stretch
end

/-! ## Late-age test

An approach tangent to the sheet, heading for red but with
radial gap strictly smaller than distance to red.
-/

structure Faint (s : Hy Shell) (t : Hy ℝ) (x : Hy (V 3)) : Prop where
  close : ‖x - (s.red t).1‖ ≺ 1
  tangent : s.sheet.gap (tx t x) ≺ ‖x - (s.red t).1‖

namespace Sky

variable [SiteCore] [HeaderFace]
    {D : Reel} {z : Hy Shot} {s : Hy Shell} {r t u q : Hy ℝ} (h : Sky D r s)
include h

omit [HeaderFace] in
lemma faint_pos {x : Hy (V 3)} {a : ℝ} (hq : BaseTime D q)
    (ht : Time q a t) (hf : Faint s t x) :
    Near (𝓝 (D.s.red a).1) x := also (h.red hq ht).fst hf.close

lemma faint_large {x : Hy (V 3)} (hf : Faint s t x) : ¬‖x‖ ≺ 1 := by
  intro he
  obtain ⟨q, hq, a, ha⟩ := baseTime h.base t
  exact red_ne h.base.host a ((h.faint_pos hq ha hf).unique (tiny_zero.mpr he))

variable [Lor.PathCalc] [Sheet.BasinAPI]

lemma move_red : ‖(s.red u).1 - (s.red t).1‖ ≲ u-t := by
  let z : Hy Shot := ⟨0, s.red 0⟩
  have g (v : Hy ℝ) : Ev (z.In s v ∧ z.pos s v = (s.red v).1) := by
    filter_upwards [h.header] with i hs
    have he : z.pos s v = (s.red v).1 := congrArg Prod.fst (hs.pRay_red 0 v)
    refine ⟨⟨hs.lives_red 0 v, ?_⟩, he⟩
    rw [Shot.gap, Shot.point, he]
    exact (red_gap hs v).le
  refine (h.move ((g t).mono And.left) ((g u).mono And.left)).congr ?_ (.of_forall rfl)
  filter_upwards [g t, g u] with i ht hu
  rw [ht.2, hu.2]

lemma write_faint (k : Stretch D z s t u) (hq : BaseTime D q)
    {p : V 3} (hp : Line D.s D.w D.wr.1 p)
    (ht : At z s t q D.w (D.wr.1, p))
    (he : Ev (z.pos s t = (s.red t).1))
    (hu : u-t ≲ 1) :
    ¬ Faint s u (z.pos s u) := by
  intro hf
  obtain ⟨b, hb⟩ := ht.time.after hu
  let x : Shot := ⟨D.w, D.wr.1, p⟩
  have hx : x.Alive D.s 0 := by
    rw [Shot.Alive, h.base.clean]; exact hp.through.lives
  have hxg : x.gap D.s 0 ≠ 0 := by
    have : x.pos D.s 0 = 0 := by
      rw [Shot.pos, Shot.atTime, h.base.clean, pRay_fst]
      exact hp.to_center
    rw [Shot.gap, Shot.point, this]
    exact (vertex h.base.host 0).gap.ne
  have e₁ : x.Cross D.s D.w := by
    refine ⟨hx.init, ?_⟩
    rw [Shot.gap, Shot.point, show D.w = x.start from rfl, x.init_pos]
    exact red_gap h.base.host D.w
  have e₂ : x.Cross D.s b := by
    have : x.pos D.s b = (D.s.red b).1 := by
      rw [Shot.pos, Shot.atTime, h.base.clean]
      exact (k.follow h hq ht hb).pos.unique (h.faint_pos hq hb hf)
    constructor
    · rw [Shot.Alive, h.base.clean]
      exact (k.through h hq ht hb).lives
    · rw [Shot.gap, Shot.point, this]
      exact red_gap h.base.host b
  have := e₁.unique h.base.host e₂ hx hxg
  subst b
  have hd : fderiv ℝ D.s.sheet.gap (tx D.w D.wr.1) (tx 1 (speed D.g D.w (D.wr.1, p))) ≠ 0 := by
    have hd := e₁.deriv h.base.host hx hxg
    rw [(e₁.has_deriv h.base.host).deriv, Shot.point, Shot.v,
      show D.w = x.start from rfl, x.init_pos, x.init, speed_normed, h.base.clean] at hd
    exact hd
  have eq : Ev (s.sheet.gap (tx t (z.pos s t)) = 0) := by
    filter_upwards [he, h.header] with i hp hs
    rw [hp]
    exact red_gap hs t
  have hr := displacement
    (h.gap_chord hq ht.time hb ht.pos (k.same h hq ht hb).pos
      (red_ne h.base.host _) (k.chord h hq ht hb)) hd
  have hx' : ‖z.pos s u - (s.red u).1‖ ≲ u - t := by
    have ee : Ev (z.pos s u - (s.red u).1 =
        (z.pos s u-z.pos s t) - ((s.red u).1-(s.red t).1)) :=
      he.mono fun e => by rw [e, sub_sub_sub_cancel_right]
    vgrow [ee, h.move k.left k.right, h.move_red (t := t) (u := u)]
  exact hf.tangent (by ugrow [hr, eq, hx'])

end Sky

/-! ## Comparing logic rays -/

section
variable [SiteCore] [HeaderFace]
    {D : Reel} {z z' : Hy Shot} {s : Hy Shell} {r t u q : Hy ℝ}
    (k : Stretch D z s t u) (h : Sky D r s) (hq : BaseTime D q)
    {p p' : V 3} (ht : At z s t q 0 (0, p))
include k h hq ht

lemma Stretch.logic_cone {b d : ℝ} (hb : Time q b u) (hd : 0 ≤ d*b) :
    Incidence D.g Sector.R d (tx 0 0) p (tx b (ray D.g 0 (0, p) b).1) := by
  refine ⟨k.unit ht, by simpa, ?_, ?_⟩
  · simpa using (k.through h hq ht hb).mono vault_sub
  · simp

variable [Sheet.ArenaAPI]

lemma Stretch.logic_separate (k' : Stretch D z' s t u)
    (ht' : At z' s t q 0 (0, p')) (hn : dir p ≠ dir p')
    (he : Ev (z.pos s t = z'.pos s t))
    (hu : u-t ≲ 1) (hx : Ev (z.pos s u = z'.pos s u)) :
    Ev (u = t) := by
  obtain ⟨b, hb⟩ := ht.time.after hu
  have e : (ray D.g 0 (0, p) b).1 = (ray D.g 0 (0, p') b).1 :=
    ((k.follow h hq ht hb).pos.congr hx).unique (k'.follow h hq ht' hb).pos
  have eb : b = 0 := by
    by_contra hb'
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 ≤ d*b := by
      rcases le_total 0 b with h|h
      · exact ⟨1, .inl rfl, by simpa⟩
      · exact ⟨-1, .inr rfl, by simpa⟩
    have hr : D.s.sheet.Rail D.g Sector.R (sp (tx 0 0)) := by simpa using rail h.base.host
    have h₁ := k.logic_cone h hq ht hb hd'
    have h₂ := k'.logic_cone h hq ht' hb hd'
    rw [e] at h₁
    have hz : tx b (ray D.g 0 (0, p') b).1 ≠ tx 0 0 := fun hz => hb' (congrFun hz 0)
    have ha := h.base.host.arena_f
    exact hn (congrArg dir ((ha.aim_eq hd hr h₁ hz).symm.trans (ha.aim_eq hd hr h₂ hz)))
  subst b
  by_contra hx'
  have hm : Ev (u-t ≠ 0) := (ev_not.mpr hx').mono fun e => sub_ne_zero.mpr e
  have hv := (slope ((k.chord h hq ht hb).strict hm))
  have hv' := (slope ((k'.chord h hq ht' hb).strict hm))
  have he' : speed D.g 0 (0, p) = speed D.g 0 (0, p') :=
    (hv.congr ((hx.and he).mono fun ⟨a, b⟩ => by rw [a, b])).unique hv'
  have hg := (vault_reg h.base.host (k.start h hq ht)).sliced
  exact hn ((vel_eq_iff hg (k.ne ht) (k'.ne ht')).mp he')

omit [Sheet.ArenaAPI] in
lemma Stretch.logic_off_red [Lor.PathCalc] [Sheet.BasinAPI]
    (hp : Oblique p) (hu : u-t ≲ 1) :
    ¬ ‖z.pos s u - (s.red u).1‖ ≺ 1 := by
  intro he
  obtain ⟨b, hb⟩ := ht.time.after hu
  have e : (ray D.g 0 (0, p) b).1 = (D.s.red b).1 :=
    (k.follow h hq ht hb).pos.unique (also (h.red hq hb).fst he)
  have hgap : D.s.sheet.gap (tx b (ray D.g 0 (0, p) b).1) = 0 := by
    rw [e]; exact red_gap h.base.host _
  have hb' : 0 ≤ 1*b := by
    rw [one_mul]
    have l := (k.through h hq ht hb).lives
    apply le_of_not_gt
    intro hb
    have h₁ := past_barrier h.base.host.front.setting_f l (l.sub left_mem_uIcc) hb.le
    exact (h₁.1 (by rw [ray_self]; exact (vertex h.base.host 0).gap)).ne hgap
  have hoff := hp.outgoing h.base.host (z := tx 0 0)
    (by simpa using h.base.host.farm.rho_pos.le)
  have hcone := k.logic_cone h hq ht hb hb'
  have pe : dir p = p := by
    rw [dir, show rad p = 1 from k.unit ht, inv_one, one_smul]
  exact (hoff (by rw [pe]; exact hcone) hgap).1 (by rw [sp_tx, e]; exact red_angle h.base.host b)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
