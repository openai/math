module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates.Preface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates

/-!
# Encounters

After strong placement (Nc): follow any shot, recording encounters at
vertex times. These are combinatorial events defined through a small
position tolerance (we will record directions too, in identifying
legs). We show

* spacing;
* a comparison on stretches without encounters, using the model
  metric;
* exact itinerary on successive encounters;
* playing a short step (with good control) conversely implies encounters.

Throughout, we need such comparisons only inside the horizon. In
particular one can detect a clear stretch after trimming thin buffers
at both ends; a ray can then be tracked through the buffers by the very
short-time direction estimate.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal proofs in a fixed setup with many APIs. Not all pieces need them all.

set_option linter.unusedSectionVars false
@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates
open Set Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Hb (Arm)
open scoped Topology Matrix.Norms.Elementwise
sb_fix_matrix

/-- Behind-the-scenes data from the construction. -/
structure Settle where
  R : ℝ
  g : Met
  m : Wick
  f : Prelude
  slots : Slots

/-- Encounter tolerance. -/
def buffer (τ : Tune) : ℝ := τ.r / τ.b ^ 92000000

/-- Offset at a vertex slice. -/
def offset (p : Player) (s : Shell) (z : Shot) (k : Tick) :=
  z.pos s (p.stamp k) - sp (p.z k)

structure Visit (τ : Tune) (p : Player) (s : Shell) (z : Shot) (k : Tick) : Prop where
  spot : τ.Spot k
  inside : z.In s (p.stamp k)
  gap : ‖offset p s z k‖ ≤ buffer τ

def diary (τ : Tune) (p : Player) (s : Shell) (z : Shot) : Trace := ⟨Visit τ p s z, p.stamp⟩

def Clear (τ : Tune) (p : Player) (s : Shell) (z : Shot) (t u : ℝ) : Prop :=
  ∀ k, Visit τ p s z k → p.stamp k ∉ uIoo t u

lemma vault_inner : vault ⊆ Player.inner :=
  fun _ hx => (show _ < (0.110 : ℝ) from hx).trans (by norm_num)

section
variable [SiteCore]

/-- A play and its background. -/
structure Scene (D : Reel) (τ : Hy Tune) (p : Hy Player) (s : Hy Shell)
    (B : Hy Settle) : Prop extends Timing D τ where
  period : Ev (s.P = τ.P)
  sky : Sky D B.R s
  valid : Ev (p.Valid τ s.i)
  style_play : Player.Style p τ D.M s.i
  booth : Booth p.toDrum B.m τ D.w B.f B.g B.slots
  monitor : Monitor D B.g (pin τ)
  live : Live p B.m τ B.g s.i
  ward : Ward p τ B.g s.i

lemma Clear.sub {τ p s z t u} (c : Clear τ p s z t u) {v w : ℝ}
    (hv : v ∈ uIcc t u) (hw : w ∈ uIcc t u) : Clear τ p s z v w :=
  fun _ hk he => c _ hk
    ⟨(le_min hv.1 hw.1).trans_lt he.1, he.2.trans_le (max_le hv.2 hw.2)⟩

lemma Clear.iff_trace {τ p s z} {t u : ℝ} (le : t ≤ u) :
    Clear τ p s z t u ↔ (diary τ p s z).Clear t u := by simp [Clear, Trace.Clear, le, diary]

variable {D : Reel} {τ : Hy Tune} {p : Hy Player} {s : Hy Shell} {B : Hy Settle}
variable {t u v w : Hy ℝ} {z : Hy Shot} {k l : Hy Tick}

namespace Tempo

variable (h : Tempo τ)
include h

lemma bp : Ev (0 < buffer τ) := by unfold buffer; ugrow [h.r_pos, h.b_pos]
lemma thin : buffer τ ≺ τ.b ^ 900000 := by unfold buffer; ugrow [h.width, h.b, h.b_pos]

lemma thinρ : buffer τ ≺ τ.ρ := by ugrow [h.thin, h.b₁, h.eu, h.eρ]

end Tempo

namespace Scene

variable [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]
variable (h : Scene D τ p s B)
include h

lemma header : Ev (Header D.φ B.R s) := h.sky.header

lemma past (ht : Ev (z.In s t)) (hu : Ev (u ≤ t)) : Ev (z.In s u) := by
  filter_upwards [h.header, ht, hu] with i a b c using b.past a c

lemma arc (ht : Ev (z.In s t)) (hu : Ev (z.In s u)) :
    Ev (Through s.i Player.inner t (z.atTime s t) u) := by
  filter_upwards [h.header, ht, hu] with i a b c using (b.through a c).mono vault_inner

lemma inside (ht : Ev (z.Alive s t)) (hx : ‖z.pos s t‖ ≺ 1) : Ev (z.In s t) := by
  filter_upwards [h.header, ht, near_cavity hx] with i hd ht hr using
    ⟨ht, (Shot.small hd (hr.trans (by norm_num))).le⟩

/-! ### Visit estimates -/

lemma loc (hk : Ev (τ.Spot k)) : ‖sp (p.z k)‖ ≲ τ.ρ :=
  h.booth.setting.location (hk.mono fun s => s.1)

lemma offset_visit (hk : Ev (Visit τ p s z k)) :
    ‖z.pos s (p.stamp k) - sp (p.z k)‖ ≲ buffer τ := by
  have e := hk.mono fun k => k.gap
  unfold offset at e
  vgrow [e]

lemma near_visit (hk : Ev (Visit τ p s z k)) :
    ‖z.pos s (p.stamp k)‖ ≲ τ.ρ := by
  vgrow! [h.offset_visit hk, h.thinρ, h.loc (hk.mono fun k => k.spot)]

lemma visit (hk : Ev (τ.Spot k)) (ht : Ev (z.Alive s (p.stamp k)))
    (he : Ev (‖offset p s z k‖ ≤ buffer τ)) : Ev (Visit τ p s z k) := by
  unfold offset at he
  have i := h.inside ht (by vgrow! [he, h.thinρ, h.ρ, h.loc hk])
  filter_upwards [hk, i, he] with a b c d using ⟨b, c, d⟩

omit h in
lemma spot_dist (p : Player) (k : Tick) (t : ℝ) (x : V 3) :
    dist (tx t x) (p.z k) = max |t - p.stamp k| ‖x - sp (p.z k)‖ := by
  conv_lhs => enter [2]; rw [← tx_sp (p.z k)]
  rw [dist_eq_norm, ← tx_sub, norm_tx]; rfl

lemma spacing (hk : Ev (Visit τ p s z k)) (hl : Ev (Visit τ p s z l))
    (hn : Ev (k ≠ l)) : Ev (τ.b ^ 401 ≤ |p.stamp l - p.stamp k|) := by
  have d : Ev (τ.b ^ 400 ≤ max |p.stamp l - p.stamp k| ‖sp (p.z l) - sp (p.z k)‖) := by
    filter_upwards [h.booth.positions, hk, hl, hn] with i ps k' l' n
    rw [← spot_dist, Drum.stamp, tx_sp]
    exact ps.sep l'.spot.1 k'.spot.corner.post (by rw [l'.spot.fixed, k'.spot.fixed]; exact n.symm)
  by_contra nh
  have e : p.stamp l - p.stamp k ≺ τ.b ^ 400 := by ugrow [ev_not.mpr nh, h.b, h.b_pos]
  have x := h.sky.move (hk.mono fun k => k.inside) (hl.mono fun k => k.inside)
  have y : ‖sp (p.z l) - sp (p.z k)‖ ≺ τ.b ^ 400 := by
    conv_lhs =>
      enter [i, 1]
      rw [← sub_sub_sub_cancel_left _ _ (z.pos s (p.stamp k))]
      enter [2]
      rw [← sub_sub_sub_cancel_left _ _ (z.pos s (p.stamp l))]
    vgrow [h.offset_visit hk, h.offset_visit hl, h.thin, h.b, x, e]
  have d' := d.mono fun k => k.trans (max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  apply nh; vgrow [y, d', e, h.b_pos]

/-! ### Trimming buffers -/

lemma span_in (ht : Ev (z.In s t)) (hu : Ev (z.In s u)) :
    Ev (∀ v ∈ uIcc t u, z.In s v) := by
  filter_upwards [ht, hu, h.header] with i ht hu hd v hv
  rcases mem_uIcc.mp hv with a|a
  · exact hu.past hd a.2
  · exact ht.past hd a.2

def pad (τ : Tune) (t u : ℝ) : Set ℝ :=
  Icc (min t u + buffer τ) (max t u - buffer τ)

omit h in
private lemma pad_reach {τ : Tune} {t u v w : ℝ}
    (hv : v ∈ pad τ t u) (hw : |v-w| < buffer τ) : w ∈ uIoo t u :=
  ⟨by linarith only [hv.1, (abs_lt.mp hw).2],
    by linarith only [hv.2, (abs_lt.mp hw).1]⟩

private lemma trim (hg : buffer τ ≺ u - t) :
    ∃ v : Hy ℝ, Ev (v ∈ pad τ t u) ∧ v-t ≲ buffer τ := by
  have e : Ev (∃ v ∈ pad τ t u, |v-t| ≤ buffer τ) := by
    have hx : Ev (2 * buffer τ ≤ |u-t|) := by ugrow [hg]
    filter_upwards [hx, h.bp] with i hx bp
    unfold pad; rcases le_total t u with ht|ht
    · rw [min_eq_left ht, max_eq_right ht]
      rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hx
      exact ⟨_, ⟨le_rfl, by linarith only [hx]⟩, by simp [abs_of_pos bp]⟩
    · rw [min_eq_right ht, max_eq_left ht]
      rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hx
      exact ⟨_, ⟨by linarith only [hx], le_rfl⟩, by simp [abs_of_pos bp]⟩
  obtain ⟨v, he⟩ := ev_exists.mp e
  obtain ⟨hv, hd⟩ := ev_and.mp he
  exact ⟨v, hv, by ugrow [hd]⟩

lemma trimmed (hg : buffer τ ≺ u - t) :
    ∃ v w : Hy ℝ, Ev (v ∈ pad τ t u) ∧ Ev (w ∈ pad τ t u) ∧
      v-t ≲ buffer τ ∧ w-u ≲ buffer τ := by
  obtain ⟨v, vp, dv⟩ := h.trim hg
  obtain ⟨w, wp, dw⟩ := h.trim (show buffer τ ≺ t-u by
    conv_rhs => enter [i]; rw [← neg_sub]
    ugrow [hg])
  exact ⟨v, w, vp, wp.mono fun a => by rw [pad, min_comm, max_comm]; exact a, dv, dw⟩

section
variable (ht : Ev (z.In s t)) (hu : Ev (z.In s u)) (hc : Ev (Clear τ p s z t u))
include ht hu

lemma pad_in (hv : Ev (v ∈ pad τ t u)) : Ev (z.In s v) := by
  filter_upwards [h.span_in ht hu, hv, h.bp] with i a b bp
  exact a _ (Ioo_subset_Icc_self (pad_reach b (by simpa)))

include hc

private lemma pad_far (hv : Ev (v ∈ pad τ t u)) (hk : Ev (τ.Spot k)) :
    Ev (τ.r / τ.b ^ 91000000 ≤ dist (z.point s v) (p.z k)) := by
  by_contra hn
  have e := ev_not.mpr hn
  simp only [Shot.point, spot_dist, not_le, max_lt_iff] at e
  obtain ⟨dt, dx⟩ := ev_and.mp e
  have thin : τ.r / τ.b ^ 91000000 ≺ buffer τ := by
    unfold buffer; ugrow [h.r_pos, h.b_pos, h.b]
  have mem : Ev (p.stamp k ∈ uIoo t u) := by
    have z : Ev (|v-p.stamp k| < buffer τ) := by ugrow [dt, thin, h.bp]
    exact (hv.and z).mono fun p => pad_reach p.1 p.2
  have si : Ev (z.In s (p.stamp k)) := by
    filter_upwards [mem, h.span_in ht hu] with i m a using a _ (Ioo_subset_Icc_self m)
  have off : Ev (‖offset p s z k‖ ≤ buffer τ) := by
    unfold offset
    conv => enter [1, i, 1, 1]
            rw [← sub_sub_sub_cancel_left _ _ (z.pos s v)]
    vgrow [dt, dx, thin, h.sky.move si (h.pad_in ht hu hv), h.bp]
  refine (ev_not.mp ?_) mem
  filter_upwards [hc, hk, si, off] with i a k si off using a _ ⟨k, si, off⟩

lemma comparison (hv : Ev (v ∈ pad τ t u)) (hw : Ev (w ∈ pad τ t u)) (hd : w-v ≲ 1) :
    Ev (Through B.g Player.arena v (z.atTime s v) w ∧
      dist (z.atTime s w) (pRay B.g v (z.atTime s v) w) ≤ τ.b ^ 90000) := by
  have vi := h.pad_in ht hu hv
  have wi := h.pad_in ht hu hw
  have ho : Ev (p.Outside τ s.i v (z.atTime s v) w) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
    have xp : Ev (x ∈ pad τ t u) := by
      filter_upwards [hx, hv, hw] with i hx hv hw using ordConnected_Icc.uIcc_subset hv hw hx
    filter_upwards [h.pad_far ht hu hc xp hk, vi, h.pad_in ht hu xp] with i a vi xi
    rw [vi.alive.ray_pos xi.alive]
    exact a
  filter_upwards [h.live.outer hd (h.arc vi wi) ho, vi, wi] with i he vi wi
  rwa [vi.alive.at_pRay wi.alive] at he

end

lemma buf (ht : Ev (z.In s t)) (hu : Ev (z.In s u)) (hd : u-t ≲ buffer τ) :
    ‖z.atTime s u - z.atTime s t‖ ≺ 1 := by
  have dt : Ev (|u-t| ≤ τ.r / τ.b ^ 95000000) := by
    unfold buffer at hd; ugrow [hd, h.r_pos, h.b_pos, h.b]
  have e : Ev (dist (pRay s.i t (z.atTime s t) u) (normed (z.atTime s t)) =
      ‖z.atTime s u - z.atTime s t‖) := by
    filter_upwards [ht, hu] with i a b
    rw [a.alive.at_pRay b.alive, ← pRay_self s.i t, a.alive.at_pRay a.alive, dist_eq_norm]
  ugrow [e, h.live.tiny dt (h.arc ht hu)]

/-! ### The macroscopic comparison on a clear stretch -/

private lemma localRay (ht : Ev (z.In s t)) (hu : Ev (z.In s u))
    (hc : Ev (Clear τ p s z t u)) {q : Hy ℝ} {a b : ℝ} {e : Phase}
    (hq : BaseTime D q) (ha : At z s t q a e) (hb : Time q b u)
    (hr : Through D.g vault a e b) :
    Near (𝓝 (pRay D.g a e b)) (z.atTime s u) := by
  by_cases hd : u-t ≲ buffer τ
  · have : a = b := (ha.time.bump (by ugrow [hd, h.thinρ, h.ρ])).unique hb
    subst b
    have he := ha.unit (ht.mono fun p => p.alive)
    have self : pRay D.g a e a = e := by simp [normed, he]
    rw [self]
    exact also ha.state (h.buf ht hu hd)
  obtain ⟨v, w, vp, wp, dt, du⟩ := h.trimmed hd
  have vi := h.pad_in ht hu vp
  have wi := h.pad_in ht hu wp
  have hv : Time q a v := ha.time.bump (by ugrow [dt, h.thinρ, h.ρ])
  have hw : Time q b w := hb.bump (by ugrow [du, h.thinρ, h.ρ])
  have dw : w-v ≲ 1 := by vgrow [finite (hw.sub hv)]
  have near := (h.monitor.pan h.reel.toBase hq).pRay_near hv
    (also ha.state (h.buf ht vi dt)) hw hr
  have cmp := (h.comparison ht hu hc vp wp dw).mono fun p => p.2
  simp only [dist_eq_norm] at cmp
  refine also (also near (y := z.atTime s w) (by vgrow [cmp, h.b])) ?_
  conv_lhs => enter [i]; rw [norm_sub_rev]
  exact h.buf hu wi du

lemma stretch (ht : Ev (z.In s t)) (hu : Ev (z.In s u))
    (hc : Ev (Clear τ p s z t u)) : Stretch D z s t u := by
  have all := h.span_in ht hu
  refine ⟨all, fun hv hw => h.localRay
    ((all.and hv).mono fun p => p.1 _ p.2) ((all.and hw).mono fun p => p.1 _ p.2) ?_⟩
  filter_upwards [hv, hw, hc] with i a b c using c.sub a b

lemma cavity_time (stretch : Stretch D z s t u)
    (ht : ‖z.pos s t‖ ≲ τ.ρ) (hu : ‖z.pos s u‖ ≲ τ.ρ) : u-t ≲ τ.ρ := by
  have k := (stretch.cavity h.sky (by ugrow [ht, h.ρ]) (by ugrow [hu, h.ρ])).2
  vgrow [ht, hu, k]

/-! ### From clear pairs to short steps -/

private lemma near_spot (hk : Ev (Visit τ p s z k)) (ht : Ev (z.In s t))
    (dt : t - p.stamp k ≲ buffer τ) :
    dist (z.point s t) (p.z k) ≲ buffer τ := by
  have x := h.sky.move (hk.mono fun p => p.inside) ht
  have y : ‖z.pos s t - sp (p.z k)‖ ≲ buffer τ := by
    conv_lhs => enter [i, 1]; rw [← sub_add_sub_cancel _ (z.pos s (p.stamp k))]
    vgrow [x, h.offset_visit hk, dt]
  have x' : Ev (dist (z.point s t) (p.z k) ≤ |t - p.stamp k| + ‖z.pos s t - sp (p.z k)‖) := by
    apply Ev.of_forall; intro
    rw [Shot.point, spot_dist]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  vgrow [x', dt, y]

def Found (p : Player) (s : Shell) (τ : Tune) (B : Settle) (z : Shot) (a : Tick) : Prop :=
  dist (z.atTime s (p.middle a)) (B.m.proj p.toDrum B.g a (p.middle a)) ≤ τ.b ^ 20000

lemma step (hk : Ev (Visit τ p s z k)) (hl : Ev (Visit τ p s z l))
    (lt : Ev (p.stamp k < p.stamp l))
    (hc : Ev (Clear τ p s z (p.stamp k) (p.stamp l))) :
    Ev (∃ a, τ.Step a ∧ τ.place a = k ∧ τ.place a.succ = l ∧ Found p s τ B z a) := by
  have n : Ev (k ≠ l) := lt.mono fun a b => a.ne (congrArg _ b)
  have sp := h.spacing hk hl n
  have ht := hk.mono fun p => p.inside
  have hu := hl.mono fun p => p.inside
  have c := h.cavity_time (h.stretch ht hu hc) (h.near_visit hk) (h.near_visit hl)
  have g : buffer τ ≺ p.stamp l - p.stamp k := by ugrow [sp, h.b_pos, h.thin, h.b]
  obtain ⟨v, w, vp, wp, dv, dw⟩ := h.trimmed g
  have e : Ev (w-v = p.stamp l - p.stamp k + (w-p.stamp l) - (v-p.stamp k)) :=
    .of_forall (by intro; ring)
  have le : Ev (v ≤ w) := by ugrow [e, dv, dw, g, lt]
  have d : w-v ≲ 1 := by ugrow [e, dv, dw, c, h.ρ, g]
  have x := h.near_spot hk (h.pad_in ht hu vp) dv
  have y := h.near_spot hl (h.pad_in ht hu wp) dw
  obtain ⟨tr, cmp⟩ := ev_and.mp (h.comparison ht hu hc vp wp d)
  let y₁ : Hy (V 4) := tx w (ray B.g v (z.atTime s v) w).1
  have y₂ : Ev (dist y₁ (p.z l) ≤ τ.b ^ 30000) := by
    have a : Ev (dist y₁ (p.z l) ≤ τ.b ^ 90000 + dist (z.point s w) (p.z l)) := by
      filter_upwards [cmp] with i cmp
      refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
      rw [dist_comm, Shot.point, Shot.pos, dist_eq_norm]
      unfold y₁
      rw [← tx_sub, norm_tx, sub_self, norm_zero, max_eq_right (norm_nonneg _), ← pRay_fst, ← dist_eq_norm]
      rw [Prod.dist_eq] at cmp
      exact (le_max_left ..).trans cmp
    ugrow [a, y, h.thin, h.b, h.b_pos]
  have x₂ : Ev (dist (z.point s v) (p.z k) ≤ τ.b ^ 30000) := by ugrow [x, h.thin, h.b, h.b_pos]
  obtain ⟨a, ha⟩ := ev_exists.mp (h.booth.clear
    (hk.mono fun p => p.spot) (hl.mono fun p => p.spot) n le d tr x₂ y₂)
  have mp := ha.mono fun p => p.2.2.2.1
  have mp' : Ev (p.middle a ∈ pad τ (p.stamp k) (p.stamp l)) := by
    filter_upwards [mp, vp, wp] with i m v w using ⟨v.1.trans m.1, m.2.trans w.2⟩
  have dm : p.middle a - v ≲ 1 := by
    have m := ev_and.mp mp
    have x : Ev (p.middle a - v ≤ w-v) := m.2.mono fun q => sub_le_sub_right q _
    ugrow [m.1, x, d]
  have cst : Ev (τ.b ^ 90000 + τ.b ^ 25000 ≤ τ.b ^ 20000) := by ugrow [h.b, h.b_pos]
  filter_upwards [ha, cst, h.comparison ht hu hc vp mp' dm] with i ha cst cmp
  exact ⟨a, ha.1, ha.2.1, ha.2.2.1, (dist_triangle _ _ _).trans
    ((add_le_add cmp.2 ha.2.2.2.2).trans cst)⟩

lemma pair_step : Ev (∀ k l, (diary τ p s z).Pair k l →
    ∃ a, τ.Step a ∧ τ.place a = k ∧ τ.place a.succ = l ∧ Found p s τ B z a) :=
  ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun g =>
    h.step (g.mono fun p => p.fst) (g.mono fun p => p.snd)
      (g.mono fun p => p.lt) (g.mono fun p => (Clear.iff_trace p.lt.le).mpr p.clear)

lemma rule (z : Hy Shot) : Ev ((diary τ p s z).Rule τ.toScore) := by
  have sp : Ev (∀ k l, Visit τ p s z k → Visit τ p s z l → k ≠ l →
      τ.b ^ 401 ≤ |p.stamp l - p.stamp k|) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hk =>
      ev_imp.mpr fun hl => ev_imp.mpr (h.spacing hk hl)
  filter_upwards [sp, h.pair_step (z := z), h.b_pos, h.score] with i sp step bp g
  refine ⟨g, fun k => Visit.spot k, ⟨_, pow_pos bp _, sp⟩, fun pair => ?_⟩
  obtain ⟨a, x, y, z, -⟩ := step _ _ pair
  exact ⟨a, x, y, z⟩

lemma found (hk : Ev ((diary τ p s z).Hit τ.toScore k)) : Ev (Found p s τ B z k) := by
  filter_upwards [h.rule z, h.pair_step (z := z), hk] with i r st hk
  obtain ⟨a, s, e, f, g⟩ := st _ _ (r.pair hk)
  have ha : (diary τ p _ z).Hit τ.toScore a :=
    ⟨s, by rw [e]; exact hk.start, by rw [f]; exact hk.finish⟩
  exact (r.hit_inj ha hk (by simpa using congrArg Tick.i e)) ▸ g

end Scene
end

/-! ### Playing a leg -/

def readCut (p : Player) (s : Shell) (z : Shot) (k : Tick) (a : Half) : Cut.Pos :=
  (p.cut k a).coord (z.pos s (p.stamp (k.tip a)))

/-- Playing a leg in the player box. -/
structure Follows (τ : Tune) (p : Player) (s : Shell) (z : Shot) (k : Tick)
    (q : Hb.Ends) : Prop where
  leg : τ.Leg k
  bound : ‖q‖ ≤ τ.box
  alive : z.Alive s (p.stamp k)
  start : z.atTime s (p.stamp k) = normed (p.start k q)

/-- Playing with bounded endpoint data on both sides. -/
def Tap (p : Player) (s : Shell) (z : Shot) (k : Tick) (U : ℝ) : Prop :=
  Touch p s.i U z.start z.e k

/-- Playing with data in the player box, the test used for traps. -/
def Sound (τ : Tune) (p : Player) (s : Shell) (z : Shot) (k : Tick) : Prop :=
  Tap p s z k τ.box

/-- Playing with much tighter bounds, as on marked paths. -/
def Press (τ : Tune) (p : Player) (s : Shell) (z : Shot) (k : Tick) : Prop :=
  Tap p s z k τ.b⁻¹

section Play
variable {τ : Tune} {p : Player} {s : Shell} {z : Shot} {k : Tick} {q : Hb.Ends}

lemma Tap.follows {U : ℝ} (t : Tap p s z k U) (l : τ.Leg k) (h : U ≤ τ.box) :
    ∃ q, Follows τ p s z k q := by
  obtain ⟨a, q, b, _, f⟩ := t
  exact ⟨q, l, b.trans h, a, f⟩

lemma Sound.follows (m : Sound τ p s z k) (l : τ.Leg k) : ∃ q, Follows τ p s z k q :=
  Tap.follows m l le_rfl

lemma Tap.mono {U R : ℝ} (t : Tap p s z k U) (h : U ≤ R) : Tap p s z k R := by
  obtain ⟨a, q, b, c, f⟩ := t
  exact ⟨a, q, b.trans h, c.trans h, f⟩

namespace Follows

variable (f : Follows τ p s z k q) (g : p.Valid τ s.i)
include f g

lemma finish : z.Alive s (p.stamp k.succ) := by
  apply f.alive.from_iff.mp
  rw [f.start]
  exact (through_normed.mpr (g.through f.leg f.bound)).lives

lemma at_span {u} (hu : u ∈ p.span k) : z.Alive s u :=
  f.alive.between (f.finish g) (mem_uIcc.mpr (.inl hu))

lemma at_tip (a : Half) : z.Alive s (p.stamp (k.tip a)) := by
  cases a
  · exact f.finish g
  · exact f.alive

lemma state {u} (hu : u ∈ p.span k) :
    z.atTime s u = p.state s.i k u q := by
  rw [← f.alive.at_pRay (f.at_span g hu), f.start, pRay_normed]
  rfl

lemma read_start : readCut p s z k .future = q.1 := by
  rw [readCut, Tick.tip, Shot.pos, f.start]
  exact congrArg Prod.fst (((g.charts f.leg _).there (Hb.launch (p.E k) q).1).chart)

lemma read_finish : readCut p s z k .past = (p.E k q, q.2) := by
  rw [readCut, Tick.tip, Shot.pos, ← f.alive.at_pRay (f.finish g), f.start, pRay_normed]
  exact congrArg Prod.fst ((g.leg f.leg f.bound).eq)

lemma sound (b : ‖readCut p s z k .past‖ ≤ τ.box) : Sound τ p s z k := by
  rw [f.read_finish g, Prod.norm_mk] at b
  exact ⟨f.alive, q, f.bound, (max_le_iff.mp b).1, f.start⟩

end Follows

lemma Tap.read {U : ℝ} (t : Tap p s z k U) (g : p.Valid τ s.i) (l : τ.Leg k)
    (h : U ≤ τ.box) (a : Half) : ‖readCut p s z k a‖ ≤ U := by
  obtain ⟨x, q, b, c, f⟩ := t
  have r : Follows τ p s z k q := ⟨l, b.trans h, x, f⟩
  rw [Prod.norm_def, max_le_iff] at b
  cases a
  · rw [r.read_finish g, Prod.norm_mk, max_le_iff]
    exact ⟨c, b.2⟩
  · rw [r.read_start g]
    exact b.1

lemma stamp_place (g : p.Valid τ s.i) (hk : τ.Post k) :
    p.stamp (τ.place k) = p.stamp k :=
  congrArg (fun x => x.x 0) (g.place_v hk)

lemma offset_place (g : p.Valid τ s.i) (hk : τ.Post k) :
    offset p s z (τ.place k) = offset p s z k := by
  unfold offset
  rw [stamp_place g hk]
  unfold Drum.z
  rw [g.place_v hk]

lemma tip_post (hk : τ.Leg k) (a : Half) : τ.Post (k.tip a) := by
  cases a
  · exact hk.finish
  · exact hk.start

end Play

variable [SiteCore]
variable {D : Reel} {τ : Hy Tune} {p : Hy Player} {s : Hy Shell} {B : Hy Settle}
variable {t u v w : Hy ℝ} {z : Hy Shot} {k l : Hy Tick}

/-! ### Reading scale at vertices -/

lemma Tempo.inBox (h : Tempo τ) : Ev (τ.b⁻¹ ≤ τ.box) := by
  unfold Tune.box; ugrow [h.b, h.b_pos]

namespace Scene

variable [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]
variable (h : Scene D τ p s B)
include h

/-- Coordinate on vertex scale. -/
def unitOffset (τ : Tune) (p : Player) (s : Shell) (z : Shot) (k : Tick) :=
  τ.r⁻¹ • offset p s z k

section
variable {a : Hy Half} (leg : Ev (τ.Leg k))
include leg

local notation "y" => unitOffset τ p s z (k.tip a)
local notation "read" => readCut p s z k a

private lemma estimates (z' : Hy Shot) (a' : Hy Half) :
    let v : Hy (V 3) := unitOffset τ p s z' (k.tip a')
    let q : Hy Cut.Pos := readCut p s z' k a'
    (τ.L * q.1 - dotProductB (p.U k a') v ≲ 1) ∧ Ev (q.2 = p.T (k.tip a') v) := by
  intro v q
  have e : Ev (p.coord τ k a' v = q) := by
    filter_upwards [h.r_pos] with i r
    unfold Player.coord v q unitOffset offset
    rw [smul_inv_smul₀ r.ne', add_sub_cancel]
    rfl
  constructor
  · have b : Ev (|τ.L * q.1 - dotProductB (p.U k a') v| ≤ τ.b ^ (0.3 : ℝ)) := by
      filter_upwards [h.valid, leg, e] with i g l e
      rw [← e]
      exact g.lin_error l a' v
    ugrow [b, h.b_pos, h.b]
  · filter_upwards [h.valid, leg, e] with i g l e
    rw [← e]
    exact g.coord_T l a' v

lemma read_bound {R : Hy ℝ} (hR : 1 ≲ R) (hy : ‖y‖ ≲ R) : ‖read‖ ≲ R := by
  have tip := h.style_play.tip leg a

  obtain ⟨b, e⟩ := h.estimates leg z a
  vgrow [b, e, h.L, hR, hy, tip.U, tip.T]

lemma offset_bound {R : Hy ℝ} (hR : 1 ≲ R) (hq : ‖read‖ ≲ R) : ‖y‖ ≲ τ.L * R := by
  have k := (h.style_play.tip leg a).lower y
  change ‖y‖ ≲ ‖(dotProductB (p.U _ _) y, _)‖ at k
  obtain ⟨b, e⟩ := h.estimates leg z a
  vgrow [b, e, h.L, hR, hq, k]

lemma read_visit (visit : Ev (Visit τ p s z (τ.place (k.tip a)))) :
    Ev (‖read‖ ≤ τ.box) := by
  have o : Ev (‖offset p s z (k.tip a)‖ ≤ buffer τ) := by
    filter_upwards [h.valid, leg, visit] with i g l v
    rw [← offset_place g (tip_post l a)]
    exact v.gap
  have hy : ‖y‖ ≲ 1 / τ.b ^ 92000000 := by
    unfold unitOffset; unfold buffer at o
    vgrow [o, h.r_pos, h.b_pos]
  have c := h.read_bound leg (by ugrow [h.b_pos, h.b]) hy
  unfold Tune.box; ugrow [c, h.b_pos, h.b]

lemma tight (tap : Ev (Press τ p s z k)) (a : Hy Half) :
    Ev (‖offset p s z (k.tip a)‖ < buffer τ) := by
  have r : Ev (‖readCut p s z k a‖ ≤ τ.b⁻¹) := by
    filter_upwards [h.valid, h.inBox, leg, tap] with i g b l tap
    exact Tap.read tap g l b a
  have b := h.offset_bound leg (z := z) (a := a) (R := τ.b⁻¹)
    (by ugrow [h.b, h.b_pos]) (by ugrow [r])
  unfold unitOffset at b
  unfold buffer
  vgrow [b, h.r_pos, h.b_pos, h.b₁, h.Lu]

lemma visit_press (tap : Ev (Press τ p s z k)) (c : Ev (τ.Corner (k.tip a))) :
    Ev (Visit τ p s z (τ.place (k.tip a))) := by
  apply h.visit
  · filter_upwards [h.score, c] with i g c
    exact g.place_spot c
  · filter_upwards [h.valid, h.inBox, leg, tap] with i g b l tap
    rw [stamp_place g (tip_post l a)]
    obtain ⟨q, f⟩ := Tap.follows tap l b
    exact f.at_tip g a
  · filter_upwards [h.tight leg tap a, h.valid, leg] with i off g l
    rw [offset_place g (tip_post l a)]
    exact off.le

end

/-! ### Inverse step -/

lemma sound (hk : Ev ((diary τ p s z).Hit τ.toScore k)) : Ev (Sound τ p s z k) := by
  have v₁ : Ev (Visit τ p s z (τ.place k)) := hk.mono fun a => a.start
  have v₂ : Ev (Visit τ p s z (τ.place k.succ)) := hk.mono fun a => a.finish
  have l := hk.mono fun a => a.step.leg
  filter_upwards [h.found hk, h.valid, h.live.near, h.header, l, v₁, v₂,
    h.read_visit l (a := .future) v₁, h.read_visit l (a := .past) v₂]
    with i found g near hd l x y r₁ r₂
  let q := (readCut p s z k .future, (readCut p s z k .past).2)
  have b : ‖q‖ ≤ τ.box :=
    max_le r₁ ((le_max_right ..).trans r₂)
  have t := x.inside; rw [stamp_place g l.start] at t
  have u := y.inside; rw [stamp_place g l.finish] at u
  have mid : p.middle k ∈ uIcc (p.stamp k) (p.stamp k.succ) := by
    rw [uIcc_of_le (g.lt l).le]
    unfold Drum.middle
    constructor <;> linarith only [g.lt l]
  have f : Follows τ p s z k q := by
    refine ⟨l, b, t.alive, ?_⟩
    rw [← normed_eq t.alive.unit]
    apply (near _ l q b).unique ((t.through hd u).mono vault_inner) rfl
    · rw [t.alive.ray_pos u.alive]
      rfl
    · rw [t.alive.at_pRay (t.alive.between u.alive mid)]
      exact found
  exact f.sound g r₂

end Scene

/-- Traversing a hit (short step with both visits). -/
abbrev Hit (τ : Tune) (p : Player) (s : Shell) (z : Shot) (k : Tick) : Prop :=
  (diary τ p s z).Hit τ.toScore k

structure AlongStep (τ : Tune) (p : Player) (s : Shell) (z : Shot)
    (k : Tick) (t : ℝ) : Prop where
  hit : Hit τ p s z k
  span : t ∈ p.span k

lemma hit_tip {τ p s z k} (hk : Hit τ p s z k) (a : Half) :
    Visit τ p s z (τ.place (k.tip a)) := by
  cases a
  · exact hk.finish
  · exact hk.start

lemma tip_span {τ : Tune} {p : Player} {s : Shell} {k : Tick}
    (g : p.Valid τ s.i) (l : τ.Leg k) (a : Half) :
    p.stamp (k.tip a) ∈ p.span k := by
  cases a
  · exact right_mem_Icc.mpr (g.lt l).le
  · exact left_mem_Icc.mpr (g.lt l).le

namespace Scene

variable [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]
variable (h : Scene D τ p s B)
include h

lemma hit_follows (hk : Ev (Hit τ p s z k)) :
    ∃ q : Hy Hb.Ends, Ev (Follows τ p s z k q) := by
  apply ev_exists.mp
  filter_upwards [hk, h.sound hk] with i hk b using b.follows hk.step.leg

lemma hit_along (hk : Ev (Hit τ p s z k)) (a : Hy Half) :
    Ev (AlongStep τ p s z k (p.stamp (k.tip a))) := by
  filter_upwards [hk, h.valid] with i hk g using ⟨hk, tip_span g hk.step.leg _⟩

/-! ### Through-traffic and release estimates -/

lemma guard {q : Hy Hb.Ends} (a : Ev (AlongStep τ p s z k t)) (f : Ev (Follows τ p s z k q)) :
    Player.Guarded p τ B.g s.i k t q :=
  h.ward (a.mono fun d => d.hit.step) (a.mono fun d => d.span) (f.mono fun d => d.bound)

lemma along_in (a : Ev (AlongStep τ p s z k t)) : Ev (z.In s t) := by
  filter_upwards [h.valid, h.header, a] with i g hd a
  have u := (hit_tip a.hit .past).inside
  rw [stamp_place g (tip_post a.hit.step.leg _)] at u
  exact u.past hd a.span.2

lemma along_pos (a : Ev (AlongStep τ p s z k t)) : ‖z.pos s t‖ ≲ τ.ρ := by
  obtain ⟨q, f⟩ := h.hit_follows (a.mono fun d => d.hit)
  refine (h.guard a f).pos.congr ?_ (.of_forall rfl)
  filter_upwards [a, f, h.valid] with i a f g
  rw [Shot.pos, f.state g a.span]

lemma along_vel (a : Ev (AlongStep τ p s z k t)) : ‖z.v s t - p.tangent B.g k‖ ≺ 1 := by
  obtain ⟨q, f⟩ := h.hit_follows (a.mono fun d => d.hit)
  have e : Ev (z.v s t - p.tangent B.g k = p.speed s.i k t q - p.tangent B.g k) := by
    filter_upwards [a, f, h.valid] with i a f g
    rw [Shot.v, f.state g a.span]; rfl
  vgrow [e, (h.guard a f).speed]

lemma step_short (hk : Ev (τ.Step k)) : p.duration k ≺ τ.e := by
  have d := h.style_play.short hk
  ugrow [d, h.b₁, h.au, h.eu]

lemma along_time (a : Ev (AlongStep τ p s z k t)) : t - p.stamp k ≺ τ.e := by
  have e : Ev (0 ≤ t - p.stamp k ∧ t - p.stamp k ≤ p.duration k) :=
    a.mono fun d => ⟨sub_nonneg.mpr d.span.1, sub_le_sub_right d.span.2 _⟩
  ugrow [e, h.step_short (a.mono fun d => d.hit.step)]

lemma hit_offset (hk : Ev (Hit τ p s z k)) (a : Hy Half) :
    ‖z.pos s (p.stamp (k.tip a)) - sp (p.z (k.tip a))‖ ≲ buffer τ := by
  have o : Ev (‖offset p s z (k.tip a)‖ ≤ buffer τ) := by
    filter_upwards [hk, h.valid] with i hk g
    rw [← offset_place g (tip_post hk.step.leg _)]
    exact (hit_tip hk _).gap
  unfold offset at o
  vgrow [o]

lemma along_offset (a : Ev (AlongStep τ p s z k t)) :
    ‖z.pos s t - sp (p.z k)‖ ≺ τ.e := by
  have hk := a.mono fun d => d.hit
  have x : ‖z.pos s (p.stamp k) - sp (p.z k)‖ ≲ buffer τ := h.hit_offset hk .future
  have j : Ev (z.In s (p.stamp k)) := h.along_in (h.hit_along hk .future)
  have y := h.sky.move j (h.along_in a)
  conv_lhs => enter [i, 1]; rw [← sub_add_sub_cancel _ (z.pos s (p.stamp k))]
  vgrow [x, y, h.along_time a, h.thin, h.eu, h.b₁]

lemma along_gap (a : Ev (AlongStep τ p s z k t)) : Ev (z.gap s t < 0) := by
  have x := near_cavity (show ‖z.pos s t‖ ≺ 1 by ugrow [h.along_pos a, h.ρ])
  filter_upwards [x, h.header] with i x hd using Shot.small hd (x.trans (by norm_num))

/-- A trunk meets a shot coming from some hit tip via a clear interval,
including the possibility of a degenerate interval. There must be a node
supporting both steps. -/
lemma trunk_related {y : Hy Shot} {a : Hy Half}
    (k' : Ev (AlongStep τ p s z k t)) (tr : Ev k.row.Trunk)
    (l' : Ev (Hit τ p s y l))
    (c : Ev (Clear τ p s y (p.stamp (l.tip a)) t))
    (alive : Ev (y.Alive s t)) (e : Ev (z.pos s t = y.pos s t)) :
    Ev (¬ Drum.Unrelated τ k l) := by
  let u : Hy ℝ := p.stamp (l.tip a)
  have m : Ev (AlongStep τ p s y l u) := h.hit_along l' a
  have x : ‖y.pos s t‖ ≲ τ.ρ := by vgrow [h.along_pos k', e]
  have i := h.inside alive (by ugrow [x, h.ρ])
  have s' := h.stretch (h.along_in m) i c
  have d := h.cavity_time s' (h.along_pos m) x
  obtain ⟨q, b, e', hq, ha⟩ := s'.anchor h.sky
  let v := speed D.g b e'
  have nv : Near (𝓝 v) (p.tangent B.g l) := by
    apply also (s'.vel h.sky hq ha)
    conv_lhs => enter [i]; rw [norm_sub_rev]
    exact h.along_vel m
  have chord : ‖y.pos s t - y.pos s u - (t-u) • v‖ ≺₀ t-u :=
    s'.chord h.sky hq ha (ha.time.bump (by ugrow [d, h.ρ]))
  have form : Ev (
      p.tangentGap B.g k l a =
      (y.pos s u - sp (p.z (l.tip a))) - (z.pos s t - sp (p.z k)) +
      (y.pos s t - y.pos s u - (t-u) • v) -
      (t-u) • (p.tangent B.g l - v) +
      (t - p.stamp k) • p.tangent B.g l) := by
    filter_upwards [e] with i e
    rw [e, Drum.tangentGap, smul_sub]
    unfold u
    simp only [sub_smul]; abel
  have oo : ‖y.pos s u - sp (p.z (l.tip a))‖ ≲ buffer τ := h.hit_offset l' a
  have dt := h.along_time k'
  have small : ‖p.tangentGap B.g k l a‖ ≺ τ.ρ := by
    vgrow [form, oo, h.along_offset k', dt, h.eρ, h.thinρ, chord, d, tiny.mp nv, finite nv]
  rw [ev_not]
  intro hn
  apply small
  apply h.booth.gapT (k'.mono fun d => d.hit.step.start) tr (l'.mono fun d => d.step) hn
  change p.stamp k - u ≲ τ.ρ
  conv_lhs => enter [i]; rw [← sub_sub_sub_cancel_left _ _ t]
  ugrow [d, dt, h.eρ]

end Scene

/-- Finite bound on a clear stretch inside, starting near the center. -/
def Limit (τ : Tune) (p : Player) (s : Shell) (C : ℝ) : Prop :=
  ∀ ⦃z : Shot⦄ ⦃t u⦄, z.NearCenter s t → z.In s u → t ≤ u →
    Clear τ p s z t u → u-t ≤ C

namespace Scene

variable [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI]
variable (h : Scene D τ p s B)
include h

lemma limit : ∃ C : ℝ, 0 ≤ C ∧ Ev (Limit τ p s C) := by
  by_contra! hn
  obtain ⟨N, n, fail⟩ := overspill (fun j => ¬Limit τ p s j)
    (fun j => ev_not.mpr (hn _ (Nat.cast_nonneg j)))
  apply (ev_not.mp fail)
  refine ev_forall.mpr fun z => ev_forall.mpr fun t => ev_forall.mpr fun u =>
    ev_imp.mpr fun ht => ev_imp.mpr fun hu => ev_imp.mpr fun le => ev_imp.mpr fun c => ?_
  have i : Ev (z.In s t) := (h.header.and ht).mono fun p => p.2.inside p.1
  obtain ⟨C, e⟩ := bound_one_iff.mp ((h.stretch i hu c).finite h.sky le ht)
  obtain ⟨j, g⟩ := exists_nat_ge C
  filter_upwards [e, n.ev (eventually_ge_atTop j)] with i e ge
  exact ((le_abs_self _).trans e).trans (g.trans (Nat.cast_le.mpr ge))

end Scene

/-! ## Internal facts for later use -/

@[mk_iff] structure Records (D : Reel) (τ : Tune) (p : Player) (s : Shell) (R : ℝ) : Prop where
  header : Header D.φ R s
  period : s.P = τ.P
  valid : p.Valid τ s.i
  good : τ.Good
  buffer_pos : 0 < buffer τ
  box : τ.b⁻¹ ≤ τ.box
  rule (z : Shot) : (diary τ p s z).Rule τ.toScore
  tight {z : Shot} {k : Tick} : τ.Leg k → Press τ p s z k → ∀ a, ‖offset p s z (k.tip a)‖ < buffer τ
  visit {z : Shot} {k : Tick} : τ.Leg k → Press τ p s z k → ∀ a, τ.Corner (k.tip a) →
    Visit τ p s z (τ.place (k.tip a))
  sound {z : Shot} {k : Tick} : Hit τ p s z k → Sound τ p s z k
  gap {z : Shot} {k : Tick} {t : ℝ} : AlongStep τ p s z k t → z.In s t ∧ z.gap s t < 0
  trunk {z : Shot} {k : Tick} {t : ℝ} {y : Shot} {l : Tick} {a : Half} : AlongStep τ p s z k t → k.row.Trunk →
    Hit τ p s y l → Clear τ p s y (p.stamp (l.tip a)) t → y.Alive s t →
    z.pos s t = y.pos s t → ¬Drum.Unrelated τ k l
  limit : ∃ C, Limit τ p s C

lemma Scene.records [HeaderFace] [Lor.PathCalc] [Sheet.BasinAPI] (h : Scene D τ p s B) :
    Ev (Records D τ p s B.R) := by
  simp only [records_iff, ev_and]
  obtain ⟨C, -, lim⟩ := h.limit
  refine ⟨h.header, h.period, h.valid, h.good, h.bp, h.inBox, ev_forall.mpr h.rule, ?_, ?_, ?_, ?_, ?_,
    lim.mono (fun l => ⟨C, l⟩)⟩
  all_goals simp only [ev_forall, ev_imp]
  · exact fun _ _ l t => h.tight l t
  · exact fun _ _ l t _ => h.visit_press l t
  · exact fun _ _ => h.sound
  · exact fun _ _ _ a => (h.along_in a).and (h.along_gap a)
  · exact fun _ _ _ _ _ _ k t l c a e => ev_imp.mp (h.trunk_related k t l c a e)

end

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Gates
open Set Filter Cal SmoothBranching.Geometry SmoothBranching.Code SmoothBranching.Rig.Strong SmoothBranching.Bichar
open SmoothBranching.Hb (Arm)

/-! ### Using the records to compare traffic -/

def Rear (τ : Tune) (p : Player) (s : Shell) (z : Shot) (j : Node) : Prop :=
  ∃ a, ∀ i ≤ a, Hit τ p s z ⟨.cy j, i⟩

def Fore (τ : Tune) (p : Player) (s : Shell) (z : Shot) (j : Node) : Prop :=
  ∃ a, ∀ i ≥ a, Hit τ p s z ⟨.cy j, i⟩

namespace Records

variable [SiteCore] {D : Reel} {τ : Tune} {p : Player} {s : Shell} {R : ℝ}
    {k l : Tick} {t u : ℝ} {z y : Shot} {i j : Node}
    (h : Records D τ p s R)
include h

lemma score : τ.toScore.Good := h.good.score

lemma screen_time (hk : τ.Post k) :
    (diary τ p s z).time (τ.place k) = p.stamp k :=
  stamp_place h.valid hk

lemma hit (l : τ.Step k) (tap : Press τ p s z k) : Hit τ p s z k :=
  ⟨l, h.visit l.leg tap .future l.start, h.visit l.leg tap .past l.finish⟩

lemma follows (l : τ.Leg k) (tap : Press τ p s z k) : ∃ q, Follows τ p s z k q :=
  Tap.follows tap l h.box

lemma echo_z (hk : τ.Post k) (d : ℤ) :
    p.z (τ.shift d k) = p.z k + tx (d * τ.P) 0 :=
  congrArg Vertex.x (h.valid.echo_v hk d)

lemma echo_stamp (hk : τ.Post k) (d : ℤ) :
    p.stamp (τ.shift d k) = p.stamp k + d * τ.P :=
  congrFun (h.echo_z hk d) 0

lemma stamp_future (hk : τ.Post k) :
    Tendsto (fun d => p.stamp (τ.shift d k)) atTop atTop := by
  simp_rw [h.echo_stamp hk]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_intCast_atTop_atTop.atTop_mul_const' h.good.P_pos)

lemma stamp_past (hk : τ.Post k) :
    Tendsto (fun d => p.stamp (τ.shift d k)) atBot atBot := by
  simp_rw [h.echo_stamp hk]
  refine tendsto_atBot_add_const_left _ _ (Tendsto.atBot_mul_const' h.good.P_pos ?_)
  exact tendsto_atBot.mpr fun x => (eventually_le_atBot ⌊x⌋).mono fun _ e => Int.le_floor.mp e

lemma along_before (past : (diary τ p s z).Past) (v : Visit τ p s z k)
    (le : t ≤ p.stamp k) : ∃ l, AlongStep τ p s z l t := by
  obtain ⟨l, a, b, c⟩ := (h.rule z).step_before past t v le
  rw [h.screen_time a.step.start.post] at b
  rw [h.screen_time a.step.finish.post] at c
  exact ⟨l, a, b.le, c⟩

lemma along_after (future : (diary τ p s z).Future) (v : Visit τ p s z k)
    (le : p.stamp k ≤ t) : ∃ l, AlongStep τ p s z l t := by
  obtain ⟨l, a, b, c⟩ := (h.rule z).step_after future t v le
  rw [h.screen_time a.step.start.post] at b
  rw [h.screen_time a.step.finish.post] at c
  exact ⟨l, a, b, c.le⟩

lemma along (past : (diary τ p s z).Past) (future : (diary τ p s z).Future) (t) :
    ∃ l, AlongStep τ p s z l t := by
  obtain ⟨_, v, c⟩ := future t
  exact h.along_before past v c.le

lemma past (r : Rear τ p s z i) : (diary τ p s z).Past := by
  intro t
  obtain ⟨a, r⟩ := r
  obtain ⟨d, m, g⟩ := ((eventually_le_atBot (0:ℤ)).and
    ((h.stamp_past (r _ le_rfl).step.start.post).eventually (eventually_lt_atBot t))).exists
  have k : Hit τ p s z (τ.shift d ⟨.cy i, a⟩) :=
    r (a + d * τ.N) (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg m h.score.N_pos.le))
  exact ⟨_, k.start, (h.screen_time k.step.start.post).trans_lt g⟩

lemma future (r : Fore τ p s z i) : (diary τ p s z).Future := by
  intro t
  obtain ⟨a, r⟩ := r
  obtain ⟨d, m, g⟩ := ((eventually_ge_atTop (0:ℤ)).and
    ((h.stamp_future (r _ le_rfl).step.start.post).eventually (eventually_gt_atTop t))).exists
  have k : Hit τ p s z (τ.shift d ⟨.cy i, a⟩) :=
    r (a + d * τ.N) (le_add_of_nonneg_right (mul_nonneg m h.score.N_pos.le))
  exact ⟨_, k.start, by rwa [h.screen_time k.step.start.post]⟩

/-- Trunk shot reaches through to a fore tail. -/
lemma reaches_forward (x : Rear τ p s z i) (w : Fore τ p s y j)
    (k' : AlongStep τ p s z k t) (tr : k.row.Trunk)
    (a : y.Alive s t) (e : z.pos s t = y.pos s t) : τ.c.Reaches i j := by
  have f := h.future w
  obtain ⟨_, v, g, c⟩ := (h.rule y).future_bound f t
  obtain ⟨l, o, rfl⟩ := (h.rule y).next f v
  rw [h.screen_time o.step.start.post] at g c
  have rel := h.trunk k' tr o (a := .future) (by
    intro k v
    rw [Tick.tip, uIoo_of_ge g.le]
    exact c k v) a e
  unfold Drum.Unrelated at rel
  push Not at rel
  obtain ⟨_, sx, sw, -⟩ := rel
  exact ((h.rule z).past_support x.choose_spec k'.hit sx).trans
    ((h.rule y).future_support w.choose_spec o sw)

lemma reaches_backward (x : Rear τ p s y i) (w : Fore τ p s z j)
    (k' : AlongStep τ p s z k t) (tr : k.row.Trunk)
    (a : y.Alive s t) (e : z.pos s t = y.pos s t) : τ.c.Reaches i j := by
  have f := h.past x
  obtain ⟨_, v, g, c⟩ := (h.rule y).past_bound f t
  obtain ⟨l, o, rfl⟩ := (h.rule y).prev f v
  rw [h.screen_time o.step.finish.post] at g c
  have rel := h.trunk k' tr o (a := .past) ((Clear.iff_trace g.le).mpr c) a e
  unfold Drum.Unrelated at rel
  push Not at rel
  obtain ⟨_, sw, sx, -⟩ := rel
  exact ((h.rule y).past_support x.choose_spec o sx).trans
    ((h.rule z).future_support w.choose_spec k'.hit sw)

variable [HeaderFace]

lemma frequents (ht : z.NearCenter s t) (hu : z.NearCenter s u)
    {C : ℝ} (m : Limit τ p s C) (lt : t ≤ u) (far : C < u-t) :
    ∃ k, Visit τ p s z k ∧ t < p.stamp k ∧ p.stamp k < u := by
  by_contra! hn
  exact far.not_ge (m ht (hu.inside h.header) lt ((Clear.iff_trace lt).mpr
    fun k v w => w.2.not_ge (hn k v w.1)))

lemma frequent_past (f : ∃ᶠ t in atBot, z.NearCenter s t) : (diary τ p s z).Past := by
  intro t
  obtain ⟨u, a, lt⟩ := (f.and_eventually (eventually_le_atBot t)).exists
  obtain ⟨C, m⟩ := h.limit
  obtain ⟨v, b, g, le⟩ := (f.and_eventually
    ((eventually_lt_atBot (u-C)).and (eventually_le_atBot u))).exists
  obtain ⟨_, k, -, x⟩ := h.frequents b a m le (by linarith only [g])
  exact ⟨_, k, x.trans_le lt⟩

lemma frequent_future (f : ∃ᶠ t in atTop, z.NearCenter s t) : (diary τ p s z).Future := by
  intro t
  obtain ⟨u, a, lt⟩ := (f.and_eventually (eventually_ge_atTop t)).exists
  obtain ⟨C, m⟩ := h.limit
  obtain ⟨v, b, g, le⟩ := (f.and_eventually
    ((eventually_gt_atTop (u+C)).and (eventually_ge_atTop u))).exists
  obtain ⟨_, k, x, -⟩ := h.frequents a b m le (by linarith only [g])
  exact ⟨_, k, lt.trans_lt x⟩

end Records

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Gates
