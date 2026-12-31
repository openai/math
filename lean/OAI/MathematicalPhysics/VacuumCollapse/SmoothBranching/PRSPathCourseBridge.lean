module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseSetting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Corr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Course transfer, including the bridge

* Arena persistence
* Corrected vertical convergence across the swap
* Provides `Course.API`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions PRS.Extensions

/-!
# Course transfer: arenas

Here we package the weak chamberwise through-ray comparison setup.
PRS I.E, IV. We allow a long-period target, comparing on windows about
any model echo translate. Using the ordinary sheets and poles themselves
as locators gives sheet and NS transfer on both chambers; in particular
gentle rates, central tests (on the home branch), and coercivity of
tracking at both past ends.

We also reduce transfer of the through-ray nonfocusing tests to a local
Bridge principle about corrected convergence of sky variation at a fixed
time on the away branch. Read the label variation there, then nonvanishing
of this variation is the input to the gentle tail comparison. Proving
Bridge (there is no compatibility assumption on corrections across
the chart transition) is deferred.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

section Rates

theorem gentle_five [RayAPI] {h : Sheet} {m : Met} {σ ξ : ℝ} (hv : h.Valid m)
    (H : h.Gentle m σ ξ) : h.Strict m σ 5 := by
  intro i hi ε hε
  obtain ⟨T, hT⟩ := H.m_hi ε hε
  obtain ⟨S, hS⟩ := H.slow_a 1 zero_lt_one
  refine ⟨max 0 (max T S), fun s x t hx ht => ?_⟩
  obtain ⟨hd, ht⟩ := max_le_iff.mp ht
  have hT := hT _ _ _ hx (max_le_iff.mp ht).1
  have hS := hS _ _ _ hx (max_le_iff.mp ht).2
  simp only [weight, Pi.mul_apply, Pi.pow_apply] at hT hS ⊢
  have ha := hv.raw.factor_a.nonneg s x t hx
  have hp : h.a m s x t ^ i ≤ Real.exp (0.9*ξ * (σ * (t-s))) := by
    have hl := pow_le_one₀ (mul_nonneg (Real.exp_pos _).le ha) hS (n := i)
    rw [mul_pow, ← Real.exp_nat_mul, ← le_inv_mul_iff₀ (Real.exp_pos _),
      mul_one, ← Real.exp_neg] at hl
    refine hl.trans (Real.exp_le_exp.mpr ?_)
    have hi' : (i:ℝ) * 0.001 ≤ 0.9 := by
      have hi' : (i:ℝ) ≤ 5 := by exact_mod_cast hi
      linarith only [hi']
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi' H.pos.le) hd)
    ring
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (hv.raw.m_pos ..).le).trans hT

theorem ev_gentle [RayAPI] {h : Hy Sheet} {m : Hy Met} {c : Hy Corr} {ξ : ℝ}
    (hc : ∀ τ : Hy ℝ, ∃ m₀ h₀,
      TracksWindow m c h τ m₀ h₀ wide ∧ h₀.Gentle m₀ (-1) ξ) :
    Ev (h.Gentle m (-1) ξ) := by
  obtain ⟨_, _, hw, hg⟩ := hc 0
  have transfer (S : Sheet → Met → Score) (β : ℝ)
      (hf : ∀ {m : Met} {h : Sheet}, h.Raw m → h.Factor m (S h m))
      (hm : ∀ {τ : Hy ℝ} {m₀ h₀}, TracksWindow m c h τ m₀ h₀ wide →
        Matches (S h m) τ (S h₀ m₀))
      (hd : ∀ {m : Met} {h : Sheet}, h.Gentle m (-1) ξ → Decay (-1) (weight (-1) β * S h m)) :
      Ev (Decay (-1) (weight (-1) β * S h m)) := by
    have e : weight (-1) β = exponential (-β) := by funext; simp [weight, exponential]; ring
    rw [e] at hd ⊢
    refine ev_decay (h' := h) (g' := m) (by simp)
      (hw.raw.mono fun hr => (tame_exponential _).toFactor.mul (hf hr)) ?_
    intro τ
    obtain ⟨_, _, hw, hg⟩ := hc τ
    exact ⟨_, (matches_exponential tendsto_const_nhds).mul (hm hw), hd hg⟩
  filter_upwards [
    transfer Sheet.m _ (fun h => h.factor_m) (fun w => w.matches_m) (fun h => h.m_hi),
    transfer (fun h m => (h.m m)⁻¹) _ (fun h => h.factor_inv_m)
      (fun w => w.matches_inv_m) (fun h => h.m_lo),
    transfer Sheet.b _ (fun h => h.factor_b) (fun w => w.stepTracks.matches_b) (fun h => h.slow_b),
    transfer Sheet.a _ (fun h => h.factor_a) (fun w => w.stepTracks.matches_a) (fun h => h.slow_a)]
    with i h1 h2 h3 h4 using ⟨hg.pos, h1, h2, h3, h4⟩

end Rates

/-! ## Comparing the chambers -/

/-- Comparison at every echo of a standard model.
Target echo is an internal multiple of model echo. -/
structure Match (n q : ℕ) (p : Hy ℕ) (f : Hy Fabric) (g : Fabric) (c : Bool → Hy Corr) :
    Prop where
  basic : Course.Basic n q g
  seed : Ev (Seed p f)
  dvd : Ev (q ∣ p)
  corr (b) : Ev ((c b).shift (shift p) = c b ∧ ∀ z ∈ wide, (c b).Regular 4 z)
  weak (b) (k : Hy ℤ) : Weak uf (fun _ => Bichar.shift (shift (k*q)) (shrink b f))
    (fun _ => (c b).shift (shift (k*q))) (shrink b g) wide

theorem seed_shift {g : Fabric} {p : ℕ} (h : Seed p g) (b) :
    Bichar.shift (shift p) (shrink b g) = shrink b g := by
  have e : focus p g = g :=
    funext (by simpa only [neg_mul, one_mul] using! h.echo.int_mul (-1))
  rw [← shrink_focus, e]

def Aligned (q : ℕ) (τ : Hy ℝ) (a : ℝ) : Prop :=
  ∃ k : Hy ℤ, Near (𝓝 a) (τ - shift (k*q))

theorem Aligned.move {q : ℕ} {τ : Hy ℝ} {a} (h : Aligned q τ a) :
    Move (shift q) 0 τ a := by
  obtain ⟨k, hh⟩ := h
  exact ⟨_, k, hh, Ev.of_forall (by simp [shift_mul])⟩

theorem aligned_zero (q) : Aligned q 0 0 :=
  ⟨0, by simp only [zero_mul, Cyl.shift_zero, sub_zero]; exact tendsto_const_nhds⟩

namespace Match
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  (H : Match n q p f g c)
include H

theorem aligned (τ : Hy ℝ) : ∃ a, Aligned q τ a := by
  obtain ⟨a, -, v, k, hv, he⟩ := exists_move_fixed (H.basic.per false).pos 0 τ
  refine ⟨a, k, near_change hv (he.mono fun e => ?_)⟩
  rw [e]; simp [shift_mul]

theorem repeats (b) :
    Ev (Sheet.Repeat (shrink b f) (c b) (sheet g b) (shift p)) := by
  filter_upwards [H.seed, H.dvd, H.corr b] with i h hd hc
  have hp := repeat_dvd (H.basic.per b) h.pos hd
  exact ⟨⟨hp.pos, seed_shift h b, hp.sheet⟩, hc.1⟩

variable [BasinAPI]

theorem model {τ : Hy ℝ} {a} (ha : Aligned q τ a) (b) :
    Model 2 False (shrink b f) (c b) (sheet g b) τ
      (Bichar.shift a (shrink b g)) ((sheet g b).shift a) wide := by
  have hs := ((H.basic.ha b).arena_shift a).setting
  refine ⟨⟨hs.valid, fun s x hx => disk_subset (shell_eq_disk ▸ hs.pt_mem _ _), ?_⟩,
    ⟨_, hs.periodic⟩, (H.basic.valid b).locates.move ha.move (ev_const.mpr (H.basic.per b).sheet),
    ?_, False.elim⟩
  · obtain ⟨k, hk⟩ := ha
    have he : shiftRegion a wide = wide := by ext; simp [shiftRegion, wide, sp_add]
    simpa only [he, Bichar.shift_shift, Corr.shift_shift, sub_add_cancel]
      using (H.weak b k).shift hk.tendsto
  · intro y hy
    filter_upwards [tendsto_fst.eventually H.seed, tendsto_fst.eventually (H.corr b),
      tendsto_snd.eventually (wide_open.eventually_mem hy)] with z hs hc hz
    let : UIdx := z.1
    have hm := cd_shrink (by decide) hs.cd b
    exact ⟨(hm.comp (contDiff_id.add contDiff_const)).contDiffAt,
      (Corr.regular_shift ..).mpr (hc.2 _ (by simpa [wide, sp_add] using hz))⟩

end Match

theorem Seed.setting {g : Fabric} {p} (H : Seed p g)
    {b} {h : Sheet} (hv : h.Valid (shrink b g)) (hp : h.Periodic (shrink b g) (shift p))
    (hi : ∀ s x, h.r s x < 0.11 ∧ 0 < h.facing s x) :
    h.Setting (shrink b g) (shift p) 0 radius := by
  have hm := cd_shrink (by decide) H.cd b
  refine ⟨hv, hp, fun s x => (hi s x).2, fun s x => ⟨hv.pos ..,
    (hi s x).1.trans (by norm_num [radius])⟩,
    ⟨le_rfl, belt_pos belt_radius, ?_, fun h => (h rfl).elim, ?_⟩,
    fun _ _ => (hm.of_le (by decide)).contDiffAt⟩
  · intro z hz
    have hz' : z ∈ wide := disk_subset hz.2.2
    exact ⟨(hm.of_le (by decide)).contDiffAt, (wide_open.eventually_mem hz').mono
      fun _ h => (H.base b).sliced_i (le_of_lt h)⟩
  · intro z _ hz v hv hn
    rw [grad_dot]
    exact (H.base b).rad_i (hz ▸ belt_radius) v hv hn

namespace Match
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  (H : Match n q p f g c)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]

/-- Main arena persistence with window comparison. -/
theorem chamber (b) :
    (Ev (let h := sheet f b
      (∃ ξ < cap n, h.Arena (shrink b f) (shift p) radius ξ) ∧
      ∀ s x, h.r s x < 0.11)) ∧
    ∀ {τ : Hy ℝ} {a}, Aligned q τ a →
      Tracks 1 ((sheet f b).corrected (c b)) τ ((sheet g b).shift a) := by
  obtain ⟨h, hc, -⟩ := TransferAPI.strict (k := 2) (σ := -1) False le_rfl (by simp)
    (H.repeats b) (fun τ => by
      obtain ⟨a, ha⟩ := H.aligned τ
      have hh := (H.basic.ha b).arena_shift a
      exact ⟨_, _, _, H.model ha b, gentle_five hh.setting.valid hh.gentle⟩)
  have tw {τ : Hy ℝ} {a} (ha : Aligned q τ a) : TracksWindow (shrink b f) (c b) h τ
      (Bichar.shift a (shrink b g)) ((sheet g b).shift a) wide := by
    have hm := H.model ha b
    exact ⟨hm.toWindow, hc.valid.mono fun hv => hv.raw,
      hc.tracks hm.valid.canonical hm.locates⟩
  have hi : Ev (∀ s x, h.r s x < 0.11 ∧ 0 < h.facing s x) := by
    apply ev_forall.mpr
    intro s
    apply ev_forall.mpr
    intro x
    obtain ⟨a, ha⟩ := H.aligned s
    obtain ⟨x₀, hx, hxn⟩ := near_angle (x := angle x) (Ev.of_forall (rad_angle x))
    have hw := (tw ha).near_state hx (show Near (𝓝 (0 : ℝ)) 0 from tendsto_const_nhds) hxn
    simp only [zero_add, Sheet.shift] at hw
    have hf := H.basic.facing b a x₀
    rw [facing, angle_eq hx] at hf
    filter_upwards [hc.valid, hw.tendsto.fst_nhds.eventually (gt_mem_nhds (H.basic.small b a x₀)),
      (hw.tendsto.snd_nhds.dotProduct hxn.tendsto).eventually (lt_mem_nhds hf)]
      with i hv hr hf
    change (h.state (s, x)).1 < _ ∧ 0 < (h.state (s, x)).2 ⬝ᵥ angle x
    rw [← hv.canonical]
    exact ⟨hr, hf⟩
  have hs : Ev (h.Setting (shrink b f) (shift p) 0 radius) := by
    filter_upwards [H.seed, hc.valid, hc.periodic, hi] with i h hv hp hi using h.setting hv hp hi
  have hg := ev_gentle (fun τ => by
    obtain ⟨a, ha⟩ := H.aligned τ
    exact ⟨_, _, tw ha, ((H.basic.ha b).arena_shift a).gentle⟩)
  have ho := transfer_only (c b) (.inl rfl) (hs.mono fun h => ⟨_, h⟩) (fun τ => by
    obtain ⟨a, ha⟩ := H.aligned τ
    have hh := (H.basic.ha b).arena_shift a
    exact ⟨_, _, _, ⟨⟨_, shell_eq_disk ▸ disk_subset, (tw ha).toWindow⟩, (tw ha).tracks⟩,
      hh.setting, hh.gentle.gentle_strict, hh.only⟩)
  have har : Ev (h.Arena (shrink b f) (shift p) radius (H.basic.pace b)) := by
    filter_upwards [hs, hg, ho] with i hs hg ho using ⟨hs, hg, ho⟩
  constructor
  · filter_upwards [har, hi] with i har hi
    rw [canonical_sheet har]
    exact ⟨⟨_, H.basic.pace_lt b, har⟩, fun s x => (hi s x).1⟩
  · intro τ a ha z hz
    refine ((tw ha).tracks z hz).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually har] with z hh
    rw [canonical_sheet hh]

theorem target : Ev (Course.Basic n p f) := by
  filter_upwards [H.seed, eventually_all.mpr fun b => (H.chamber b).1] with i h hi
  exact ⟨h.pos, h.echo, h.cd, h.base, fun b => (hi b).1, fun b => (hi b).2⟩

theorem tracks (b) {τ : Hy ℝ} {a} (ha : Aligned q τ a) :
    TracksWindow (shrink b f) (c b) (sheet f b) τ
      (Bichar.shift a (shrink b g)) ((sheet g b).shift a) wide :=
  ⟨(H.model ha b).toWindow, H.target.mono fun h => (h.valid b).raw, (H.chamber b).2 ha⟩

theorem tw (b) :
    TracksWindow (shrink b f) (c b) (sheet f b) 0 (shrink b g) (sheet g b) wide := by
  simpa [Sheet.shift_zero] using H.tracks b (aligned_zero q)

theorem window (b) {τ : Hy ℝ} {a} (ha : Aligned q τ a) :
    ArenaWindow radius (sheet f b) (shrink b f) (c b) τ
      ((sheet g b).shift a) (Bichar.shift a (shrink b g)) :=
  ⟨⟨⟨_, shell_eq_disk ▸ disk_subset, (H.tracks b ha).toWindow⟩, (H.tracks b ha).tracks⟩,
    _, _, (H.basic.ha b).arena_shift a⟩

theorem rolls (b) : Rolls radius (sheet f b) (shrink b f) (c b) := by
  constructor
  · filter_upwards [H.target, H.corr b] with i h hc using ⟨_, _, h.ha b, hc.1⟩
  intro τ
  obtain ⟨_, ha⟩ := H.aligned τ
  exact ⟨_, _, H.window b ha⟩

theorem tail {b} {u : Sky} (hu : u.2 ≠ 0)
    {v : Hy Sky} (hv : Near (𝓝 u) v) (hd : Ev (v.1 ∈ disk)) :
    Tail radius (sheet f b) (shrink b f) (c b) 0 (sheet g b) (shrink b g)
      v.t v.phase u.t u.phase := by
  have w := H.window b (aligned_zero q)
  rw [Sheet.shift_zero, Bichar.shift_zero] at w
  refine (H.rolls b).tail w ?_ ((Sky.continuous_phase.tendsto u).comp hv.tendsto) hd hu
  simp only [sub_zero]
  exact (Sky.continuous_t.tendsto u).comp hv.tendsto

/-! ## Transfer of poles -/

variable (h : Course n q g)
include h

omit H [BasinAPI] [TransferAPI] [GentleTransferAPI] in
theorem gateMoves (b) {τ : Hy ℝ} {a} (ha : Aligned q τ a) :
    Follows (src g b) τ (fun s => src g b (s+a)) ∧
    Follows (sink g b) τ (fun s => sink g b (s+a)) := by
  have hv := (h.valid b).raw
  have hp := h.poles b
  exact ⟨(follows_zero (hp.ns.sourcePole.orbit.cd hv).continuous).move ha.move
      (ev_const.mpr hp.q_period),
    (follows_zero (hp.ns.sinkPole.orbit.cd hv).continuous).move ha.move
      (ev_const.mpr hp.r_period)⟩

theorem family (b) : NSFamily (shrink b f) (sheet f b) (-1) (src g b) (sink g b) where
  sign := by simp
  center τ := by
    obtain ⟨a, ha⟩ := H.aligned τ
    exact ⟨_, _, _, _, (H.tracks b ha).stepTracks, (h.poles b).ns.shift (h.valid b).raw a,
      gateMoves h b ha⟩

variable [DynamicsAPI]

theorem poles (b) : Ev (Poles f b p (src f b) (sink f b)) ∧
    AngularClose (src f b) (src g b) ∧ AngularClose (sink f b) (sink g b) := by
  have hp := h.poles b
  obtain ⟨q', r', cq, cr, pq, pr, hns⟩ :=
    DynamicsAPI.north_south (c b) (src := src g b) (sink := sink g b) (σ := -1) (by simp)
      (H.target.mono fun h' => h'.valid b) (H.target.mono fun h' => h'.per b)
      (H.dvd.mono (per_dvd hp.q_period)) (H.dvd.mono (per_dvd hp.r_period)) (fun τ => by
        obtain ⟨a, ha⟩ := H.aligned τ
        exact ⟨_, _, _, _, _, (H.tracks b ha).toWindow, (H.tracks b ha).tracks,
          hp.ns.shift (h.valid b).raw a, gateMoves h b ha⟩)
  have hp' : Ev (Poles f b p q' r') := by
    filter_upwards [hns, pq, pr] with i hn hq hr using ⟨hn, hq, hr⟩
  have he : Ev (src f b = q' ∧ sink f b = r') := by
    filter_upwards [H.target, hp'] with i h hp using h.eq_poles hp
  refine ⟨?_, fun s => near_change (cq s) (he.mono fun ⟨eq, _⟩ => by simp only [eq]),
    fun s => near_change (cr s) (he.mono fun ⟨_, er⟩ => by simp only [er])⟩
  filter_upwards [he, hp'] with i h hp
  rwa [h.1, h.2]

end Match

theorem near_dist {E : Type*} [PseudoMetricSpace E] {x y : Hy E} {z : E}
    (hx : Near (𝓝 z) x) (h : Near (𝓝 0) (dist y x)) :
    Near (𝓝 z) y :=
  hx.tendsto.congr_dist (h.tendsto.congr (fun _ => dist_comm ..))

namespace Match
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  (H : Match n q p f g c)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
variable [DynamicsAPI]

theorem near_poles (h : Course n q g) (b) {s} {t : Hy ℝ} (ht : Near (𝓝 s) t) :
    Near (𝓝 (src g b s)) (src f b t) ∧ Near (𝓝 (sink g b s)) (sink f b t) := by
  have hv := (h.valid b).raw
  have hp := (h.poles b).ns
  have hp' := (H.poles h b).2
  exact ⟨near_dist (((hp.sourcePole.orbit.cd hv).continuous.tendsto _).comp ht.tendsto)
      (hp'.1 t),
    near_dist (((hp.sinkPole.orbit.cd hv).continuous.tendsto _).comp ht.tendsto) (hp'.2 t)⟩

end Match

/-! ## Rank via an intermediate readout

We can test vertical variations of the away label in any time slice. We then
read variation of label and of positions from variation of phase at a fixed
time on the away branch. -/

def mark (g : Fabric) (b : Bool) (z : V 4) (t : ℝ) (v : V 3) :=
  awayLabel g b (z, v) t

def outPos (g : Fabric) (b : Bool) (z : V 4) (t : ℝ) (v : V 3) :=
  sp (away g b (z, v) t).1

def palm (g : Fabric) (b : Bool) (z : V 4) (t : ℝ) (v : V 3) :=
  (away g b (z, v) t).phase

@[simp] theorem rad_mark (g b z t v) : rad (mark g b z t v) = 1 :=
  rad_stamp _ _ (seat g b (z, v)) _

theorem cd_ray {m : Met} {s t} {e} (h : Lives m s e t) :
    ContDiffAt ℝ 1 (fun x => ray m s x t) e :=
  ((contDiffAt_const (c := s)).prodMk
    ((contDiffAt_id (x := e)).prodMk (contDiffAt_const (c := t)))).andThenCd h.cd1

namespace Start
variable [BasinAPI] [ChangeAPI]
  {n p : ℕ} {g : Fabric} {b : Bool} {z : V 4} {v : V 3} {s t : ℝ}
  (H : Start n p g b (z, v))
include H

theorem cd_palm (ht : t ≤ (seat g b (z, v)).t) :
    ContDiffAt ℝ 2 (palm g b z t) v :=
  ((((contDiffAt_const (c := z)).prodMk (contDiffAt_id (x := v))).prodMk
    (contDiffAt_const (c := t))).andThenCd (H.cd_away ht)).andThenCd Sky.cd_phase.contDiffAt

theorem palm_ne (ht : t ≤ (seat g b (z, v)).t) : (palm g b z t v).2 ≠ 0 :=
  (H.away_goes ht).livesTo.finish.2

theorem palm_disk (ht : t ≤ (seat g b (z, v)).t) : rad (palm g b z t v).1 ≤ radius :=
  (H.away_goes ht).finish

theorem palm_lives (hs : s ≤ (seat g b (z, v)).t) (ht : t ≤ (seat g b (z, v)).t) :
    Through (shrink (!b) g) disk s (palm g b z s v) t :=
  (H.away_goes hs).changeStart (H.away_goes ht)

theorem near_read (ht : t ≤ (seat g b (z, v)).t) :
    ∀ᶠ w in 𝓝 v, runs g (!b) (seat g b (z, w)) t :=
  ((H.cd_seat.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).prodMk
    continuousAt_const).eventually (H.away_goes ht).livesTo.eventually

theorem palm_ray (hs : s ≤ (seat g b (z, v)).t) (ht : t ≤ (seat g b (z, v)).t) :
    palm g b z t =ᶠ[𝓝 v] (fun w => ray (shrink (!b) g) s (palm g b z s w) t) := by
  filter_upwards [H.near_read hs, H.near_read ht] with w hs ht
  exact (congrArg Sky.phase (hs.comp ht)).symm.trans (Sky.phase_atTime ..)

theorem outPos_D (hs : s ≤ (seat g b (z, v)).t) (ht : t ≤ (seat g b (z, v)).t) (w) :
    fderiv ℝ (outPos g b z t) v w =
      (phaseD (ray (shrink (!b) g)) s (palm g b z s v) t (fderiv ℝ (palm g b z s) v w)).1 := by
  have hf := ((H.cd_palm hs).differentiableAt (by decide)).hasFDerivAt
  have hg := ((cd_ray (H.palm_lives hs ht).lives).differentiableAt one_ne_zero).hasFDerivAt
  have he := ((hg.comp _ hf).congr_of_eventuallyEq (H.palm_ray hs ht)).fst
  exact DFunLike.congr_fun he.fderiv w

variable [RayAPI] [LabelAPI]

theorem cd_mark (t) : ContDiffAt ℝ 1 (mark g b z t) v :=
  (((contDiffAt_const (c := z)).prodMk (contDiffAt_id (x := v))).prodMk
    (contDiffAt_const (c := t))).andThenCd (H.cd_awayLabel t)

theorem mark_ker (s t w) (hw : fderiv ℝ (mark g b z s) v w = 0) :
    fderiv ℝ (mark g b z t) v w = 0 := by
  let F (x : V 3) := (sheet g (!b)).step (shrink (!b) g) s x t
  let y := mark g b z s v
  have hc : ContDiffAt ℝ 1 F y :=
    ((contDiffAt_const (c := s)).prodMk
      ((contDiffAt_id (x := y)).prodMk (contDiffAt_const (c := t)))).andThenCd
      ((H.valid _).raw.cd_step s (rad_mark ..) t)
  have e : mark g b z t = F ∘ mark g b z s :=
    funext fun _ => ((H.valid _).raw.step_comp ..).symm
  rw [e, fderiv_comp v (hc.differentiableAt one_ne_zero)
      ((H.cd_mark s).differentiableAt one_ne_zero)]
  simp [hw]

omit [RayAPI] in
theorem via_palm (ht : t ≤ (seat g b (z, v)).t) :
    mark g b z t =ᶠ[𝓝 v] (sheet g (!b)).label (shrink (!b) g) t ∘ palm g b z t := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually H.near,
    H.near_read ht] with w h hw
  dsimp only [id_eq] at h
  dsimp only [Function.comp, palm, away]
  rw [Sky.phase_atTime]
  exact ((H.ha _).labeling.label_ray
    (h.approaches h.seat_rad.le h.seat_ne) hw.raw).symm

theorem mark_palm (ht : t ≤ (seat g b (z, v)).t) (s w) :
    fderiv ℝ (mark g b z s) v w = 0 ↔
      fderiv ℝ ((sheet g (!b)).label (shrink (!b) g) t) (palm g b z t v)
        (fderiv ℝ (palm g b z t) v w) = 0 := by
  refine Iff.trans ⟨H.mark_ker s t w, H.mark_ker t s w⟩ ?_
  have ha := (H.ha (!b)).approaches t (H.palm_disk ht) (H.palm_ne ht)
  have hc : ContDiffAt ℝ 1 ((sheet g (!b)).label (shrink (!b) g) t) (palm g b z t v) :=
    ((contDiffAt_const (c := t)).prodMk
      (contDiffAt_id (x := palm g b z t v))).andThenCd ((H.ha _).labeling.label_cd ha)
  rw [(H.via_palm ht).fderiv_eq, fderiv_comp v
    (hc.differentiableAt one_ne_zero) ((H.cd_palm ht).differentiableAt (by decide))]
  rfl

end Start

/-! ## Sufficient intermediate comparison -/

def Well (c : Corr) := ∀ z ∈ wide, c.Regular 1 z

/-- Model and target launches being compared. One tracking window and
rolling arena control suffice; other windows needn't track this model as
they would in a Match.
No uniform rail or launch-angle regularity is needed. -/
structure Compare (n q : ℕ) (p : Hy ℕ) (f : Hy Fabric) (g : Fabric) (c : Bool → Hy Corr)
    (b : Bool) (z : V 4) (v : V 3) (z' : Hy (V 4)) (v' : Hy (V 3)) : Prop where
  well (d) : Ev (Well (c d))
  rolls (d) : Rolls radius (sheet f d) (shrink d f) (c d)
  tw (d) : TracksWindow (shrink d f) (c d) (sheet f d) 0 (shrink d g) (sheet g d) wide
  start : Start n q g b (z, v)
  nearZ : Near (𝓝 z) z'
  nearV : Near (𝓝 v) v'
  targetLaunch : Ev (Start n p f b (z', v'))

namespace Compare
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  {b : Bool} {z : V 4} {v : V 3} {z' : Hy (V 4)} {v' : Hy (V 3)}
  (H : Compare n q p f g c b z v z' v')

/-- Data for testing via an intermediate read point on the away branch. -/
structure Bridge (s : ℝ) (H : Compare n q p f g c b z v z' v') : Prop where
  earlier : s < (seat g b (z, v)).t
  seatTime : Near (𝓝 (seat g b (z, v)).t) (seat f b (z', v')).t
  read : Near (𝓝 (palm g b z s v)) (palm f b z' s v')
  readD {w} {w' : Hy (V 3)} : Near (𝓝 w) w' →
    Near (𝓝 (fderiv ℝ normed (palm g b z s v) (fderiv ℝ (palm g b z s) v w)))
      (fderiv ℝ (normed ∘ (c (!b)).dress s) (palm f b z' s v')
        (fderiv ℝ (palm f b z' s) v' w'))
  pos {t} {t' : Hy ℝ} : t ≤ (seat g b (z, v)).t → Near (𝓝 t) t' →
    TendsCAt 1 uf (fun _ => outPos f b z' t') (outPos g b z t) v

end Compare

section LimitTools
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {f : Hy (E → F)} {g : E → F} {x v : E} {y w : Hy E}

theorem near_fd (h : TendsCAt k uf (@f) g x) (hk : 1 ≤ k) (hy : Near (𝓝 x) y) :
    Near (𝓝 (fderiv ℝ g x)) (fderiv ℝ f y) :=
  (h.tendsto_fderiv hk).comp (tendsto_id.prodMk hy.tendsto)

theorem near_fd_apply (h : TendsCAt k uf (@f) g x) (hk : 1 ≤ k) (hy : Near (𝓝 x) y)
    (hw : Near (𝓝 v) w) :
    Near (𝓝 (fderiv ℝ g x v)) (fderiv ℝ f y w) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (fderiv ℝ g x, v)).comp
    ((near_fd h hk hy).tendsto.prodMk_nhds hw.tendsto)

end LimitTools

theorem earlier_near {x : ℝ} {y z : Hy ℝ} (hy : Near (𝓝 x) y) (hz : Ev (z ≤ y)) :
    (∃ w ≤ x, Near (𝓝 w) z) ∨ Near atBot z := by
  refine or_iff_not_imp_right.mpr fun h => ?_
  obtain ⟨a, ha⟩ := not_forall.mp (mt tendsto_atBot.mpr h)
  obtain ⟨w, -, hw⟩ := near_of_isCompact (x := z) (isCompact_Icc (a := a) (b := x+1)) (by
    have hn : Ev (¬ z ≤ a) := ev_not.mpr ha
    filter_upwards [hn, hz, hy.ev (ge_mem_nhds (show x < x+1 by simp))]
      with i h1 h2 h3 using ⟨le_of_not_ge h1, h2.trans h3⟩)
  exact ⟨w, le_of_tendsto_of_tendsto hw.tendsto hy.tendsto hz, hw⟩

namespace Compare.Bridge
variable [BasinAPI] [RayAPI] [GentleTransferAPI] [ChangeAPI] [LabelAPI]
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  {b : Bool} {z : V 4} {v : V 3} {z' : Hy (V 4)} {v' : Hy (V 3)}
  {H : Compare n q p f g c b z v z' v'}
  {s} (B : Bridge s H) (h : View g b z v)
include B h

/-- Transfer tests in one direction transverse to launch momentum. -/
theorem direction {w} {w' : Hy (V 3)} (hor : v ⬝ᵥ w = 0) (hne : w ≠ 0)
    (hw : Near (𝓝 w) w') :
    Ev (fderiv ℝ (mark f b z' (z' 0)) v' w' ≠ 0 ∧
      ∀ t ≤ (seat f b (z', v')).t, fderiv ℝ (outPos f b z' t) v' w' ≠ 0) := by
  have he := B.seatTime.ev (le_mem_nhds B.earlier)
  have hn₀ : fderiv ℝ (mark g b z (z 0)) v w ≠ 0 := fun e => hne (h.rank w hor e)
  have hn := (H.start.mark_palm B.earlier.le (z 0) w).not.mp hn₀
  have tw := H.tw (!b)
  have hwnd : ArenaWindow radius (sheet f (!b)) (shrink (!b) f) (c (!b)) 0
      (sheet g (!b)) (shrink (!b) g) :=
    ⟨⟨⟨_, shell_eq_disk ▸ disk_subset, tw.toWindow⟩, tw.tracks⟩, _, _, H.start.ha _⟩
  have htail := (H.rolls (!b)).tail hwnd
    (show Near (𝓝 s) (s-0) by simp only [sub_zero]; exact tendsto_const_nhds) B.read
    ((H.targetLaunch.and he).mono fun ⟨hh, he⟩ => hh.palm_disk he) (H.start.palm_ne B.earlier.le)
  have hv := htail.variation hn _ (B.readD hw)
  apply Ev.and
  · filter_upwards [H.targetLaunch, he, hv.1] with i hh he hn
    exact (hh.mark_palm he (z' 0) w').not.mpr hn
  refine ev_forall.mpr (fun t => ev_imp.mpr (fun ht => ?_))
  rcases earlier_near B.seatTime ht with ⟨t₀, h₀, ht⟩ | ht'
  · exact (near_fd_apply (B.pos h₀ ht) le_rfl H.nearV hw).ev
      (eventually_ne_nhds (fun e => hne (h.lens _ h₀ w hor e)))
  · have hv := hv.2 t (by simpa using ht')
    filter_upwards [H.targetLaunch, he, ht, hv] with i hh he ht hv
    rwa [hh.outPos_D he ht]

theorem view : Ev (View f b z' v') := by
  have hk : Ev (∀ w', w' ≠ 0 → v' ⬝ᵥ w' = 0 →
      fderiv ℝ (mark f b z' (z' 0)) v' w' ≠ 0 ∧
      ∀ t ≤ (seat f b (z', v')).t, fderiv ℝ (outPos f b z' t) v' w' ≠ 0) := by
    refine ev_forall.mpr (fun w' => ev_imp.mpr (fun hn => ev_imp.mpr (fun ho => ?_)))
    obtain ⟨w, hunit, hw⟩ := near_angle (x := dir w') (hn.mono fun hw => rad_dir hw)
    have hor : v ⬝ᵥ w = 0 := tendsto_nhds_unique (H.nearV.tendsto.dotProduct hw.tendsto)
      (tendsto_const_nhds.congr' (by filter_upwards [ho] with i ho; simp [dir, ho]))
    filter_upwards [B.direction h hor (unit_ne hunit) hw] with i h
    exact ⟨fun e => h.1 (by rw [dir, map_smul, e, smul_zero]),
      fun t ht e => h.2 t ht (by rw [dir, map_smul, e, smul_zero])⟩
  filter_upwards [hk] with i hk
  exact ⟨fun t ht w ho e => by_contra fun hn => (hk w hn ho).2 t ht e,
    fun w ho e => by_contra fun hn => (hk w hn ho).1 e⟩

end Compare.Bridge

def BridgePrinciple : Prop :=
  ∀ {n q p f g c b z v z' v'} (H : Compare n q p f g c b z v z' v'),
    ∃ s, Compare.Bridge s H

section
variable [BasinAPI] {n : ℕ} {p : Hy ℕ} {f : Hy Fabric}

/-- A tracking window can be used after refocusing. -/
theorem refocus_tracks (hf : Ev (Course.Basic n p f)) (j : Hy ℤ)
    {d : Bool} {c : Hy Corr} {τ : Hy ℝ} {m : Met} {h : Sheet}
    (w : TracksWindow (shrink d f) c (sheet f d) (τ + shift j) m h wide) :
    TracksWindow (shrink d (focus j f)) (c.shift (shift j)) (sheet (focus j f) d) τ m h wide := by
  refine ⟨⟨w.valid, w.inside, ?_⟩, hf.mono fun e => ((refocus e _).good.valid d).raw, ?_⟩
  · simpa only [shrink_focus, Bichar.shift_shift, Corr.shift_shift] using w.weak
  intro x hx
  refine (w.tracks x hx).congr ?_ EventuallyEq.rfl
  filter_upwards [tendsto_fst.eventually hf] with z hz
  rw [(refocus hz _).sheet_eq, ← corrected_shift, ← Sheet.shift_add, add_comm]

/-- Track transfer with a net of windows. The target chambers, shifted by
an internal tick count, are each tracked by the corresponding chamber of
a model; the shift places the launch time under consideration in finite
range. Different times may use different models.
-/
theorem track_of_windows [RayAPI] [GentleTransferAPI] [LabelAPI] [ChangeAPI]
    (bp : BridgePrinciple) {b : Bool} {x : V 3} {y : Hy (V 3)} (hy : Near (𝓝 x) y)
    (target : Ev (Course.Basic n p f))
    (c : Bool → Hy Corr) (corr : ∀ d, Ev ((c d).shift (shift p) = c d ∧ Well (c d)))
    (net : ∀ t : Hy ℝ, ∃ (s : ℝ) (j : Hy ℤ) (q : ℕ) (g : Fabric),
      Near (𝓝 s) (t - shift j) ∧ Course.Basic n q g ∧ Track g b x ∧
      ∀ d, TracksWindow (shrink d f) (c d) (sheet f d) (shift j) (shrink d g) (sheet g d) wide) :
    Ev (Track f b y) := by
  -- On any tick translate: arena comparisons on all windows (since the
  -- net has finite gaps). In the home chamber we can transfer the rail.
  have atTick (k : Hy ℤ) (d) :
      Rolls radius (sheet (focus k f) d) (shrink d (focus k f)) ((c d).shift (shift k)) ∧
      (d = b → Ev ((sheet (focus k f) d).Rail (shrink d (focus k f)) radius y)) := by
    have arena : Ev (∃ P ξ,
        (sheet (focus k f) d).Arena (shrink d (focus k f)) P radius ξ ∧
        ((c d).shift (shift k)).shift P = (c d).shift (shift k)) := by
      filter_upwards [target, corr d] with i hf hc
      exact ⟨_, _, (refocus hf _).good.ha d,
        by rw [Corr.shift_shift, add_comm, ← Corr.shift_shift, hc.1]⟩
    have freeze (τ : Hy ℝ) : ∃ h m,
        ArenaWindow radius (sheet (focus k f) d) (shrink d (focus k f))
          ((c d).shift (shift k)) τ h m ∧ (d = b → h.Rail m radius x) := by
      obtain ⟨s, j, _, g, ha, hg, hx, w⟩ := net (τ + shift k)
      have tw := (w d).shift ha
      rw [show shiftRegion s wide = wide by ext; simp [shiftRegion, wide, sp_add]] at tw
      simp only [sub_add_cancel] at tw
      have tw := refocus_tracks target k tw
      refine ⟨_, _, ⟨⟨⟨_, shell_eq_disk ▸ disk_subset, tw.toWindow⟩, tw.tracks⟩,
        _, _, (hg.ha d).arena_shift s⟩, ?_⟩
      rintro rfl
      exact (rail_shift ..).mpr hx.rail
    constructor
    · refine ⟨arena, fun τ => ?_⟩
      obtain ⟨_, _, hw, _⟩ := freeze τ
      exact ⟨_, _, hw⟩
    · refine fun h => transfer_rail _ hy arena fun τ => ?_
      obtain ⟨_, _, hw, hr⟩ := freeze τ
      exact ⟨_, _, hw, hr h⟩
  -- It remains to check the away tests at any launch. Use the nearby
  -- pair of window models from the net for this launch.
  suffices hv : Ev (∀ t v, rad v = 1 → View f b (tx t y) v) by
    filter_upwards [(atTick 0 b).2 rfl, hv] with i hr hv
    exact ⟨by simpa [focus] using hr,
      fun t v h => (hv t v h).lens, fun t v h => (hv t v h).rank⟩
  refine ev_forall.mpr (fun t => ev_forall.mpr (fun v => ev_imp.mpr (fun hu => ?_)))
  obtain ⟨s, j, q, g, ht, hg, hx, hw⟩ := net t
  obtain ⟨w, hu₀, hv⟩ := near_angle hu
  have h0 : Start n q g b (tx s x, w) := ⟨hg, (hx.rail s).gap, unit_ne hu₀⟩
  have hf : Ev (Start n p (focus j f) b (tx (t - shift j) y, v)) := by
    filter_upwards [target, (atTick j b).2 rfl, hu] with i h hr hu
    exact ⟨(refocus h _).good, (hr _).gap, unit_ne hu⟩
  have hz : Near (𝓝 (tx s x)) (tx (t-shift j) y) :=
    ((txCLE 3).continuous.tendsto _).comp (ht.tendsto.prodMk_nhds hy.tendsto)
  have well (d) : Ev (Well ((c d).shift (shift j))) := by
    refine (corr d).mono fun h z hz => ?_
    rw [Corr.regular_shift]
    exact h.2 _ (by simpa [wide, sp_add] using hz)
  obtain ⟨_, hb⟩ := bp ⟨well, fun d => (atTick j d).1,
    fun d => refocus_tracks target j (by simpa only [zero_add] using hw d), h0, hz, hv, hf⟩
  filter_upwards [hb.view (hx.view s hu₀), hf, target] with i hv hs hh
  simpa [← tx_add] using (refocus hh _).view hs hv

end

namespace Match
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI] [LabelAPI] [ChangeAPI]
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  (H : Match n q p f g c)
include H

theorem track_from (bp : BridgePrinciple) {b x} (hx : Track g b x)
    {y : Hy (V 3)} (hy : Near (𝓝 x) y) : Ev (Track f b y) := by
  refine track_of_windows bp hy H.target c
    (fun d => (H.corr d).mono fun h => ⟨h.1, fun z hz => (h.2 z hz).of_le (by decide)⟩)
    (fun t => ?_)
  obtain ⟨s, j, ht⟩ := H.aligned t
  refine ⟨_, _, _, _, ht, H.basic, hx, fun d => ?_⟩
  have a : Aligned q (shift (j*q)) 0 :=
    ⟨j, by simp only [sub_self]; exact tendsto_const_nhds⟩
  simpa [Sheet.shift_zero] using H.tracks d a

theorem bare_from (bp : BridgePrinciple) (h : Course.Bare n q g) :
    Ev (Course.Bare n p f) := by
  filter_upwards [H.target,
    eventually_all.mpr (fun b => H.track_from bp (h.track b)
      (show Near (𝓝 (0 : V 3)) 0 from tendsto_const_nhds))] with i h ht
  exact ⟨h, ht⟩

theorem course_from [DynamicsAPI] (bp : BridgePrinciple) (h : Course n q g) :
    Ev (Course n p f) := by
  filter_upwards [H.bare_from bp h.toBare,
    eventually_all.mpr (fun b => (H.poles h b).1)] with i h hp
  exact ⟨h, hp⟩

end Match
end Flight
end PRS
end

/-!
# Bridge across the swap

PRS I.E, IV. We prove the through-ray comparison required in `Arena`, for weakly
converging chamber metrics.

At the home launch we have vertical C¹ convergence for the dress by assumption.
So at fixed ring crossing radii in the overlap, the spacetime locations converge
in vertical C¹, using projective corrected flow and simple passage. In particular,
the swapped locations at two distinct radii have this convergence. But we have
imposed no compatibility assumption about the corrections on both sides; so
a priori we only know C⁰ convergence of the new momentum.

Take the two radii to be the endpoints of a tiny interval at the start of the
overlap. Varying the *corrected unit* momentum at the seat (the starting event
in away coordinates), the position at the second swapped time has injective
derivative on the momentum sphere (short lens property). Moreover this observation
map converges in C¹, thanks to corrected flow comparison in the away chamber.
Thus vertical C¹ convergence upgrades to include this corrected unit momentum.
Now the same flow comparison propagates it.

Finally apply this to the strong metric convergence, and assemble the Course API.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

section Helpers
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {f' : Hy (E → F)} {x : E}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.eqNear {k : ℕ∞ω} {g : E → F} {g' : Hy (E → F)}
    (h : TendsCAt k uf @f' f x)
    (he : ∀ y : Hy E, Near (𝓝 x) y → Ev (f' y = g' y))
    (he₀ : f =ᶠ[𝓝 x] g) :
    TendsCAt k uf @g' g x :=
  h.congr ((eventually_prod_near (fun a => f' a = g' a)).mpr he) he₀

/-- IFT for upgrading convergence of known solutions to overdetermined systems. -/
theorem upgrade [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ G]
    {R : E × F → G} {R' : Hy (E × F → G)}
    (h : TendsCAt 1 uf @R' R (x, f x))
    (hd : ∀ v, fderiv ℝ (fun b => R (x, b)) (f x) v = 0 → v = 0)
    (hc : ContinuousAt f x)
    (he : ∀ᶠ u in 𝓝 x, R (u, f u) = 0)
    (ht : ∀ u : Hy E, Near (𝓝 x) u →
      Near (𝓝 (f x)) (f' u) ∧ Ev (R' (u, f' u) = 0)) :
    TendsCAt 1 uf @f' f x := by
  obtain ⟨L, hL⟩ := (fderiv ℝ (fun b => R (x, b)) (f x)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr hd)
  let π := L.toContinuousLinearMap
  refine (h.andThen π.contDiff.contDiffAt.tendsCAt).implicit le_rfl ?_
    ((tendsto_prod_near ..).mpr fun u hu => (ht u hu).1) hc ?_
    (he.mono fun _ h => by rw [h, map_zero])
  · have cd := ((contDiffAt_const (c := x)).prodMk (contDiffAt_id (x := f x))).andThenCd h.contDiffAt
    have hf := π.hasFDerivAt.comp _ (cd.differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨ContinuousLinearEquiv.refl .., Eq.symm
      (hf.fderiv.trans (DFunLike.ext _ _ fun u => ?_))⟩
    exact DFunLike.congr_fun hL u
  · exact (eventually_prod_near (fun u => π (R' (u, f' u)) = 0)).mpr fun u hu =>
      (ht u hu).2.mono fun e => by rw [e, map_zero]
end Helpers

/-! ## Finite comparison helpers -/

abbrev channel (g : Fabric) (b : Bool) (u : Sky) :=
  u.ThroughTo (shrink b g) wide

theorem to_channel {g b u t} (h : goes g b u t) : channel g b u t :=
  h.raw.mono disk_subset

theorem well_unit : Well Corr.unit := fun _ _ => Corr.regular_unit ..

/-- Corrected unit state. -/
def posted (c : Corr) (u : Sky) := normed (c.dress u.t u.phase)

namespace Well
variable {g : Fabric} {b : Bool} {u : Sky} {t : ℝ} {c : Corr}
  (hc : Well c)
include hc

@[elab_without_expected_type]
theorem run (h : channel g b u t) :
    pcRay (shrink b g) c u.t (posted c u) t = posted c (home g b u t) := by
  have hs := hc _ h.raw.start
  have hl := clives_dress.mpr (h.raw.mono (fun _ hz => hc _ hz))
  unfold posted
  rw [hl.pc_normed, pcRay, cRay_dress hs.fiber, home, Sky.phase_atTime]
  rfl

theorem unit (h : channel g b u t) : rad (posted c u).2 = 1 :=
  rad_normed ((hc _ h.raw.start).fiber.dress_ne h.livesTo.start.2)
end Well

@[simp] theorem posted_fst (c u) : (posted c u).1 = sp u.1 := rfl

namespace Compare
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  {d : Bool} {z : V 4} {v : V 3} {z' : Hy (V 4)} {v' : Hy (V 3)}
  (H : Compare n q p f g c d z v z' v')
include H

theorem weak_zero (b) : Weak uf (fun _ => shrink b f) (@c b) (shrink b g) wide := by
  simpa [Corr.shift_zero] using (H.tw b).weak

variable {b : Bool} {u : Sky} {u' : Hy Sky}

theorem finite_ray {t} (h : goes g b u t)
    (hu : Near (𝓝 u) u') {t' : Hy ℝ} (ht : Near (𝓝 t) t') :
    Near (𝓝 (home g b u t)) (home f b u' t') ∧ Ev (channel f b u' t') := by
  have hw := (H.weak_zero b).toLite
  have hl := (to_channel h).raw
  have hs := (hu.map_nhds Sky.continuous_t.continuousAt).tendsto
  have hp := (hu.map_nhds Sky.continuous_phase.continuousAt).tendsto
  have hr := hw.tendsto_ray hl hs hp ht.tendsto
  exact ⟨((Sky.cd_ofPhase (k := 0)).continuous.tendsto _).comp (ht.tendsto.prodMk_nhds hr),
    hw.tends_through hl hs hp ht.tendsto⟩

theorem near_post (hd : u.1 ∈ disk) (hne : u.2 ≠ 0) (hu : Near (𝓝 u) u') :
    Near (𝓝 (posted Corr.unit u)) (posted (c b) u') := by
  have hs := hu.map_nhds Sky.continuous_t.continuousAt
  have hp := hu.map_nhds Sky.continuous_phase.continuousAt
  have hd : tx u.t u.phase.1 ∈ wide := by rw [Sky.tx_phase]; exact disk_subset hd
  exact tendsto_normed ((H.weak_zero b).corr.tendsto_dress hd hne hs.tendsto hp.tendsto) hne

theorem near_across [ChangeAPI] (hd : rpos u.1 ∈ collar) (hne : u.2 ≠ 0)
    (hu : Near (𝓝 u) u') :
    Near (𝓝 (acrossSky g b u)) (acrossSky f b u') := by
  exact (tendsOnSky (k := 0) (H.start.swapAt b hd) ((cd_swap hd).of_le (by decide))
    hne ((H.weak_zero b).metric _ (disk_subset hd.2))).near hu

end Compare

/-! ## Home vertical convergence -/

namespace Compare
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  {b : Bool} {z : V 4} {v : V 3} {z' : Hy (V 4)} {v' : Hy (V 3)}
  (H : Compare n q p f g c b z v z' v')
include H

theorem near_launch : Near (𝓝 ((z, v) : Sky)) (z', v') := H.nearZ.prodMk H.nearV

theorem changeV {w : Hy (V 3)} (hw : Near (𝓝 v) w) : Compare n q p f g c b z v z' w := by
  refine { H with nearV := hw, targetLaunch := ?_ }
  filter_upwards [H.targetLaunch, hw.ev (eventually_ne_nhds H.start.ne)] with i h hn
  exact ⟨h.toBasic, h.inside, hn⟩

theorem vertical {t} (ht : goes g b (z, v) t) :
    TendsCAt 1 uf (fun _ (x : V 3 × ℝ) => (home f b (z', x.1) x.2).1)
      (fun x => (home g b (z, x.1) x.2).1) (v, t) := by
  have hh := H.weak_zero b
  have hw := (to_channel ht).raw
  have hs := H.nearZ.apply 0
  have hx := H.nearZ.map_nhds continuous_sp.continuousAt
  have hd := hh.corr.vertical' hw.start (tendsto_tx₄ hs.tendsto hx.tendsto) H.start.ne
  have hi := (tendsCAt_const hs.tendsto (x := (v, t))).prodMk
    (((tendsCAt_const hx.tendsto).prodMk (tendsCAt_fst.andThen hd)).prodMk tendsCAt_snd)
  have hp := (hi.andThen (hh.proj _ hw)).fst
  have hb := (tendsCAt_snd.prodMk hp).andThen (txCLE 3).contDiff.contDiffAt.tendsCAt
  refine hb.eqNear (fun y _ => ?_) .rfl
  filter_upwards [H.targetLaunch, H.well b] with i h hc
  have hw : tx (z' 0) (sp z') ∈ wide := by rw [tx_sp]; exact disk_subset h.hd
  change tx y.2 (cRay (shrink b f) (c b) (z' 0) ((c b).dress (z' 0) (sp z', y.1)) y.2).1 = _
  rw [cRay_dress ((hc _ hw).fiber)]
  rfl

variable [BasinAPI] {r : ℝ}

theorem passC (hr : r ∈ collar) :
    TendsCAt 1 uf (fun _ w => pass f b (z', w) r) (fun w => pass g b (z, w) r) v := by
  have hp := H.start.crossed hr
  have hth := hp.through H.start.hd hr.2
  let R (g : Fabric) (z : V 4) (x : V 3 × ℝ) := rpos (home g b (z, x.1) x.2).1 - r
  have hv : TendsCAt 1 uf (fun _ => R f z') (R g z) (v, pass g b (z, v) r) :=
    ((H.vertical hth).andThen (cd_rpos
      ((collar_pos hr).trans_eq hp.rad.symm)).tendsCAt).sub tendsCAt_fixed
  have hd : (fderiv ℝ (fun t => R g z (v, t)) (pass g b (z, v) r)).IsInvertible :=
    simple_inv (by simpa only [R, deriv_sub_const] using hp.transverse.ne')
  obtain ⟨t, s, hc, he, ht, hs, -⟩ := hv.exists_implicit le_rfl (sub_eq_zero.mpr hp.rad) hd
  refine hc.eqNear (fun w hw => ?_) ?_
  · have h := H.changeV hw
    have hn := hc.near hw
    rw [he] at hn
    filter_upwards [h.targetLaunch, (H.finite_ray hth h.near_launch hn).2, hw.index_pair.ev ht]
      with i h hl ht
    exact ((h.crossed hr).eq hl.livesTo).mp (sub_eq_zero.mp ht)
  · have hn := hc.contDiffAt.continuousAt.tendsto
    rw [he] at hn
    have hu := (tendsto_const_nhds (x := z)).prodMk_nhds (show Tendsto id _ (𝓝 v) from tendsto_id)
    filter_upwards [hs, hu.eventually H.start.near, (hu.prodMk_nhds hn).eventually hp.run.eventually]
      with w he hw hl
    exact ((hw.crossed hr).eq hl).mp (sub_eq_zero.mp he)

end Compare

/-- Swapped observation (at away radius r). -/
def glimpse (g : Fabric) (b : Bool) (u : Sky) (r : ℝ) :=
  swap.f (home g b u (pass g b u (invR r))).1

@[simp] theorem glimpse_t (g b u r) : glimpse g b u r 0 = awayPass g b u r := rfl
@[simp] theorem glimpse_radius (g b u) : glimpse g b u radius = (seat g b u).1 := rfl

namespace Compare
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  {b : Bool} {z : V 4} {v : V 3} {z' : Hy (V 4)} {v' : Hy (V 3)}
  (H : Compare n q p f g c b z v z' v')
include H
variable [BasinAPI]

theorem obs {r} (hr : r ∈ collar) :
    TendsCAt 1 uf (fun _ w => glimpse f b (z', w) r) (fun w => glimpse g b (z, w) r) v := by
  have hi := invR_mem hr
  have hh := H.vertical ((H.start.crossed hi).through H.start.hd hi.2)
  have h := cd_swap (H.start.at_collar hi)
  exact (tendsCAt_id.prodMk (H.passC hi)).andThen
    (hh.andThen (h.of_le (by decide)).tendsCAt)

theorem away_time {r} (hr : r ∈ collar) :
    TendsCAt 1 uf (fun _ w => awayPass f b (z', w) r) (fun w => awayPass g b (z, w) r) v :=
  (H.obs hr).andThen (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt.tendsCAt

theorem seat_time :
    TendsCAt 1 uf (fun _ w => (seat f b (z', w)).t) (fun w => (seat g b (z, w)).t) v :=
  H.away_time radius_mem

variable [ChangeAPI]

theorem near_seat : Near (𝓝 (seat g b (z, v))) (seat f b (z', v')) := by
  have hp := H.start.crossed enter_mem
  have h := H.finite_ray (hp.through H.start.hd enter_lt.le) H.near_launch
    ((H.passC enter_mem).near H.nearV)
  exact H.near_across (H.start.at_collar enter_mem) hp.run.finish.2 h.1

theorem near_posted : Near (𝓝 (posted Corr.unit (seat g b (z, v))))
    (posted (c (!b)) (seat f b (z', v'))) :=
  H.near_post H.start.seat_rad.le H.start.seat_ne H.near_seat

end Compare

/-! ## Two-point observation -/

/-- Test for a candidate posted momentum at the seat. -/
def residual (g : Fabric) (c : Corr) (b : Bool) (z : V 4) (r : ℝ) (x : V 3 × V 3) :=
  let u := (z, x.1)
  (rad x.2 - 1,
   (pcRay (shrink (!b) g) c (seat g b u).t ((seat g b u).phase.1, x.2) (awayPass g b u r)).1 -
      sp (glimpse g b u r))

def guess (g : Fabric) (c : Corr) (b : Bool) (z : V 4) (v : V 3) :=
  (posted c (seat g b (z, v))).2

namespace Start
variable [BasinAPI] [ChangeAPI]
  {n p : ℕ} {g : Fabric} {b : Bool} {z : V 4} {v : V 3} (H : Start n p g b (z, v))
include H

theorem solve {c} (hc : Well c) {r} (hr : r ∈ collar) :
    residual g c b z r (v, guess g c b z v) = 0 := by
  have ht := to_channel (H.away_goes (H.awayPass_le hr))
  refine Prod.ext (sub_eq_zero.mpr (hc.unit ht)) (sub_eq_zero.mpr ?_)
  have e := congrArg Prod.fst (hc.run ht)
  refine e.trans ?_
  change sp (away _ _ _ _).1 = _
  rw [H.matching hr]
  rfl

theorem posted_along {t} (ht : t ≤ (seat g b (z, v)).t) :
    Through (shrink (!b) g) wide (seat g b (z, v)).t (posted Corr.unit (seat g b (z, v))) t :=
  through_normed.mpr (to_channel (H.away_goes ht))

theorem guess_unit : rad (guess g Corr.unit b z v) = 1 :=
  rad_normed H.seat_ne

theorem guess_cont : ContinuousAt (guess g Corr.unit b z) v := by
  have hc := H.cd_seat.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hp := (Sky.continuous_phase.tendsto _).comp hc.tendsto
  exact ((diff_normed (e := (seat g b (z, v)).phase) H.seat_ne).continuousAt.tendsto.comp
    hp).snd_nhds

theorem observing_time [LensAPI] :
    ∃ r ∈ collar, Lens (shrink (!b) g) (seat g b (z, v)).t (posted Corr.unit (seat g b (z, v)))
      (awayPass g b (z, v) r) := by
  have hl := (H.posted_along le_rfl).lives.lens_punctured
  have hs := H.away_crossed radius_mem
  have hc := continuousAt_rad_home hs.run
  obtain ⟨t, ht, hlt, hr⟩ := ((hl.filter_mono (nhdsLT_le_nhdsNE _)).and
    ((eventually_mem_nhdsWithin).and (hc.continuousWithinAt.eventually
      (le_mem_nhds (enter_lt.trans_eq hs.rad.symm))))).exists
  have ha := H.away_goes (le_of_lt hlt)
  have hr : rpos (away g b (z, v) t).1 ∈ collar := ⟨hr, ha.finish⟩
  refine ⟨_, hr, ?_⟩
  rwa [← ((H.away_crossed hr).eq ha.livesTo).mp rfl]

end Start

/-- Taking the radial coordinate together with another observation. -/
theorem radial_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} {v} (hv : rad v = 1) (hf : DifferentiableAt ℝ f v)
    (y : E) (w) :
    fderiv ℝ (fun a => (rad a - 1, f a - y)) v w =
      (v ⬝ᵥ w, fderiv ℝ f v w) := by
  have hd := differentiableAt_rad (unit_ne hv)
  rw [((hd.hasFDerivAt.sub_const 1).prodMk (hf.hasFDerivAt.sub_const y)).fderiv]
  exact Prod.ext (by simp [fderiv_rad (unit_ne hv), dir, hv]) rfl

theorem lens_test [LensAPI] {m : Met} {s t} {e}
    (hl : Lives m s e t) (h : Lens m s e t) (hu : rad e.2 = 1) (y w)
    (hw : fderiv ℝ (fun a => (rad a - 1, (ray m s (e.1, a) t).1 - y)) e.2 w = 0) :
    w = 0 := by
  have hc := (((contDiffAt_const (c := e.1)).prodMk (contDiffAt_id (x := e.2))).andThenCd
    (cd_ray hl)).fst
  have he := (radial_test hu (hc.differentiableAt one_ne_zero) y w).symm.trans hw
  exact hl.lens_fderiv_iff.mp h w (congrArg Prod.fst he) (congrArg Prod.snd he)

namespace Compare
variable {n q : ℕ} {p : Hy ℕ} {f : Hy Fabric} {g : Fabric} {c : Bool → Hy Corr}
  {b : Bool} {z : V 4} {v : V 3} {z' : Hy (V 4)} {v' : Hy (V 3)}
  (H : Compare n q p f g c b z v z' v')
include H
variable [BasinAPI]

theorem seat_x :
    TendsCAt 1 uf (fun _ w => (seat f b (z', w)).phase.1) (fun w => (seat g b (z, w)).phase.1) v :=
  (H.obs radius_mem).andThen contDiff_sp.contDiffAt.tendsCAt

variable [ChangeAPI]

theorem tends_residual {r} (hr : r ∈ collar) :
    TendsCAt 1 uf (fun _ => residual f (c (!b)) b z' r)
      (residual g Corr.unit b z r) (v, guess g Corr.unit b z v) := by
  have hl := H.start.posted_along (H.start.awayPass_le hr)
  have hv := tendsCAt_fst (p := (v, guess g Corr.unit b z v)) (n := 1) (l := uf)
  have hs := (hv.andThen H.seat_time).prodMk
    (((hv.andThen H.seat_x).prodMk tendsCAt_snd).prodMk (hv.andThen (H.away_time hr)))
  have hb := (hs.andThen ((H.weak_zero (!b)).proj _ hl)).fst
  have he := contDiffAt_rad (unit_ne H.start.guess_unit) (k := 1)
  exact (((tendsCAt_snd (p := (v, guess g Corr.unit b z v))).andThen he.tendsCAt).sub
    (tendsCAt_fixed (c := (1 : ℝ)))).prodMk
    (hb.sub ((hv.andThen (H.obs hr)).andThen contDiff_sp.contDiffAt.tendsCAt))

variable [LensAPI]

theorem tends_guess :
    TendsCAt 1 uf (fun _ => guess f (c (!b)) b z') (guess g Corr.unit b z) v := by
  obtain ⟨r, hr, hl⟩ := H.start.observing_time
  refine upgrade (H.tends_residual hr) ?_ H.start.guess_cont ?_ ?_
  · intro w hw
    exact lens_test (H.start.posted_along (H.start.awayPass_le hr)).lives hl H.start.guess_unit
      (sp (glimpse g b (z, v) r)) w hw
  · exact ((continuousAt_const.prodMk continuousAt_id).eventually H.start.near).mono
      fun _ h => h.solve well_unit hr
  intro u hu
  have h := H.changeV hu
  refine ⟨h.near_posted.snd, ?_⟩
  filter_upwards [h.targetLaunch, H.well (!b)] with i h hc using h.solve hc hr

theorem seat_posted :
    TendsCAt 1 uf (fun _ u => posted (c (!b)) (seat f b (z', u)))
      (fun u => posted Corr.unit (seat g b (z, u))) v :=
  H.seat_x.prodMk H.tends_guess

theorem post_at {t} {t' : Hy ℝ} (ht : t ≤ (seat g b (z, v)).t) (ht' : Near (𝓝 t) t') :
    TendsCAt 1 uf (fun _ u => posted (c (!b)) (away f b (z', u) t'))
      (fun u => posted Corr.unit (away g b (z, u) t)) v := by
  have hh := H.start.away_goes ht
  have hs := H.seat_time.prodMk (H.seat_posted.prodMk (tendsCAt_const ht'.tendsto))
  have hp := hs.andThen ((H.weak_zero (!b)).proj _ (H.start.posted_along ht))
  refine hp.eqNear (fun w hw => ?_) ?_
  · filter_upwards [(H.finite_ray hh (H.changeV hw).near_seat ht').2, H.well (!b)]
      with i h hc using hc.run h
  · have hn := H.start.cd_seat.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact ((hn.prodMk continuousAt_const).eventually ((to_channel hh).eventually wide_open)).mono
      fun _ h => well_unit.run h
end Compare

/-! ## Reading from the away ray -/

theorem Start.postD [BasinAPI] [ChangeAPI] {n p} {g} {b} {z v} (H : Start n p g b (z, v))
    {s} (hs : s ≤ (seat g b (z, v)).t) {c} (hc : Well c) (w) :
    fderiv ℝ (fun u => posted c (away g b (z, u) s)) v w =
      fderiv ℝ (normed ∘ c.dress s) (palm g b z s v) (fderiv ℝ (palm g b z s) v w) := by
  let e := palm g b z s v
  have he := H.palm_ne hs
  have hr := hc (tx s e.1) (disk_subset (tx_mem_disk.mpr (H.palm_disk hs)))
  have hd := (((contDiffAt_const (c := s)).prodMk (contDiffAt_id (x := e))).andThenCd
    (hr.cd_dress he)).andThenCd (cd_normed (hr.fiber.dress_ne he))
  have hd : DifferentiableAt ℝ (normed ∘ c.dress s) e := hd.differentiableAt one_ne_zero
  exact DFunLike.congr_fun (fderiv_comp v hd ((H.cd_palm hs).differentiableAt (by decide))) w

theorem bridge [BasinAPI] [ChangeAPI] [LensAPI] : BridgePrinciple := by
  intro n q p f g c b z v z' v' H
  obtain ⟨s, hs⟩ := exists_lt (seat g b (z, v)).t
  have ht := H.seat_time.near H.nearV
  refine ⟨s, hs, ht, ?_, ?_, fun h h' => (H.post_at h h').fst⟩
  · have hh := H.finite_ray (H.start.away_goes hs.le) H.near_seat (.const s)
    exact hh.1.map_nhds Sky.continuous_phase.continuousAt
  intro w w' hw
  have hn := near_fd_apply (H.post_at hs.le (.const s)) le_rfl H.nearV hw
  rw [H.start.postD hs.le well_unit] at hn
  refine hn.congr ?_
  filter_upwards [H.targetLaunch, ht.ev (le_mem_nhds hs), H.well (!b)] with i h hs hc
  exact h.postD hs hc _

/-! ## Strong comparison setup -/

/-- Strong comparison against an echo and basic arena. -/
structure Calm (k n p : ℕ) (f : Hy Fabric) (g : Fabric) : Prop where
  five : 5 ≤ k
  basic : Course.Basic n p g
  cd : IsCd k g
  echo : Ev (Echo p f)
  gauge : (cdGauge k).Tendsto (@f) uf g

namespace Calm
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Calm k n p f g)
include H

theorem targetCd : Ev (IsCd k f) := by
  filter_upwards [H.gauge 1 one_pos] with i h
  simpa only [sub_add_cancel] using (CdBall.isCd h).add H.cd

theorem tends : TendsCOn k uf (fun _ => f) g X :=
  of_cdGauge_tendsto H.cd H.gauge

theorem base (b) : Ev (Base (face b f)) :=
  (H.basic.base b).stable_echo H.basic.pos (tendsCOn_face (finite_le _) H.tends b)
    (H.echo.mono fun h => h.face b)

theorem metr (b) (z) : TendsCAt k uf (fun _ => shrink b f) (shrink b g) z :=
  shrinkC H.tends b z

theorem strong : Strong (k-1) f g := by
  have hk := H.five
  refine ⟨by omega, eventually_all.mpr H.base, fun b z _ => ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact H.metr b z

theorem weak (b) :
    Weak uf (fun _ => shrink b f) (fun _ => Corr.unit) (shrink b g) wide := by
  have hk : (2 : ℕ∞ω) ≤ k := by exact_mod_cast (show 2 ≤ k from le_trans (by decide) H.five)
  exact (plus_of_tends ⟨wide_open, fun _ hz => H.basic.reg b hz, fun _ hz => H.strong.reg b hz,
    fun _ _ => (H.metr b _).of_le zero_le⟩ (fun _ _ => (H.metr b _).of_le hk)).toWeak

omit H in
theorem echo_eq {g : Fabric} {p} (h : Echo p g) (b) (k : ℤ) :
    Bichar.shift (shift (k*p)) (shrink b g) = shrink b g := by
  have e : focus (k*p) g = g := funext (by simpa only [neg_mul] using! h.int_mul (-k))
  rw [← shrink_focus, e]

theorem matching : Match n p p f g (fun _ => Corr.unit) where
  basic := H.basic
  seed := by
    filter_upwards [H.echo, H.targetCd, eventually_all.mpr H.base] with i he hc hb
    exact ⟨H.basic.pos, he, hc.of_le (by exact_mod_cast H.five), hb⟩
  dvd := Ev.of_forall (dvd_refl _)
  corr _ := Ev.of_forall ⟨rfl, fun _ _ => Corr.regular_unit ..⟩
  weak b _ := (H.weak b).congr (H.echo.mono fun he => (echo_eq he b _).symm) .rfl

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

theorem track {b x} {y : Hy (V 3)} (hx : Track g b x) (hy : Near (𝓝 x) y) :
    Ev (Track f b y) :=
  H.matching.track_from bridge hx hy

theorem bare (h : Course.Bare n p g) : Ev (Course.Bare n p f) :=
  H.matching.bare_from bridge h

theorem course [DynamicsAPI] (h : Course n p g) : Ev (Course n p f) :=
  H.matching.course_from bridge h

end Calm
end Flight

/-! ## Course API -/

open Flight

namespace Course

theorem robust_if {P : Fabric → Prop} {n p} {g} (h : Basic n p g)
    (ht : ∀ {f : Hy Fabric}, Calm 5 n p f g → Ev (P f)) :
    ∃ ε > 0, ∀ f, cdGauge 5 (f - g) ε → Echo p f → P f := by
  by_contra! hc
  obtain ⟨r, hr⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hr' : Ev (0 < r) := hr.mem_of_within
  obtain ⟨f, hf⟩ := ev_exists.mp (hr'.mono (fun hr => hc _ hr))
  refine ev_not.mp (hf.mono fun h => h.2.2) (ht ⟨le_rfl, h, h.cd, hf.mono (fun h => h.2.1), ?_⟩)
  intro ε hε
  filter_upwards [hf, hr.of_within.ev (ge_mem_nhds hε)] with i hf hr
  exact CdBall.mono hf.1 hr

theorem makeCourse [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
    [ChangeAPI] [LensAPI] [LabelAPI] [DynamicsAPI] : API where
  sheet_eq := canonical_sheet
  sheet_eq_of_valid H _ _ := H.eq_valid
  poles_eq H _ _ _ := H.eq_poles
  mono h := h.larger
  bare_mono h := h.larger
  robust h := robust_if h.toBasic fun H => H.course h
  bare_robust h := robust_if h.toBasic fun H => H.bare h
  transfer {n g p f} h ht hc := by
    choose c hcorr hw using hc
    have H : Match n 1 p f g c := {
      basic := h.toBasic
      seed := ht.mono fun ⟨hp, he, hd, hb⟩ => ⟨hp, he, hd, hb⟩
      dvd := Ev.of_forall (one_dvd _)
      corr := hcorr
      weak := fun b k => hw b _
    }
    exact H.course_from bridge h

end Course

end PRS
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Course.makeCourse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
