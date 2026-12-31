module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.After
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.FinaleCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.RadioEcho
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.RadioPlay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Scratch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Head
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Blending the fast wave into the capsule

The aligned difference between the fast term and its candidate cusp is
called the fizz, at both plain and tangent level. This file proves two
estimates. For both we assume the `Nectar` inputs for the candidate cusp:
readiness and, at each parameter, `Motif` (ordinary smoothness, echoes,
stack support, ...).

* `Nectar.blends`, `blends_d`: pointwise fine value estimates near the red,
  given matching radio recording at a single parameter (`FizzHeard`).
  The gain is limited by the playback error and by the 0.17 margin.
  We reduce by echoes to two cases (`Loft.landing`):
  off both lanes and pages (so even strip-head terms all vanish),
  or a single incoming fundamental lane well inside the label cutoff
  (`Home`). At home just term zero can play (`Stacks.first`); we then use
  the phase and amplitude leading coefficients. The differentiated
  fast term has two parts: `Home.slow` applies to the amplitude change,
  `Home.fast` to the phase change. These again match the differentiated
  strip-head, via conductor and page change respectively.
* `Nectar.pure`, `pure_d`: much weaker sector orders, but on all joint
  zoomed jets. No matching needed.

We give elementary formulas for assembling a `Parade` with a wing,
an extra term that selectively cancels the fizz by a shade. Use a compact
bump in the zoomed coordinates. `FoamFit` adjusts the shade so that
outside its full-strength core (inside which we won't need the extra
margin), playback error in the estimate doesn't matter.
We use interpolation of the two estimates to show that the unshaded
remainder enjoys high decay (`FoamFit.residual`). The base shade
can be set once for all; each linear request can then use a fresh shade
when prescribing its follow-frame wing correction.

`Satin.patch`, `patch_d` harvests full pre-clipping certificates given
recordings (`Satin`) at the shade cost. Finally `Finale.primable`:
starting with `Radio` and `Process.Listen`, produce the recordings
(`Scratch` and `Satin`) and the opportunistically shaded candidates.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
namespace Board
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open SmoothBranching.Ultra Filter Set Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray

variable {θ : Turf} (B : Board θ)

structure Loft : Prop extends B.Axle, B.Auditorium, B.Shelved where
  overlap : B.baseDrop + 2 ≤ B.S.r.m
  decay : B.capsule.start θ ≤ θ.prominence

abbrev lastρ (x : Sp) := B.S.ρ (sp x)
abbrev leadTone := B.S.r.m
abbrev spare (_ : Board θ) := 0.17 * θ.α
abbrev nowBeat (x : Sp) := B.S.r.d 0 (x 0)
abbrev nowPage (x : Sp) := sp (B.S.r.unroll 0 x)

structure Last (x : Hy Sp) : Prop where
  band : Ev (x ∈ B.S.band)
  tiny : B.lastρ x ≺[B.ω.poly] 1

structure Home (x : Hy Sp) (i : Fin B.count) (l : Hy Label) : Prop extends B.Last x where
  tune : B.Tuning i l (B.X x)
  time : B.nowBeat x ≐ B.lastρ x
  through : Ev (B.nowPage x ∈ B.fleet.page B.τ i)
  err : ‖B.nowPage x - B.fleet.σ B.τ i l‖ ≲ B.nowBeat x ^ (0.4 * θ.α)

abbrev touches (x : Sp) : Prop :=
  ∃ k : ℤ, sp (B.S.r.unroll (k * B.P) x) ∈ B.stack

variable {B} {x : Hy Sp} {i : Fin B.count} {l : Hy Label}

namespace Loft

variable (a : B.Loft)
include a

lemma now_unwind (x : Sp) :
    Ray.unwind B.τ (B.X x) = B.S.r.unroll 0 x := by
  change B.S.r.unroll 0 (B.unX _) = _
  rw [a.unX_X]

lemma refρ (x : Sp) : B.τ.view.ρ (B.X x) = B.lastρ x := by
  change B.S.ρ (B.tag.coord _) = _
  rw [a.tag_X]

lemma on_home (h : B.Last x) {s : Hy Half}
    (on_ : Ev (B.fleet.On i s l (B.X x)))
    (sm : (‖B.nowPage x - B.fleet.σ B.τ i l‖ ≲ B.nowBeat x ^ (0.4 * θ.α)) →
      Ev (B.fleet.size l < 5)) :
    B.Home x i l := by
  have ht : ‖B.τ.view.coord (B.X x)‖ ≺ 1 :=
    by
      have r := a.r_tiny (ℓ := B.focus x) (h.band.mono fun hv => .inr ⟨_, hv, rfl⟩) h.tiny.strict
      simpa only [focus_x] using! r
  obtain ⟨hs, t⟩ := a.tail.back on_ ((a.tail.tiny_iff on_).mp ht)
  have comp : B.τ.rates.d 0 (B.X x 0) ≐ B.lastρ x := by
    exact ⟨by simpa only [a.refρ] using t.scale, by simpa only [a.refρ] using t.rho⟩
  have err : ‖B.nowPage x - B.fleet.σ B.τ i l‖ ≲ B.nowBeat x ^ (0.4 * θ.α) := by
    have b := Budget.bound_base.mp t.err_A.val
    refine Bound.trans ?_ (b.congr (.of_forall rfl) (t.time.mono fun t0 => by
      rw [← t0.1, X_time]; rfl))
    refine Bound.of_le (.of_forall (norm_nonneg _)) ?_
    exact ((t.A_eq.and t.on_).and on_).mono fun ⟨⟨e, o⟩, o'⟩ => by
      rw [Pi.sub_apply, e, a.now_unwind]
      apply le_trans _ (norm_sp_le _)
      rw [sp_sub, Fleet.A₀, sp_tx,
        ← a.fleet_core.on_label o, a.fleet_core.on_label o']
  refine ⟨h, ⟨h.band.mono fun v => a.X_sector v.1,
    (on_.and hs).mono fun ⟨o, e⟩ => e ▸ o, sm err, ?_⟩, ?_, ?_, err⟩
  · exact fun bad => h.tiny (bad.trans (Budget.of_bound _ comp.1))
  · simpa only [X_time] using! comp
  · simpa only [a.now_unwind] using t.through

lemma cell_home (h : B.Last x) (c : Ev (B.nowPage x ∈ B.cell i)) :
    ∃ l : Hy Label, B.Home x i l := by
  obtain ⟨z, hz, nz⟩ := (a.compact i).exists_near c
  have zm := (a.cell_spec hz).1
  have zp : 0 < B.S.ρ z := a.sector_valid.weights.rho_pos ((a.tail.paged i).angle zm)
  have nt : Near (𝓝 0) (B.nowBeat x) := by
    have n := (near_zero_iff.mpr h.tiny.strict).div
      (nz.map_nhds a.sector_valid.continuous_ρ.continuousAt) zp.ne'
    rw [zero_div] at n
    exact n.congr (h.band.mono fun b => by
      rw [nowPage, a.sector_valid.unroll_ρ, lastρ, nowBeat]
      field_simp [(a.sector_valid.ρ_pos b).ne'])
  have t := a.tail.read (i := i) (z := B.S.r.unroll 0 x)
    (c.mono fun h => (a.cell_spec h).1)
    (c.mono fun h => (a.cell_spec h).2.trans (by norm_num))
    (near_zero_iff.mp nt)
  let l : Hy Label := Label.unpack (B.fleet.B B.τ (B.S.r.unroll 0 x))
  refine ⟨l, a.on_home (s := .back) h (t.on_.mono fun p => ?_) ?_⟩
  · have e : rewind B.τ (B.S.r.unroll 0 x) = B.X x := by
      change B.X (B.S.r.roll _ _) = _
      rw [B.S.r.roll_unroll]
    exact e ▸ p
  intro err
  have p : 0 < 0.4 * θ.α := mul_pos (by norm_num) (Frame.common_pos _)
  have n := nt.map_nhds (continuousAt_id.rpow_const (.inr p.le))
  simp only [id_eq, Real.zero_rpow p.ne'] at n
  have n₁ : Near (𝓝 z) (B.fleet.σ B.τ i l) := nz.trans_dist (by
    simp only [dist_eq_norm]; exact near_zero_iff.mpr (err.trans_strict (near_zero_iff.mp n)))
  have n₂ := n₁.map_nhds ((a.tail.paged i).ofPage_cd zm).continuousAt
  have n₃ := n₂.congr (t.labels.mono fun l => (a.tail.paged i).ofPage_σ (Fleet.tags_of l))
  exact (n₃.map_nhds (B.fleet.cd_size (m := ∞)).continuous.continuousAt).mem
    (gt_mem_nhds (a.cell_small hz))

end Loft

def prelude (B : Board θ) (x : Sp) (k : ℤ) := x - k • tx B.P 0

lemma prelude_time (x : Sp) (k : ℤ) : B.prelude x k 0 = x 0 - k * B.P := by
  simp [prelude]

lemma prelude_sp (x : Sp) (k : ℤ) : sp (B.prelude x k) = sp x := by
  ext j
  simp [prelude, sp]

lemma prelude_page (x : Sp) (k : ℤ) :
    B.nowPage (B.prelude x k) = sp (B.S.r.unroll (k * B.P) x) := by
  simp only [nowPage, Frame.Rates.unroll, Frame.Rates.roll, sp_tx, prelude_sp, prelude_time,
    sub_zero]

lemma Last.prelude (h : B.Last x) (k : Hy ℤ) : B.Last (B.prelude x k) where
  band := h.band.mono fun b => by
    have time : B.S.time = univ := rfl
    simpa only [Sector.band, Sector.domain, Sector.lower, Set.mem_sdiff, mem_ofPred_eq, time,
      mem_univ, prelude_sp] using b
  tiny := by simpa only [lastρ, prelude_sp] using h.tiny

namespace Loft

variable (a : B.Loft)
include a

lemma prelude_X (x : Sp) (k : ℤ) :
    B.X (B.prelude x k) = B.X x - k • tx B.P 0 := by
  have per : Function.Periodic (B.X - id) (tx B.P 0) := fun y => by simp [a.X_add]
  have e : B.X (B.prelude x k) - B.prelude x k = B.X x - x := (per.zsmul k).sub_eq x
  exact sub_left_inj.mp (e.trans (by unfold prelude; abel))

omit a in
private lemma finite_choice {α : Type} [Finite α] {P : Hy (α → Prop)}
    (h : Ev (∃ i, P i)) : ∃ i : α, Ev (P i) := by
  by_contra! e
  have f : Ev (∀ i : α, ¬ P i) := eventually_all.mpr (fun i => ev_not.mpr (e i))
  exact (ev_not.mp (f.mono fun q => not_exists.mpr q)) h

lemma landing (h : B.Last x) :
    Ev (B.X x ∉ B.rays 3 ∧ ¬ B.touches x) ∨
      ∃ (k : Hy ℤ) (i : Fin B.count) (l : Hy Label), B.Home (B.prelude x k) i l := by
  by_cases r : Ev (B.X x ∈ B.rays 3)
  · have q := r.mono (q := ∃ i k s l, B.fleet.Echo i k s l (B.X x)) (fun r => r.2.1)
    obtain ⟨i, q⟩ := finite_choice q
    obtain ⟨k, q⟩ := ev_exists.mp q
    obtain ⟨s, q⟩ := ev_exists.mp q
    obtain ⟨l, q⟩ := ev_exists.mp q
    refine .inr ⟨k, i, l, a.on_home (s := s) (h.prelude k) ?_ (fun _ => ?_)⟩
    · exact q.mono fun o => by
        rw [a.prelude_X, show k • tx B.P 0 = B.fleet.step k from ?_]
        · exact o
        · ext j; cases j using Fin.cases <;> simp [Fleet.step, a.period]
    · exact (q.and r).mono fun ⟨o, r⟩ => by
        rw [← a.fleet_core.echo_label o]
        exact lt_trans r.2.2 (by norm_num)
  by_cases c : Ev (B.touches x)
  · obtain ⟨k, q⟩ := ev_exists.mp c
    simp only [← prelude_page, stack, mem_iUnion] at q
    obtain ⟨i, q⟩ := finite_choice q
    exact .inr ⟨k, i, a.cell_home (h.prelude k) q⟩
  exact .inl ((ev_not.mpr r).and (ev_not.mpr c))

end Loft

variable (B)

def Blends (δ : Hy ℝ) (z : Hy ℂ) (g : Hy TenField) : Prop :=
  ∀ x : Hy Sp, B.Last x → ∀ w : Hy ℝ, δ ≲[B.ω.poly] w →
    B.lastρ x ^ B.spare ≲[B.ω.poly] w →
    ‖g (B.X x)‖ ≲[B.ω.poly] B.fee z x * (B.lastρ x ^ B.leadTone * w)

variable {B}

lemma Loft.blends (a : B.Loft)
    {δ : Hy ℝ} {z : Hy ℂ} {g : Hy (Duo TenField)} (hz : Ev (z ≠ 0))
    (echo : Ev (Repeats z (tx B.P 0) B.E g))
    (local_est : ∀ x : Hy Sp, B.Last x → ∀ w : Hy ℝ, δ ≲[B.ω.poly] w →
      B.lastρ x ^ B.spare ≲[B.ω.poly] w →
      (Ev (B.X x ∉ B.rays 3 ∧ ¬ B.touches x) ∨
        ∃ (i : Fin B.count) (l : Hy Label), B.Home x i l) →
      ∀ j : Bool, ‖g j (B.X x)‖ ≲[B.ω.poly] B.fee z x * (B.lastρ x ^ B.leadTone * w))
    (j : Bool) : B.Blends δ z (g j) := by
  intro x h w d e
  obtain miss|⟨k, i, l, b⟩ := a.landing h
  · exact local_est _ h _ d e (.inl miss) j
  have est := local_est _ b.toLast _ d (by simpa only [lastρ, prelude_sp] using e) (.inr ⟨_, _, b⟩)
  refine Budget.Bound.trans ?_ (((Budget.Bound.refl (‖z ^ k‖)).mul
    ((est false).add (est true))).trans (.of_ev_eq ?_))
  · exact .of_le (.of_forall (norm_nonneg _))
      (((echo.and hz).and b.tune.exterior).mono fun ⟨⟨r, n⟩, m⟩ => by
        have h := (r.zsmul n a.E_per k _ m).norm_le j
        rwa [show B.X (B.prelude x k) + k • tx B.P 0 = B.X x by rw [a.prelude_X, sub_add_cancel]] at h)
  · exact hz.mono fun n => by
      simp only [lastρ, fee, prelude_time, prelude_sp]
      rw [← mul_assoc, mul_comm ‖_‖, ← fare_step a.pos.ne' n, sub_add_cancel]

variable (B)

def Stacks (p : RunList) := ∀ k, tsupport (p k) ⊆ B.stack

abbrev strip (J : ℝ → Matrix SymIx (Fin 2) ℝ) (p : RunList) : TenField :=
  JP B.S.r B.P J (fun k => hit θ (p k))

namespace Stacks

variable {B} {p : RunList} (h : B.Stacks p) (J : ℝ → Matrix SymIx (Fin 2) ℝ)
include h

lemma off (x : Sp) (k : ℤ) (m : sp (B.S.r.unroll (k*B.P) x) ∉ B.stack) :
    jp B.S.r (k*B.P) J (hit θ (p k)) x = 0 := by
  rw [jp, show hit θ (p k) (sp (B.S.r.unroll (k*B.P) x)) = 0
    from not_ne_iff.mp fun n => m (h _ (support_hit _ n)), Matrix.mulVec_zero, Matrix.mulVec_zero]

lemma miss (x : Sp) (m : ¬ B.touches x) : B.strip J p x = 0 :=
  (tsum_congr fun k => h.off J x k fun b => m ⟨_, b⟩).trans tsum_zero

lemma first (a : B.Loft) (x : Sp) (m : B.nowPage x ∈ B.fleet.page B.τ i) :
    B.strip J p x = B.send J (x 0) (hit θ (p 0) (B.nowPage x)) := by
  unfold strip JP
  rw [tsum_eq_single 0]
  · simp only [jp, Int.cast_zero, zero_mul, sub_zero]; rfl
  intro k hk
  apply h.off J
  intro c
  obtain ⟨j, c⟩ := mem_iUnion.mp c
  refine hk (a.tail.unique (j := j) k m ?_).1
  rw [a.period, show B.τ.rates.dil (k * B.P) * B.nowPage x =
    sp (B.S.r.unroll (k*B.P) x) from ?_]
  · exact (a.cell_spec c).1
  change B.S.r.dil _ * _ = _
  ext b
  simp [nowPage, Frame.Rates.unroll, Frame.Rates.roll, Frame.Rates.dil, ← mul_assoc, ← Real.exp_add]
  left
  rw [show (-B.S.r).speed b = -(B.S.r.speed b) by cases b using Fin.cases <;> rfl]
  ring

end Stacks

/-! ## Reading strips -/

variable {E : Type} [NormedAddCommGroup E]

def Echoes (w : Hy ℝ) (x y : Hy E) : Prop :=
  ‖x - y‖ ≲[B.ω.poly] w

namespace Echoes

variable {B} {x y z : Hy E} {w v : Hy ℝ}

lemma of_eq (h : Ev (x = y)) : B.Echoes w x y :=
  (Budget.Bound.of_ev_eq (h.mono fun e => by change ‖x - y‖ = 0; rw [e, sub_self, norm_zero])).trans .zero

lemma mono (h : B.Echoes w x y) (k : w ≲[B.ω.poly] v) : B.Echoes v x y :=
  Budget.Bound.trans h k

lemma symm (h : B.Echoes w x y) : B.Echoes w y x := by
  simpa only [Echoes, norm_sub_rev] using h

lemma trans (h : B.Echoes w x y) (k : B.Echoes w y z) : B.Echoes w x z :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ y _))).trans
    (Budget.Bound.add h k)

lemma add {t : Hy E} (h : B.Echoes w x y) (k : B.Echoes w z t) : B.Echoes w (x+z) (y+t) := by
  unfold Echoes
  simp only [add_sub_add_comm]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _))).trans
    (Budget.Bound.add h k)

variable [NormedSpace ℝ E]

lemma smul {r : Hy ℝ} (h : B.Echoes w x y) (k : r ≲[B.ω.poly] v) :
    B.Echoes (v*w) (r • x) (r • y) := by
  simpa [Echoes, ← smul_sub, norm_smul] using k.abs.mul h

lemma offset {r s : Hy ℝ} (h : r - s ≲[B.ω.poly] w) (k : ‖x‖ ≲[B.ω.poly] v) :
    B.Echoes (w*v) (r • x) (s • x) := by
  simpa [Echoes, ← sub_smul, norm_smul] using h.abs.mul k

lemma matrix {m n : Type} [Fintype m] [Fintype n] {x y : Hy (n → ℝ)} (h : B.Echoes w x y)
    {A : Hy (Matrix m n ℝ)} (k : ‖A‖ ≲[B.ω.poly] v) :
    B.Echoes (v*w) (A *ᵥ x) (A *ᵥ y) := by
  simp only [Echoes, ← Matrix.mulVec_sub]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_mulVec_le_card ..))).trans (((Budget.Bound.const _).mul_left k).mul h)

end Echoes

variable {B} {w : Hy ℝ}

lemma Last.suppress (h : B.Last x) (a : B.Loft) (hw : B.lastρ x ^ B.spare ≲[B.ω.poly] w) :
    B.lastρ x ^ (B.leadTone + B.spare) ≲[B.ω.poly] B.lastρ x ^ B.leadTone * w :=
  (Budget.Bound.of_ev_eq (h.band.mono fun b => Real.rpow_add (a.sector_valid.ρ_pos b) _ _)).trans
    ((Budget.Bound.refl _).mul hw)

lemma send_scale (J) (t c) (x) : c • B.send J t x = B.send J t ((c : ℝ) • x) := by
  rw [send, send, Matrix.mulVec_smul, Matrix.mulVec_smul]

namespace Home

variable (h : B.Home x i l) (a : B.Loft)
include h a

lemma scale (s : ℝ) : B.nowBeat x ^ s ≲[B.ω.poly] B.lastρ x ^ s :=
  Budget.of_bound _ (rpow_same h.time (.of_forall (B.S.r.d_pos ..))
    (h.band.mono fun b => a.sector_valid.ρ_pos b) (.const s)).1

lemma msg : ‖B.S.r.msg (x 0)‖ ≲[B.ω.poly] B.lastρ x ^ B.leadTone := by
  have v : B.S.r.Valid θ.a := by
    obtain ⟨_, _, _, b⟩ := a.ref
    exact b.ok.aligned.valid
  refine Budget.Bound.trans ?_ (h.scale a _)
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  apply (B.S.r.norm_msg_le _).trans
  rw [nowBeat, Frame.Rates.d, Frame.Rates.dil, Frame.Rates.speed_zero,
    ← Real.exp_mul, sub_zero, mul_assoc, leadTone, v.κ_mul_m, mul_comm]
  exact le_rfl

lemma room : B.nowBeat x ^ B.spare ≲[B.ω.poly] 1 :=
  (h.scale a _).trans (.of_le
    (h.band.mono fun b => (Real.rpow_pos_of_pos (a.sector_valid.ρ_pos b) _).le)
    (h.band.mono fun b => Real.rpow_le_one (a.sector_valid.ρ_pos b).le
      (a.sector_valid.ρ_lt_one_band b).le (mul_nonneg (by norm_num) (Frame.common_pos _).le)))

variable (hw : B.lastρ x ^ B.spare ≲[B.ω.poly] w)
include hw

lemma early : B.nowBeat x ^ B.spare ≲[B.ω.poly] w :=
  (h.scale a _).trans hw

lemma late :
    B.nowBeat x ^ (B.leadTone + B.spare) ≲[B.ω.poly] B.lastρ x ^ B.leadTone * w :=
  (h.scale a _).trans (h.suppress a hw)

lemma close_page : ‖B.nowPage x - B.fleet.σ B.τ i l‖ ≲[B.ω.poly] w :=
  (Budget.of_bound _ h.err).trans ((h.scale a _).trans
    ((Budget.Bound.of_le
      (h.band.mono fun b => (Real.rpow_pos_of_pos (a.sector_valid.ρ_pos b) _).le)
      (h.band.mono fun b => Real.rpow_le_rpow_of_exponent_ge (a.sector_valid.ρ_pos b)
        (a.sector_valid.ρ_lt_one_band b).le
        (mul_le_mul_of_nonneg_right (by norm_num) (Frame.common_pos _).le))).trans hw))

omit hw in
lemma sent {A : Hy ℝ} {J : Hy (ℝ → Matrix SymIx (Fin 2) ℝ)} {f : Hy RunList} {v : Hy (V 2)}
    (hg : Ev (B.Stacks f)) (j : ‖J (x 0)‖ ≲[B.ω.poly] A)
    (e : B.Echoes w (hit θ (f 0) (B.nowPage x)) v) :
    B.Echoes (A * (B.lastρ x ^ B.leadTone * w)) (B.send J (x 0) v) (B.strip J f x) :=
  ((e.symm.matrix (h.msg a)).matrix j).trans
    (.of_eq ((hg.and h.through).mono fun ⟨g, m⟩ => (g.first _ a _ m).symm))

end Home

/-! ## Fast readout in the following frame -/

open Branching.WJ SmoothBranching.WJ

section

variable (K : ℝ) (r dr : Scroll θ)

abbrev hiAmp := r.w.amp ∘ r.l.YA
abbrev hiΦ := r.w.φ ∘ r.l.Y
abbrev hiAmpD := r.l.followA dr.l r.w.amp dr.w.amp
abbrev hiΦD := r.l.follow dr.l r.w.φ dr.w.φ
abbrev hiArg (x : Sp) := (x, K * hiΦ r x)
abbrev hiFast := r.w.fast K ∘ r.l.Y
abbrev hiFastD := r.l.follow dr.l (r.w.fast K) (r.w.dfast dr.w K)

lemma hiFast_eq (x : Sp) :
    hiFast K r x = K⁻¹ • hiAmp r (hiArg K r x) := by
  simp only [hiFast, Wave.fast, Function.comp_apply, Pi.smul_apply, WJ.angle, inv_inv]
  rfl

lemma Loft.fast_d (a : B.Loft) (ne : K ≠ 0) (p : B.ScrollProper r)
    {x : Sp} (m : x ∈ B.E) :
    hiFastD K r dr x = K⁻¹ • hiAmpD r dr (hiArg K r x) +
      hiΦD r dr x • dTheta (hiAmp r) (hiArg K r x) := by
  unfold hiFastD hiAmpD hiΦD Lilt.follow Lilt.followA along Wave.dfast Wave.fast
  have y : r.l.Y x ∈ B.now r.l := ⟨_, m, rfl⟩
  let z := hiArg K r x
  have arg : WJ.angle r.w.φ K⁻¹ (r.l.Y x) = r.l.YA z := by rw [WJ.angle, inv_inv]; rfl
  have dy := (a.Y_cd p.lilt.fit).differentiable (by simp) x
  have da : DifferentiableAt ℝ r.w.amp (r.l.YA z) :=
    (p.flash.amp _ y _).differentiableAt (by simp)
  have da' := arg.symm ▸ da
  have dp := (p.flash.φ _ y).differentiableAt (by simp)
  have anga : DifferentiableAt ℝ (WJ.angle r.w.φ K⁻¹) (r.l.Y x) :=
    (p.flash.cd_angle y).differentiableAt (by simp)
  have ea : fderiv ℝ (WJ.angle r.w.φ K⁻¹) (r.l.Y x) (dr.l.ξ x) =
      dr.l.ξA z + (K * fderiv ℝ r.w.φ (r.l.Y x) (dr.l.ξ x)) • ((0, 1) : Pad) := by
    unfold WJ.angle
    simp only [inv_inv]
    change fderiv ℝ (fun t => (id t, K * r.w.φ t)) _ _ = _
    rw [((hasFDerivAt_id _).prodMk (dp.hasFDerivAt.const_mul K)).fderiv]
    simp [Lilt.ξA, z, hiArg]
  have et : dTheta (hiAmp r) z = dTheta r.w.amp (r.l.YA z) := by
    have dy' : DifferentiableAt ℝ r.l.Y z.1 := dy
    have dz := ((dy'.hasFDerivAt.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    unfold dTheta hiAmp
    rw [(da.hasFDerivAt.comp z dz).fderiv]
    simp
  rw [fderiv_const_smul (da'.comp _ anga), fderiv_comp _ da' anga, arg, et,
    smul_apply, ContinuousLinearMap.comp_apply, ea,
    map_add, map_smul, smul_add, ← mul_smul, inv_mul_cancel_left₀ ne, add_smul, smul_add]
  simp only [dTheta, z]
  abel

end

variable (B)

structure FizzHeard (δ : Hy ℝ) (r : Hy (Scroll θ)) (ψ : Hy B.Limits)
    (P : Hy B.Airwaves) (f : Hy RunList) : Prop where
  listen : B.Listens ψ P r
  catch0 : B.Catches δ ψ (B.echoAmp B.ω.K P) (f 0)
  angle (i : Fin B.count) (l : Hy Label) (sm : Ev (B.fleet.size l < 5)) (t : Hy ℝ) :
    ‖B.theta P i (l, t)‖ ≲[B.ω.poly] 1

structure FizzHeardD (ε : Hy ℝ) (z : Hy ℂ) (r dr : Hy (Scroll θ)) (ψ d : Hy B.Limits)
    (P : Hy B.Airwaves) (g : Hy RunList) : Prop where
  listen : B.ListensPair z d P r dr
  catch0 : B.Catches ε ψ (B.detune d P) (g 0)
  level (i : Fin B.count) (l : Hy Label) (sm : Ev (B.fleet.size l < 5)) :
    d i l ≲[B.ω.poly] 1
  pin : Ev (‖z‖ = 1) ∨ Ev (g = 0 ∧ ∀ i l, B.fleet.size l < 5 → d i l = 0)

abbrev conductor (r : Scroll θ) := (B.stem r.l).J
abbrev conductorD (r dr : Scroll θ) := (B.stem r.l).dJ (B.dStem dr.l)

variable {B}
variable {δ ε : Hy ℝ} {r : Hy (Scroll θ)} {ψ : Hy B.Limits} {P : Hy B.Airwaves}
  {f : Hy RunList} {z : Hy ℂ}

namespace Home

variable (h : B.Home x i l) (a : B.Loft) (hw : B.lastρ x ^ B.spare ≲[B.ω.poly] w)
variable (b : B.FizzHeard δ r ψ P f)
include h a hw b

lemma phase : hiΦ r (B.X x) - ψ i l ≲[B.ω.poly] w := by
  have p := b.listen.phase h.tune
  simp only [X_time] at p
  exact p.trans (h.early a hw)

local notation "t" => B.ω.K * hiΦ r (B.X x)

local notation "cost" => B.lastρ x ^ B.leadTone * w

lemma slow (s : Ev (B.Stacks f)) (d : δ ≲[B.ω.poly] w)
    {J : Hy (ℝ → Matrix SymIx (Fin 2) ℝ)} {A : Hy ℝ}
    (j : ‖J (x 0)‖ ≲[B.ω.poly] A)
    {m : Hy (Ten ℝ)} (amp : ‖m - B.send J (x 0) (P i (l, t))‖ ≲[B.ω.poly]
      A * B.nowBeat x ^ (B.leadTone + B.spare)) :
    B.Echoes (A * cost) (B.ω.K⁻¹ • m) (B.strip J f x) := by
  have e : B.Echoes (A * cost) m (B.send J (x 0) (P i (l, t))) :=
    amp.trans ((Budget.Bound.refl _).mul (h.late a hw))
  have k : B.ω.K⁻¹ ≲[B.ω.poly] 1 := by ugrow [B.ω.K_poly]
  have e := e.smul k
  simp only [one_mul, send_scale] at e
  refine e.trans (h.sent a s j ?_)
  exact b.catch0 i l h.tune.size w _ _ d (h.close_page a hw) (h.phase a hw b)

variable {dr : Hy (Scroll θ)} {d : Hy B.Limits} {g : Hy RunList}
variable (c : B.FizzHeardD ε z r dr ψ d P g)
include c
local notation "A" => B.fee z x

lemma fast (s : Ev (B.Stacks g)) (e : ε ≲[B.ω.poly] w)
    (j : ‖B.conductor r (x 0)‖ ≲[B.ω.poly] 1) :
    B.Echoes (A * cost)
      (hiΦD r dr (B.X x) • dTheta (hiAmp r) (hiArg B.ω.K r (B.X x)))
      (B.strip (B.conductor r) g x) := by
  have p := c.listen.phase h.tune
  simp only [fee, X_time] at p
  have ph : hiΦD r dr (B.X x) ≲[B.ω.poly] A := by
    refine (Budget.Bound.of_ev_eq (.of_forall (sub_add_cancel _ (d i l)).symm)).trans
      ((p.trans ((Budget.Bound.refl _).mul_right (h.room a))).add ?_)
    rcases c.pin with u|u
    · exact (c.level _ _ h.tune.size).trans (.of_ev_eq (u.mono fun n => (fare_of_unit _ n _).symm))
    · exact (Budget.Bound.of_ev_eq ((u.and h.tune.size).mono fun ⟨v, q⟩ => v.2 _ _ q)).trans .zero
  have ang : B.Echoes cost (dTheta (hiAmp r) (hiArg B.ω.K r (B.X x)))
      (B.send (B.conductor r) (x 0) (B.theta P i (l, t))) := by
    have v := b.listen.angle h.tune t
    simp only [X_time] at v
    exact v.trans (h.late a hw)
  have ang := ang.smul ph
  simp only [send_scale] at ang
  refine ang.trans ?_
  refine (h.sent a (w := A*w) s j ?_).mono (.of_ev_eq (.of_forall (by intro; ring)))
  have off := Echoes.offset (B := B) (p.trans ((Budget.Bound.refl _).mul (h.early a hw)))
    (b.angle i l h.tune.size t)
  simp only [mul_one] at off
  refine Echoes.trans ?_ off.symm
  rcases c.pin with u|u
  · exact Budget.Bound.trans
      (c.catch0 _ _ h.tune.size _ _ _ e (h.close_page a hw) (h.phase a hw b))
      (.of_ev_eq (u.mono fun n => by rw [fee, fare_of_unit _ n, one_mul]))
  · refine .of_eq ((u.and h.tune.size).mono fun ⟨v, q⟩ => ?_)
    rw [v.2 _ _ q, v.1, zero_smul]
    by_contra not
    have := support_hit _ not
    change _ ∈ tsupport (0 : V 3 → V 2) at this
    simp at this

end Home

/-! ## Actual blended gap -/

variable [Cusp.Engine]

variable (B)

section
variable (r dr : Scroll θ) (f g : RunList)
variable (K : ℝ)

def highPlay := B.capsule.cusp (B.packet r.l f)
def highPlayD := B.capsule.dcusp (B.packet r.l f) (B.pvar dr.l g)

def foam := B.highPlay r f ∘ r.l.Y
def foamD := r.l.follow dr.l (B.highPlay r f) (B.highPlayD r dr f g)

def fizz := hiFast K r - B.foam r f
def fizzD := hiFastD K r dr - B.foamD r dr f g

structure Motif : Prop where
  proper : B.ScrollProper r
  shine : B.Shine 2 r.l r.w
  ring : B.RingPair r.l 1 (fun _ => B.highPlay r f)
  pages : Repeats 1 1 univ (fun _ => f)
  pile : B.Stacks f

end

structure MotifPair (z : ℂ) (r : Scroll θ) (dr : Duo (Scroll θ))
    (f : RunList) (g : Duo RunList) : Prop where
  proper : B.ScrollPair r.l z dr
  shine (j) : B.Shine 2 r.l (dr j).w
  ring : B.RingPair r.l z (fun j => B.highPlayD r (dr j) f (g j))
  pages : Repeats z 1 univ g
  pile (j) : B.Stacks (g j)

variable {B}

namespace Motif

variable {r : Scroll θ} {f : RunList} (m : B.Motif r f) (a : B.Loft) {K : ℝ}
include m

lemma echo : Repeats 1 (tx B.P 0) B.E (fun _ => B.fizz r f K) :=
  (Axle.echo_pull m.proper.lilt m.proper.wave_echo.echo_fast).sub
    (Axle.echo_pull m.proper.lilt (m.ring.echo.mono (subset_univ _)))

include a

lemma foam_sector {x : Sp} (b : x ∈ B.S.domain) :
    B.foam r f (B.X x) = B.capsule.cusp (B.packet r.l f) ((B.packet r.l f).chart x) := by
  rw [foam, Function.comp_apply, a.packet_sector m.proper.lilt.fit b f]; rfl

lemma off {x : Sp} (hx : x ∈ B.E) (r0 : x ∉ B.rays 3) : hiFast K r x = 0 :=
  (a.fast_off m.proper.lilt.fit m.shine hx r0 (by norm_num) (by norm_num) K).self_of_nhds

variable {z : ℂ} {dr : Duo (Scroll θ)} {g : Duo RunList} (n : B.MotifPair z r dr f g)
include n

lemma echo_d : Repeats z (tx B.P 0) B.E (fun j => B.fizzD r (dr j) f (g j) K) :=
  (a.echo_follow m.proper.lilt n.proper.lilt m.proper.wave_echo.echo_fast
    (m.proper.wave_echo.echo_dfast n.proper.wave_echo (a.isOpen_now m.proper.lilt.fit))).sub
    (a.echo_follow m.proper.lilt n.proper.lilt (m.ring.echo.mono (subset_univ _))
      (n.ring.echo.mono (subset_univ _)))

lemma foamD_sector {x : Sp} (b : x ∈ B.S.domain) (j) :
    B.foamD r (dr j) f (g j) (B.X x) =
      B.capsule.followCusp (B.packet r.l f) (B.pvar (dr j).l (g j)) x := by
  rw [foamD, Lilt.follow, along, a.packet_sector m.proper.lilt.fit b f,
    a.pvar_sector (n.proper.lilt.fit j) b (g j)]
  rfl

lemma off_d {x : Sp} (hx : x ∈ B.E) (r0 : x ∉ B.rays 3) (j) : hiFastD K r (dr j) x = 0 := by
  have o := a.fast_off m.proper.lilt.fit m.shine hx r0 (by norm_num) (by norm_num) K
  have q := a.dfast_off m.proper.lilt.fit m.shine hx r0 (by norm_num) (by norm_num)
    (n.shine j) K
  rw [hiFastD, Lilt.follow, along, q.self_of_nhds, o.fderiv_eq]
  simp

end Motif

variable (B)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Nectar (U : Set X) (r : Hy (X → Scroll θ)) (f : Hy (X → RunList)) : Prop where
  motif : Ev (∀ p ∈ U, B.Motif (r p) (f p))
  ready : B.capsule.Ready B.ω.poly U (fun p => B.packet (r p).l (f p))

structure NectarPair (z : Hy ℂ) (U : Set X) (r : Hy (X → Scroll θ)) (dr : Hy (X → Duo (Scroll θ)))
    (f : Hy (X → RunList)) (g : Hy (X → Duo RunList)) : Prop where
  motif : Ev (∀ p ∈ U, B.MotifPair z (r p) (dr p) (f p) (g p))
  twist : Ev (z ≠ 0)
  variation (j) : B.capsule.Variation B.ω.poly U (fare B.P z)
    (fun p => B.packet (r p).l (f p)) (fun p => B.pvar (dr p j).l (g p j))

namespace Nectar

variable {B} [Capsule.HeadAPI] {U : Set X}
variable {r : Hy (X → Scroll θ)} {f : Hy (X → RunList)} (n : B.Nectar U r f)
variable (a : B.Loft) {p : Hy X} (hp : Ev (p ∈ U))
variable (b : B.FizzHeard δ (r p) ψ P (f p))
include n a hp b

lemma blends : B.Blends δ 1 (B.fizz (r p) (f p) B.ω.K) := by
  have m := (n.motif.and hp).mono (q := B.Motif (r p) (f p)) fun ⟨m, h⟩ => m _ h
  refine a.blends (.of_forall one_ne_zero)
    (g := fun _ => B.fizz (r p) (f p) B.ω.K) (m.mono fun m => m.echo) ?_ false
  intro x h w d hw loc _
  simp only [fizz, Pi.sub_apply, fee, fare_one, one_mul]
  change B.Echoes (B.lastρ x ^ B.leadTone * w)
    (hiFast B.ω.K (r p) (B.X x)) (B.foam (r p) (f p) (B.X x))
  obtain ⟨j, u⟩ := n.ready.head hp
  have close : B.Echoes (B.lastρ x ^ B.leadTone * w)
      (B.foam (r p) (f p) (B.X x)) (B.strip (B.conductor (r p)) (f p) x) :=
    (Echoes.of_eq ((m.and h.band).mono fun ⟨m, h⟩ => m.foam_sector a h.1)).trans
      ((u _ h.band).trans (h.suppress a hw))
  refine Echoes.trans ?_ close.symm
  rcases loc with o|⟨i, l, g⟩
  · exact .of_eq (((m.and h.band).and o).mono fun ⟨⟨m, h⟩, om, ot⟩ => by
      exact (m.off a (a.X_sector h.1) om).trans (m.pile.miss _ _ ot).symm)
  simp only [hiFast_eq]
  refine (g.slow a hw b (m.mono fun m => m.pile) d
    (J := B.conductor (r p)) (j _) ?_).mono (.of_ev_eq (.of_forall (one_mul _)))
  simpa only [one_mul, X_time] using! b.listen.amp g.tune (B.ω.K * hiΦ (r p) (B.X x))

lemma blends_d {dr : Hy (X → Duo (Scroll θ))} {g : Hy (X → Duo RunList)}
    (v : B.NectarPair z U r dr f g)
    {η : Hy ℝ} (hη : δ ≲[B.ω.poly] η)
    (hc : ∀ j : Bool, ∃ (d : Hy B.Limits) (e : Hy ℝ), e ≲[B.ω.poly] η ∧
      B.FizzHeardD e z (r p) (dr p j) ψ d P (g p j)) (j : Bool) :
    B.Blends η z (B.fizzD (r p) (dr p j) (f p) (g p j) B.ω.K) := by
  have m := (n.motif.and hp).mono (q := B.Motif (r p) (f p)) fun ⟨m, h⟩ => m _ h
  have mv := (v.motif.and hp).mono
    (q := B.MotifPair z (r p) (dr p) (f p) (g p)) fun ⟨m, h⟩ => m _ h
  refine a.blends v.twist
    (g := fun j => B.fizzD (r p) (dr p j) (f p) (g p j) B.ω.K)
    ((m.and mv).mono fun ⟨m, l⟩ => m.echo_d a l) ?_ j
  intro x h w hw hs loc i
  obtain ⟨d, e, he, c⟩ := hc i
  obtain ⟨j0, _⟩ := n.ready.head hp
  obtain ⟨j1, u⟩ := n.ready.dhead (v.variation i) hp
  change B.Echoes (B.fee z x * (B.lastρ x ^ B.leadTone * w))
    (hiFastD B.ω.K (r p) (dr p i) (B.X x))
    (B.foamD (r p) (dr p i) (f p) (g p i) (B.X x))
  have close : B.Echoes (B.fee z x * (B.lastρ x ^ B.leadTone * w))
      (B.foamD (r p) (dr p i) (f p) (g p i) (B.X x))
      (B.strip (B.conductorD (r p) (dr p i)) (f p) x +
        B.strip (B.conductor (r p)) (g p i) x) :=
    (Echoes.of_eq (((m.and mv).and h.band).mono fun ⟨⟨m, l⟩, h⟩ =>
      m.foamD_sector a l h.1 i)).trans
      ((u _ h.band).trans ((Budget.Bound.refl _).mul (h.suppress a hs)))
  refine Echoes.trans ?_ close.symm
  rcases loc with o|⟨_, _, home⟩
  · exact .of_eq ((((m.and mv).and h.band).and o).mono fun ⟨⟨⟨m, l⟩, h⟩, om, ot⟩ => by
      rw [m.off_d a l (a.X_sector h.1) om i, m.pile.miss _ _ ot,
        (l.pile i).miss _ _ ot, add_zero])
  refine (Echoes.of_eq (((m.and h.band).and B.ω.K_pos).mono fun ⟨⟨m, h⟩, k⟩ =>
    a.fast_d _ _ _ k.ne' m.proper (a.X_sector h.1))).trans (Echoes.add ?_ ?_)
  · refine home.slow a hs b (m.mono fun m => m.pile) (hη.trans hw) (j1 _) ?_
    simpa only [fee, X_time] using! c.listen.amp home.tune (B.ω.K * hiΦ (r p) (B.X x))
  · exact home.fast a hs b c (mv.mono fun l => l.pile i) (he.trans hw) (j0 _)

end Nectar

/-! ## Preliminary estimates -/
attribute [local irreducible] AllJetAt

variable [NormedSpace ℝ E]
variable {B} {U : Set X} {r : Hy (X → Scroll θ)} {dr : Hy (X → Duo (Scroll θ))}
  {φ : Scalar}

section
omit [Cusp.Engine]

lemma spend_slim (s : Scale) {f : Hy (X → E)} {x : Hy X}
    (h : AllJetAt s.slim (s.a*w) f x) : AllJetAt .base (1*w) f x := by
  unfold AllJetAt at *
  intro n
  refine ⟨(h n).cd, ?_⟩
  ugrow [((h n).mono_budget s.slim_le).bound, s.a_sub]

lemma Roll.hiAmp (h : B.Roll φ U r) :
    B.SoundA .base 1 1 U B.baseDrop (fun p => hiAmp (r p)) :=
  soundA_of_uses fun _ hp _ m t => spend_slim _ (h.amp.uses hp m t)

lemma RollPair.hiAmp (h : B.RollPair z U r dr) (i) :
    B.SoundA .base 1 z U B.baseDrop (fun p => hiAmpD (r p) (dr p i)) :=
  soundA_of_uses fun _ hp _ m t => spend_slim _ ((h.amp i).uses hp m t)

lemma RollPair.hiΦ (h : B.RollPair z U r dr) (i) :
    B.Sound .base 1 z U 0 (fun p => hiΦD (r p) (dr p i)) :=
  sound_of_uses fun _ hp _ m => spend_slim _ ((h.phase i).uses hp m)

lemma Bright.bright (h : B.Bright φ) : B.Sound .base 1 1 U 0 (fun _ => φ) where
  flat p _ x m := by
    simp only [fee, fare_one, one_mul]
    exact (h.1 x m).comp_centered (f := Prod.snd) Scratch.ctr.snd
  band p _ x m := by
    simp only [feeBand, fee, fare_one, Real.rpow_zero, one_mul]
    exact (h.2 x m).comp_centered (x := (p, 0)) (f := Prod.snd) Scratch.ctr.snd

lemma Roll.hiΦ (h : B.Roll φ U r) (s : B.Bright φ) :
    B.Sound .base 1 1 U 0 (fun p => hiΦ (r p)) := by
  refine sound_of_uses fun p hp ℓ m =>
    ((spend_slim _ (h.phase.uses hp m)).add (s.bright.uses hp m)).congr ?_
  exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

namespace Roll

variable (r0 : B.Roll φ U r) (s : B.Bright φ)
include r0 s

lemma osc {b : Hy (X → Pad → E)} (hb : B.SoundA .base 1 z U B.baseDrop b) :
    B.Sound B.ω.poly 1 z U B.baseDrop (fun p => b p ∘ hiArg B.ω.K (r p)) := by
  refine sound_of_uses fun p hp ℓ m => ?_
  have j := ((r0.hiΦ s).uses hp m).mono_budget (Budget.base_le B.ω.poly)
  have k := j.const_smul B.ω.K_poly.1
  simp only [fee, fare_one, Real.rpow_zero, one_mul, smul_eq_mul] at k
  exact ((hb.uses hp m _).mono_budget (Budget.base_le _)).comp_centered
    (f := fun u => (u.1, u.2, B.ω.K * Board.hiΦ (r u.1) (ℓ.cam u.2))) (x := (p, ℓ.dot))
    (Scratch.ctr.fst.prodMk (Scratch.ctr.snd.prodMk (k.sub (.const k.val))))

lemma pulse_bound :
    B.Sound B.ω.poly 1 1 U B.baseDrop (fun p => hiFast B.ω.K (r p)) := by
  refine sound_of_uses fun p hp ℓ m => ?_
  have k : B.ω.K⁻¹ ≲[B.ω.poly] 1 := by ugrow [B.ω.K_poly]
  simp only [hiFast_eq]
  exact (((r0.osc s r0.hiAmp).uses hp m).const_smul k).mono (.of_ev_eq (.of_forall (one_mul _)))

end Roll

variable [FiniteDimensional ℝ X]

lemma SoundA.turn {β : Budget} {A : Hy ℝ} {c : ℝ} {v : Hy (X → Pad → E)}
    (hv : B.SoundA β A z U c v) (a : B.Axle) :
    B.SoundA β A z U c (fun p => dTheta (v p)) := by
  refine soundA_of_uses fun p hp ℓ m t => ?_
  exact TJetAt.base ((a.warp_cam β 1 p m).dTheta (t := t) (v := fun _ => v)
    (TJetAt.stationary (hv.uses hp m t)))

lemma Loft.pulse_bound_d (a : B.Loft) (s : B.Bright φ) (ho : IsOpen U)
    (r0 : B.Roll φ U r) (d0 : B.RollPair z U r dr) (i) :
    B.Sound B.ω.poly 1 z U B.baseDrop (fun p => hiFastD B.ω.K (r p) (dr p i)) := by
  refine sound_of_uses fun p hp ℓ m => ?_
  have k : B.ω.K⁻¹ ≲[B.ω.poly] 1 := by ugrow [B.ω.K_poly]
  have am := ((r0.osc s (d0.hiAmp i)).uses hp m).const_smul k
  have ph := (((d0.hiΦ i).uses hp m).mono_budget (Budget.base_le B.ω.poly)).smul
    ((r0.osc s (r0.hiAmp.turn a.toAxle)).uses hp m)
  simp only [fee, fare_one, one_mul, Real.rpow_zero, mul_one] at am ph ⊢
  refine (am.add ph).congr ?_
  exact ((((m.and hp).and r0.proper).and B.ω.K_pos).mono fun ⟨⟨⟨m, hp⟩, h⟩, k⟩ => by
    filter_upwards [continuousAt_fst.eventually (ho.eventually_mem hp),
      ((a.cam_cd m).continuous.comp continuous_snd).continuousAt.eventually
        (a.isOpen_E.eventually_mem (a.used m))] with y hy e
    exact a.fast_d _ _ _ k.ne' (h _ hy) e)

omit [FiniteDimensional ℝ X]

abbrev TonePure (B : Board θ) (U : Set X) (z : Hy ℂ) (d : ℝ) (g : Hy (X → TenField)) :=
  JointPure B.ω.poly U B.S (fare B.P z) d (fun p => g p ∘ B.X)

lemma Loft.wvalid (a : B.Loft) : WValid B.S := a.sector_valid.wvalid

lemma Loft.grace (a : B.Loft) : B.baseDrop ≤ B.leadTone :=
  (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans a.overlap

lemma fare_one_fn (P : ℝ) : fare P 1 = 1 := funext (fare_one P)

lemma Sound.pure_tone {g : Hy (X → TenField)} {d : ℝ}
    (h : B.Sound B.ω.poly 1 z U d g)
    (hl : Ev (∀ p ∈ U, ∀ x ∈ B.S.lower, g p (B.X x) = 0)) :
    B.TonePure U z d g where
  band p hp x hx := (h.band p hp x hx).mono (.of_ev_eq (.of_forall (one_mul _)))
  lower := hl

end

namespace Nectar

variable [Capsule.ForwardAPI] {f : Hy (X → RunList)}
variable (n : B.Nectar U r f) (a : B.Loft) (r0 : B.Roll φ U r) (s : B.Bright φ)
include n a r0 s

lemma pure : B.TonePure U 1 B.baseDrop (fun p => B.fizz (r p) (f p) B.ω.K) := by
  have cusp : B.TonePure U 1 B.leadTone (fun p => B.foam (r p) (f p)) := by
    unfold TonePure
    simp only [fare_one_fn]
    exact n.ready.forward.ripple.pure.congr n.ready.region.open_ a.wvalid
      (n.motif.mono fun m p hp _ b => (m p hp).foam_sector a b)
  exact ((r0.pulse_bound s).pure_tone
    (n.motif.mono fun m p hp _ h => (m p hp).off a (a.collar_E (.inl h)) (a.collar_off (.inl h) _))).sub
    (cusp.mono_b a.wvalid (.of_forall a.grace))

variable [FiniteDimensional ℝ X]

lemma pure_d {g : Hy (X → Duo RunList)} (v : B.NectarPair z U r dr f g)
    (d0 : B.RollPair z U r dr) (i) :
    B.TonePure U z B.baseDrop (fun p => B.fizzD (r p) (dr p i) (f p) (g p i) B.ω.K) := by
  have cusp : B.TonePure U z B.leadTone
      (fun p => B.foamD (r p) (dr p i) (f p) (g p i)) :=
    (n.ready.forwardD (v.variation i)).follow.congr n.ready.region.open_ a.wvalid
      ((n.motif.and v.motif).mono fun ⟨m, l⟩ p hp _ b => (m p hp).foamD_sector a (l p hp) b i)
  exact ((a.pulse_bound_d s (ev_const.mp n.ready.region.open_) r0 d0 i).pure_tone
    ((n.motif.and v.motif).mono fun ⟨m, l⟩ p hp _ h =>
      (m p hp).off_d a (l p hp) (a.collar_E (.inl h)) (a.collar_off (.inl h) _) i)).sub
    (cusp.mono_b a.wvalid (.of_forall a.grace))

end Nectar

/-! ## Attaching shaded corrections -/

def veil (c : Scalar) (g : TenField) (x : Sp) := (-c x) • g x

variable (B)

def clearZone := B.X '' B.collar

def chalk (c : Scalar) := (tsupport c)ᶜ ∪ B.clearZone

structure Shade (c : Scalar) : Prop where
  cd : ContDiff ℝ ∞ c
  echo : Function.Periodic c (tx B.P 0)
  flat : B.flat ⊆ B.chalk c
  high {x : Sp} : x ∈ B.top → B.X x ∈ B.E → B.X x ∈ B.chalk c

section
variable (K : ℝ) (c d : Scalar) (r dr : Scroll θ) (f g : RunList)

abbrev wash := veil c (B.fizz r f K)
abbrev washD := veil d (B.fizzD r dr f g K)

def glint : Plus := ⟨f, B.highPlay r f, B.wash K c r f ∘ r.l.Z⟩

def glintD : Plus := ⟨g, B.highPlayD r dr f g, (B.washD K d r dr f g -
  fun x => fderiv ℝ (B.glint K c r f).wing (r.l.Y x) (dr.l.ξ x)) ∘ r.l.Z⟩

def serve : Parade θ := ⟨r, B.glint K c r f⟩

def serveD : Parade θ := ⟨dr, B.glintD K c d r dr f g⟩
end

variable {B}

omit [Cusp.Engine] in
lemma Loft.clear_open (a : B.Loft) : IsOpen B.clearZone := by
  rw [show B.clearZone = B.unX ⁻¹' B.collar by
    ext x
    exact ⟨by rintro ⟨y, h, rfl⟩; simpa [a.unX_X] using h, fun h => ⟨_, h, a.X_unX _⟩⟩]
  exact a.collar_open.preimage a.unX_cd.continuous

namespace Motif

variable {K : ℝ} {c d : Scalar} {r : Scroll θ} {f : RunList}
variable (m : B.Motif r f) (a : B.Loft) (s : B.Shade c)
include m

lemma wing : (B.glint K c r f).wing ∘ r.l.Y = B.wash K c r f :=
  funext fun _ => congrArg (B.wash K c r f) (m.proper.lilt.fit.left _)

lemma wingD (dr : Scroll θ) (g : RunList) :
    r.l.follow dr.l (B.glint K c r f).wing (B.glintD K c d r dr f g).wing =
      B.washD K d r dr f g := by
  ext1 x
  simp only [Lilt.follow, along, glintD, Function.comp_apply, m.proper.lilt.fit.left x,
    Pi.sub_apply, sub_add_cancel]

include a

omit m [Cusp.Engine] in
lemma play_clear {q : TenField} (ring : B.Ring r.l q) (fit : B.Fitted r.l)
    {y} (h : y ∈ B.collar) : q =ᶠ[𝓝 (r.l.Y (B.X y))] 0 := by
  apply a.eventually_at_Y_X fit
  exact (a.collar_open.eventually_mem h).mono fun y h => by
    rw [a.Y_sector fit (a.collar_sub h)]
    exact h.elim (ring.low y) fun t => ring.high y t.1

omit m [Cusp.Engine] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Loft.chalk_open :
    IsOpen (B.chalk c) := (isClosed_tsupport _).isOpen_compl.union a.clear_open

lemma clear {x : Sp} (h : x ∈ B.chalk c) : B.wash K c r f x = 0 := by
  rw [wash, veil]
  rcases h with h|⟨y, h, rfl⟩
  · rw [image_eq_zero_of_notMem_tsupport h, neg_zero, zero_smul]
  · have q := play_clear a (m.ring.ring false) m.proper.lilt.fit h
    rw [fizz, Pi.sub_apply, m.off a (a.collar_E h) (a.collar_off h _),
      foam, Function.comp_apply, q.self_of_nhds, Pi.zero_apply, sub_self, smul_zero]

lemma clear_wing {x : Sp} (h : x ∈ B.chalk c) :
    (B.glint K c r f).wing =ᶠ[𝓝 (r.l.Y x)] 0 :=
  (m.proper.lilt.fit.Z_cd.continuous.continuousAt.eventually
    (a.chalk_open.eventually_mem (by rw [m.proper.lilt.fit.left]; exact h))).mono
    fun _ y => m.clear a y

include s

omit a in
lemma glow : B.PlusEcho r.l 1 (fun _ => B.glint K c r f) where
  pages := m.pages
  cusp := m.ring.echo
  wing := ((m.echo (K := K)).smul (c := -c) (fun x _ => congrArg Neg.neg (s.echo x))).comp
    (fun _ => m.proper.lilt.fit.mem_now.mp)
    (fun x _ => m.proper.lilt.Z_add x)

omit s m [Cusp.Engine] in
lemma pileBox (p : B.Stacks f) (j) :
    Function.support (f j) ⊆ Page.box (B.venue + 2) :=
  (subset_tsupport _).trans ((p _).trans a.stack_box)

lemma glow_smooth : B.Gleam r.l (B.glint K c r f) where
  pages := pileBox a m.pile
  cusp := (m.ring.ring false).cd
  high := (m.ring.ring false).high
  wing_flat _ h := (m.clear_wing a (s.flat h)).self_of_nhds
  wing_high _ t e := (m.clear_wing a (s.high t e)).self_of_nhds
  wing x hx := by
    have fit := m.proper.lilt.fit
    have y := (a.Y_cd fit).contDiffAt (x := r.l.Z x)
    have e : r.l.Y (r.l.Z x) ∈ B.now r.l := by rwa [fit.right]
    exact (s.cd.contDiffAt.neg.smul (((m.proper.flash.cd_fast (K := K) e).comp _ y).sub
      (((m.ring.ring false).cd _ e).comp _ y))).comp _ fit.Z_cd.contDiffAt

variable {z : ℂ} {dr : Duo (Scroll θ)} {g : Duo RunList}
variable (n : B.MotifPair z r dr f g) (t : B.Shade d)
include n

omit s in
lemma clear_d {x : Sp} (h : x ∈ B.chalk d) (i) : B.washD K d r (dr i) f (g i) x = 0 := by
  rw [washD, veil]
  rcases h with h|⟨y, h, rfl⟩
  · rw [image_eq_zero_of_notMem_tsupport h, neg_zero, zero_smul]
  · have q := play_clear a (m.ring.ring false) m.proper.lilt.fit h
    have qd := play_clear a (n.ring.ring i) m.proper.lilt.fit h
    rw [fizzD, Pi.sub_apply, m.off_d a n (a.collar_E h) (a.collar_off h _) i,
      foamD, Lilt.follow, along, qd.self_of_nhds, q.fderiv_eq]
    simp

omit s in
lemma clear_wing_d {x : Sp} (h : x ∈ B.chalk c) (l : x ∈ B.chalk d) (i) :
    (B.glintD K c d r (dr i) f (g i)).wing (r.l.Y x) = 0 := by
  have o := congrFun (m.wingD (K := K) (c := c) (d := d) (dr i) (g i)) x
  rw [Lilt.follow, along, (m.clear_wing a h).fderiv_eq, m.clear_d a n l] at o
  simpa using o

include t

lemma glow_d : B.PlusEcho r.l z (fun i => B.glintD K c d r (dr i) f (g i)) where
  pages := n.pages
  cusp := n.ring.echo
  wing := by
    have ew := (m.echo_d (K := K) a n).smul (c := -d) (fun x _ => congrArg Neg.neg (t.echo x))
    have P := fderiv_periodicOn (a.isOpen_now m.proper.lilt.fit)
      (repeats_one_diag.mp (m.glow (K := K) s).wing)
    have v : ∀ x ∈ B.E, fderiv ℝ (B.glint K c r f).wing (r.l.Y (x + tx B.P 0)) =
        fderiv ℝ (B.glint K c r f).wing (r.l.Y x) := fun x hx => by
      rw [m.proper.lilt.Y_add, P _ ⟨_, hx, rfl⟩]
    have x := (n.proper.lilt.echo.ξ.mono (subset_univ B.E)).apply_clm
      (L := fun y => fderiv ℝ (B.glint K c r f).wing (r.l.Y y)) v
    exact (ew.sub x).comp (fun _ => m.proper.lilt.fit.mem_now.mp)
      (fun x _ => m.proper.lilt.Z_add x)

lemma glow_smooth_d (i) : B.Gleam r.l (B.glintD K c d r (dr i) f (g i)) where
  pages := pileBox a (n.pile i)
  cusp := (n.ring.ring i).cd
  high := (n.ring.ring i).high
  wing_flat _ h := m.clear_wing_d a n (s.flat h) (t.flat h) i
  wing_high _ h e := m.clear_wing_d a n (s.high h e) (t.high h e) i
  wing x hx := by
    have fit := m.proper.lilt.fit
    have v := n.proper.lilt.fit i
    have y := (a.Y_cd fit).contDiffAt (x := r.l.Z x)
    have e : r.l.Y (r.l.Z x) ∈ B.now r.l := by rwa [fit.right]
    have wf := a.cd_follow fit v (m.proper.flash.cd_fast (K := K) e)
      (m.proper.flash.cd_dfast (K := K) e (n.proper.flash i))
    have cf := a.cd_follow fit v ((m.ring.ring false).cd _ e) ((n.ring.ring i).cd _ e)
    have wing := (((m.glow_smooth (K := K) a s).wing _ e).fderiv_right (m := ∞) (by simp)).comp _ y
    exact ((t.cd.contDiffAt.neg.smul (wf.sub cf)).sub
      (wing.clm_apply (a.dξ_cd v).contDiffAt)).comp _ fit.Z_cd.contDiffAt

omit n t

omit s a in
lemma served :
    B.long (B.serve K c r f) K =
      B.short r.l + (B.fizz r f K + B.wash K c r f) ∘ B.X := by
  ext1
  simp only [serve, long, short, tail, Parade.u, Parade.cusp, fizz, hiFast, foam,
    ← m.wing, Function.comp_apply, Pi.sub_apply, Pi.add_apply]
  unfold glint
  abel

omit m a s [Cusp.Engine] in
lemma duo {l dl : Lilt θ} {x : Sp} {g h g' h' : TenField}
    (cg : ContDiffAt ℝ ∞ g (l.Y x)) (ch : ContDiffAt ℝ ∞ h (l.Y x)) :
    l.follow dl (g+h) (g'+h') x = l.follow dl g g' x + l.follow dl h h' x := by
  simp only [Lilt.follow, along, Pi.add_apply,
    fderiv_add (cg.differentiableAt (by simp)) (ch.differentiableAt (by simp)),
    add_apply]
  abel

lemma served_d (dr : Scroll θ) (g : RunList) :
    EqOn (B.dlong (B.serve K c r f) (B.serveD K c d r dr f g) K)
      (B.dshort r.l dr.l + (B.fizzD r dr f g K + B.washD K d r dr f g) ∘ B.X)
      B.S.domain := by
  intro x hx
  have e : r.l.Y (B.X x) ∈ B.now r.l := ⟨_, a.X_sector hx, rfl⟩
  have cg := m.proper.lilt.lit.g _ e
  have wf := m.proper.flash.cd_fast (K := K) e
  have wing := (m.glow_smooth (K := K) a s).wing _ e
  have cf := (m.ring.ring false).cd _ e
  have cf : ContDiffAt ℝ ∞ (B.glint K c r f).cusp _ := cf
  rw [← m.wingD (c := c)]
  simp only [serve, serveD, dlong, dshort, dTail, Parade.u, Parade.du, Parade.cusp, Function.comp_apply,
    Pi.sub_apply, Pi.add_apply, hiFastD, fizzD, foamD]
  rw [duo (g := _+_) (cg.add wf) wing, duo cg wf, duo (m.proper.lilt.lit.cusp _ e) cf]
  simp only [glint, glintD]
  abel

end Motif

end Board
end

section
namespace Board
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open SmoothBranching.Ultra Filter Set Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

structure Dye where
  χ : V 3 → ℝ
  cd : ContDiff ℝ ∞ χ
  compact : IsCompact (tsupport χ)
  one : ∀ᶠ y in 𝓝 0, χ y = 1

variable {θ : Turf} (B : Board θ) (p : Dye)

def shadow (d : ℝ) (x : Sp) : V 3 :=
  B.tag.coord x / B.S.r.scale d

def stain (p : Dye) (d : ℝ) : Scalar := p.χ ∘ B.shadow d

namespace Loft

variable {B} (a : B.Loft)
include a

lemma smooth_shadow {d : ℝ} : ContDiff ℝ ∞ (B.shadow d) := by
  unfold shadow
  simp only [div_eq_mul_inv]
  exact a.coord_cd.mul contDiff_const

variable {d : Hy ℝ} {x : Hy Sp}
variable (f : Floor B.ω d)

lemma shadow_compact (t : Ev (x ∈ tsupport (B.stain p d))) :
    Ev (B.shadow d x ∈ tsupport p.χ) :=
  t.mono fun t => by
    exact (closure_minimal (t := B.shadow d ⁻¹' tsupport p.χ)
      (fun _ h => subset_closure (s := Function.support p.χ) h)
      (isClosed_closure.preimage a.smooth_shadow.continuous)) t

include f

lemma stained (t : Ev (x ∈ tsupport (B.stain p d))) : ‖B.tag.coord x‖ ≺ 1 := by
  obtain ⟨z, _, nz⟩ := p.compact.exists_near (a.shadow_compact p t)
  have near : Near (𝓝 (0 : V 3)) (B.tag.coord x) := by
    refine near_pi.mpr fun i => ?_
    have w := (a.sector_valid.weights.weight i).1
    have n := (nz.apply i).mul ((near_zero_iff.mpr f.tiny.strict).map_nhds
      (continuousAt_id.rpow_const (.inr w.le)))
    simp only [id_eq, Real.zero_rpow w.ne', mul_zero] at n
    exact n.congr (f.pos.mono fun h => by
      rw [shadow, Pi.div_apply, ← Frame.Rates.scale_apply, div_mul_cancel₀ _ (B.S.r.scale_pos h i).ne'])
  exact near_zero_iff.mp (by simpa only [norm_zero] using near.norm)

lemma shade : Ev (B.Shade (B.stain p d)) := by
  have ff : Ev (B.flat ⊆ B.chalk (B.stain p d)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    by_cases m : Ev (y ∈ tsupport (B.stain p d))
    · exact (a.tiny_lower hy (a.stained p f m)).mono fun h =>
        .inr ⟨_, .inl h, a.X_unX _⟩
    · exact (ev_not.mpr m).mono fun h => .inl h
  have hh : Ev (∀ x ∈ B.top, B.X x ∈ B.E → B.X x ∈ B.chalk (B.stain p d)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun h => ev_imp.mpr fun e => ?_
    by_cases m : Ev (B.X y ∈ tsupport (B.stain p d))
    · have t := a.tiny_sector (e.mono fun v => v.1) (a.stained p f m)
      simp only [a.unX_X] at t
      exact (h.and t).mono fun q => .inr ⟨_, .inr q, rfl⟩
    · exact (ev_not.mpr m).mono fun v => .inl v
  exact (ff.and hh).mono fun ⟨v, h⟩ => ⟨p.cd.comp a.smooth_shadow,
    fun x => by simp only [stain, Function.comp_apply, shadow, a.tag_per x], v, h _⟩

lemma price (t : Ev (B.X x ∈ tsupport (B.stain p d))) : B.lastρ x ≲ d := by
  obtain ⟨z, _, nz⟩ := p.compact.exists_near (a.shadow_compact p t)
  have hb : B.S.ρ (B.shadow d (B.X x)) ≲ 1 := by
    obtain ⟨c, _, q⟩ := (nz.map_nhds a.sector_valid.continuous_ρ.continuousAt).bounded
    exact bound_one_iff.mpr ⟨c, q.mono fun h => (le_of_lt h)⟩
  refine ((Bound.refl d).mul hb).congr ?_ (.of_forall (mul_one _))
  exact f.pos.mono fun h => by
    rw [← a.sector_valid.ρ_scale h, shadow, a.tag_X]
    unfold lastρ
    congr 1
    ext i
    exact mul_div_cancel₀ _ (B.S.r.scale_pos h i).ne'

lemma white (hx : Ev (x ∈ B.S.band)) (hs : B.lastρ x ≺ d) :
    Ev (B.stain p d (B.X x) = 1) := by
  suffices Near (𝓝 0) (B.shadow d (B.X x)) from this.ev p.one
  refine near_pi.mpr fun i => near_zero_iff.mpr ?_
  have c := a.wvalid.coord hx i
  simp only [shadow, a.tag_X, Pi.div_apply, Frame.Rates.scale_apply] at *
  unfold lastρ at hs
  have q := hx.mono fun h => a.sector_valid.ρ_pos h
  let b := B.S.r.weight i
  have w : 0 < b := (a.sector_valid.weights.weight i).1
  have n : Near (𝓝 0) ((B.S.ρ (sp x) / d) ^ b) := by
    have n₀ := near_zero_iff.mpr (show B.S.ρ (sp x) / d ≺ 1 from by ugrow [hs, f.pos])
    simpa [Real.zero_rpow w.ne'] using n₀.map_nhds (continuousAt_id.rpow_const (.inr w.le))
  have n' : B.S.ρ (sp x) ^ b / d ^ b ≺ 1 := near_zero_iff.mp
    (n.congr ((q.and f.pos).mono fun ⟨u, v⟩ => Real.div_rpow u.le v.le _))
  ugrow [n', c, f.pos.mono fun h => Real.rpow_pos_of_pos h b]

attribute [local irreducible] AllJetAt

lemma shadow_jet (hx : Ev (x ∈ B.S.band)) (hs : B.lastρ x ≲ d) :
    AllJetAt .base 1 (B.shadow d ∘ B.cam x) 0 := by
  refine AllJetAt.pi fun i => ?_
  have c := a.wvalid.coord hx i
  have r : B.S.r.scale (B.S.ρ (sp x)) i ≲ B.S.r.scale d i := by
    simp only [Frame.Rates.scale_apply]
    exact rpow_bound hs (f.pos.mono fun h => h.le) (.const _)
      (.of_forall (a.sector_valid.weights.weight i).1.le)
  simp only [Function.comp_apply, cam, shadow, a.tag_X, Pi.div_apply, Sector.zoom_def, sp_add,
    Frame.Rates.scaleL_apply]
  simp only [sp, Pi.add_apply, Pi.mul_apply, Frame.Rates.scale4_succ, add_div]
  have nd := f.pos.mono fun h => B.S.r.scale_pos h i
  unfold sp at *
  refine (.add (.const (by ugrow [c, r, nd])) ?_)
  have k : B.S.r.scale (B.S.ρ (fun i => x i.succ)) i / B.S.r.scale d i ≲[.base] 1 := by ugrow [r, nd]
  simp only [mul_div_right_comm]
  refine (((AllJetAt.id ?_).apply i.succ).const_smul k).mono (.of_ev_eq (.of_forall (one_mul _)))
  exact .const _

lemma stain_jet (hx : Ev (x ∈ B.S.band))
    (t : Ev (B.X x ∈ tsupport (B.stain p d))) :
    AllJetAt .base 1 (B.stain p d ∘ B.cam x) 0 := by
  refine (a.shadow_jet f hx (a.price p f t)).comp_left
    (AllJetAt.of_compact p.compact (fun _ _ => p.cd.contDiffAt) ?_)
  simpa only [Function.comp_apply, cam_zero] using a.shadow_compact p t

lemma cleared_lens {ℓ : Hy Lens} (m : Ev (B.Uses ℓ)) (l : 1 ≲[B.ω.poly] ℓ.r) :
    Ev (ℓ.x ∈ B.chalk (B.stain p d)) := by
  rcases split_uses m with ⟨x, h, e⟩|⟨x, _, e⟩
  · exact ((e.and h).and (a.shade p f)).mono fun ⟨⟨r, h⟩, s⟩ => by rw [r]; exact s.flat h
  · by_cases t : Ev (B.X x ∈ tsupport (B.stain p d))
    · have l' : 1 ≲[B.ω.poly] B.lastρ x :=
        l.trans (.of_ev_eq (e.mono fun r => by rw [r]; rfl))
      exact (f.tiny (l'.trans (Budget.of_bound _ (a.price p f t)))).elim
    · exact (e.and (ev_not.mpr t)).mono fun ⟨r, v⟩ => by rw [r, focus_x]; exact .inl v

end Loft

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure FoamFit (d : Hy ℝ) (z : Hy ℂ) (U : Set X) (g : Hy (X → TenField)) : Prop where
  floor : Floor B.ω d
  steady : Steady (fare B.P z)
  region : ParamRegion B.ω.poly U
  pure : B.TonePure U z B.baseDrop g
  blends (q : Hy X) (hq : Ev (q ∈ U)) : B.Blends d z (g q)

variable {B} {d : Hy ℝ} {z : Hy ℂ} {U : Set X}

attribute [local irreducible] AllJetAt

namespace FoamFit

variable [JointInterpAPI] {g : Hy (X → TenField)}
variable (a : B.Loft) (h : B.FoamFit d z U g)
include a h

lemma mid : B.TonePure U z (B.baseDrop + 1) g := by
  refine h.pure.interp h.region a.wvalid (.of_forall rfl) h.steady (.const _) (.const _) one_pos ?_
  intro q hq x hx tx
  have s := h.blends _ hq x ⟨hx, tx⟩ 1 h.floor.tiny.bound
    (.of_le (hx.mono fun x => (Real.rpow_pos_of_pos (a.sector_valid.ρ_pos x) _).le)
      (hx.mono fun x => Real.rpow_le_one (a.sector_valid.ρ_pos x).le
        (a.sector_valid.ρ_lt_one_band x).le (mul_nonneg (by norm_num) (Frame.common_pos _).le)))
  simp only [mul_one] at s
  exact s.trans ((Budget.Bound.refl _).mul (.of_le
    (hx.mono fun x => (Real.rpow_pos_of_pos (a.sector_valid.ρ_pos x) _).le)
    (hx.mono fun x => Real.rpow_le_rpow_of_exponent_ge (a.sector_valid.ρ_pos x)
      (a.sector_valid.ρ_lt_one_band x).le (by rw [add_assoc]; norm_num; exact a.overlap))))

lemma budget : JointPure B.ω.poly U B.S (fun t => d * fare B.P z t) B.baseDrop
    (fun q => veil (B.stain p d) (g q) ∘ B.X) where
  lower := h.pure.lower.mono fun l q hq x hx => by
    have m := l q hq hx
    simp only [Function.comp_apply, veil, Pi.zero_apply] at m ⊢
    rw [m, smul_zero]
  band q hq x hx := by
    by_cases t : Ev (B.X x ∈ tsupport (B.stain p d))
    · have e : AllJetAt B.ω.poly 1
          (fun v : X × Sp => B.stain p d (B.cam x v.2)) (q, 0) :=
        ((a.stain_jet p h.floor hx t).mono_budget (Budget.base_le _)).comp_centered
          (x := (q, 0)) (f := Prod.snd) Scratch.ctr.snd
      refine (e.neg.smul ((h.mid a).band q hq x hx)).mono ?_
      refine (Budget.Bound.of_ev_eq (hx.mono fun x => ?_)).trans
        (( (Budget.of_bound _ (a.price p h.floor t)).mul (.refl _)).mul (.refl _))
      rw [Real.rpow_add (a.sector_valid.ρ_pos x), Real.rpow_one]
      unfold lastρ
      ring
    · refine AllJetAt.zero.congr ?_
      exact ((ev_not.mpr t).and hx).mono fun ⟨n, m⟩ => by
        have co := (a.cam_cd (show B.Uses (B.focus x) from .inr ⟨_, m, rfl⟩)).continuous
        change Continuous (B.cam x) at co
        filter_upwards [(co.comp continuous_snd).continuousAt.eventually
          (isClosed_tsupport _ |>.isOpen_compl |>.eventually_mem (by simpa [cam_zero] using n))]
        intro v m'
        change (-B.stain p d (B.cam x v.2)) • _ = 0
        have off : B.stain p d (B.cam x v.2) = 0 := image_eq_zero_of_notMem_tsupport m'
        rw [off, neg_zero, zero_smul]

lemma residual : B.TonePure U z (B.capsule.start θ)
    (fun q => g q + veil (B.stain p d) (g q)) := by
  have cheap : B.TonePure U z B.baseDrop (fun q => veil (B.stain p d) (g q)) :=
    (h.budget p a).mono fun _ _ => h.floor.tiny.bound.mul_left (.refl _)
  have hp : 0 < 0.03 * θ.α := mul_pos (by norm_num) (Frame.common_pos _)
  refine (h.pure.add cheap).interp h.region a.wvalid (.of_forall rfl) h.steady
    (.const _) (.const _) hp ?_
  intro q hq x hx tx
  by_cases hs : d ≲ B.lastρ x
  · have small : θ.α < 1e-2 := by
      obtain ⟨_, _, _, b⟩ := a.ref
      exact Frame.common_small b.ok.aligned.valid.large
    have d0 : d ≲[B.ω.poly] B.lastρ x ^ B.spare :=
      Budget.of_bound _ (hs.trans (.of_le (hx.mono fun x => (a.sector_valid.ρ_pos x).le)
        (hx.mono fun x => Real.self_le_rpow_of_le_one (a.sector_valid.ρ_pos x).le
          (a.sector_valid.ρ_lt_one_band x).le (by unfold spare; linarith))))
    have cl := h.blends _ hq x ⟨hx, tx⟩ _ d0 .rfl
    have y : (1 - B.stain p d (B.X x)) ≲[B.ω.poly] 1 := by
      refine (Budget.Bound.const 1).sub ?_
      by_cases t : Ev (B.X x ∈ tsupport (B.stain p d))
      · have v := (a.stain_jet p h.floor hx t).val.mono (Budget.base_le B.ω.poly)
        simp only [Function.comp_apply, cam_zero, Real.norm_eq_abs] at v
        ugrow [v]
      · exact (Budget.Bound.of_ev_eq ((ev_not.mpr t).mono fun t =>
          image_eq_zero_of_notMem_tsupport t)).trans .zero
    refine (Budget.Bound.of_ev_eq (.of_forall ?_)).trans
      ((y.abs.mul_left cl).trans (.of_ev_eq (hx.mono fun x => ?_)))
    · intro
      simp only [Pi.add_apply, Function.comp_apply, veil, ← Real.norm_eq_abs, ← norm_smul,
        add_smul, one_smul, neg_smul, sub_eq_add_neg]
    · rw [← Real.rpow_add (a.sector_valid.ρ_pos x)]
      rw [show B.capsule.start θ + 0.03 * θ.α = B.leadTone + B.spare from
        by change B.leadTone + 0.14 * θ.α + _ = _ + 0.17 * θ.α; ring]
      rfl
  · refine (Budget.Bound.of_ev_eq ((a.white p h.floor hx hs).mono fun e => ?_)).trans .zero
    simp only [Pi.add_apply, Function.comp_apply, veil, e, neg_smul, one_smul,
      add_neg_cancel, norm_zero]

lemma sound {w : Hy (X → TenField)}
    (same : Ev (∀ q ∈ U, w q = veil (B.stain p d) (g q)))
    (off : Ev (∀ q ∈ U, ∀ x ∈ B.chalk (B.stain p d),
      veil (B.stain p d) (g q) x = 0)) :
    B.Sound B.ω.poly d z U B.baseDrop w where
  flat q hq x hx := by
    refine AllJetAt.zero.congr ?_
    exact ((((h.region.open_.and hq).and ((a.shade p h.floor).and hx)).and
      (same.and off))).mono fun ⟨⟨⟨o, b⟩, s, t⟩, e, l⟩ => by
        filter_upwards [continuousAt_fst.eventually (o.eventually_mem b),
          continuousAt_snd.eventually (a.chalk_open.eventually_mem (s.flat t))] with y r m
        exact (congrFun (e _ r) _).trans (l _ r _ m)
  band q hq x hx := by
    refine (((h.budget p a).band q hq x hx).mono (.of_ev_eq (.of_forall (mul_assoc ..)))).congr ?_
    exact ((h.region.open_.and hq).and same).mono fun ⟨⟨o, b⟩, e⟩ => by
      filter_upwards [continuousAt_fst.eventually (o.eventually_mem b)] with y r
      exact congrFun (e _ r) _

end FoamFit

/-! ## Assembly from recorded loops -/

variable (B)

/-- Fast loop, base. `d` is also the shading radius we'll use. -/
structure Satin (U : Set X) (d : Hy ℝ) (f : Hy (X → RunList)) (r : Hy (X → Scroll θ))
    (ψ : Hy (X → B.Limits)) (P : Hy (X → B.Airwaves)) : Prop where
  floor : Floor B.ω d
  spin : Ev (∀ q ∈ U, B.Stacks (f q) ∧ Repeats 1 1 univ (fun _ => f q))
  notes : B.Notes B.ω.poly 1 1 U f
  smooth : Ev (SmoothNotes U f)
  heard (q : Hy X) (hq : Ev (q ∈ U)) : B.FizzHeard d (r q) (ψ q) (P q) (f q)

structure SatinPair (z : Hy ℂ) (U : Set X) (e : Hy ℝ) (g : Hy (X → Duo RunList))
    (r : Hy (X → Scroll θ)) (dr : Hy (X → Duo (Scroll θ)))
    (ψ : Hy (X → B.Limits)) (P : Hy (X → B.Airwaves)) : Prop where
  floor : Floor B.ω e
  twist : Ev (z ≠ 0)
  pin : Ev (‖z‖ = 1 ∨ ∀ q ∈ U, g q = 0)
  spin : Ev (∀ q ∈ U, (∀ i, B.Stacks (g q i)) ∧ Repeats z 1 univ (g q))
  notes (i) : B.Notes B.ω.poly 1 z U (fun q => g q i)
  heard (q : Hy X) (hq : Ev (q ∈ U)) (i : Bool) :
    ∃ u : Hy B.Limits, B.FizzHeardD e z (r q) (dr q i) (ψ q) u (P q) (g q i)

variable {B}

def thread (θ : Turf) (f : RunList) : ℤ → Page := fun j => Page.long θ (f j)

lemma thread_add (f g : RunList) : thread θ (f+g) = thread θ f + thread θ g :=
  funext fun _ => map_add _ _ _

lemma thread_zero : thread θ 0 = 0 :=
  funext fun _ => map_zero _

abbrev Spool (B : Board θ) (U : Set X) (A : Hy (ℝ → ℝ)) (f : Hy (X → RunList)) :=
  B.capsule.Tapes B.ω.poly U A (fun q => thread θ (f q))

variable {f : Hy (X → RunList)} {A : Hy (ℝ → ℝ)}

lemma splice {g : Hy (X → RunList)} (h : B.Spool U A f) (k : B.Spool U A g) :
    B.Spool U A (fun q => f q + g q) := by
  simp only [Spool, thread_add]
  refine ⟨?_, (h.clears.and k.clears).mono (fun ⟨h, k⟩ q b j => (h q b j).add (k q b j)),
    fun q b j y t => (h.joint q b j y t).add (k.joint q b j y t)⟩
  obtain ⟨r, hr, h⟩ := h.box
  obtain ⟨s, hs, k⟩ := k.box
  exact ⟨max r s, hr.trans_le (le_max_left ..), (h.and k).mono fun ⟨h, k⟩ q b j =>
    (tsupport_add _ _).trans (union_subset
      ((h q b j).trans (Page.box_mono hr (le_max_left ..)))
      ((k q b j).trans (Page.box_mono hs (le_max_right ..))))⟩

variable [Cusp.Engine]

section
variable {l : Hy (X → Lilt θ)} {v : Hy (X → Duo (Lilt θ))}

lemma Medium.augment (h : B.Medium U l) (p : B.Spool U 1 f) :
    B.capsule.Ready B.ω.poly U (fun q => B.packet (l q) (f q)) :=
  { h.ready.mono_budget (Budget.base_le _) with tapes := p }

lemma MediumPair.augment (h : B.MediumPair z U l v) {g : Hy (X → RunList)}
    (p : B.Spool U (fare B.P z) g) (i) :
    B.capsule.Variation B.ω.poly U (fare B.P z)
      (fun q => B.packet (l q) (f q)) (fun q => B.pvar (v q i) (g q)) :=
  { (h.variation i).mono_budget (Budget.base_le _) with tapes := p }

end

section
variable {K : ℝ} {c c' : Scalar} {r dr : Scroll θ} {f g : RunList}

lemma play_served (m : B.capsule.cusp (B.muted r.l) = r.l.cusp) :
    B.capsule.cusp (B.full (B.serve K c r f)) = (B.serve K c r f).cusp := by
  change ((B.stem r.l).play _ _ (thread θ (r.l.pages + f))).uncurry =
    r.l.cusp + B.highPlay r f
  rw [← m, thread_add, map_add]
  rfl

lemma played_zero : B.highPlay r 0 = 0 := by
  change ((B.stem r.l).play _ _ (thread θ 0)).uncurry = 0
  rw [thread_zero, map_zero]; rfl

lemma dplay_served (m : B.capsule.dcusp (B.muted r.l) (B.muteVar dr.l) = dr.l.cusp) :
    B.capsule.dcusp (B.full (B.serve K c r f)) (B.fullVar (B.serveD K c c' r dr f g))
      = (B.serveD K c c' r dr f g).cusp := by
  change ((B.stem r.l).dplay _ _ _ (thread θ (r.l.pages + f))
    (thread θ (dr.l.pages + g))).uncurry = dr.l.cusp + B.highPlayD r dr f g
  rw [← m, thread_add, thread_add, Cusp.Input.dplay, map_add, map_add, add_add_add_comm]
  rfl

lemma quiet_glint (silent : EqOn r.w.amp 0 (padded B.E)) (y : r.l.Y = id)
    (hf : B.Fitted r.l) :
    B.Quiet (B.glint K c r 0) where
  pages := rfl
  cusp := played_zero
  wing x m := by
    change (-c (r.l.Z x)) • B.fizz r 0 K (r.l.Z x) = 0
    have h := hf.left x
    rw [y, id_eq] at h
    rw [h, fizz, Pi.sub_apply, hiFast_eq, foam, played_zero, hiAmp, Function.comp_apply, silent]
    · simp
    · change r.l.Y x ∈ B.E
      rwa [y]

end

variable {g : Hy (X → Duo RunList)} {e : Hy ℝ} {φ : Scalar}
variable {ψ : Hy (X → B.Limits)} {P : Hy (X → B.Airwaves)}
variable {r : Hy (X → Scroll θ)} {dr : Hy (X → Duo (Scroll θ))}

namespace Satin

variable (s : B.Satin U d f r ψ P) (a : B.Loft)
variable (h : B.Medium U (fun q => (r q).l)) (u : B.Roll φ U r) (w : B.Bright φ)
include s a h

lemma playable : Ev (∀ q ∈ U, B.Play (r q).l (f q)) :=
  ((s.spin.and h.proper).and h.ready.well).mono fun ⟨⟨n, m⟩, b⟩ q x =>
    ⟨(m q x).fit, (m q x).lit.under, b q x, (m q x).echo.slots, (m q x).echo.under, (n q x).2,
      fun j => (Motif.pileBox a (n q x).1 j).trans a.box_plus⟩

lemma spool : B.Spool U 1 f :=
  a.tapes_one s.notes (ev_const.mp h.ready.region.open_)
    ((s.playable a h).mono fun m q b => (m q b).box)

variable (t : B.SatinPair z U e g r dr ψ P)
variable (h' : B.MediumPair z U (fun q => (r q).l) (fun q i => (dr q i).l))
  (u' : B.RollPair z U r dr)

include t h'

omit s h in
lemma playable_d : Ev (∀ q ∈ U, B.PlayPair z (fun i => (dr q i).l) (g q)) :=
  ((t.spin.and h'.proper).and t.pin).mono fun ⟨⟨n, m⟩, p⟩ q x =>
    ⟨fun i => ((m q x).fit i).slots_cd, fun i => ((m q x).lit i).under,
      (m q x).echo.slots, (m q x).echo.under, (n q x).2,
      fun i j => (Motif.pileBox a ((n q x).1 i) j).trans a.box_plus, p.imp_right fun p => p _ x⟩

omit s in
lemma spool_d (i) : B.Spool U (fare B.P z) (fun q => g q i) :=
  a.tapes (t.notes i) (ev_const.mp h.ready.region.open_)
    ((playable_d a t h').mono fun m q b => (m q b).box i)
    (t.pin.mono fun m => m.imp_right fun f q b => congrFun (f q b) i)

variable [Cusp.EmitAPI] [Cusp.FlashAPI]
include u
omit t h'

lemma nectar : B.Nectar U r f where
  ready := h.augment (s.spool a h)
  motif :=
    (((s.playable a h).and s.spin).and
      (u.proper.and (u.shine (show (0:ℝ)<2 from by norm_num)))).mono
      fun ⟨⟨p, n⟩, m, k⟩ q b => ⟨m q b, k q b, a.play (p q b), (n q b).2, (n q b).1⟩

omit u in
include t h' u' in
lemma nectar_d : B.NectarPair z U r dr f g where
  twist := t.twist
  variation i := h'.augment (spool_d a h t h' i) i
  motif :=
    ((((s.playable a h).and (playable_d a t h')).and t.spin).and
      (u'.proper.and (u'.shine (show (0:ℝ)<2 from by norm_num)))).mono
      fun ⟨⟨⟨p, o⟩, n⟩, m, k⟩ q b => ⟨m q b, k q b, a.dplay (p q b) (o q b), (n q b).2, (n q b).1⟩

variable [Capsule.HeadAPI] [Capsule.ForwardAPI]
include w

lemma fit : B.FoamFit d 1 U (fun q => B.fizz (r q) (f q) B.ω.K) := by
  have n := s.nectar a h u
  exact ⟨s.floor, by simpa only [fare_one_fn] using Steady.one, n.ready.region, n.pure a u w,
    fun q b => n.blends a b (s.heard _ b)⟩

variable [JointInterpAPI]
local notation "K" => B.ω.K
local notation "c" => B.stain p d
local notation "v" => B.stain p e

lemma patch : B.Patch U (fun q => B.serve K c (r q) (f q)) := by
  have n := s.nectar a h u
  have pairs := n.motif.and (a.shade p s.floor)
  have fit := s.fit a h u w
  have k := h.ready.mono_budget (Budget.base_le B.ω.poly)
  refine {
    pages := s.smooth
    play := h.cusp.mono fun m q b => play_served (m _ b)
    ready := h.augment (splice k.tapes (s.spool a h))
    trim := {
      pages := s.notes
      gleam := pairs.mono fun ⟨m, p⟩ q b => (m q b).glow_smooth a p
      echo := pairs.mono fun ⟨m, p⟩ q b => (m q b).glow p
      wing := ⟨_, s.floor.pos, s.floor.tiny, fit.sound p a
        (n.motif.mono fun m q b => (m q b).wing)
        (n.motif.mono fun m q b _ y => (m q b).clear a y)⟩
    }
    hidden := fun _ m l => (n.motif.and (a.cleared_lens p s.floor m l)).mono fun ⟨t, z⟩ =>
      (a.chalk_open.eventually_mem z).mono fun _ y q b =>
        ((t q b).clear_wing a y).self_of_nhds
    low := ?_
  }
  have l := fit.residual p a
  simp only [TonePure, fare_one_fn] at l
  exact ((((h.short.mono_budget (Budget.base_le _)).mono_b a.wvalid
      (.of_forall (a.decay.trans (by linarith)))).add l).congr k.region.open_ a.wvalid
    (n.motif.mono fun m q b _ _ => congrFun ((m q b).served) _))

variable [FiniteDimensional ℝ X]
include t h' u'

lemma patch_d (le : d ≲[B.ω.poly] e) :
    B.PatchPair z U (fun q => B.serve K c (r q) (f q))
      (fun q i => B.serveD K c v (r q) (dr q i) (f q) (g q i)) := by
  have n := s.nectar a h u
  have j := s.nectar_d a h t h' u'
  have pair := n.motif.and j.motif
  have base := a.shade p s.floor
  have pairs := pair.and (base.and (a.shade p t.floor))
  have fit (i) : B.FoamFit e z U (fun q => B.fizzD (r q) (dr q i) (f q) (g q i) K) := by
    refine ⟨t.floor, (j.variation i).steady, n.ready.region, n.pure_d a u w j u' i,
      fun q b => n.blends_d a b (s.heard _ b) j le ?_ i⟩
    intro k
    obtain ⟨d, m⟩ := t.heard q b k
    exact ⟨d, e, .rfl, m⟩
  refine {
    play := h'.cusp.mono fun m q b i => dplay_served (m _ b i)
    variation := fun i => h'.augment
      (splice ((h'.variation i).mono_budget (Budget.base_le _)).tapes
        (spool_d a h t h' i)) i
    trim := {
      pages := t.notes
      gleam := pairs.mono fun ⟨⟨m, j⟩, p, k⟩ q b => (m q b).glow_smooth_d a p (j q b) k
      echo := pairs.mono fun ⟨⟨m, j⟩, p, k⟩ q b => (m q b).glow_d a p (j q b) k
      wing := fun i => ⟨_, t.floor.pos, t.floor.tiny, (fit i).sound p a
        (n.motif.mono fun m q b => (m q b).wingD _ _)
        (pair.mono fun ⟨m, j⟩ q b _ y => (m q b).clear_d a (j q b) y i)⟩
    }
    hidden := fun i _ m l => by
      have y := a.cleared_lens p s.floor m l
      have z := a.cleared_lens p t.floor m l
      exact (pair.and (y.and z)).mono fun ⟨⟨m, j⟩, y, z⟩ =>
        ((a.chalk_open.eventually_mem y).and (a.chalk_open.eventually_mem z)).mono
          fun _ h q b => (m q b).clear_wing_d a (j q b) h.1 h.2 i
    low := ?_
  }
  intro i
  have l := (fit i).residual p a
  exact ((((h'.dshort i).mono_budget (Budget.base_le _)).mono_b a.wvalid
      (.of_forall a.decay)).add l).congr n.ready.region.open_ a.wvalid
    ((n.motif.and base).mono fun ⟨m, p⟩ q b => (m q b).served_d a p _ _)

end Satin

/-! ## Producing recordings -/

omit [Cusp.Engine]

lemma Satin.freeze (s : B.Satin U d f r ψ P) {x : Hy X} (hx : Ev (x ∈ U)) :
    B.Satin U d (fun _ => f x) (fun _ => r x) (fun _ => ψ x) (fun _ => P x) where
  floor := s.floor
  spin := (s.spin.and hx).mono fun ⟨h, q⟩ _ _ => h _ q
  notes := s.notes.freeze hx
  smooth := (s.smooth.and hx).mono fun ⟨h, q⟩ y _ j a =>
    (h _ q j a).comp (f := fun u : X × V 3 => (x, u.2)) (y, a) (by fun_prop)
  heard _ _ := s.heard _ hx

lemma Loft.make_satin (a : B.Loft) (ho : IsOpen U)
    (b : B.Radio U ψ P)
    (l : ∀ x : Hy X, Ev (x ∈ U) → B.Listens (ψ x) (P x) (r x)) :
    ∃ (d : Hy ℝ) (f : Hy (X → RunList)), B.Satin U d f r ψ P ∧
      Ev (∀ x ∈ U, B.Silent (P x) → f x = 0) := by
  obtain ⟨k, δ, h, s, t, c⟩ := a.cast ho b.echoAmp
  obtain ⟨d, v, w⟩ := (Admits.pow t).choose
  refine ⟨d, fun x _ => k x,
    ⟨v, ?_, ?_, ?_, fun x q => ⟨l _ q, ?_, ?_⟩⟩, ?_⟩
  · exact h.support.mono fun h x q => ⟨fun _ => h x q,
      fun _ _ => turns_one.mpr fun _ => rfl⟩
  · intro x q j y
    simp only [fare_one, one_mul]
    exact h.jet (x, y) q
  · exact h.cd.mono fun h x q _ y => h (x, y) q
  · have le : δ ≲[B.ω.poly] d := by simpa only [pow_one] using w 1
    exact fun i l b _ _ _ v => c _ q _ _ b _ _ _ (le.trans v)
  · exact fun i y m t => (b.theta.jet _ q i y m t).val.mono B.ω.sub_le
  · exact s.mono fun s x q silent =>
      funext fun _ => s x q fun i y m t => by rw [echoAmp, amplify, silent i y m, smul_zero]

lemma stack_loop {x : Duo Page} (h : ∀ i, tsupport (x i) ⊆ B.stack) (z : ℂ) (i : Bool) :
    B.Stacks (Duo.loop z x i) := by
  intro j y hh
  contrapose! hh
  have n (i) : ∀ᶠ a in 𝓝 y, x i a = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun k => hh (h i k))
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [n true, n false] with a ha hb
  simp [Duo.loop, zMix_def, ha, hb]

lemma loop_notes (a : B.Loft) (n : Ev (z ≠ 0)) {f : Hy (Duo Page)}
    (h : ∀ i, B.PageRun U B.stack (fun _ => f i)) (i : Bool) :
    B.Notes B.ω.poly 1 z U (fun _ => Duo.loop z f i) := by
  intro x m j y
  have k := jet_zMix (z := z ^ j) (f := fun k (u : X × V 3) => f k u.2)
    (fun k => (h k).jet (x, y) m) i
  refine (k.mono ?_).congr ?_
  · exact .of_ev_eq (n.mono fun h => by simpa [fare] using (fare_step a.pos.ne' h j 0).symm)
  · exact .of_forall (.of_forall fun u => by simp [Duo.loop, zMix_def])

lemma Loft.make_satin_d (a : B.Loft) (ho : IsOpen U) (b : B.Radio U ψ P)
    {x : Hy X} (hx : Ev (x ∈ U))
    {r : Hy (Scroll θ)} {dr : Hy (Duo (Scroll θ))} {u : Hy (Duo B.Limits)}
    (fd : ∀ i, B.Frequency U (fun _ => u i))
    (l : ∀ i, B.ListensPair z (u i) (P x) r (dr i))
    (n : Ev (z ≠ 0)) {pin : Prop}
    (un : ¬pin → Ev (‖z‖ = 1))
    (s : pin → Ev (∀ j i l, B.fleet.size l < 5 → u j i l = 0))
    (hd : Floor B.ω d) :
    ∃ (e : Hy ℝ) (g : Hy (Duo RunList)), d ≲[B.ω.poly] e ∧
      B.SatinPair z U e (fun _ => g) (fun _ => r) (fun _ => dr)
        (fun _ => ψ x) (fun _ => P x) ∧
      (pin → Ev (∀ i, g i = 0)) := by
  choose k δ h mute t c using fun i => a.cast ho (b.detune (fd i))
  obtain ⟨e, v, p, q⟩ :=
    ((Admits.pow hd.tiny).and (Admits.both fun i => Admits.pow (t i))).choose
  let f : Hy (Duo Page) := fun i => k i x
  let g : Hy (Duo RunList) := Duo.loop z f
  have zero (pin : pin) : Ev (∀ i, g i = 0) := by
    have o : Ev (∀ i, f i = 0) := eventually_all.mpr fun i =>
      (((s pin).and hx).and (mute i)).mono fun ⟨⟨m, h⟩, v⟩ =>
        v x h fun j y b t => by rw [detune, amplify, m i j y b, zero_smul]
    exact o.mono fun o i => funext fun j => by simp [g, Duo.loop, zMix_def, o]
  refine ⟨e, g, by simpa only [pow_one] using p 1, ⟨v, n, ?_, ?_, ?_, ?_⟩, zero⟩
  · by_cases m : pin
    · exact (zero m).mono fun h => .inr fun _ _ => funext h
    exact (un m).mono Or.inl
  · have o : Ev (∀ i, tsupport (f i) ⊆ B.stack) :=
      eventually_all.mpr fun i => ((h i).support.and hx).mono fun ⟨h, x⟩ => h _ x
    exact (o.and n).mono fun ⟨o, n⟩ _ _ => ⟨stack_loop o _, Duo.loop_repeats n _⟩
  · exact loop_notes a n (f := f) (fun i => (h i).freeze hx)
  · intro _ _ i
    refine ⟨u i, l i, ?_, ?_, ?_⟩
    · simp only [g, Duo.loop_zero]
      have le : δ i ≲[B.ω.poly] e := by simpa only [pow_one] using q i 1
      exact fun _ y h _ _ _ p => c i _ hx _ _ h _ _ _ (le.trans p)
    · intro j y m
      have k := ((fd i).jet _ hx j y m).val.mono B.ω.sub_le
      simp only [Real.norm_eq_abs] at k
      ugrow [k]
    · by_cases m : pin
      · exact .inr (((zero m).and (s m)).mono fun ⟨k, v⟩ => ⟨k i, v i⟩)
      exact .inl (un m)

lemma Dye.exists_dye : Nonempty Dye := by
  let f (x : V 3) := 2 - ∑ i, x i ^ 2
  have h : ContDiff ℝ ∞ f := by unfold f; fun_prop
  refine ⟨Real.smoothTransition ∘ f, Real.smoothTransition.contDiff.comp h, ?_, ?_⟩
  · refine (isCompact_closedBall (0 : V 3) 2).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x m
    have e : 0 < f x := lt_of_not_ge (fun y => m (Real.smoothTransition.zero_of_nonpos y))
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    intro i
    have u : x i ^ 2 ≤ ∑ i, x i ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    unfold f at e
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · exact (h.continuous.continuousAt.eventually (le_mem_nhds (show 1 < f 0 by simp [f]))).mono
      fun _ => Real.smoothTransition.one_of_one_le

end Board
end

namespace Finale
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Board Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped SmoothBranching.FastInstances

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount] [Process]
variable [Cusp.Engine] [Cusp.EmitAPI] [Cusp.FlashAPI]
variable [Capsule.HeadAPI] [Capsule.ForwardAPI] [JointInterpAPI]
variable {e : Cal.Env}

local notation "B" => board e

lemma primable (a : (B).Loft) {φ : Scalar} (w : (B).Bright φ)
    (u : Process.Compliant e φ) (h : Process.Audio e) (act : Process.Actor e) :
    Primable e := by
  have ho : IsOpen (disk e) := Metric.isOpen_ball
  obtain ⟨p⟩ := Dye.exists_dye
  obtain ⟨ψ, P, b⟩ := act
  obtain ⟨d, f, s, m⟩ := a.make_satin ho b.radio b.listen
  refine ⟨fun q => (B).glint (B).ω.K ((B).stain p d) (Process.path e q) (f q),
    ⟨s.patch p a h.medium u.roll w, ?_⟩, ?_⟩
  · exact (((m.and b.silent).and u.start).and u.roll.proper).mono fun ⟨⟨⟨m, t⟩, k⟩, j⟩ => by
      dsimp only
      rw [m _ (zero_disk e) t]
      refine quiet_glint k.amp ?_ (j _ (zero_disk e)).lilt.fit
      rw [Lilt.Y, k.slow, u.origin.ξ, add_zero]
  intro r n
  have nz := (n.good.twist_bound.2.nz (.of_forall one_ne_zero)).mono fun t =>
    norm_ne_zero_iff.mp t
  have hx := requested_point n
  obtain ⟨_, l⟩ := b.pair n
  obtain ⟨c, g, le, k, o⟩ := a.make_satin_d ho b.radio hx l.frequency l.listen nz
    n.good.unit l.pin s.floor
  refine ⟨fun i => (B).glintD (B).ω.K ((B).stain p d) ((B).stain p c) (Process.path e r.point)
    (Process.response r i) (f r.point) (g i), ?_, o⟩
  exact (s.freeze hx).patch_d p a (h.medium.freeze hx h.medium.ready.region)
    (u.roll.freeze hx) w k (h.pair_medium n) (u.pair_roll n) le

end Finale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
