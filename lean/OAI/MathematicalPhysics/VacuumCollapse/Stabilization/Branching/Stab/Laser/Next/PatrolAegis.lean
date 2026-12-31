module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Pen.Score
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Paladin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Therm
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreRobustAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaLinear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# From chamber geometry to low wave estimates

Part of the wave application for the two continuation steps; see
`Paladin` and `Deck` for the interfaces.

* Uniform chamber geometry. `Patrol.Guard` gives strict outflow
  margins resilient to pointwise perturbation, by reference periodicity.
  Depending on which continuation, the rim of the central ball is also
  an outflow boundary, or lies strictly below the active layer; in the
  latter case a wave vanishing below the inner boundary has no interaction
  with the rim, and we work on the whole torus.
* At a C¹-close profile (`Pen.Resident`): current certificates including
  C¹ closeness of principal, C⁰ closeness of first-order part, and surface
  hypotheses.
* For periodic data (`Patrol.Posture`), fit the chamber geometry and
  equation into the shared reactor and machine theory. High qualitative
  certificates (`Guild`) for raw and mild linearizations.
* `Duel` pairs a reference machine with one having C¹/C⁰-close instantaneous
  coefficients and qualitative regularity; start preparing low stability.
  One case: raw reference versus mild current (`Watch.duel`). Another:
  plain non-delayed machines (`plain_duel`) for top-order propagation,
  with no stationarity required of the perturbed machine.
* `Duel.lower`: for two machines with C¹/C⁰-close instantaneous
  coefficients (only reference required stationary), the needed robust
  estimates on the one-turn propagation on the torus.
* `Watch.ballast`: use this, the delay comparison and renewal to first
  get low-level exponential stability for the *mild* machine (reference
  potential). In particular we don't need estimates on high derivatives
  to do this. Also get high-level thermal hypotheses for the actual machine.
* `escort`, `defend`: chamber wave estimate with no delay. Use the weak
  wave estimate of renewal (low level suffices, since the system may be
  a prolongation), absorbing the acceleration and velocity errors
  (slice calculus); pass through the extension operator.
* `chief_cold`, `plain_cold`: both applications get their thermal input
  from one of two places: sharp transport along trapped rays, or just
  a lifetime bound for causal paths in the shell.
* Thus `PaladinAPI` and the estimate for `BulwarkAPI`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Micro SmoothBranching.Micro

/-! ## Outflow margins -/
section
open SmoothBranching.Extensions
open Laser.Phase (outer)

variable {d : Deck} {q b : ℕ}

namespace Deck.Firm

variable (hd : d.Firm q b) {p : Sp}
include hd

lemma gate_radpos : 0 < d.R := lt_of_lt_of_le (by norm_num) hd.radius.1
lemma gate_radsmall : d.R < 1 / 2 := lt_of_le_of_lt hd.radius.2 (by norm_num)

lemma gate_shop_good [PanelAPI] : d.shop.Good where
  out := by
    rcases le_or_gt d.rate 0 with hw|he
    · rw [west_shop hw]; exact PanelAPI.forBall.2 _ hd.radius
    · rw [east_out he]; exact Shop.inward_univ _
  inner t := let ⟨st, h⟩ := hd.stencil; ⟨st, h.inner t⟩
  sub := by
    intro t x h
    change d.h (tx t x) < 0 at h
    rcases le_or_gt d.rate 0 with hw|he
    · rw [west_shop hw]
      simpa only [sp_tx] using! hd.inside hw _ (h.le.trans (by norm_num))
    · rw [east_out he]
      trivial

lemma gate_shop_period : d.shop.Periodic d.P := by
  intro t
  ext x
  change d.h (tx _ _) < 0 ↔ d.h (tx _ _) < 0
  rw [tx_jump, hd.echo]

lemma gate_field_closure (r : outer p ≤ d.R) : p ∈ closure d.field := by
  have c : sp p ∈ closure d.center := by rw [center, closure_rad_lt hd.gate_radpos]; exact r
  have m : MapsTo (tx (p 0)) d.center d.field := fun x h => by
    change sp _ ∈ d.center; rwa [sp_tx]
  simpa only [tx_sp] using m.closure
    ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)) c

lemma gate_shell_active : d.shell ⊆ closure d.active :=
  fun _ h => (isOpen_lt continuous_const hd.cd_height.continuous).closure_inter
    ⟨hd.gate_field_closure h.1, lt_of_lt_of_le (neg_neg_of_pos
      (lt_of_lt_of_le (by norm_num) hd.deep)) h.2⟩

lemma gate_rad (r : outer p ≤ d.R) : torRad (sp p) = outer p :=
  torRad_eq (mem_cube.mpr ((norm_le_rad _).trans (r.trans hd.gate_radsmall.le)))

lemma gate_cage (h : |d.h p| ≤ 1) : sp p ∈ ball d.R := by
  rcases le_or_gt d.rate 0 with w|e
  · exact hd.inside w _ ((abs_le.mp h).2.trans (by norm_num))
  · exact ball_mono (by linarith) (hd.contained e _ (by linarith [hd.deep, (abs_le.mp h).1]))

lemma gate_rim_low (he : 0 < d.rate) (r : outer p = d.R) : d.h p < -1 := by
  by_contra! k
  linarith [mem_ball.mp (hd.contained he p (by linarith [hd.deep])), hd.gate_rad r.le]

lemma gate_rim_high (hw : d.rate ≤ 0) (r : outer p = d.R) : 4 < d.h p := by
  by_contra! k
  exact (mem_ball.mp (hd.inside hw _ k)).ne ((hd.gate_rad r.le).trans r)

lemma gate_rim_active (hw : d.rate ≤ 0) (r : outer p = d.R) : p ∈ closure d.active :=
  hd.gate_shell_active ⟨r.le, le_of_lt (lt_trans (by norm_num) (hd.gate_rim_high hw r))⟩

lemma gate_inside_active (r : outer p ≤ d.R) (h : |d.h p| ≤ 1) : p ∈ d.active :=
  ⟨(hd.gate_rad r).symm.trans_lt (mem_ball.mp (hd.gate_cage h)), by
    linarith [hd.deep, (abs_le.mp h).1]⟩

/-- Take a spatial translate of a zero point to the central ball. -/
lemma gate_zero_point (h : d.h p = 0) :
    ∃ k : Λ 3, let z := p + tx 0 (grid k)
    z ∈ d.field ∧ d.h z = 0 ∧ grad d.h z = grad d.h p := by
  obtain ⟨k, hk⟩ := hd.gate_cage (p := p) (by simp [h])
  have echo : Shifts univ (tx 0 (grid k)) d.h := by
    intro x _
    rw [← tx_sp x, ← tx_sum, add_zero]
    exact hd.height.per ..
  refine ⟨k, ?_, (echo p trivial).trans h, echo.grad isOpen_univ p trivial⟩
  change sp p + sp (tx 0 (grid k)) ∈ d.center
  rwa [sp_tx]

lemma gate_zero_grad (h : d.h p = 0) : sp (grad d.h p) ≠ 0 :=
  let ⟨_, r, h, e⟩ := hd.gate_zero_point h
  by rw [← e]; exact hd.normal _ r (by rw [h]; norm_num)

lemma gate_backtrack {v : Sp} (pos : 0 < grad d.h p ⬝ᵥ v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, d.h (p - t • v) < d.h p := by
  have k := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub p
  have f := ((hd.cd_height.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 k)
  simp only [zero_smul, sub_zero, one_smul, map_neg, ← grad_dot] at f
  have lt := (hasDerivAt_iff_tendsto_slope_left_right.mp f).2.eventually
    (gt_mem_nhds (neg_neg_of_pos pos))
  filter_upwards [lt, self_mem_nhdsWithin] with t h ht
  simpa only [slope_def_field, sub_zero, (div_lt_iff₀ (show 0 < t from ht)), zero_mul,
    Function.comp_apply, zero_smul, sub_neg] using h

lemma gate_inner_region : Shop.region d.shop.inner = {p | d.h p ≤ 0} := by
  ext p
  change sp p ∈ closure {x | d.h (tx (p 0) x) < 0} ↔ d.h p ≤ 0
  constructor
  · intro h
    rw [← tx_sp p]
    have c : Continuous fun x => d.h (tx (p 0) x) :=
      hd.cd_height.continuous.comp ((txCLE 3).continuous.comp
        (continuous_const.prodMk continuous_id))
    exact closure_minimal (fun _ h => show _ ≤ _ from le_of_lt h)
      (isClosed_le c continuous_const) h
  intro h
  obtain lt | e := h.lt_or_eq
  · exact subset_closure (show d.h _ < 0 by rwa [tx_sp])
  let w := sp (grad d.h p)
  let v := tx 0 w
  have g : 0 < grad d.h p ⬝ᵥ v := by
    rw [dotProduct, Fin.sum_univ_succ, show v 0 = 0 from rfl, mul_zero, zero_add]
    change 0 < w ⬝ᵥ sp (tx 0 w)
    rw [sp_tx]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (dotProduct_self_eq_zero.not.mpr (hd.gate_zero_grad e)))
  have t : Tendsto (fun t : ℝ => p - t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa only [zero_smul, sub_zero] using! (tendsto_const_nhds (x := p)).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds (x := v)))
  refine mem_closure_of_tendsto (((txCLE 3).symm.continuous.snd.tendsto p).comp t) ?_
  filter_upwards [hd.gate_backtrack g] with t ht
  change d.h (tx (p 0) (sp (p - t • v))) < 0
  have eq : (p - t • v) 0 = p 0 := by
    change _ - t • (0 : ℝ) = _
    rw [smul_zero, sub_zero]
  rw [← eq, tx_sp]
  exact ht.trans_le e.le

lemma gate_inner_past {g : Sp → Mat 4 4} (hs : ∀ p, Sliced (g p))
    (flux : ∀ p, d.h p = 0 → (Cone.ofSlice (g p)).temporal (grad d.h p)) :
    Shop.Past g univ d.shop.inner where
  isClosed := hd.gate_inner_region ▸ isClosed_le hd.cd_height.continuous continuous_const
  step := by
    rw [hd.gate_inner_region]
    intro p h _
    obtain l | e := lt_or_eq_of_le (show d.h p ≤ 0 from h)
    · exact .of_mem_nhds (hd.cd_height.continuous.continuousAt.eventually
        (ge_mem_nhds l))
    intro v pos hv
    have ne : v ≠ 0 := fun hz => (show (0 : ℝ) < 0 by rw [hz] at pos; exact pos).false
    have hp := flux p e v ((hs p).causal_iff.mpr ⟨hv.le, pos.le⟩) ne
    exact (hd.gate_backtrack hp).mono fun _ h => h.le.trans e.le

end Deck.Firm

namespace Patrol

lemma sliced {A : Mat 4 4} (h : GoodA A) : Sliced A⁻¹ :=
  ⟨h.1.inv, by rw [h.1.inv_inv, h.2]; norm_num⟩

abbrev symbol (d : Deck) (u : Ten ℝ) : Mat 4 4 := Reduced.psym (clipValue d.γ u)
abbrev base (d : Deck) := symbol d ∘ d.u.uncurry

lemma chart [ClipAPI] (d : Deck) : Continuous (symbol d) := by
  change Continuous ((clip d.γ).form.a ∘ (fun u => (0, u)))
  exact (ClipAPI.a_cd d.γ).continuous.comp (continuous_const.prodMk continuous_id)

lemma good [ClipAPI] (d : Deck) (u) : GoodA (symbol d u) :=
  ClipAPI.good d.γ (0, u)

/-- Strict covector flow with margin. -/
def Flux (A : Mat 4 4) (n : Sp) (ε : ℝ) : Prop :=
  bil A n n < -ε ∧ (A *ᵥ n) 0 < 0

lemma Flux.temporal {A : Mat 4 4} {n : Sp} {ε} (h : Flux A n ε) (g : GoodA A) (pos : 0 ≤ ε) :
    (Cone.ofSlice A⁻¹).temporal n := by
  rw [(sliced g).temporal_iff, g.1.inv_inv]
  exact ⟨h.1.trans_le (neg_nonpos.mpr pos), h.2⟩

end Patrol

open Patrol

namespace Deck.Firm

variable (hd : d.Firm q b) {p : Sp}
include hd

lemma gate_base_cont : Continuous d.u.uncurry :=
  continuous_iff_continuousAt.mpr fun _ =>
    (hd.cd_base ((show 1 < 100 * W by decide).trans_le hd.large) _).continuousAt

lemma gate_sliced_base (hp : p ∈ closure d.active) : Sliced (met d.u p) :=
  (Reduced.sliced_decode _).mpr (hd.good hp)

variable [ClipAPI]

lemma gate_conformal (hp : p ∈ closure d.active) :
    ∃ c : ℝ, 0 < c ∧ Patrol.base d p = c • (met d.u p)⁻¹ := by
  refine ⟨_, inv_pos.mpr (neg_pos.mpr (hd.gate_sliced_base hp).inv_neg), ?_⟩
  rw [Patrol.base, Function.comp_apply, symbol, (ClipAPI.clips _).eq _ (hd.safe p hp)]
  exact Reduced.psym_decode _

lemma gate_flux (hp : p ∈ closure d.active) {n : Sp}
    (h : (Cone.ofSlice (met d.u p)).temporal n) :
    Flux (Patrol.base d p) n 0 := by
  obtain ⟨c, hc, eq⟩ := hd.gate_conformal hp
  rw [eq, Flux, smul_bil, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, neg_zero]
  have ht := (hd.gate_sliced_base hp).temporal_iff.mp h
  exact ⟨mul_neg_of_pos_of_neg hc ht.1, mul_neg_of_pos_of_neg hc ht.2⟩

end Deck.Firm

namespace Patrol

lemma by_near {P : ℝ → Prop} (f : ∀ e : Hy ℝ, Near (𝓝 0) e → Ev (P e)) :
    ∃ e > 0, P e :=
  ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((eventually_iff_near.mpr f).filter_mono (nhdsWithin_le_nhds (s := Ioi _)))).exists

lemma by_close {E : Type} [NormedAddCommGroup E] {x : E} {y z : Hy E} {e : Hy ℝ}
    (h : Near (𝓝 x) y) (he : Near (𝓝 0) e) (k : Ev (‖z - y‖ < e)) : Near (𝓝 x) z :=
  h.trans_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds he.tendsto (.of_forall fun _ => dist_nonneg)
    (k.mono fun h => (dist_comm .. |>.trans (dist_eq_norm ..)).trans_le h.le))

lemma Flux.persist {A : Mat 4 4} {n : Sp} (h : Flux A n 0)
    {B : Hy (Mat 4 4)} {m : Hy Sp} {ε : Hy ℝ} (hB : Near (𝓝 A) B)
    (hm : Near (𝓝 n) m) (he : Near (𝓝 0) ε) : Ev (Flux B m ε) :=
  let hv := (hB.prodMk hm).map_nhds (continuous_fst.matrix_mulVec continuous_snd).continuousAt
  let hd := (hm.prodMk hv).map_nhds (continuous_fst.dotProduct continuous_snd).continuousAt
  ev_and.mpr ⟨hd.ev_lt he.neg h.1, (hv.apply 0).ev_lt (.const _) h.2⟩

def Shadow (d : Deck) (p : Sp) (x : Hy Sp) :=
  ∃ k : Hy ℤ, Near (𝓝 p) (x + k • d.jump)

lemma Shadow.map {E : Type} [TopologicalSpace E] {p} {x : Hy Sp} (s : Shadow d p x)
    {f : Sp → E} (per : Function.Periodic f d.jump) (c : ContinuousAt f p) :
    Near (𝓝 (f p)) (f x) :=
  let ⟨_, h⟩ := s
  (h.map_nhds c).congr (.of_forall (per.zsmul ..))

lemma periodic_outer (d : Deck) : Function.Periodic Phase.outer d.jump :=
  fun _ => congrArg rad (Deck.sp_jump _)

lemma Shadow.grad {p} {x : Hy Sp} (s : Shadow d p x) {f : Sp → ℝ}
    (per : Function.Periodic f d.jump) (c : ContDiffAt ℝ ∞ f p) :
    Near (𝓝 (SmoothBranching.grad f p)) (SmoothBranching.grad f x) :=
  s.map (fun _ => (Shifts.grad (fun y _ => per y) isOpen_univ _ trivial))
    (c.grad (k := 0) (by decide)).continuousAt

lemma shadow {x : Hy Sp} (hd : d.Firm q b) (hx : Ev (Phase.outer x ≤ d.R)) :
    ∃ p, Shadow d p x := by
  let K := txCLE 3 '' (Icc 0 (0 + d.P) ×ˢ {y | rad y ≤ d.R})
  have cp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  have h : Ev (∃ k : ℤ, x + k • d.jump ∈ K) := by
    filter_upwards [hx] with i hi
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico
      (zero_lt_one.trans_le hd.period) (x 0) 0).exists
    exact ⟨k, (_, _), ⟨⟨hk.1, hk.2.le⟩, ((periodic_outer d).zsmul k x).trans_le hi⟩,
      tx_sp (x + k • d.jump)⟩
  obtain ⟨k, hk⟩ := ev_exists.mp h
  obtain ⟨p, -, hp⟩ := near_of_isCompact cp hk
  exact ⟨p, k, hp⟩

/-- Uniform central outflow margins, resilient to a pointwise
principal perturbation. -/
def Guard (d : Deck) (δ : ℝ) : Prop :=
  ∀ (p : Sp) (A : Mat 4 4), Phase.outer p ≤ d.R → ‖A - base d p‖ < δ →
    (|d.h p| ≤ 1 → Flux A (grad d.h p) δ ∧ δ < ‖sp (grad d.h p)‖) ∧
    (d.R - δ < Phase.outer p →
      d.h p < -1 ∨ 1 < d.h p ∧ Flux A (grad Phase.outer p) δ)

theorem guard [ClipAPI] (hd : d.Firm q b) : ∃ δ > 0, Guard d δ := by
  refine by_near fun e he => ev_forall.mpr fun x => ev_forall.mpr fun A =>
    ev_imp.mpr fun r => ev_imp.mpr fun k => ?_
  obtain ⟨p, s⟩ := shadow hd r
  have hr := s.map (periodic_outer d)
    (continuous_rad.comp (txCLE 3).symm.continuous.snd).continuousAt
  have rp := hr.le (.const _) r
  have hh := s.map hd.echo hd.cd_height.continuous.continuousAt
  have hb := (s.map (Deck.jump_periodic hd.base_per) hd.gate_base_cont.continuousAt).map_nhds
    (chart d).continuousAt
  have a := by_close hb he k
  refine ev_and.mpr ⟨ev_imp.mpr (fun h => ?_), ev_imp.mpr (fun h => ?_)⟩
  · have lt : |d.h p| ≤ 1 := hh.closed (isClosed_le continuous_abs continuous_const) h
    have hp := hd.gate_inside_active rp lt
    have g := s.grad hd.echo hd.cd_height.contDiffAt
    have n := (g.map_nhds (txCLE 3).symm.continuous.snd.continuousAt).norm
    exact ev_and.mpr ⟨(hd.gate_flux (subset_closure hp) (hd.outflow.2 p hp.1 lt)).persist a g he,
      he.ev_lt n (norm_pos_iff.mpr (hd.normal p hp.1 lt))⟩
  · have eq : Phase.outer p = d.R := le_antisymm rp (by
      simpa only [sub_zero] using ((Near.const _).sub he).le hr (h.mono (fun h => h.le)))
    rcases lt_or_ge 0 d.rate with east|hw
    · exact ev_or.mpr (.inl (hh.ev_lt (.const _) (hd.gate_rim_low east eq)))
    refine ev_or.mpr (.inr ?_)
    have ne : sp p ≠ 0 := fun z => hd.gate_radpos.ne (by
      rw [← eq, Phase.outer, z, rad_zero])
    have g := s.grad (periodic_outer d)
      ((contDiffAt_rad ne).comp p (txCLE 3).symm.contDiff.contDiffAt.snd)
    exact ev_and.mpr ⟨(Near.const _).ev_lt hh (lt_trans (by norm_num) (hd.gate_rim_high hw eq)),
      (hd.gate_flux (hd.gate_rim_active hw eq) (hd.outflow.1 hw p eq)).persist a g he⟩

def Defense (d : Deck) (g : Sp → Mat 4 4) :=
  Shop.Past g univ (fun _ => d.shop.out) ∧ Shop.Past g univ d.shop.inner

lemma Guard.defense [PanelAPI] {δ} (g : Guard d δ) (pos : 0 < δ) (hd : d.Firm q b)
    {A : Sp → Mat 4 4} (per : Phase.Periodic A) (sym : ∀ p, GoodA (A p))
    (k : ∀ p, Phase.outer p ≤ d.R → ‖A p - base d p‖ < δ) :
    Defense d (fun p => (A p)⁻¹) := by
  constructor
  · rcases lt_or_ge 0 d.rate with he|hw
    · rw [Deck.east_out he]; exact Shop.past_univ
    rw [Deck.west_shop hw]
    refine PanelAPI.past_ball hd.gate_radpos hd.gate_radsmall
      (fun _ _ _ => congrArg Inv.inv (per ..)) ⟨fun _ _ => sliced (sym _), ?_⟩
    intro p r
    rw [one_smul]
    change Phase.outer p = d.R at r
    have rim := (g p _ r.le (k p r.le)).2 ((sub_lt_self _ pos).trans_eq r.symm)
    have notlow : ¬ d.h p < -1 := not_lt.mpr
      (le_trans (by norm_num) (hd.gate_rim_high hw r).le)
    exact (rim.resolve_left notlow).2.temporal (sym p) pos.le
  · refine hd.gate_inner_past (fun _ => sliced (sym _)) ?_
    intro p h
    obtain ⟨n, r, z, e⟩ := hd.gate_zero_point h
    have eq : A (p + tx 0 (grid n)) = A p := by
      rw [← tx_sp p, ← Deck.tx_sum, add_zero]; exact per ..
    rw [← e, ← eq]
    have le := (show Phase.outer _ < d.R from r).le
    exact ((g _ _ le (k _ le)).1 (by simp [z])).1.temporal (sym _) pos.le

def Gap {E : Type} [NormedAddCommGroup E] (u v : Ground E) (ε : ℝ) :=
  ∀ t x, ‖u t x - v t x‖ < ε

lemma gap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Hy (Ground E)} {j : ℕ}
    (k : u - v ≺₀g[Iso j univ] 1) {ε : ℝ} (pos : 0 < ε) : Ev (Gap u v ε) :=
  (Iso_valid.evValid.little_one.mp k _ (half_pos pos)).mono fun h t x =>
    (Iso_eval h (mem_univ t) x).trans_lt (half_lt_self pos)

lemma gap_trans {E : Type} [NormedAddCommGroup E] {u v w : Ground E} {ε : ℝ}
    (k : Gap u v (ε / 2)) (l : Gap v w (ε / 2)) : Gap u w ε :=
  fun _ _ => (norm_sub_le_norm_sub_add_norm_sub ..).trans_lt
    ((add_lt_add (k ..) (l ..)).trans_eq (add_halves _))

variable [ClipAPI]

lemma optic_open [PanelAPI] (hd : d.Firm q b) :
    ∃ ε > 0, ∀ u : State, Gap u d.u ε → u.Per univ → Defense d (Reactor.optic d.γ u) := by
  obtain ⟨δ, pos, g⟩ := guard hd
  refine by_near fun e he => ev_forall.mpr fun u => ev_imp.mpr fun k => ev_imp.mpr fun per => ?_
  have close : Ev (∀ p, Phase.outer p ≤ d.R → ‖symbol d (u.uncurry p) - base d p‖ < δ) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun r => ?_
    obtain ⟨p, s⟩ := shadow hd r
    have h := s.map (Deck.jump_periodic hd.base_per) hd.gate_base_cont.continuousAt
    have y : Near (𝓝 (d.u.uncurry p)) (u.uncurry x) := by_close h he (k.mono fun k => k _ _)
    exact ((y.map_nhds (chart d).continuousAt).sub (h.map_nhds (chart d).continuousAt)).norm.ev_lt
      (.const δ) (by simpa)
  filter_upwards [per, close] with _ per close
  apply g.defense pos hd _ (fun _ => good ..) close
  intro t x n
  simp only [uncurry_tx, per t trivial x n]

lemma safe_open (hd : d.Firm q b) :
    ∃ ε > 0, ∀ u : State, Gap u d.u ε →
      ∀ p ∈ closure d.active, Safe d.γ (u.uncurry p) := by
  refine by_near fun e he => ev_forall.mpr fun u => ev_imp.mpr fun k =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have cp := hd.folds_active.image (Deck.jump_periodic hd.base_per) hd.gate_base_cont.continuousOn
  obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := near_of_isCompact cp
    (hx.mono fun hx => mem_image_of_mem d.u.uncurry hx)
  exact (by_close h he (k.mono fun k => k _ _)).open (ClipAPI.isOpen_safe _) (hd.safe p hp)

end Patrol

open Pen

/-! ## C¹-close profiles: quantitative low, qualitative high

The geometry works because the symbol depends *only* on the field;
closeness of the first-order coefficient also uses closeness of
environment and first jet, which suffices after suppressing potential.
-/

lemma Patrol.principal_eq (d : Deck) (X : Request) :
    (Deck.principal (d.lc X.1 X.2)).uncurry = symbol d ∘ X.2.uncurry := by
  funext p
  change ((d.lc X.1 X.2).uncurry p).a = _
  rw [lc_full]
  rfl

lemma Patrol.good_lc [ClipAPI] (d : Deck) (ξ u t x) : (d.lc ξ u t x).good :=
  ClipAPI.good _ _

lemma Deck.Firm.gate_tall_height (hd : d.Firm q b) (n) : High n d.h :=
  ⟨fun t _ => hd.height.per t,
    (hd.height.of_le le_top).iso (curry_periodic hd.echo) (zero_lt_one.trans_le hd.period)⟩

namespace Pen.Station

variable (S : Station d q b)
include S

lemma raw_high {X : Request} (h : Size W X) : High 4000000 (d.lc X.1 X.2).uncurry :=
  S.lc_high (by have := S.bhigh; unfold W at *; omega) (h.lower (by decide))

lemma base_high : High 4000000 d.refLC.uncurry :=
  S.raw_high (X := origin d) (S.smooth0.lower (by decide))

end Pen.Station

variable {x : Hy Request}
namespace Pen.Resident

variable (R : Resident d q b x)
include R

theorem current [ClipAPI] : d.Current x.1 x.2 where
  field := R.size.mono fun h => High.raw.mp ((R.raw_high h).lower (by decide))
  safe := let ⟨_, pos, k⟩ := safe_open R.firm
          (gap R.close.state pos).mono fun g => k _ g
  good := .of_forall (good_lc _ _ _)
  principal := by simpa only [op_main] using! R.near
  mild := by
    refine R.op_close.congr (.of_forall ?_)
    intro i
    rw [curry_op, curry_op]
    funext t y
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (0 : Matrix _ _ ℝ) - 0 = (d.refLC t y).c - (d.refLC t y).c
    rw [sub_self, sub_self]

lemma substrate (p : Hy Sp) : Phase.Substrate (d.lc x.1 x.2).uncurry p := by
  constructor
  · exact R.size.mono fun h =>
      ((R.raw_high h).cd (m := 100000) (by decide)).contDiffAt
  · rw [show (fun [UIdx] => ((d.lc x.1 x.2).uncurry p).a) =
          (fun [UIdx] => (frame d).a (heads d x p)) by
          funext i; rw [lc_full d x]; rfl]
    obtain ⟨_, bd⟩ := bound_one_iff.mp <| Budget.bound_base.mp
      (R.heads_low R.low p (.of_forall trivial)).val
    obtain ⟨_, sh⟩ := exists_near_of_norm_le (bd.mono fun h => (le_abs_self _).trans h)
    exact ⟨.of_forall (R.good _), _, R.good _, sh.map_nhds R.frame_ok.a.continuous.continuousAt⟩
  · have cost := (R.heads_low R.low p (.of_forall trivial)).standard_comp_base
      (R.frame_ok.a.of_le (by decide))
    refine (Budget.bound_base.mp (jet_j1 cost).snd.val).congr (.of_forall ?_) (.of_forall rfl)
    intro i; rw [lc_full d x]; rfl
  · have c := (R.args_low R.low p (.of_forall trivial)).standard_comp_base
      (R.frame_ok.bare.of_le (by decide))
    refine (Budget.bound_base.mp c.snd.fst.val).congr (.of_forall ?_) (.of_forall rfl)
    intro i; rw [lc_full d x]; rfl

end Pen.Resident

lemma Patrol.not_small {δ : ℝ} (pos : 0 < δ) {a : Hy ℝ} (h : Ev (δ < |a|)) : 1 ≲ a := by
  have low : δ ≲ a := .of_abs_le (h.mono fun h => by rw [abs_of_pos pos]; exact h.le)
  simpa only [inv_mul_cancel₀ pos.ne'] using low.const_mul δ⁻¹

lemma Patrol.outflow {δ : ℝ} (pos : 0 < δ) {A : Hy (Mat 4 4)} {n : Hy Sp}
    (h : Ev (Flux A n δ)) : Phase.Outflow A n where
  timelike := h.mono fun t => t.1.trans (neg_neg_of_pos pos)
  margin := not_small pos (h.mono fun t =>
    (by simpa only [neg_neg] using neg_lt_neg t.1 : δ < -bil A n n).trans_le (neg_le_abs _))
  sign := h.mono fun t => t.2

theorem Pen.Resident.surface [ClipAPI] (R : Resident d q b x) :
    d.Surface x.1 x.2 := by
  obtain ⟨δ, pos, g⟩ := guard R.firm
  have close (p : Hy Sp) : Ev (‖((d.lc x.1 x.2).uncurry p).a - Patrol.base d p‖ < δ) := by
    filter_upwards [gap R.current.principal pos] with i h
    rw [show Patrol.base d p = (Deck.principal d.refLC).uncurry p from
      (congrFun (principal_eq d (origin d)) p).symm]
    exact h _ _
  refine ⟨fun p => Budget.bound_base.mp
    (R.base_high.jb (m := 0) (by decide) p (.of_forall trivial)).snd.snd.val,
    R.substrate, ?_, ?_, δ, pos, ?_⟩
  · intro p
    have h := R.firm.gate_tall_height 5
    have j := ((h.second (by decide)).map (ContinuousLinearMap.fst ℝ _ _)).map
      (ContinuousLinearMap.snd ℝ _ _)
    have h₁ : High 3 (grad d.h) := j
    exact ⟨.of_forall (R.firm.cd_height.contDiffAt.of_le (by decide)),
      Budget.bound_base.mp (h.jb (m := 0) (by decide) p (.of_forall trivial)).val,
      Budget.bound_base.mp
        ((h₁.second (by decide)).jb (m := 0) (by decide) p (.of_forall trivial)).val⟩
  · intro p h
    exact ⟨outflow pos ((h.and (close p)).mono fun t => ((g _ _ t.1.1 t.2).1 t.1.2).1),
      not_small pos ((h.and (close p)).mono fun t =>
        ((g _ _ t.1.1 t.2).1 t.1.2).2.trans_le (le_abs_self _))⟩
  · intro p h
    rcases ev_or.mp ((h.and (close p)).mono fun t => (g _ _ t.1.2 t.2).2 t.1.1) with a|a
    · exact .inl a
    · exact .inr ⟨a.mono (·.1), outflow pos (a.mono (·.2))⟩

/-! ## Reactor data and machine readiness

Keep qualitative certificates separate: no high uniformity.
As a bonus, some regularity of slab solutions is automatic by
bootstrap, useful when applying phase estimates.
-/

variable {j : ℕ} {ξ η : Dial} {u : State}

namespace Deck.Firm

variable (hd : d.Firm q b)
include hd

lemma gate_shape (hi : j ≤ b) : Ha.Shape j (d.scene ξ) where
  smooth := ⟨hd.smooth.of_le (by exact_mod_cast hi), Paint.basic_smooth _⟩
  timed := let ⟨_, p, t⟩ := hd.timed
           let e := t.expand (ξ := ξ)
           ⟨_, p, t, e.recv, e.send⟩
  span_pos := hd.periodic.span_pos

lemma gate_scene_period (dial : d.setup.Valid d.P ξ) : (d.scene ξ).Periodic d.P :=
  ⟨hd.periodic, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, dial⟩

lemma gate_quiet : Reactor.Quiet d.shop (d.scene ξ) := by
  rintro p (h|h) k
  · change d.h (tx _ _) < 0 at k
    rw [tx_sp] at k
    exact k.not_ge (le_trans (by norm_num) (hd.locus (.inr h)).2)
  · rw [show (d.scene ξ).paint.send = 0 from rfl, footprint_zero] at h
    exact h.elim

lemma gate_bend : Reactor.Bend d.P d.shop d.shop where
  erase := .of_forall rfl
  inside := by
    intro x hx y k n
    have c : Continuous fun x => d.h (tx 0 x) :=
      hd.cd_height.continuous.comp ((txCLE 3).continuous.comp
        (continuous_const.prodMk continuous_id))
    filter_upwards [k.open (isOpen_lt c continuous_const) hx] with i h
    have e := Function.Periodic.zsmul hd.gate_shop_period n 0
    rw [zero_add, zsmul_eq_mul] at e
    rw [e]
    exact h

end Deck.Firm

namespace Patrol

lemma shape (h : Ha.Shape j (d.scene ξ)) : Ha.Shape j (d.scene η) where
  smooth := ⟨h.smooth.setup, h.smooth.paint⟩
  timed := let ⟨_, p, t⟩ := h.timed; ⟨_, p, t.setup, t.recv, t.send⟩
  span_pos := h.span_pos

set_option synthInstance.maxSize 512 in
lemma sheet {r : ℝ} (h : slotsGauge (η - ξ) r) :
    Score j ((d.scene η).sheet - (d.scene ξ).sheet) r := by
  have z := (Score_valid (k := j)).mono Score_valid.zero (bank.nonneg h)
  simp only [Scene.sheet, Deck.scene, Prod.mk_sub_mk, sub_self]
  exact ⟨z.1, z.2.1, z.2.2.1, h⟩

theorem lit {η : Hy Dial} {w : Hy State}
    (firm : d.Firm q b) (charge : d.Charged b j ξ u)
    (dial : η - ξ ≺₀g[slotsGauge] 1)
    (state : w - u ≺₀g[Iso j univ] 1)
    (per : Ev (w.Per univ)) :
    Reactor.Lit d.γ d.P (d.cell ξ u) j (d.cell η w) where
  calm := ⟨firm.gate_bend, .of_forall (shape charge.hub.shape),
    .of_forall ⟨rfl, rfl, rfl, rfl⟩, per,
    dial.map (.of_forall fun _ => sheet), state⟩
  equipped :=
    let ⟨_, p, k⟩ := charge.near
    (per.and (gap state p)).mono fun t => k _ _ t.1 t.2

lemma stable (h : d.Stable ξ u) (le : 32 ≤ j) :
    Reactor.Stable d.γ (d.cell ξ u) j :=
  fun w ⟨_, cost⟩ r fits eq => h w ⟨_, Wave_of_le cost (by exact_mod_cast le)⟩ r fits
    (fun t ht x hx => eq t ht x (Deck.center_out hx))

lemma global {n} (h : d.Ext n u) : High n u.uncurry :=
  High.raw.mpr ⟨h.per, h.iso⟩

/-- Deck posture at a fixed high station. Includes the ability to
apply nonlinear correction locally if stable and thermally favorable. -/
structure Posture (d : Deck) (q b j : ℕ) (X : Request) : Prop extends Station d q b where
  lo : W ≤ j
  hi : j ≤ b
  dial : d.setup.Valid d.P X.1
  ext : d.Ext j X.2
  echo : Function.Periodic X.2 d.P
  gap : ∃ ε > 0, ∀ w : State, Gap w X.2 ε → w.Per univ → Defense d (Reactor.optic d.γ w)

structure Watch (d : Deck) (q b j : ℕ) (x : Hy Request) : Prop extends Resident d q b x where
  posture : Ev (Posture d q b j x)

lemma watch [PanelAPI] [ClipAPI] (S : Station d q b) (lo : W ≤ j) (hi : j ≤ b)
    (f : d.Forecast j x.1 x.2) :
    Watch d q b j x := by
  refine ⟨⟨S, f.close, f.ext.mono (fun e => (global e).lower lo)⟩, ?_⟩
  obtain ⟨_, pos, k⟩ := optic_open S.firm
  filter_upwards [f.valid, f.ext, f.per, gap f.close.state (half_pos pos)] with i dial e per g
  exact ⟨S, lo, hi, dial, e, per, _, half_pos pos, fun _ gw => k _ (gap_trans gw g)⟩

lemma anchor [PanelAPI] [ClipAPI] (S : Station d q b) : Posture d q b q (origin d) :=
  ⟨S, (by decide : W ≤ 100 * W).trans S.qhigh, S.firm.levels, S.firm.valid,
    S.firm.ext, S.firm.base_per, optic_open S.firm⟩

variable {X : Request}
namespace Posture

variable (H : Posture d q b j X)
include H

lemma size : Size W X :=
  ⟨H.dial.mem_slots H.firm.periodic, (global H.ext).lower H.lo⟩

lemma defense : Defense d (Reactor.optic d.γ X.2) :=
  let ⟨_, pos, k⟩ := H.gap
  k _ (fun _ _ => by simpa) H.ext.per

variable [PanelAPI]

lemma hub : Reactor.Hub d.γ d.P (d.cell X.1 X.2) j :=
  ⟨H.firm.period, ⟨H.firm.gate_shop_period, H.firm.gate_scene_period H.dial, H.echo⟩, H.firm.gate_shape H.hi,
    H.ext.iso, H.ext.per, ⟨H.firm.gate_shop_good, H.defense.2, H.firm.gate_quiet⟩,
    let ⟨_, pos, k⟩ := H.gap
    ⟨_, pos, fun _ p g => (k _ g p).1⟩⟩

theorem charged
    (cold : ∀ i : ℕ, 1 ≤ i → i ≤ b → Reactor.Cold d.γ d.P (d.cell X.1 X.2) i) :
    d.Charged b j X.1 X.2 where
  hub := H.hub
  cold := cold
  near :=
    let ⟨_, pos, k⟩ := H.gap
    ⟨_, pos, fun _ _ p g => ⟨H.firm.gate_shop_good, (k _ g p).2, H.firm.gate_quiet⟩⟩
  works s :=
    have lo : 600000 ≤ j := le_trans (by decide) H.lo
    ⟨lo, H.hub, fun i hi => cold i (by have := hi.1; omega) (hi.2.trans H.hi),
      stable s (by omega)⟩

end Posture

section Service
variable {T : Set ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact slab: qualitative spacetime regularity gives an iso budget. -/
lemma class_iso {f : Ground E} (k : f.Class j T) (p : f.Per T)
    (h : Span T) (c : IsCompact T) : (Iso j T).mem f := by
  obtain ⟨B, hb⟩ := ((c.prod isCompact_cube).image (txCLE 3).continuous).bddAbove_image
    (f := jnorm j f.uncurry) (by
      rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      exact (k t ht x).continuousAt_jnorm.continuousWithinAt)
  refine ⟨_, (Iso_jnorm_iff h k).mpr ⟨le_max_left _ B, fun z hz => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_grid_cube (sp z)
  let a := tx 0 (grid n)
  have t (y : Sp) : (y + a) 0 = y 0 := add_zero _
  have s (y : Sp) : sp (y + a) = sp y + grid n := by
    change sp y + sp (tx 0 _) = _
    rw [sp_tx]
  have hm : (z + a) 0 ∈ T := by rwa [t]
  have hs : sp (z + a) ∈ cube := (s z).symm ▸ hn
  have g : ContDiffAt ℝ j (fun y => f.uncurry (y + a)) z :=
    (k.at hm).comp z (contDiffAt_id.add contDiffAt_const)
  suffices e : jnorm j f.uncurry z = jnorm j f.uncurry (z + a) from
    e.trans_le ((hb ⟨_, ⟨(_, _), ⟨hm, hs⟩, tx_sp (z + a)⟩, rfl⟩).trans (le_max_right ..))
  rw [← jnorm_comp_add_right, ← jnormWithin_eq_jnorm h.uniqueDiffOn_slab hz g,
    ← jnormWithin_eq_jnorm h.uniqueDiffOn_slab hz (k.at hz)]
  refine jnormWithin_congr ?_ hz
  filter_upwards [self_mem_nhdsWithin] with y hy
  change f _ _ = f _ _
  rw [t, s]
  exact (p _ hy ..).symm

variable [FiniteDimensional ℝ E] [RegAPI] {f : Ground E}

lemma boot_tri (h : (Iso 101 T).mem f) (p : f.Per T) :
    (Tri (100 - 2) 30 T).mem f :=
  let ⟨_, _, k⟩ := Iso_tri (E := E) 100
  let ⟨_, g⟩ := h
  ⟨_, Tri_of_le (k g p) (by norm_num) (by decide)⟩

lemma boot_cake {r} (h : (Cake r).mem f) :
    (Tri (100 - 2) 30 T).mem f :=
  let ⟨_, g⟩ := Cake_mem_iso h
  boot_tri ⟨_, Iso_mono (Iso_of_le g (by decide)) (subset_univ _)⟩
    (fun _ _ => Cake_mem_per h _ trivial)

lemma cake (h : High 4000000 f.uncurry) :
    (Cake 1000000).mem f :=
  let ⟨p, g⟩ := High.raw.mp h
  Iso_mem_cake g p (by decide) (by norm_num)

end Service

variable {I : Type} [Fintype I] {l : Machine I}

/-- Qualitative high machine regularity. -/
structure Banner (d : Deck) (l : Machine I) : Prop where
  layout : l.Layout
  high : High 4000000 l.lc.uncurry
  ready : l.Ready d.shop 1000000 univ

/-- Periodic certificate. -/
structure Guild (d : Deck) (l : Machine I) : Prop extends l.Established d.P 1000000 where
  high : High 4000000 l.lc.uncurry
  fit : l.Fit d.shop
  shop : d.shop.Periodic d.P

lemma threshold : Machine.threshold ≤ 1000000 := by norm_num [Machine.threshold]

namespace Guild

variable [LabelAPI]

lemma banner (G : Guild d l) : Banner d l :=
  ⟨G.layout, G.high, G.regular G.fit⟩

lemma low_post (G : Guild d l) : l.Post d.shop d.P Machine.threshold :=
  (G.of_le le_rfl threshold).post G.fit G.shop

theorem service [RegAPI] [ThermAPI] {l : Machine SymIx} (G : Guild d l) :
    d.Service l where
  ready := G.banner.ready
  periodic := G.period
  boot f v a b al lt p c sol := by
    have t := Span.Icc lt
    obtain ⟨_, h⟩ := ThermAPI.boot (s := 100) (j := 30) t (Delay.window_Icc al)
      (by norm_num) (by norm_num) (G.banner.ready.mono (subset_univ _))
      G.layout.choice G.layout.k (sol.of_le (by norm_num))
      (boot_cake G.lc) (fun i hi => boot_cake (G.sender i hi))
      (boot_tri (class_iso (c.of_le (by decide)) p t isCompact_Icc) p)
    obtain ⟨_, _, k⟩ := Tri_iso (E := Ten ℝ) 7
    exact Iso_class (Iso_mono (k (Tri_of_le h (by norm_num) (by decide))) Ioo_subset_Icc_self)
      isOpen_Ioo

end Guild

namespace Posture

variable [LabelAPI] [PanelAPI] (H : Posture d q b j X)
include H

omit [LabelAPI] in
lemma label : Label (d.scene X.1) d.P j X.2 :=
  ⟨le_trans (by decide) H.lo, H.hub.one, H.hub.shape, H.hub.period.scene,
    H.ext.iso, H.ext.per, H.echo⟩

theorem raw : Guild d (d.raw X.1 X.2) := by
  have room : (1000000 : ℝ) + 20 ≤ j := le_trans (by norm_num [W])
    (Nat.cast_le.mpr H.lo)
  have e : (d.raw X.1 X.2).Established d.P 1000000 :=
    H.label.established _ threshold room
  have defn : Defense d (d.raw X.1 X.2).g := by
    have eq : (d.raw X.1 X.2).g = Reactor.optic d.γ X.2 :=
      funext fun p => congrArg Inv.inv (congrFun (principal_eq d X) p)
    exact eq.symm ▸ H.defense
  refine ⟨e, H.raw_high H.size, ⟨H.firm.gate_shop_good, defn.1, defn.2, ?_⟩, H.firm.gate_shop_period⟩
  intro i hi
  exact Duty.sender_safe ((clip d.γ).duty (d.scene X.1) X.2)
    H.firm.gate_shop_good H.firm.gate_quiet (e.sender_per i hi) hi

end Posture

-- When comparing mild to raw fields, grouping via `mute` avoids costly
-- definitional equality tests between current and reference.

def mute (l : Machine I) (k : Ground (LC I ℝ)) : Machine I :=
  { l with lc := fun t x => ((l.lc t x).a, (l.lc t x).b, (k t x).c) }

open ContinuousLinearMap in
lemma Guild.mute_good [RegAPI] (G : Guild d l) {k : Ground (LC I ℝ)}
    (h : High 4000000 k.uncurry) (p : Function.Periodic k d.P) :
    Guild d (mute l k) := by
  have ht : High 4000000 (mute l k).lc.uncurry :=
    (G.high.map (fst ℝ _ _)).prod (((G.high.map (snd ℝ _ _)).map (fst ℝ _ _)).prod
      ((h.map (snd ℝ _ _)).map (snd ℝ _ _)))
  refine
    { one := G.one
      level := G.level
      layout := ⟨G.layout.choice, G.layout.damp, G.layout.k, G.layout.good, G.layout.schedule⟩
      period := ⟨?_, G.period.pulse, G.period.delay⟩
      lc := cake ht
      sensor := G.sensor
      sender := G.sender
      high := ht
      fit := ⟨G.fit.shop, G.fit.out, G.fit.inner, G.fit.sender⟩
      shop := G.shop }
  intro t
  funext y
  simp only [mute]
  rw [p, G.period.lc]

theorem Posture.mild [PanelAPI] [LabelAPI] [RegAPI] (H : Posture d q b j X) :
    Guild d (d.mild X.1 X.2) :=
  H.raw.mute_good H.base_high (H.lc_echo (X := origin d) H.firm.valid H.firm.base_per)

lemma bare_raw (h : l.Bare) (v : Ground (I → ℝ)) :
    l.raw v = Deck.hit l.lc v + l.delay.act v := by
  rw [Machine.raw, h.1, h.2, He.Damp.op_off, add_zero]
  exact congrArg (· + _) (funext fun _ => funext fun _ => WaveChoice.op_actual ..)

lemma derivative [LabelAPI] (d : Deck) (ξ u v) : (d.raw ξ u).raw v = d.dF ξ u v 0 := by
  rw [Deck.raw, LabelAPI.raw_eq, He.Damp.op_off, add_zero]

theorem delay [LabelAPI] (d : Deck) (ξ : Dial) (u v : State) :
    d.dF ξ u v 0 = Deck.hit (d.lc ξ u) v + (d.raw ξ u).delay.act v :=
  (derivative ..).symm.trans (bare_raw ⟨rfl, rfl⟩ _)

lemma zero [LabelAPI] [RunAPI] [StabilityAPI] (G : Guild d (d.raw ξ u)) (s : d.Stable ξ u) :
    (d.raw ξ u).Zero d.shop d.P 32 0 := by
  rw [G.low_post.zero_iff (by norm_num) (by norm_num [Machine.threshold]), Machine.noTrail_zero_iff]
  intro v sol t ht
  refine s v sol.wave sol.smooth sol.fits ?_ t ht
  obtain ⟨_, reg⟩ := G.low_post.ready
  have e := (G.low_post.ready.mono (subset_univ _)).op_eq reg.delay.window_Iic sol.smooth
  intro t ht y hy
  rw [← derivative, ← e ht]
  exact sol.eqn t ht (Deck.center_out hy)

/-! ## The two machine comparisons to make -/

/-- Regularity and instantaneous comparison for the low wave estimate.
No stationarity of the perturbed machine is required. -/
structure Duel (d : Deck) (l : Machine I) (v : Hy (Machine I)) : Prop where
  guild : Guild d l
  banner : Ev (Banner d v)
  principal : Deck.principal v.lc - Deck.principal l.lc ≺₀g[Iso 1 univ] 1
  close : v.lc - l.lc ≺₀g[Iso 0 univ] 1

abbrev chief (d : Deck) := d.raw d.ξ d.u

omit [Fintype I] in
lemma mute_delay (l : Machine I) (k : Ground (LC I ℝ)) :
    (mute l k).delay = l.delay := rfl

lemma mild_delay (d : Deck) (ξ u) :
    (d.mild ξ u).delay = (d.raw ξ u).delay :=
  mute_delay (d.raw ξ u) _

omit [Fintype I] in
lemma mute_principal (l : Machine I) (k : Ground (LC I ℝ)) :
    Deck.principal (mute l k).lc = Deck.principal l.lc := rfl

lemma mild_principal (d : Deck) (ξ u) :
    Deck.principal (d.mild ξ u).lc = Deck.principal (d.lc ξ u) :=
  mute_principal (d.raw ξ u) _

theorem Watch.duel [ClipAPI] [PanelAPI] [LabelAPI] [RegAPI] (w : Watch d q b j x) :
    Duel d (chief d) (d.mild x.1 x.2) where
  guild := (anchor w.toStation).raw
  banner := w.posture.mono fun h => h.mild.banner
  principal := w.current.principal.congr
    (.of_forall (congrArg (· - _) (mild_principal _ _ _).symm))
  close := w.current.mild

def plain (k : Ground (LC I ℝ)) : Machine I :=
  ⟨k, .actual, 0, 0, .off⟩

variable {k : Ground (LC I ℝ)}

omit [Fintype I] in
lemma plain_layout (g : ∀ t x, (k t x).good) : (plain k).Layout :=
  ⟨rfl, rfl, rfl, g, fun h => (h rfl).elim⟩

lemma plain_op {T : Set ℝ} {v : Ground (I → ℝ)} (c : v.Class 2 T) :
    EqOn ((plain k).op v) (Deck.hit k v) T := by
  intro t ht
  rw [(show (plain k).NoDelay from rfl).op_apply c ht]
  simp only [plain, He.Damp.op_off, Pi.zero_apply, add_zero]
  exact funext fun _ => WaveChoice.op_actual ..

variable [PanelAPI] [ClipAPI] [RegAPI]

omit [ClipAPI] [RegAPI] in
lemma plain_fit (hd : d.Firm q b) {δ : ℝ} (pos : 0 < δ) (g : Guard d δ)
    (pk : k.Per univ) (good : ∀ t x, (k t x).good)
    (tiny : Gap (Deck.principal k) (Deck.principal d.refLC) δ) :
    (plain k).Fit d.shop := by
  have h : Defense d (plain k).g := by
    refine g.defense pos hd (A := (Deck.principal k).uncurry) ?_ (fun _ => good _ _) ?_
    · intro t x n
      simp only [uncurry_tx]
      exact congrArg LC.a (pk _ trivial x n)
    · have eq : (Deck.principal d.refLC).uncurry = base d := principal_eq d (origin d)
      rw [← eq]
      exact fun _ _ => tiny _ _
  exact ⟨hd.gate_shop_good, h.1, h.2, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

variable [DecidableEq I]

lemma plain_guild (hd : d.Firm q b) (t : d.Tower k) : Guild d (plain k) := by
  obtain ⟨_, pos, g⟩ := guard hd
  have h : High 4000000 k.uncurry := (High.raw.mpr t.reg).lower (by decide)
  refine
    { one := hd.period
      level := threshold
      layout := plain_layout t.good
      period := ⟨t.per, fun _ => rfl, Delay.periodic_off⟩
      lc := cake h
      sensor := fun _ hi => (Nat.not_lt_zero _ hi).elim
      sender := fun _ hi => (Nat.not_lt_zero _ hi).elim
      high := h
      fit := plain_fit hd pos g t.reg.1 t.good ?_
      shop := hd.gate_shop_period }
  rw [t.principal]
  exact fun _ _ => by dsimp only [Deck.refLC]; simpa

theorem plain_duel [LoneBenchAPI] (hd : d.Firm q b) (t : d.Tower k)
    {v : Hy (Ground (LC I ℝ))}
    (good : Ev (∀ t x, (v t x).good)) (reg : Ev (Global W v))
    (aclose : Deck.principal v - Deck.principal k ≺₀g[Iso 1 univ] 1)
    (close : v - k ≺₀g[Iso 0 univ] 1) :
    Duel d (plain k) (plain v) := by
  have g := plain_guild hd t
  refine ⟨g, ?_, aclose, close⟩
  have hi : Ev (High 4000000 v.uncurry) :=
    reg.mono fun h => (High.raw.mpr h).lower (by decide)
  have fit : Ev ((plain v).Fit d.shop) := by
    obtain ⟨_, pos, a⟩ := guard hd
    filter_upwards [reg, good, gap aclose pos] with _ h c s
    rw [t.principal] at s
    exact plain_fit hd pos a h.1 c s
  have layout := good.mono plain_layout
  have ready := g.lone_ready layout (.of_forall rfl) fit close threshold (hi.mono cake)
  filter_upwards [layout, hi, ready] with _ l h r using ⟨l, h, r⟩

end Patrol

end

open Pen

/-! ## Two-machine comparison -/

namespace Patrol
open scoped SmoothBranching.Ultra.Grow

variable {d : Deck} {I : Type} [Fintype I] {l : Machine I} {v : Hy (Machine I)}

section

variable {E F : Type}

/-- Shared shadow. -/
def Twin [TopologicalSpace E] (x y : Hy E) := ∃ z, Near (𝓝 z) x ∧ Near (𝓝 z) y

namespace Twin

lemma map [TopologicalSpace E] [TopologicalSpace F] {x y : Hy E} (h : Twin x y)
    {f : E → F} (c : Continuous f) : Twin (f x) (f y) :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.map_nhds c.continuousAt, b.map_nhds c.continuousAt⟩

lemma prod [TopologicalSpace E] [TopologicalSpace F] {x y : Hy E} {p q : Hy F}
    (h : Twin x y) (k : Twin p q) : Twin (x, p) (y, q) :=
  let ⟨_, a, b⟩ := h
  let ⟨_, c, d⟩ := k
  ⟨_, a.prodMk c, b.prodMk d⟩

variable [NormedAddCommGroup E] {x y : Hy E}

lemma sub_zero (h : Twin x y) : Near (𝓝 0) (x - y) :=
  let ⟨_, a, b⟩ := h
  by simpa only [sub_self] using a.sub b

lemma small (h : Twin x y) : ‖x - y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa only [norm_zero] using h.sub_zero.norm)

lemma compact [ProperSpace E] (b : ‖y‖ ≲ 1) (s : ‖x - y‖ ≺ 1) : Twin x y := by
  obtain ⟨_, c⟩ := bound_one_iff.mp b
  obtain ⟨_, h⟩ := exists_near_of_norm_le (c.mono fun c => (le_abs_self _).trans c)
  have k : Near (𝓝 0) (x - y) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr s)
  exact ⟨_, by simpa only [zero_add, sub_add_cancel] using k.add h, h⟩

end Twin
end

lemma twin {E : Type} [NormedAddCommGroup E] [ProperSpace E] {x y : Hy E} {b : ℝ}
    (byd : Ev (‖y‖ ≤ b)) (tiny : ∀ ε > 0, Ev (‖x - y‖ < ε)) : Twin x y := by
  obtain ⟨_, h⟩ := exists_near_of_norm_le byd
  have e : Near (𝓝 0) (x - y) :=
    Metric.tendsto_nhds.mpr fun ε p => (tiny ε p).mono fun s => (dist_zero_right _).trans_lt s
  exact ⟨_, by simpa only [zero_add, sub_add_cancel] using e.add h, h⟩

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : Ground E} {f : Hy (Ground E)}

lemma twin_eval {j} (h : (Iso j univ).mem g)
    (tiny : f - g ≺₀g[Iso j univ] 1) (t : Hy ℝ) (x : Hy (V 3)) : Twin (f t x) (g t x) :=
  let ⟨_, k⟩ := h
  twin (.of_forall (Iso_eval k trivial _)) (fun _ p => (gap tiny p).mono fun a => a _ _)

omit [FiniteDimensional ℝ E] in
lemma fd_bound {r} (c : g.Class 1 univ) (k : Iso 1 univ g r) (x : Sp) :
    ‖fderiv ℝ g.uncurry x‖ ≤ r :=
  ((norm_le_jnorm 0 _ _).trans jnorm_fderiv_le).trans
    (((Iso_jnorm_iff .univ c).mp k).2 x trivial)

lemma twin_fd (hi : High 2 g.uncurry) (hf : Ev (High 2 f.uncurry))
    (tiny : f - g ≺₀g[Iso 1 univ] 1) (x : Hy Sp) :
    Twin (fderiv ℝ f.uncurry x) (fderiv ℝ g.uncurry x) := by
  have c : g.Class 1 univ :=
    by simpa only [curry_uncurry] using hi.reg (m := 1) (by decide)
  obtain ⟨_, k⟩ := (High.raw.mp (hi.lower (show 1 ≤ 2 by decide))).2
  refine twin (.of_forall (fd_bound c k _)) (fun ε p => ?_)
  filter_upwards [hf, Iso_valid.evValid.little_one.mp tiny _ (half_pos p)] with i h r
  have cf : f.Class 1 univ :=
    by simpa only [curry_uncurry] using h.reg (m := 1) (by decide)
  rw [← fderiv_sub ((cf.at trivial).differentiableAt (by decide))
    ((c.at trivial).differentiableAt (by decide))]
  exact (fd_bound (cf.sub c) r _).trans_lt (half_lt_self p)

lemma twin_ws (hi : High 1 g.uncurry) (hf : Ev (High 1 f.uncurry))
    (k : ∀ (t : Hy ℝ) (x : Hy (V 3)), Twin (f t x) (g t x)) :
    f - g ≺₀g[WS 0 0 univ] 1 := by
  refine WS_valid.evValid.little_one.mpr fun ε p => ?_
  have tiny : Ev (Gap f g ε) := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
    exact (k t x).sub_zero.norm.ev_lt (.const _) (by simpa)
  filter_upwards [hf, tiny] with i h s
  have d : High 1 (f - g).uncurry := h.sub hi
  have r : (f - g).Class 0 univ :=
    by simpa only [curry_uncurry] using d.reg (m := 0) (by decide)
  refine WS_zero_iff.mpr ⟨p.le, fun t ht => ?_⟩
  rw [sob_zero]
  exact torBall_of_bound ((High.raw.mp d).1 t ht) (r.space ht).continuous (fun x => (s t x).le)

omit [FiniteDimensional ℝ E] in
lemma one_high {r} (h : (Cake r).mem g) : High 1 g.uncurry :=
  (High.raw.mpr ⟨Cake_mem_per h, Cake_mem_iso h⟩).lower (by decide)

end

omit [Fintype I] in
lemma medium (l : Machine I) : Core.medium l.lc.uncurry = l.w := by
  funext t x
  rw [Core.medium, uncurry_tx]
  rfl

lemma Banner.core (h : Banner d l) (r : ℝ) :
    Core.Regular 100000 d.P (advance r l.lc).uncurry where
  cd x _ := by
    rw [advance_uncurry]
    exact (h.high.cd (by decide)).contDiffAt.comp x (contDiffAt_id.add contDiffAt_const)
  per t _ := by
    simp only [uncurry_tx]
    exact (High.raw.mp h.high).1 _ trivial
  good _ _ := h.layout.good _ _

lemma Banner.core_ref (h : Banner d l) : Core.Regular 1 d.P l.lc.uncurry where
  cd x _ := (h.high.cd (by decide)).contDiffAt
  per t _ := by
    simp only [uncurry_tx]
    exact (High.raw.mp h.high).1 _ trivial
  good _ _ := h.layout.good _ _

lemma grad_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Sp → E) (z x) : grad (fun y => f (y + z)) x = grad f (x + z) := by
  funext i
  simp only [grad, pd, fderiv_comp_add_right]

abbrev topA (l : Machine I) := (Deck.principal l.lc).uncurry

lemma top_high (h : High 4000000 l.lc.uncurry) : High 2 (topA l) :=
  (h.map (ContinuousLinearMap.fst ℝ _ _)).lower (by decide)

namespace Duel

variable (duel : Duel d l v)
include duel

lemma pair (t : Hy ℝ) (x : Hy (V 3)) : Twin (v.lc t x) (l.lc t x) :=
  twin_eval (High.raw.mp (duel.guild.high.lower (by decide))).2 duel.close t x

lemma fd (x : Hy Sp) :
    Twin (fderiv ℝ (topA v) x) (fderiv ℝ (topA l) x) :=
  twin_fd (top_high duel.guild.high)
    (duel.banner.mono fun h => top_high h.high) duel.principal x

lemma grad_pair (x : Hy Sp) : Twin (grad (topA v) x) (grad (topA l) x) :=
  (duel.fd x).map (continuous_pi fun _ => continuous_id.clm_apply continuous_const)

omit duel in
lemma tiny_replace {x y : Hy ℝ} (h : x ≺ 1) (e : Ev (x = y)) : y ≺ 1 :=
  near_zero_iff.mp ((near_zero_iff.mpr h).congr e)

lemma shifted (i : Hy ℤ) :
    Core.MildClose d.P l.lc.uncurry (advance (i * d.P) v.lc).uncurry := by
  right
  intro x _
  let z : Hy Sp := tx (i * d.P) 0
  refine ⟨tiny_replace (duel.pair ((x + z) 0) (sp (x + z))).small ?_,
    tiny_replace (duel.grad_pair (x + z)).small ?_⟩
  all_goals
    apply Ev.of_forall
    intro u
    dsimp only
    have e : l.lc = advance (i * d.P) l.lc := by
      funext t
      rw [← zsmul_eq_mul]
      exact (duel.guild.period.lc.zsmul _ t).symm
    conv_rhs => rw [e, advance_uncurry, advance_uncurry]
  · rfl
  · rw [← grad_add, ← grad_add (topA l)]
    rfl

theorem lower [RobustAPI] [LabelAPI] [DecidableEq I]
    (delay : l.delay.Closer v.delay 0 univ) :
    l.Lower d.shop d.P v univ where
  change := ⟨duel.banner.mono (fun h => h.layout.bare), delay,
    twin_ws (duel.guild.high.lower (by decide)) (duel.banner.mono fun h => h.high.lower (by decide))
      duel.pair⟩
  ready := duel.banner.mono fun h => h.ready.of_le le_rfl threshold
  tor i _ := by
    have regular := duel.guild.banner.core_ref
    let a : Hy (Machine I) := v.advance (i * d.P)
    have hi : Ev (Core.Regular 100000 d.P a.lc.uncurry) :=
      duel.banner.mono fun h => h.core _
    have robust := (RobustAPI.low (zero_lt_one.trans_le duel.guild.one)
      regular hi (duel.shifted i)).1
    have ref_ok : He.Regular d.P (Core.medium l.lc.uncurry) :=
      by rw [medium]; exact duel.guild.low_post.regular
    have near := RobustAPI.near duel.guild.one regular hi (duel.shifted i) ref_ok
    simp only [Core.Priced, Core.onePeriod, medium] at robust near
    exact ⟨robust, near⟩

lemma delta_close : He.Close d.P l.w v.w := by
  intro t _ x
  have c : Continuous (fun h : LC I ℝ => h.toComplex.b) :=
    continuous_pi fun i =>
      ((continuous_apply i).comp continuous_snd.fst).matrix_map Complex.continuous_ofReal
  have a : ‖(v.w t).a x - (l.w t).a x‖ ≺ 1 :=
    ((duel.pair t x).map continuous_fst).small
  have b : ‖(v.w t).b x - (l.w t).b x‖ ≺ 1 :=
    ((duel.pair t x).map c).small
  have r := (duel.fd (tx t x)).small
  change ‖(v.w t).a x - _‖ + ‖fderiv ℝ (topA v) (tx t x) - fderiv ℝ (topA l) (tx t x)‖ +
    ‖(v.w t).b x - (l.w t).b x‖ ≺ 1
  ugrow [a, b, r]

end Duel

lemma Guild.cold_persist [DecidableEq I] [LabelAPI] [He.RenewalAPI] (g : Guild d l)
    (h : Ev (Guild d v)) (k : He.Close d.P l.w v.w)
    {i : ℝ} (cold : l.Cold d.shop d.P i 0) :
    Ev (v.Cold d.shop d.P i 0) := by
  obtain ⟨_, lt, V, -, sub, p⟩ :=
    He.RenewalAPI.persist g.one g.low_post.regular cold
  exact (p _ k (h.mono fun h => h.low_post.regular)).mono fun c =>
    (c.subset cold.compact.isClosed (sub.trans subset_closure)).mono lt.le

lemma unmute {k : Ground (LC I ℝ)}
    (h : He.Close d.P l.w (mute v k).w) : He.Close d.P l.w v.w :=
  h

variable {q b j : ℕ} {X : Hy Request}

theorem Watch.charged [LabelAPI] [ClipAPI] [PanelAPI] [RegAPI] [He.RenewalAPI]
    (w : Watch d q b j X)
    (cold : ∀ i : ℕ, 1 ≤ i → i ≤ b → (chief d).Cold d.shop d.P i 0) :
    Ev (d.Charged b j X.1 X.2) := by
  let v : Hy (Machine SymIx) := d.raw X.1 X.2
  have k : He.Close d.P (chief d).w v.w :=
    unmute (k := d.refLC) w.duel.delta_close
  have c : Ev (∀ i ∈ Icc 1 b, v.Cold d.shop d.P i 0) :=
    (finite_Icc _ _).eventually_all.mpr fun i h =>
      w.duel.guild.cold_persist (w.posture.mono fun h => h.raw) k (cold i h.1 h.2)
  exact (w.posture.and c).mono fun t => t.1.charged fun i a b => t.2 i ⟨a, b⟩

open EAlg.Reduced (Param)

/-! ### Completing ballast in the presence of delay

The weak topology only asks for comparison of readings in L²;
in fact we get uniform C⁰. Key observation (`reply_eq`): dependence
on parameter doesn't touch the principal symbol. Thus there is no
second-derivative cost in the sender operation.
-/

def reply (γ : ℕ) (z : Variables) : Param →L[ℝ] Ten ℝ :=
  (fderiv ℝ (clip γ).form.rhs z).comp (ContinuousLinearMap.inl ℝ _ _)

lemma reply_cont [ClipAPI] (γ) : Continuous (reply γ) :=
  ((ClipAPI.rhs_cd γ).continuous_fderiv (by decide)).clm_comp continuous_const

lemma feel_cont [ClipAPI] (γ) : Continuous (clip γ).feedLin :=
  ((ClipAPI.C_cd γ).continuous_fderiv (by decide)).clm_comp continuous_const

lemma reply_eq [ClipAPI] (γ) (p u) : (clip γ).recvLin (p, u) = reply γ (p, u.1) := by
  have h : HasFDerivAt (fun z => (clip γ).form.resid (z, u)) ((clip γ).recvLin (p, u)) p :=
    ((ClipAPI.resid_cd γ).differentiable (by decide) _).hasFDerivAt.comp p
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const u _))
  have g : HasFDerivAt (fun z => (clip γ).form.rhs (z, u.1)) (reply γ (p, u.1)) p :=
    ((ClipAPI.rhs_cd γ).differentiable (by decide) _).hasFDerivAt.comp p
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const u.1 _))
  simp only [WJ.Form.resid, neg_sub] at h
  exact h.unique (g.sub_const (boxJet ((clip γ).form.a (p, u.1.1)) u.2))

lemma Watch.twins (w : Watch d q b j X) (p : Hy Sp) :
    Twin (args d X p) (args d (origin d) p) := by
  obtain ⟨_, s, k⟩ := w.toResident.tiny
  have g := w.lower_model.lower (Nat.zero_le _)
  have e := Budget.bound_base.mp ((w.args_gap w.low g k p (.of_forall trivial)).val)
  exact .compact (Budget.bound_base.mp ((w.args_low g p (.of_forall trivial)).val))
    (by change ‖(args d X - args d (origin d)) p‖ ≺ 1; ugrow [s, e])

abbrev duty (d : Deck) (x : Request) :=
  (clip d.γ).duty (d.scene x.1) x.2

lemma args_tx (d : Deck) (x : Request) (t y) :
    args d x (tx t y) = (d.env x.1 x.2 t y, x.2.j1 t y) := by
  simp only [args, Pen.notes, ← uncurry_j1, uncurry_tx]

lemma duty_recv [ClipAPI] (d : Deck) (x : Request) (t y) :
    (duty d x).recv t y = reply d.γ (args d x (tx t y)) := by
  rw [args_tx]
  exact reply_eq ..

lemma twin_profile {P : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : Ground E} (pos : 0 < P)
    (h : Profile 0 g) (p : Function.Periodic g P) (t : Hy ℝ) (y : Hy (V 3)) :
    Twin (g t y) (g t y) :=
  let ⟨_, k⟩ := h.iso (k := 0) p pos
  twin (.of_forall (Iso_eval k trivial _)) (fun _ pos => .of_forall (by intro; simpa))

lemma jet_cont : Continuous (Function.uncurry Duty.jetRead) := by
  unfold Function.uncurry Duty.jetRead
  refine Continuous.prodMk (continuous_pi fun _ =>
    continuous_fst.dotProduct (continuous_snd.clm_apply continuous_const))
    (continuous_pi fun _ => continuous_pi fun _ =>
      continuous_fst.dotProduct (continuous_snd.clm_apply continuous_const))

section
variable {P : ℝ} {s : Scene} (pos : 0 < P) (sm : s.Smooth 1) (per : s.Periodic P)
  {u : Hy Duty} {r : Duty} {t : Hy ℝ} {y : Hy (V 3)}

include pos sm per

lemma sensor_twin (feed : Twin (u.feed t y) (r.feed t y)) (i : ℕ) :
    Twin ((u.delay s).sensor i t y) ((r.delay s).sensor i t y) := by
  have h := sm.of_le (show (0 : ℕ∞) ≤ 1 by decide)
  simp only [Duty.delay, Setup.weave, weaveTwo]
  by_cases k : i < s.setup.nx <;> simp only [k, ↓reduceIte]
  · exact (twin_profile pos (h.setup.recvX i) (per.setup.recvX i) t y).map
      (continuous_id.prodMk continuous_const)
  by_cases k : i - s.setup.nx < s.setup.nc <;> simp only [k, ↓reduceIte]
  · exact ((twin_profile pos (h.setup.recvC _) (per.setup.recvC _) t y).prod feed).map jet_cont
  by_cases k : i - s.setup.nx - s.setup.nc < s.setup.na <;> simp only [k, ↓reduceIte]
  · exact (twin_profile pos (h.setup.recvA _) (per.setup.recvA _) t y).map
      (continuous_id.prodMk continuous_const)
  · exact (twin_profile pos h.paint.recv per.recv t y).map
      (continuous_id.prodMk continuous_const)

lemma sender_twin (recv : Twin (u.recv t y) (r.recv t y)) (i : ℕ) :
    Twin ((u.delay s).sender i t y) ((r.delay s).sender i t y) := by
  have h := sm.of_le (show (0 : ℕ∞) ≤ 1 by decide)
  have w {f : Ground Param} (pr : Profile 0 f) (p : Function.Periodic f P) :
      Twin (u.sender f t y) (r.sender f t y) :=
    (recv.prod (twin_profile pos pr p t y)).map (continuous_fst.clm_apply continuous_snd)
  simp only [Duty.delay, Setup.weave, weaveTwo]
  by_cases k : i < s.setup.nx <;> simp only [k, ↓reduceIte]
  · exact w (sm.XWire i) (per.XWire i)
  by_cases k : i - s.setup.nx < s.setup.nc <;> simp only [k, ↓reduceIte]
  · exact w (h.CWire _) (per.CWire _)
  by_cases k : i - s.setup.nx - s.setup.nc < s.setup.na <;> simp only [k, ↓reduceIte]
  · exact w (h.AWire _) (per.AWire _)
  · exact w sm.scaleWire per.scaleWire

end

namespace Watch

variable (w : Watch d q b j X)
include w

lemma smooth : (d.scene d.ξ).Smooth 1 :=
  (w.firm.gate_shape (le_trans (by decide : 1 ≤ 100 * W) w.bhigh)).smooth

variable [ClipAPI]

lemma feeds (t : Hy ℝ) (y : Hy (V 3)) :
    Twin ((duty d X).feed t y) ((duty d (origin d)).feed t y) := by
  have g := w.twins (tx t y)
  simp only [args_tx] at g
  have s := twin_profile w.firm.periodic.pos w.smooth.envBase
    (w.firm.gate_scene_period w.firm.valid).envBase t y
  exact (s.prod (g.map continuous_snd)).map (feel_cont _)

lemma receives (t : Hy ℝ) (y : Hy (V 3)) :
    Twin ((duty d X).recv t y) ((duty d (origin d)).recv t y) := by
  simp only [duty_recv]
  exact (w.twins _).map (reply_cont _)

lemma sensors (t : Hy ℝ) (y : Hy (V 3)) (i : ℕ) :
    Twin ((d.mild X.1 X.2).delay.sensor i t y) ((chief d).delay.sensor i t y) :=
  sensor_twin w.firm.periodic.pos w.smooth (w.firm.gate_scene_period w.firm.valid) (w.feeds t y) i

lemma senders (t : Hy ℝ) (y : Hy (V 3)) (i : ℕ) :
    Twin ((d.mild X.1 X.2).delay.sender i t y) ((chief d).delay.sender i t y) :=
  sender_twin w.firm.periodic.pos w.smooth (w.firm.gate_scene_period w.firm.valid) (w.receives t y) i

omit w [ClipAPI] in
lemma delay_layout (d : Deck) (ξ u) :
    (d.mild ξ u).delay.count = (chief d).delay.count ∧
    ((chief d).delay.count ≠ 0 → (d.mild ξ u).delay.span = (chief d).delay.span) :=
  let n := d.setup.nx + (d.setup.nc + (d.setup.na + 1))
  ⟨Eq.trans (b := n) rfl rfl, fun _ => Eq.trans (b := d.setup.span) rfl rfl⟩

variable [LabelAPI] [PanelAPI] [RegAPI]

lemma closer : (chief d).delay.Closer (d.mild X.1 X.2).delay 0 univ where
  layout := .of_forall (delay_layout ..)
  sensor i hi := twin_ws (one_high (w.duel.guild.sensor i hi))
    (w.posture.mono fun h => one_high (h.mild.sensor i (hi.trans_eq (delay_layout ..).1.symm)))
    (fun _ _ => w.sensors _ _ i)
  sender i hi := twin_ws (one_high (w.duel.guild.sender i hi))
    (w.posture.mono fun h => one_high (h.mild.sender i (hi.trans_eq (delay_layout ..).1.symm)))
    (fun _ _ => w.senders _ _ i)

end Watch

lemma tight (hd : d.Firm q b) : d.shop.Tight :=
  let ⟨_, h⟩ := hd.stencil
  h.tight

theorem Watch.ballast [LabelAPI] [PanelAPI] [RegAPI] [ClipAPI] [He.RenewalAPI]
    [ThermAPI] [RunAPI] [StabilityAPI] [LowStabilityAPI] [RobustAPI] (w : Watch d q b j X)
    (cold : ∀ i : ℕ, 1 ≤ i → i ≤ b → (chief d).Cold d.shop d.P i 0) :
    d.Ballast b j X.1 X.2 where
  charged := w.charged cold
  current := w.current
  surface := w.surface
  raw := w.posture.mono fun h => h.raw.service
  mild := w.posture.mono fun h => h.mild.service
  brisk := by
    have c₁ := cold 1 le_rfl (le_trans (by decide) w.bhigh)
    have c₂ := cold 32 (by decide) (le_trans (by decide) w.bhigh)
    norm_num at c₁ c₂
    have g := w.duel.guild
    exact (w.duel.lower w.closer).brisk g.low_post (tight w.firm) c₁ c₂ (zero g w.firm.stable)

/-! ## The top energy application on the chamber

For a test field vanishing on the inner chamber, the canonical cut is
a solution in chamber theory; it fits at acceleration level too. The
negative-norm velocity error in the weak wave estimate is interpolated
between value and acceleration (`Deck.absorb_phase`). For this we bound
acceleration in H⁻¹. This step uses the equation on the chamber and
extension bounds at H⁻¹; see `escort_accel`.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Global`, with dot namespace here. -/
abbrev Wide (n : ℕ) (u : Ground E) := Global n u

def trim [FiniteDimensional ℝ E] (c : Shop) (u : Ground E) : Ground E := fun t => c.cut (u t)

namespace Wide

variable {u : Ground E} {m n : ℕ}

lemma high (h : Wide n u) : High n u.uncurry := High.raw.mpr h

lemma lower (h : Wide n u) (le : m ≤ n) : Wide m u :=
  High.raw.mp (h.high.lower le)

lemma sub {v : Ground E} (h : Wide n u) (k : Wide n v) : Wide n (u - v) :=
  High.raw.mp (h.high.sub k.high)

lemma add {v : Ground E} (h : Wide n u) (k : Wide n v) : Wide n (u + v) :=
  High.raw.mp (h.high.add k.high)

variable [FiniteDimensional ℝ E]

lemma reg (h : Wide n u) (lt : m < n) : u.Class m univ := by
  simpa only [curry_uncurry] using h.high.reg lt

lemma dt (h : Wide n u) (lt : m < n) (pos : 1 < n) : Wide m u.dt :=
  let c := h.reg pos
  let ⟨_, k⟩ := (h.lower lt).2
  ⟨h.1.dt c .univ, _, Iso_derivSlice k c .univ 0⟩

variable [RegAPI]

lemma wave (h : Wide n u) (le : 50 ≤ n) : (Wave 32 univ).mem u := by
  obtain ⟨_, i⟩ := (h.lower (by omega : 33 ≤ n)).2
  obtain ⟨_, _, t⟩ := Iso_tri (E := E) 32
  obtain k := t i h.1
  norm_num at k
  have c := h.reg (m := 1) (by omega)
  exact ⟨_, Wave_iff.mpr ⟨c, Tri_ws_zero k, Tri_ws_zero (Tri_dt k c .univ)⟩⟩

lemma trace (h : Wide n u) (le : 50 ≤ n) (t) : (torGauge (sob 5)).mem (u t) :=
  let ⟨_, w⟩ := h.wave le
  ⟨_, WS_apply (WS_of_le (Wave_iff.mp w).2.1 (by norm_num) le_rfl) trivial⟩

lemma force (h : Wide n u) (le : 50 ≤ n) (c : Shop) : (c.erase.force 20 univ).mem u := by
  obtain ⟨_, w⟩ := h.wave le
  refine ⟨_, fun _ _ => Shop.safe_erase, ?_, WS_of_le (Wave_iff.mp w).2.1 (by norm_num) le_rfl⟩
  have cont := (h.high.cd (m := 0) (by omega)).continuous
  apply Continuous.continuousOn
  refine continuous_pi fun x => ?_
  have g : Continuous (fun t => u.uncurry (tx t x)) :=
    cont.comp ((txCLE 3).continuous.comp (continuous_id.prodMk continuous_const))
  simpa only [uncurry_tx] using g

variable {c : Shop}

lemma canon_deriv (h : Wide n u) (le : 51 ≤ n) (g : c.Good)
    (hc : ∀ t, c.Canon (u t)) (t) : c.Canon (u.dt t) :=
  dt_extendPhys g.out .univ (h.reg (by omega)) (fun _ _ => h.trace (by omega) _) (fun _ _ => hc _)
    (mem_univ t) ((h.dt (m := 50) (by omega) (by omega)).trace le_rfl _) (fun _ _ => rfl)

/-- Fits when the value is canonical and zero on the inner chamber. -/
lemma fits [PanelAPI] (h : Wide n u) (le : 51 ≤ n) (hd : d.Firm q b)
    (hc : ∀ t, d.shop.Canon (u t)) (safe : ∀ t, d.shop.Safe t (u t)) :
    d.shop.FitsOn univ u := by
  refine fun t _ => ⟨⟨hc t, safe t⟩, h.canon_deriv le hd.gate_shop_good hc t, fun x hx => ?_⟩
  have c : Continuous fun s => d.h (tx s x) :=
    hd.cd_height.continuous.comp ((txCLE 3).continuous.comp
      (continuous_id.prodMk continuous_const))
  have e : (fun s => u s x) =ᶠ[𝓝 t] (fun _ => 0) :=
    ((c.tendsto t).eventually (gt_mem_nhds hx)).mono fun _ h => safe _ x h
  exact e.deriv_eq.trans (deriv_const ..)

variable [ParaPhysAPI]

lemma trimmed (h : Wide n u) (le : m + 6 ≤ n) (ln : 50 ≤ n)
    (g : c.Good) : Wide m (trim c u) := by
  obtain ⟨_, i⟩ := (h.lower le).2
  have o := g.out.torOpen.isOpen
  obtain ⟨_, _, k⟩ := Iso_extendPhys (E := E) c.st m
  refine ⟨fun t _ => ?_, _, k o i h.1⟩
  obtain ⟨_, _, a⟩ := c.st.bd_extendPhys (E := E) (s := 5) (by norm_num)
  obtain ⟨_, t⟩ := h.trace ln t
  exact (a o t).per

lemma eq_trim (h : Wide n u) (le : 50 ≤ n) (g : c.Good) (t) :
    EqOn (trim c u t) (u t) c.out :=
  g.out.eqOn_extendPhys (by norm_num) (h.trace le t)

lemma trim_canon (h : Wide n u) (le : 50 ≤ n) (g : c.Good) (t) :
    c.Canon (trim c u t) :=
  g.out.extendPhys_extendPhys (by norm_num) (h.trace le t)

lemma trim_fits [PanelAPI] (h : Wide n u) (le : 100 ≤ n) (hd : d.Firm q b)
    (safe : ∀ t, d.shop.Safe t (u t)) :
    d.shop.FitsOn univ (trim d.shop u) :=
  have g := hd.gate_shop_good
  have lt : 50 ≤ n := by omega
  (h.trimmed (m := 51) (by omega) lt g).fits le_rfl hd (h.trim_canon lt g)
    (fun t x hx => (h.eq_trim lt g t (g.sub t hx)).trans (safe t x hx))

end Wide

variable [PanelAPI]

open MeasureTheory in
lemma center_integral (hd : d.Firm q b) {f : V 3 → ℝ} (p : TPer f)
    {t : ℝ} (s : d.shop.Safe t f) :
    ∫ x in d.shop.out, f x ∂tvol = ∫ x in d.center, f x := by
  have g := hd.gate_shop_good.out.torOpen
  have m := g.isOpen.measurableSet
  have pi : TPer (d.shop.out.indicator f) := by
    intro x k
    by_cases h : x ∈ d.shop.out
    · rw [indicator_of_mem h, indicator_of_mem ((g.shift ..).mpr h), p]
    · rw [indicator_of_notMem h, indicator_of_notMem ((g.shift ..).not.mpr h)]
  rw [← integral_indicator m, ← pi.integral_closedBall 0, setIntegral_indicator m]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_closedBall.inter m).nullMeasurableSet
    (subset_inter hd.center_sub Deck.center_out) (.of_forall ?_)
  rintro x ⟨⟨hx, h⟩, hc⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact s x ((hd.cover_out h t).resolve_left fun h =>
    hc ((torRad_eq (mem_cube.mpr hx)).symm.trans_lt (mem_ball.mp h)))

lemma trim_cost [RegAPI] [ParaAPI] [FiniteDimensional ℝ E] (hd : d.Firm q b) :
    ∃ C > 0, ∀ {u : Ground E}, Wide 50 u → (∀ t, d.shop.Safe t (u t)) → ∀ {A}, d.sl u A →
      WS 0 0 univ (trim d.shop u) (C * A) := by
  obtain ⟨_, pos, k⟩ := d.shop.st.bd_extendPhys_L2 (E := E)
  refine ⟨_, pos, fun {u} h hs _ low => WS_zero_iff.mpr ⟨mul_nonneg pos.le low.1, fun t _ =>
    k hd.gate_shop_good.out (by norm_num) (h.trace le_rfl t) low.1 ?_⟩⟩
  have s : d.shop.Safe t (fun x => ‖u t x‖ ^ 2) := fun x hx => by simp [hs t x hx]
  rw [center_integral hd ((h.1 t trivial).map (fun y => ‖y‖ ^ 2)) s]
  exact (low.2 t).lintegral_sq

end

lemma hit_high {k : Ground (LC I ℝ)} {u : Ground (I → ℝ)} {n : ℕ}
    (high : Wide (n + 1) k) (h : Wide (n + 3) u) : Wide n (Deck.hit k u) := by
  have sec : High (n + 1) u.j2.uncurry := by
    rw [uncurry_j2]
    exact h.high.second (by omega)
  exact High.raw.mp ((high.high.prod sec).smooth (n.lt_succ_self)
    (((LC.residL I ℝ).contDiff.comp contDiff_fst).clm_apply contDiff_snd))

lemma hit_safe {k : Ground (LC I ℝ)} {u : Ground (I → ℝ)} (hd : d.Firm q b)
    (h : ∀ t, d.shop.Safe t (u t)) :
    ∀ t, d.shop.Safe t (Deck.hit k u t) := by
  intro t x hx
  have e : u.uncurry =ᶠ[𝓝 (tx t x)] 0 :=
    (hd.cd_height.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy =>
      h _ _ (show d.h (tx (y 0) (sp y)) < 0 by rw [tx_sp]; exact hy)
  change (k t x).resid (u.j2 t x) = 0
  rw [← uncurry_tx u.j2, uncurry_j2, WJ.j2_congr e, j2_zero]
  exact (LC.residL I ℝ _).map_zero

lemma agree_second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Ground E} {s : Set (V 3)} (o : IsOpen s) (eq : ∀ t, EqOn (u t) (v t) s) (t) :
    EqOn (u.j2 t) (v.j2 t) s := by
  intro x hx
  rw [← uncurry_tx u.j2, ← uncurry_tx v.j2, uncurry_j2, uncurry_j2]
  apply WJ.j2_congr
  filter_upwards [((txCLE 3).symm.continuous.snd.tendsto (tx t x)).eventually
    (o.mem_nhds (show sp (tx t x) ∈ s by rwa [sp_tx]))] with p hp
  exact eq _ hp

section

variable [RegAPI] [ParaAPI]

lemma escort_accel (m : ℝ) (g : d.shop.Good) :
    ∃ K ≥ 1, ∀ {k : Ground (LC I ℝ)} {u f : Ground (I → ℝ)} {B},
      Deck.Basic k m → Wide 100 k → Wide 100 u → Wide 100 f →
      (plain k).Sol d.shop 20 univ f u →
      WS 0 0 univ f B → Wave 1 univ u B →
      WS (-1) 0 univ u.dt.dt (K * B) := by
  obtain ⟨C, _, a⟩ := Deck.accel_bound (I := I) m
  obtain ⟨D, _, p⟩ := d.shop.st.bd_extendPhys_low (E := I → ℝ) (-1)
  refine ⟨max 1 (D * (C + 1)), le_max_left .., ?_⟩
  intro k u f B low high h hf sol cost w
  let z := u.dt.dt - Deck.hit k u + f
  have du := h.dt (m := 99) (by decide) (by decide)
  have hz : Wide 50 z :=
    ((du.dt (by decide) (by decide)).sub
      (hit_high (high.lower (by decide)) (h.lower (by decide)))).add (hf.lower (by decide))
  have eq (t) : d.shop.cut (z t) = u.dt.dt t := by
    refine dt_extendPhys g.out .univ (du.reg (by decide))
      (fun _ _ => du.trace (by decide) _) (fun t ht => (sol.fits t ht).2.1) (mem_univ t)
      (hz.trace le_rfl t) ?_
    intro x hx
    change _ - Deck.hit k u t x + f t x = _
    rw [← plain_op sol.smooth (mem_univ t), sol.eqn t trivial hx, sub_add_cancel]
  have zd : WS (-1) 0 univ z ((C + 1) * B) := by
    rw [add_mul, one_mul]
    exact WS_valid.add (a _ _ _ low w sol.smooth) (WS_of_le cost (by norm_num) le_rfl)
  refine WS_valid.mono ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) w.nonneg)
  rw [mul_assoc]
  refine WS_zero_iff.mpr ⟨mul_nonneg (by positivity) zd.1, fun t ht => ?_⟩
  rw [← eq]
  exact p g.out.torOpen.isOpen (by norm_num) (hz.trace le_rfl t) (WS_apply zd ht)

lemma escort_torus (m L : ℝ) (g : d.shop.Good) :
    ∃ C > 0, ∀ {k : Ground (LC I ℝ)} {u f : Ground (I → ℝ)} {A},
      Deck.Basic k m → Wide 100 k → Wide 100 u → Wide 100 f →
      (plain k).Weak d.shop L → (plain k).Sol d.shop 20 univ f u →
      WS 0 0 univ f A → WS 0 0 univ u A →
      Wave 1 univ u (C * A) := by
  obtain ⟨_, pos, a⟩ := escort_accel (I := I) m g
  obtain ⟨_, c, close⟩ := Deck.absorb_phase (E := I → ℝ) (abs_nonneg L) pos
  refine ⟨_, c, ?_⟩
  intro k u f A low high h hf weak sol force cost
  obtain ⟨_, w⟩ := sol.wave
  exact close u A ⟨_, Wave_of_le w (by norm_num)⟩ sol.smooth cost
    (fun _ le => a low high h hf sol (WS_valid.mono force le))
    (fun _ w => Wave_valid.mono (weak sol (hf.force (by decide) _) force w)
      (mul_le_mul_of_nonneg_right (le_abs_self L) (add_nonneg force.1 w.nonneg)))

variable [PanelAPI] [ParaPhysAPI]

omit [ParaAPI] in
lemma trim_sol {k : Ground (LC I ℝ)} {u f : Ground (I → ℝ)}
    (hd : d.Firm q b) (h : Wide W u) (hf : Wide 106 f) (eq : Deck.hit k u = f)
    (safe : ∀ t, d.shop.Safe t (u t)) :
    (plain k).Sol d.shop 20 univ (trim d.shop f) (trim d.shop u) := by
  have g := hd.gate_shop_good
  have hu := h.trimmed (m := 100) (by decide) (by decide) g
  have c := hu.reg (m := 2) (by decide)
  obtain ⟨_, w⟩ := hu.wave (by decide)
  refine ⟨⟨_, Wave_of_le w (by norm_num)⟩, h.trim_fits (by decide) hd safe, c, ?_⟩
  intro t ht x hx
  rw [plain_op c ht, hf.eq_trim (by decide) g t hx, ← eq]
  exact congrArg (k t x).resid
    (agree_second g.out.torOpen.isOpen (h.eq_trim (by decide) g) t hx)

open MeasureTheory in
theorem escort (m L : ℝ) (hd : d.Firm q b) :
    ∃ C > 0, ∀ {k : Ground (LC I ℝ)} {u : Ground (I → ℝ)} {A},
      Deck.Basic k m → Wide 107 k → Wide W u →
      (plain k).Weak d.shop L → (∀ t, d.shop.Safe t (u t)) →
      d.sl u A → d.sl (Deck.hit k u) A → d.sl u.j1 (C * A) := by
  have g := hd.gate_shop_good
  obtain ⟨_, c, p⟩ := escort_torus (I := I) m L g
  obtain ⟨_, r, k⟩ := trim_cost (E := I → ℝ) hd
  obtain ⟨_, t, s⟩ := Deck.wave_sl (E := I → ℝ) hd
  refine ⟨_, mul_pos t (mul_pos c r), ?_⟩
  intro l u A low high h weak safe bu bf
  have hf := hit_high (n := 106) high (h.lower (by decide))
  have y := s _ _ <| p low (high.lower (by decide)) (h.trimmed (by decide) (by decide) g)
    (hf.trimmed (by decide) (by decide) g) weak (trim_sol hd h hf rfl safe)
    (k (hf.lower (by decide)) (hit_safe hd safe) bf) (k (h.lower (by decide)) safe bu)
  rw [mul_assoc, mul_assoc]
  refine ⟨y.1, fun t => (y.2 t).lcongr ?_⟩
  have o : IsOpen d.center := isOpen_lt continuous_rad continuous_const
  filter_upwards [ae_restrict_mem o.measurableSet] with x hx
  exact congrArg Prod.fst
    (agree_second g.out.torOpen.isOpen (h.eq_trim (by decide) g) t (Deck.center_out hx))

end

lemma Duel.bank (duel : Duel d l v) : ∃ m : ℝ, Ev (Deck.Basic v.lc m) := by
  obtain ⟨a, ha⟩ := (High.raw.mp (duel.guild.high.lower (m := 0) (by decide))).2
  obtain ⟨b, hb⟩ :=
    (High.raw.mp ((top_high duel.guild.high).lower (m := 1) (by decide))).2
  refine ⟨max (1 + a) (1 + b), ?_⟩
  filter_upwards [Iso_valid.evValid.little_one.mp duel.close _ one_pos,
    Iso_valid.evValid.little_one.mp duel.principal _ one_pos, duel.banner] with i c p banner
  have hi : Wide 4000000 v.lc := High.raw.mp banner.high
  exact
    { good := banner.layout.good
      per := hi.1
      reg := hi.reg (by decide)
      bd := Iso_valid.mono (by simpa only [sub_add_cancel] using Iso_valid.add c ha) (le_max_left ..)
      top := Iso_valid.mono (by simpa only [sub_add_cancel] using Iso_valid.add p hb) (le_max_right ..) }

lemma sl_valid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (d.sl (E := E)).Valid :=
  Gauge.pi_valid fun _ => Gauge.L_valid

variable [PanelAPI] [LabelAPI] [RegAPI] [RobustAPI] [LowStabilityAPI]
  [ParaAPI] [ParaPhysAPI] [DecidableEq I]

theorem defend (hd : d.Firm q b)
    {k₀ : Ground (LC I ℝ)} {k : Hy (Ground (LC I ℝ))} {u : Hy (Ground (I → ℝ))}
    {ε : Hy ℝ} (duel : Duel d (plain k₀) (plain k))
    (cold : (plain k₀).Cold d.shop d.P 1 0)
    (hi : Ev (Wide W u)) (safe : Ev (∀ t, d.shop.Safe t (u t)))
    (low : u ≲g[d.sl] ε) (source : Deck.hit k u ≲g[d.sl] ε) :
    u.j1 ≲g[d.sl] ε := by
  have lower := duel.lower ⟨.of_forall ⟨rfl, fun _ => rfl⟩,
    fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨L, weak⟩ :=
    LowStabilityAPI.weak duel.guild.low_post (tight hd) rfl cold lower
  obtain ⟨m, hm⟩ := duel.bank
  obtain ⟨C, _, p⟩ := escort (I := I) m L hd
  obtain ⟨A, a, ha⟩ := low
  obtain ⟨B, b, hb⟩ := source
  refine ⟨C * (A + B), ?_, by ugrow [ha, hb]⟩
  filter_upwards [hm, duel.banner, weak, hi, safe, a, b] with _ h g w hi s a b
  exact p h (High.raw.mp (g.high.lower (by decide))) hi w s
    (sl_valid.mono a (le_add_of_nonneg_right b.1))
    (sl_valid.mono b (le_add_of_nonneg_left a.1))

end Patrol

/-! ## Both applications: obtaining favorable thermal rates

Use transport bounds where available; under finite lifetime, the complete
trapped rays needed for renewal simply can't exist. We spell out the latter
observation since renewal runs on a covered torus with the clipped symbol,
whereas the lifetime hypothesis only concerns the actual shell metric.
-/

namespace Patrol

open Branching.Gear SmoothBranching.Gear
open SmoothBranching.He (inflate compact_inflate inflate_mono)

def lid (d : Deck) : Set (V 3) := {x | rad x ≤ d.R}
def plug (d : Deck) := lid d ∩ {x | 0 ≤ d.h (tx 0 x)}
def shield (d : Deck) : Bichar.Met := fun p => (base d p)⁻¹

variable {d : Deck} {q b : ℕ} (hd : d.Firm q b)
include hd

lemma panel : (closure d.shop.out \ d.shop.inner 0) ∩ cube ⊆ plug d := by
  rintro x ⟨⟨r, h⟩, c⟩
  have r' : x ∈ closure (ball d.R) := by
    rcases le_or_gt d.rate 0 with hw|he
    · rw [Deck.west_shop hw] at r; exact r
    · exact subset_closure ((hd.cover_out (by rw [Deck.east_out he]; trivial) 0).resolve_right h)
  have le := (mem_closure_ball hd.gate_radpos hd.gate_radsmall).mp r'
  rw [torRad_eq c] at le
  exact ⟨le, show 0 ≤ d.h _ from le_of_not_gt h⟩

lemma plug_compact : IsCompact (plug d) :=
  (isCompact_rad_le _).inter_right (isClosed_le continuous_const
    (hd.cd_height.continuous.comp ((txCLE 3).continuous.comp
      (continuous_const.prodMk continuous_id))))

section
variable [ClipAPI]

lemma basin (hw : d.rate ≤ 0) : Basin (shield d) (lid d) := by
  refine ⟨0, d.R, le_rfl, hd.gate_radpos, hd.gate_radsmall,
    Set.ext (fun x => (and_iff_right (rad_nonneg x)).symm),
    fun h => (h rfl).elim, .inl ?_⟩
  intro x e
  exact (hd.gate_flux (hd.gate_rim_active hw e) (hd.outflow.1 hw x e)).temporal (good d _) le_rfl

lemma shield_causal {x v} (hx : x ∈ d.shell)
    (h : (Cone.ofSlice (shield d x)).causal v) :
    (Cone.ofSlice (met d.u x)).causal v := by
  have p := hd.gate_shell_active hx
  obtain ⟨_, pos, g⟩ := hd.gate_conformal p
  rw [shield, g, mat_inv_real_smul, (hd.gate_sliced_base p).1.inv_inv,
    Cone.ofSlice_smul (inv_pos.mpr pos), Cone.scale_causal _ (inv_pos.mpr pos)] at h
  exact h

/-- A global causal track for the shield inside the central ball,
starting in the shell, is ruled out by lifetime. -/
lemma track [Lor.PathCalc] (life : d.Lifetime) (p : ℝ → Sp)
    (clock : ∀ t, p t 0 = t)
    (range : ∀ t, sp (p t) ∈ lid d)
    (der : ∀ t, DifferentiableAt ℝ p t)
    (nz : ∀ t, deriv p t ≠ 0)
    (causal : ∀ t, (Cone.ofSlice (shield d (p t))).causal (deriv p t))
    (start : 0 ≤ d.h (p 0)) : False := by
  obtain ⟨_, B, k⟩ := life
  obtain ⟨T, hT⟩ := exists_gt (max B 0)
  have cont := hd.cd_height.continuous.comp (show Differentiable ℝ p from der).continuous
  have pos : Icc 0 T ⊆ {t | 0 ≤ d.h (p t)} := by
    refine ((isClosed_le continuous_const cont).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      start ?_
    rintro t ⟨h, -⟩
    obtain h|h := (show 0 ≤ d.h (p t) from h).lt_or_eq
    · exact mem_nhdsWithin_of_mem_nhds ((cont.tendsto t) (le_mem_nhds h))
    have a : |d.h (p t)| ≤ 1 := by simp [← h]
    have out := hd.outflow.2 _ (hd.gate_inside_active (range t) a).1 a
    have gt := out _ (shield_causal hd ⟨range t, h.le⟩ (causal t)) (nz t)
    have f := ((hd.cd_height.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (der t).hasDerivAt)
    rw [← grad_dot] at f
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp f).2.eventually
      (le_mem_nhds gt), self_mem_nhdsWithin] with s hs lt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr lt), zero_mul, sub_nonneg] at hs
    exact h.trans_le hs
  have m : MapsTo p (Icc 0 T) d.shell := fun t ht => ⟨range t, pos ht⟩
  have c : (Lor.ofSlice (met d.u)).CausalOn p (Icc 0 T) :=
    .of_deriv (fun t _ => der t) (fun t ht => shield_causal hd (m ht) (causal t))
  obtain ⟨lt, gt⟩ := max_lt_iff.mp hT
  exact lt.not_ge (by simpa only [clock, sub_zero] using k _ _ (c.causal gt.le m))

lemma captive [Lor.PathCalc] (life : d.Lifetime) (z) :
    ¬ Captive d.P (shield d) (lid d) (inflate (plug d)) z := by
  intro h
  let y := Bichar.ray (shield d) 0 z
  let p := fun t => tx t (y t).1
  have range (t) : sp (p t) ∈ lid d :=
    interior_subset ((h.through t).mem t right_mem_uIcc)
  have derv (t) : HasDerivAt p (Bichar.tang (shield d (p t)) (y t).2) t :=
    (h.through t).lives.base_deriv
  have zero : (y 0).1 ∈ lid d := by simpa only [p, sp_tx] using range 0
  have seam := h.seam 0
  rw [Int.cast_zero, zero_mul] at seam
  have core : (y 0).1 ∈ plug d :=
    by_contra fun k => (basin hd life.1).not_inflate inter_subset_left zero k seam
  refine track hd life p (fun _ => rfl) range (fun t => (derv t).differentiableAt)
    ?_ ?_ core.2
  · intro t
    rw [(derv t).deriv]
    exact fun e => one_ne_zero (congrFun e 0)
  intro t
  rw [(derv t).deriv]
  exact Bichar.tang_causal (sliced (good d _)) (h.through t).lives.finish.2

end

variable {I : Type} [Fintype I] {l : Machine I}

omit hd in
lemma Guild.reel [LabelAPI] (g : Guild d l) : Reel d.P l.w :=
  ⟨g.region, fun t => by funext x; simp only [Machine.w, g.period.lc t]⟩

variable [TurnAPI] [PanelAPI] [LabelAPI] [DecidableEq I]

lemma rated_cold (g : Guild d l) {i : ℝ} {K ν v}
    (sub : d.shell ⊆ sp ⁻¹' K) (w : Zephyr d.P ν (met d.u) K)
    (r : Rated d.P K (met d.u) l.lc v)
    (gap : v + ν * |i - 1 / 2| < 0) :
    l.Cold d.shop d.P i 0 := by
  have inc : plug d ⊆ K := by
    rintro x ⟨a, b⟩
    rw [← sp_tx 0 x]
    exact sub ⟨by simpa only [sp_tx], b⟩
  exact hd.gate_shop_good.cold_panel ((panel hd).trans inc)
    (w.cold r (Machine.realizes g.reel (fun _ _ _ => rfl)) gap)

variable [ClipAPI] [Lor.PathCalc]

lemma lifetime_cold (life : d.Lifetime) (g : Guild d l)
    (e : Deck.principal l.lc = Deck.principal d.refLC) (i : ℝ) :
    l.Cold d.shop d.P i 0 := by
  have eq : backdrop l.w = shield d := by
    change (fun p => ((Deck.principal l.lc).uncurry p)⁻¹) = _
    rw [e, show (Deck.principal d.refLC).uncurry = base d from principal_eq d (origin d)]
    rfl
  have lifts : Lifts d.P l.w (shield d) (lid d) :=
    eq ▸ g.reel.backdrop_lifts (zero_lt_one.trans_le hd.period) (by rw [eq]; exact basin hd life.1)
  exact hd.gate_shop_good.cold_panel (panel hd) (lifts.cold (compact_inflate (plug_compact hd))
    (inflate_mono inter_subset_left) (fun _ _ => captive hd life _) i _)

lemma chief_cold (g : Guild d (chief d)) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ b) :
    (chief d).Cold d.shop d.P i 0 := by
  rcases hd.climate with life | ⟨K, ν, v, sub, -, w, r, -, pos, gap⟩
  · exact lifetime_cold hd life g rfl _
  refine rated_cold hd g sub w r ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ pos.le)).trans_lt gap)
  have : (1 : ℝ) ≤ i := by exact_mod_cast lo
  rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (by norm_num) this))]
  exact (sub_le_self _ (by norm_num)).trans ((Nat.cast_le.mpr hi).trans
    (le_add_of_nonneg_right (by positivity)))

lemma plain_cold {l₀ : Ground (LC I ℝ)} (t : d.Tower l₀) (g : Guild d (plain l₀)) :
    (plain l₀).Cold d.shop d.P 1 0 := by
  rcases t.climate with life | ⟨K, ν, v, sub, -, w, r, pos, gap⟩
  · exact lifetime_cold hd life g t.principal _
  exact rated_cold hd g sub w r ((add_le_add le_rfl
    (mul_le_of_le_one_right pos.le (by norm_num))).trans_lt gap)

theorem bulwark [RegAPI] [RobustAPI] [LowStabilityAPI] [LoneBenchAPI] [ParaAPI] [ParaPhysAPI]
    {l₀ : Ground (LC I ℝ)} {l : Hy (Ground (LC I ℝ))} {v : Hy (Ground (I → ℝ))}
    {ε : Hy ℝ}
    (tower : d.Tower l₀)
    (good : Ev (∀ t x, (l t x).good))
    (reg : Ev (Global W l))
    (aclose : Deck.principal l - Deck.principal l₀ ≺₀g[Iso 1 univ] 1)
    (close : l - l₀ ≺₀g[Iso 0 univ] 1)
    (high : Ev (Global W v))
    (traces : Ev (∀ t, d.shop.Safe t (v t)))
    (low : v ≲g[d.sl] ε)
    (source : Deck.hit l v ≲g[d.sl] ε) :
    v.j1 ≲g[d.sl] ε :=
  let duel := plain_duel hd tower good reg aclose close
  defend hd duel (plain_cold hd tower duel.guild) high traces low source

end Patrol

theorem paladin [ClipAPI] [PanelAPI] [LabelAPI] [CableAPI] [RegAPI]
    [Gear.TurnAPI] [Lor.PathCalc] [He.RenewalAPI]
    [ThermAPI] [RunAPI] [StabilityAPI] [LowStabilityAPI] [RobustAPI] :
    PaladinAPI where
  delay := Patrol.delay
  current {_ _ _ ξ u} firm close high :=
    Resident.current (x := (ξ, u)) ⟨station firm, close, high.mono High.raw.mpr⟩
  ballast {_ _ _ _ ξ u} firm lo hi forecast :=
    let w := Patrol.watch (x := (ξ, u)) (station firm) lo hi forecast
    w.ballast (Patrol.chief_cold firm w.duel.guild)
  lit := Patrol.lit

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.paladin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
