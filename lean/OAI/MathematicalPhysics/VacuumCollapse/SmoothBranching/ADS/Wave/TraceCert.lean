module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates

/-!
# Transferring a finite comparison and reading the reversed fill

`Future.Test`: a through-finite-order certificate in **future** time.
It accompanies `Trace` (direction to the past) via `TraceFin`, prior
to and after diagonalization. This way we can construct the future
fields directly in a block, and deal with the time reversal of the
comparison and residuals only afterwards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

open Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Elementwise

noncomputable section

open Ultra Canvas WGeo Ext.G

@[expose] public section
open scoped DiagGate

namespace Trace.Future

/-- Reverse a change of gauge. -/
def br (b : Gauge) : Gauge where
  map p := timeFlip (b.map (timeFlip p))
  scale p := b.scale (timeFlip p)

@[simp] theorem br_br (b : Gauge) : br (br b) = b := by simp [br]

def res (g : Rep) : Rep := fun p =>
  let γ := phys 1 g
  Coord.ricci γ p + (3 : ℝ) • γ p

variable [Request] [Design]

def Cap [Moment] (a : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (p : V 4) : Prop :=
  ContDiffAt ℝ (S 210) f p ∧ jnorm (S 210) f p ≤ a

def loss (r : ℝ) : ℝ := r⁻¹ ^ (c 181)

def accuracy [Moment] : ℝ := M ^ (0.435 : ℝ)

local notation "T" => Canvas.tube 0.65

structure Test [Moment] (g lab : Rep) (b : Gauge) : Prop where
  smooth : ContDiff ℝ ∞ g
  symm (p) : (g p).IsSymm
  flip (p) : pull (g (Yard.flip p)) (-eta 4) = g p
  close (p) : p ∈ T → Cap accuracy (g - emptyMetric) p
  center (t) : |t| ≤ 0.65 → ‖g (tx t 0) - eta 4‖ ≤ m * loss h
  residual (p : V 4) : |p 0| ≤ 0.65 → rad (sp p) ≤ 0.225 → Cap m (res g) p

  zero : b.map 0 = 0
  parity (p) : b.map (Yard.flip p) = Yard.flip (b.map p) ∧ b.scale (Yard.flip p) = b.scale p
  exact_gauge (p) : p ∈ T →
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b.map q ∧ ContDiffAt ℝ ∞ b.scale q) ∧
      factor 1 p = b.scale p * factor 1 (b.map p)
  map (p) : p ∈ T → Cap accuracy (b.map - id) p
  scale (p) : p ∈ T → Cap accuracy (fun q => b.scale q - 1) p
  compare (p) : p ∈ T → Cap (m * loss M) (b.act (Yard.polar lab) - g) p

/-- Exact marking in **past** time. -/
def Mark [Scene] [Puffer] [Outer] [UIdx] (b : Gauge) : Prop :=
  ∀ p : V 4, rad (sp p) = π / 2 → |p 0| ≤ 0.65 →
    b.scale p = 1 ∧ Yard.labMark (Yard.toDisk (b.map p)) = Outer.twist.mark p

end Trace.Future

open Trace Trace.Future

variable [Request] [Design]

class TraceFin [Scene] [Puffer] [Outer] [Trace] : Prop where
  test : Ev (Test (rev fill) Puffer.g (br b))
  mark : Ev (Mark b)

attribute [local instance] Puffer.diag Outer.diag Trace.diag in
@[diag_gate] theorem trace_fin_gate [Blocks]
    [∀ [Track], Puffer] [∀ [Track], Outer] [∀ [Track], Trace]
    [∀ [Track], TraceFin] :
    DiagGate TraceFin := by
  refine ⟨Test (rev fill) Puffer.g (br b) ∧ Mark b, ?_, ?_⟩
  · exact Ev.and TraceFin.test TraceFin.mark
  · intro diag h
    exact ⟨h.left, h.right⟩

end

namespace Trace.Future
open SmoothBranching.Extensions Ultra.Extensions

/-! ## Reversal identities -/

section
local notation "τ" => timeFlip
local notation "E" => eta 4

private lemma jac_zero {f : V 4 → V 4} {p} (hn : ¬DifferentiableAt ℝ f p) :
    jacmat f p = 0 := by
  ext
  simp [jacmat, pd, fderiv_zero_of_not_differentiableAt hn]

variable [Canvas.API]

private lemma jac_br (f : V 4 → V 4) (p) :
    jacmat (τ ∘ f ∘ τ) p = E * (jacmat f (τ p) * E) := by
  have d := (Canvas.API.smooth_timeFlip.differentiable (by simp))
  by_cases hf : DifferentiableAt ℝ f (τ p)
  · rw [jacmat_comp (d _) (hf.comp p (d p)), jacmat_comp hf (d p),
      Canvas.API.jacmat_timeFlip, Canvas.API.jacmat_timeFlip]
  rw [jac_zero hf, zero_mul, mul_zero]
  apply jac_zero
  intro hn
  apply hf
  have hi : DifferentiableAt ℝ (τ ∘ (τ ∘ f ∘ τ) ∘ τ) (τ p) := by
    refine (d _).comp _ (DifferentiableAt.comp _ ?_ (d _))
    rwa [timeFlip_timeFlip]
  rwa [show τ ∘ (τ ∘ f ∘ τ) ∘ τ = f by funext; simp] at hi

private lemma rev_pull (f : V 4 → V 4) (g : Rep) :
    rev (Coord.pullback f g) = Coord.pullback (τ ∘ f ∘ τ) (rev g) := by
  funext p
  simp only [Coord.pullback, rev, Function.comp_apply, timeFlip_timeFlip, jac_br, ← pull_mul]
  rw [← mul_assoc E E, eta_mul_eta, one_mul]

private lemma rev_polar (g : Rep) :
    rev (Yard.polar g) = Yard.polar (rev g) := by
  have disk : τ ∘ Yard.toDisk ∘ τ = Yard.toDisk := by
    have eq (p : V 4) : Yard.toDisk p = tx (p 0) (sph.stereo true (S3.exp (sp p))) := by
      rw [Yard.toDisk, ESU.stereo_apply]
      funext i
      cases i using Fin.cases <;> simp only [vecT_zero, vecT_succ, tx_zero, tx_succ] <;> rfl
    funext p
    simp only [Function.comp_apply, eq, timeFlip_tx, timeFlip_coord, sp_timeFlip, neg_neg]
  have h := rev_pull Yard.toDisk g
  rw [disk] at h
  exact h

private lemma rev_act (f : Gauge) (g : Rep) :
    rev (f.act g) = (br f).act (rev g) := by
  funext p
  rw [rev, Gauge.act, smul_pull]
  change _ • rev (Coord.pullback _ _) _ = _
  rw [rev_pull]
  rfl

private def mirror : Gauge := ⟨τ, fun _ => 1⟩

private lemma mirror_pull (g : Rep) : Coord.pullback τ g = rev g := by
  funext p
  rw [Coord.pullback, Canvas.API.jacmat_timeFlip]
  rfl

private lemma mirror_act (g : Rep) : mirror.act g = rev g := by
  funext p
  simp [Gauge.act, mirror, mirror_pull]

omit [Canvas.API] in
private lemma eta_det : (eta 4).det ≠ 0 := (sliced_eta _).det_ne

private lemma mirror_good {p : V 4} (hp : rad (sp p) ≤ π / 2) : mirror.Good p where
  source := hp
  target := by simpa only [mirror, sp_timeFlip]
  near_map := .of_forall fun _ => Canvas.API.smooth_timeFlip.contDiffAt
  near_scale := .of_forall fun _ => contDiffAt_const
  det := by
    change (jacmat τ p).det ≠ 0
    rw [Canvas.API.jacmat_timeFlip]
    exact eta_det
  pos := one_pos
  factor_eq := by simp [factor, mirror]

variable [Gauge.API] {g : Rep} {p : V 4}

private lemma basic_rev (hg : Basic 1 ∞ g (τ p)) : Basic 1 ∞ (rev g) p := by
  rw [← mirror_act]
  have mem : rad (sp p) ≤ π / 2 := by simpa using hg.mem
  refine Gauge.API.basic_act (mirror_good mem) hg ?_
  rw [mirror_act]
  unfold rev
  exact hg.sliced.pull_of_zero eta_det fun v hv => by
    change τ v 0 = 0
    rw [timeFlip_coord, hv, neg_zero]

private lemma res_rev (hp : rad (sp p) < π / 2) (hg : Basic 1 ∞ g (τ p)) :
    res (rev g) =ᶠ[𝓝 p] rev (res g) := by
  have inside : ∀ᶠ q in 𝓝 p, rad (sp q) < π / 2 :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hp)
  have ht : Tendsto τ (𝓝 p) (𝓝 (τ p)) :=
    Canvas.API.smooth_timeFlip.continuous.continuousAt
  filter_upwards [inside, inside.eventually_nhds, ht.eventually hg.near_cd.eventually_nhds,
    ht.eventually hg.near_sliced.eventually_nhds] with q hq hn cd hs
  have e := Gauge.API.ricci_act (hn.mono fun _ h => mirror_good h.le) hq
    (g := g) ⟨hg.pos, hg.low, hg.high, by simpa only [mirror, sp_timeFlip, one_mul] using hq.le,
      cd, hs⟩
  change _ = Coord.pullback τ _ q at e
  rw [mirror_act, mirror_pull] at e
  simp only [res]
  rw [e, phys_rev]
  simp only [rev, res, add_pull, smul_pull]

end

local notation "T" => Canvas.tube 0.65
local notation "τ" => timeFlip

private lemma compact : IsCompact T := by
  refine (isCompact_closedBall 0 (max 0.65 (π / 2))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (continuous_rad.comp continuous_sp) continuous_const).inter
      (isClosed_le (continuous_apply 0).abs continuous_const)
  · intro p hp
    rw [mem_closedBall_zero_iff, ← tx_sp p, norm_tx, Real.norm_eq_abs]
    exact max_le_max hp.2 ((norm_le_rad _).trans hp.1)

private lemma mem {p} (hp : p ∈ T) : τ p ∈ T := by simpa [Canvas.tube]

private lemma ev_mem {p : Hy (V 4)} (hp : Ev (p ∈ T)) : Ev (τ p ∈ T) :=
  hp.mono (fun h => mem h)

private lemma rev_sub (f g : Rep) : rev (f - g) = rev f - rev g :=
  funext fun _ => sub_pull ..

private def P : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => pull m (eta 4)
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }

section
variable [Canvas.API] {p : Hy (V 4)} {A : Hy ℝ} {bgt : Budget}

private lemma time_jet (hp : Ev (p ∈ T)) : AllJetAt bgt 1 τ p :=
  .of_compact compact (fun _ _ => Canvas.API.smooth_timeFlip.contDiffAt) hp

private lemma rev_jet {g : Hy Rep}
    (hp : Ev (p ∈ T)) (hg : AllJetAt bgt A g (τ p)) :
    AllJetAt bgt A (rev g) p :=
  ((time_jet hp).comp_left hg).map P

private lemma map_jet {f : Hy Gauge}
    (hp : Ev (p ∈ T)) (hg : AllJetAt bgt A (f.map - id) (τ p)) :
    AllJetAt bgt A ((br f).map - id) p := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' (eta 4))
  refine (((time_jet hp).comp_left hg).map L).congr ?_
  refine Ev.of_forall ?_
  intro
  refine Eventually.of_forall fun q => ?_
  change _ = L (_ - τ q)
  rw [map_sub]
  change τ (f.map (τ q)) - q = τ (f.map (τ q)) - τ (τ q)
  rw [timeFlip_timeFlip]

end

/-! ## Reading the certificate -/

private lemma flip_comm (p) : τ (Yard.flip p) = Yard.flip (τ p) := by
  simp [Yard.flip, timeFlip_tx]

variable [Request] [Design] [Scene]

private lemma small : Near (𝓝 0) accuracy := by
  have hM : Near (𝓝 0) M := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (near_zero_iff.mpr d_small).tendsto (Ev.of_forall M_pos.le)
      (Ev.of_forall (M_lt_h.trans h_lt_d).le)
  have z := hM.tendsto.rpow_const (p := 0.435) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (0.435 : ℝ) ≠ 0)] at z
  exact z

private lemma loss_bound {r : Hy ℝ} (hr : Ev (0 < r)) : m * loss r ≲[(.poly 0 r⁻¹)] m := by
  refine .mul_right (.refl _) ((Budget.bound_one _).mpr ?_)
  refine ⟨↑(c 181), .const _, hr.mono ?_⟩
  intro i hi
  have pos := inv_pos.mpr hi
  change |loss r| ≤ max 2 r⁻¹ ^ (c 181 : ℝ)
  rw [loss, abs_of_pos (pow_pos pos _), Real.rpow_natCast]
  exact pow_le_pow_left₀ pos.le (le_max_right ..) _

private lemma cap_jet [Sparse] {p : Hy (V 4)} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Hy (V 4 → E)} {a A : Hy ℝ} {bgt : Budget}
    (ha : a ≲[bgt] A) (hf : Ev (Cap a f p)) : AllJetAt bgt A f p :=
  fun k => (JetAt.of_bound (k := S 210) ha hf).of_le
    (Sparse.infinite (by decide) (by decide) k)

variable [Puffer] {g : Hy Rep} {f : Hy Gauge} (hf : Ev (Test g Puffer.g f))
include hf

private lemma basic [EmptyAPI] {p : Hy (V 4)} (hp : Ev (p ∈ T)) :
    Ev (Basic 1 ∞ g p) := by
  obtain ⟨x, hx, hn⟩ := compact.exists_near hp
  have hg : Near (𝓝 (emptyMetric x)) (g p) := by
    refine (hn.map_nhds EmptyAPI.smooth.continuous.continuousAt).tendsto.congr_dist ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small.tendsto
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hf, hp] with i hf hp
    rw [dist_comm, dist_eq_norm]
    exact (norm_le_jnorm _ (g - emptyMetric) p).trans (hf.close _ hp).2
  have hs : Ev (Sliced (g p)) :=
    hg.tendsto.eventually_sliced (EmptyAPI.valid hx.1).sliced (hf.mono fun h => h.symm _)
  filter_upwards [hf, hp, hs] with i hf hp hs
  exact {
    pos := one_pos
    low := WithTop.coe_le_coe.mpr le_top
    high := le_rfl
    mem := by simpa using hp.1
    near_cd := .of_forall fun _ => hf.smooth.contDiffAt
    near_sliced := hf.smooth.continuous.continuousAt.tendsto.eventually_sliced hs
      (.of_forall hf.symm) }

private lemma center {t : Hy ℝ} (ht : Ev (|t| ≤ 0.65)) :
    ‖rev g (tx t 0) - eta 4‖ ≲[(.poly 0 h⁻¹)] m := by
  have eta' : pull (eta 4) (eta 4) = eta 4 := by
    rw [pull, show (eta 4)ᵀ = eta 4 from (sliced_eta 4).isSymm, eta_mul_eta, one_mul]
  have e : ‖g (tx (-t) 0) - eta 4‖ ≲[(.poly 0 h⁻¹)] m := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (loss_bound (.of_forall h_pos))
    filter_upwards [hf, ht] with i hf ht
    exact hf.center _ (by simpa)
  have j := ((AllJetAt.const (E := ℝ) (x := fun [_i : UIdx] => 0) e).map P).val
  change ‖pull (g (tx (-t) 0) - eta 4) (eta 4)‖ ≲[(.poly 0 h⁻¹)] m at j
  simpa only [rev, timeFlip_tx, sub_pull, eta'] using j

variable [Sparse] [Canvas.API]

private lemma close [EmptyAPI] {p : Hy (V 4)} (hp : Ev (p ∈ T)) :
    AllJetAt .base accuracy (rev g - emptyMetric) p := by
  have hfut : AllJetAt .base accuracy (g - emptyMetric) (τ p) :=
    cap_jet (.refl _) ((hf.and (ev_mem hp)).mono fun e => e.1.close _ e.2)
  simpa only [rev_sub, EmptyAPI.rev_emptyMetric] using rev_jet hp hfut

private lemma compare {p : Hy (V 4)} (hp : Ev (p ∈ T)) :
    AllJetAt (.poly 0 M⁻¹) m ((br f).act (Yard.polar Yard.past) - rev g) p := by
  have hfut : AllJetAt (.poly 0 M⁻¹) m (f.act (Yard.polar Puffer.g) - g) (τ p) :=
    cap_jet (loss_bound (.of_forall M_pos)) ((hf.and (ev_mem hp)).mono fun e => e.1.compare _ e.2)
  simpa only [rev_sub, rev_act, rev_polar, Yard.past] using rev_jet hp hfut

variable [Gauge.API]

private lemma gauge : Gauge.Small .base accuracy (br f) T := by
  have cd := Canvas.API.smooth_timeFlip
  apply Gauge.API.small_intro (Budget.strict_base.mpr (near_zero_iff.mp small))
  · refine hf.mono ?_
    intro i hf p hp
    obtain ⟨hn, he⟩ := hf.exact_gauge _ (mem hp)
    refine ⟨hp.1, (cd.continuous.continuousAt.tendsto.eventually hn).mono ?_, ?_⟩
    · intro q e
      exact ⟨cd.contDiffAt.comp q (e.1.comp q cd.contDiffAt), e.2.comp q cd.contDiffAt⟩
    · simpa only [br, factor, sp_timeFlip] using he
  · intro p hp
    exact map_jet hp (cap_jet (.refl _) ((hf.and (ev_mem hp)).mono fun e => e.1.map _ e.2))
  · intro p hp
    have u : AllJetAt .base accuracy (fun q => f.scale q - 1) (τ p) :=
      cap_jet (.refl _) ((hf.and (ev_mem hp)).mono fun e => e.1.scale _ e.2)
    exact (time_jet hp).comp_left u

variable [EmptyAPI]

private lemma residual {p : Hy (V 4)}
    (hp : Ev (|p 0| ≤ 0.65 ∧ rad (sp p) ≤ 0.225)) :
    AllJetAt (.poly 0 h⁻¹) m (res (rev g)) p := by
  have hi : Ev (rad (sp p) < π / 2) :=
    hp.mono fun e => e.2.trans_lt (by linarith only [Real.two_le_pi])
  have hp' : Ev (p ∈ T) := (hi.and hp).mono fun e => ⟨e.1.le, e.2.1⟩
  have up : AllJetAt (.poly 0 h⁻¹) m (res g) (τ p) := by
    refine cap_jet (.refl _) ?_
    filter_upwards [hf, hp] with i hf hp
    exact hf.residual _ (by simpa using hp.1) (by simpa using hp.2)
  exact (rev_jet hp' up).congr
    ((hi.and (basic hf (ev_mem hp'))).mono fun e => res_rev e.1 e.2)

variable [Outer]

private theorem api (hm : Ev (Mark (br f))) :
    @TraceAPI _ _ _ _ _ ⟨rev g, br f⟩ := by
  let : Trace := ⟨rev g, br f⟩
  exact {
    fill_basic := ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      (basic hf (ev_mem hp)).mono fun h => basic_rev h
    fill_close hp := close hf hp
    fill_center ht := center hf ht
    residual hp := residual hf hp
    fill_flip := by
      refine hf.mono ?_
      intro i hf p _
      change pull (rev g (Yard.flip p)) _ = rev g p
      rw [rev, rev, flip_comm, ← pull_mul, mul_neg, ← neg_mul, pull_mul, hf.flip]
    b_small := gauge hf
    b_zero := by
      refine hf.mono ?_
      intro i hf
      change (br f).map 0 = 0
      simp [br, hf.zero]
    b_flip := by
      refine hf.mono ?_
      intro i hf p _
      obtain ⟨hl, hr⟩ := hf.parity (τ p)
      change (br f).map (Yard.flip p) = Yard.flip ((br f).map p) ∧
        (br f).scale (Yard.flip p) = (br f).scale p
      simp only [br, flip_comm, hl, hr, and_self]
    b_diff hp := compare hf hp
    b_mark := hm }

omit hf

public theorem provide [Trace] [TraceFin] : TraceAPI := by
  have e : Ev (Mark (br (br b))) := by simpa only [br_br] using TraceFin.mark
  have z := api TraceFin.test e
  have ef : (fun [UIdx] => rev (rev fill)) = (fun [UIdx] => fill) :=
    funext (fun _ => rev_rev _)
  have eb : (fun [UIdx] => br (br b)) = (fun [UIdx] => b) :=
    funext (fun _ => br_br _)
  rw [ef, eb] at z
  exact z

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Trace.Future.provide

end Trace.Future

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
