module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Earnings
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamAffordable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

open scoped Names

open_stabilization_methods

/-!
# Staging

Basic facts about a theater in the spectral proof of Hm3.

* Prices: slab estimates affordable in polynomial budget.
* Views of the wedge: perturbed coordinates are compatible with
  the actual slot near the red ray. We have a cone, and can check outflow
  in the actual metric on the closure; this applies also to the moving,
  dipped wedges when needed.
* Sensors and senders stay in the wedge.
* Lifetime of exterior support.

For the basic hypothesis see `Theater.Stage`; this file specifies the
`StageAPI` of booked theaters. It also sets notation for state evolution.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Matrix.Norms.Elementwise

sb_fix_matrix

noncomputable section

@[expose] public section

namespace Theater

variable {e : Cal.Env} (N : Theater e)

def tip : Hy (ℝ → V 4) := fun t => (N.slot t).pt t
def move : Hy (ℝ → Mold.Shape → ℝ → Set (V 4)) :=
  N.rim.moving N.view (-1) 0
def real : Hy (V 4 → WJ.LC SymIx ℝ) := (N.τ.scene.lc N.τ.u).uncurry

structure Stage [Cusp.Engine] [Tracks] (N : Theater e) : Prop where
  built : N.rim.Built N.R
  radius : N.R.R = 0.133
  close : Close N.R N.view
  closeSlots : CloseSlots N.R N.R.r N.slot
  periodic : Ev (Function.Periodic N.view.coord (tx N.P 0))
  rates : Ev (N.τ.rates = N.R.r)
  rates_view : Ev (N.view.r = N.R.r)
  coord {x : Hy (V 4)} (h : ‖x - N.src (x 0)‖ ≺ 1) :
    Ev (N.view.coord x = (N.slot (x 0)).inv (sp x))
  chamber {x : Hy (V 4)} (hx : Ev (x ∈ N.R.chamber)) : Approx N.R N.τ.I x
  honed {x : Hy (V 4)} (hx : Ev (x ∈ closure N.wedge)) :
    Honed N.R N.view N.τ.I x
  rho_nn : Ev (∀ x, 0 ≤ N.view.ρ x)
  locus_cap : Ev (N.τ.setup.locus ⊆ N.rim.cap (-2))
  locus : ∃ δ : ℝ, 0 < δ ∧ δ ≤ N.rim.d₀ ∧
    Ev (∀ l n p, |l - N.rim.lo| ≤ 2 → 0 ≤ p → ∀ x ∈ N.τ.setup.locus,
      p * Real.exp (N.R.r.κ * x 0) ≤ δ → x ∈ N.move l n p)

  basic : Ev N.τ.Basic
  priced : Take.Priced N.poly N.P N.τ e.θ.roof
  real_per : Ev (Function.Periodic N.real (tx N.P 0))
  reg_real : Dual.Reg N.ω (e.θ.S + 2000) N.real N.region
  off : Ev (N.τ.k = 0)
  wave : Ev (∀ x, N.eqn x = (N.real x).toComplex)
  venue : 0 < N.venue
  z_lower : Ev (Real.exp (-2 * N.τ.γ * N.P) ≤ ‖N.z‖)
  z_upper : ‖N.z‖ ≲ 1

end Theater

class StageAPI [Booking] [Cusp.Engine] [Tracks] : Prop where
  stage {e : Cal.Env} {N : Theater e} (h : booked N) : N.Stage

export StageAPI (stage)

end

public section

namespace Theater.Stage
open scoped SmoothBranching.Ultra.Grow

variable [Cusp.Engine] [Tracks] {e : Cal.Env} {N : Theater e} (h : N.Stage)
include h

lemma period : Ev (N.τ.P = N.P) := h.priced.period

lemma ready : Ev N.τ.Ready := h.priced.venue

lemma ok : N.R.OK := h.built.ok

lemma pos : 0 < N.P := h.ok.aligned.pos

lemma valid : e.θ.Valid :=
  ev_const.mp (h.basic.mono (fun u => u.valid))

lemma one : 1 ≤ N.P :=
  ev_const.mp ((h.basic.and h.period).mono (fun e => e.2 ▸ e.1.one))

lemma z_nn : Ev (0 < ‖N.z‖) :=
  h.z_lower.mono fun e => (Real.exp_pos _).trans_le e

lemma z_ne : Ev (N.z ≠ 0) := h.z_nn.mono fun e => norm_pos_iff.mp e

lemma z_ge : 1 ≲ ‖N.z‖ := by
  let lo := Real.exp (-2 * (e.θ.α ^ 9 * N.R.r.κ) * N.P)
  have hp : 0 < lo := Real.exp_pos _
  have hl : Ev (lo ≤ ‖N.z‖) := by
    filter_upwards [h.z_lower, h.rates] with i hz hr
    rwa [Take.γ, hr] at hz
  ugrow [hl, hp]

lemma src_ok (t) : (N.R.s t).OK := (h.ok.aligned.good t).ok

lemma slot_ok : Ev (∀ t, (N.slot t).OK) :=
  h.basic.mono fun a t => (a.aligned.good t).ok

lemma slot_per : Ev (Function.Periodic N.slot N.P) :=
  (h.basic.and h.period).mono fun a => a.2 ▸ a.1.aligned.periodic

lemma src_coord (t) : N.R.view.coord (N.src t) = 0 := by
  change (N.R.s t).inv (sp (tx t ((N.R.s t).X 0))) = 0
  rw [sp_tx]
  exact (h.src_ok t).inv_X _

lemma src_diff : Differentiable ℝ N.src := by
  intro t
  let z := (N.R.s t, t)
  let f (a : Frame.Slot e.θ.a × ℝ) := a.1.pt a.2
  have hf : ContDiffAt ℝ 1 f z := Frame.Slot.cd_pt contDiffAt_fst contDiffAt_snd
  exact (hf.differentiableAt one_ne_zero).comp (f := fun x => (N.R.s x, x)) t
    ((h.ok.aligned.hasDerivAt t).differentiableAt.prodMk differentiableAt_id)

lemma tip_close (t : Hy ℝ) : ‖N.tip t - N.src t‖ ≺ 1 := by
  let L : Frame.Slot e.θ.a →L[ℝ] V 3 :=
    ((Frame.Slot.lin_X 0).mk' _).toContinuousLinearMap
  have he : Ev (‖N.tip t - N.src t‖ ≤ ‖L‖ * ‖N.slot t - N.R.s t‖) :=
    .of_forall (by
      intro
      change ‖tx t (L (N.slot t)) - tx t (L (N.R.s t))‖ ≤ _
      rw [← tx_sub, ← map_sub, norm_tx, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
      exact L.le_opNorm _)
  ugrow [he, h.closeSlots.value t]

lemma tip_coord : Ev (∀ t, N.view.coord (N.tip t) = 0) := by
  refine ev_forall.mpr fun t => ?_
  filter_upwards [h.coord (x := N.tip t) (h.tip_close t), h.slot_ok] with i e hs
  rw [e]
  change (N.slot t).inv (sp (tx t ((N.slot t).X 0))) = _
  rw [sp_tx]
  exact (hs t).inv_X _

lemma chamber_eq : N.R.chamber = Geometry.shell 0 0.133 := by
  rw [Ref.chamber, h.radius]

lemma mem_chamber {x : V 4} : x ∈ N.R.chamber ↔ sp x ∈ Ha.ki := by
  rw [h.chamber_eq]
  exact ⟨fun hx => hx.2, fun hx => ⟨rad_nonneg _, hx⟩⟩

lemma cap_sub {u : ℝ} (hu : u ≤ 2) : N.rim.cap u ⊆ N.R.chamber :=
  fun _ hx => ⟨rad_nonneg _, (h.built.inside _ ((le_of_lt hx).trans hu)).le⟩

lemma region_sub : N.region ⊆ N.R.chamber :=
  fun _ hx => h.cap_sub (by norm_num) hx.1

lemma wedge_sub : Ev (N.wedge ⊆ N.R.chamber) :=
  .of_forall fun hx => h.cap_sub (by norm_num) hx.1

lemma fit [MoldAPI] : ∃ ε > 0, Ev (N.rim.Fit N.R N.view ε) :=
  let ⟨ε, p, f⟩ := h.built.fits
  ⟨ε, p, f _ h.close⟩

lemma region_open [MoldAPI] : IsOpen N.region :=
  let ⟨_, _, f⟩ := h.built.fit
  (f.roomy_D (by norm_num) (by norm_num)).isOpen

lemma wedge_room [MoldAPI] : ∃ ε > 0, Ev (Roomy ε N.wedge) :=
  let ⟨ε, p, f⟩ := h.fit
  ⟨_, p, f.mono fun g => g.roomy_D (by norm_num) (by norm_num)⟩

lemma wedge_open [MoldAPI] : Ev (IsOpen N.wedge) :=
  let ⟨_, _, f⟩ := h.wedge_room
  f.mono fun g => g.isOpen

lemma zero_box (c : View) : 0 ∈ N.rim.box c := by
  have hr : 0 < N.rim.R := h.built.core_valid.R.1
  have hz : 0 < N.rim.Z := by unfold Mold.Z; linarith only [h.built.lo, h.built.hi]
  constructor
  · simpa using (mul_pos hr hz).le
  · simpa [Frame.Rates.rho] using hr.le

lemma src_cap (t) : N.src t ∈ N.rim.cap (-2) :=
  (h.built.box_fits _ (by rw [h.src_coord]; exact h.zero_box _)).2

lemma tip_cap [MoldAPI] : Ev (∀ t, N.tip t ∈ N.rim.cap (-2)) := by
  obtain ⟨_, _, f⟩ := h.fit
  filter_upwards [h.built.maps h.closeSlots, h.tip_coord, f] with i m e f t
  have c : N.tip t ∈ N.R.chamber := by
    have hy := m.map_box (z := tx t 0) (by rw [sp_tx]; exact h.zero_box _)
    rwa [Frame.chart_tx] at hy
  exact (f.box_fits c (by rw [e]; exact h.zero_box _)).2

lemma src_out (t) : N.src t ∉ N.region := by
  intro e
  have h' := e.2 (by rw [h.src_coord, norm_zero]; exact h.built.rad_pos.le)
  simp [View.v, View.ρ, h.src_coord, Frame.Rates.rho, Mold.bar] at h'

lemma tip_wedge [MoldAPI] : Ev (∀ t, N.tip t ∈ closure N.wedge) := by
  obtain ⟨_, _, f⟩ := h.fit
  filter_upwards [h.tip_coord, h.tip_cap, f] with i e c f t
  refine (f.closed_D (by norm_num) (by norm_num) _).mpr
    ⟨le_trans (le_of_lt (c t)) (by norm_num), fun _ => ?_⟩
  simp [View.v, View.ρ, e, Frame.Rates.rho]

private lemma D_plus (c : View) {x : V 4}
    (p : c.coord (x + tx N.P 0) = c.coord x) :
    x + tx N.P 0 ∈ N.rim.D c (-1) 0 ↔ x ∈ N.rim.D c (-1) 0 := by
  rw [Mold.mem_D, Mold.mem_D]
  simp only [View.v, View.ρ, p, Mold.cap, Set.mem_ofPred_eq, h.built.periodic x]

lemma region_plus (x) : x + tx N.P 0 ∈ N.region ↔ x ∈ N.region := by
  have e : N.R.view.coord (x + tx N.P 0) = N.R.view.coord x := by
    simp [Ref.view, View.slot, h.ok.aligned.periodic _, sp_add]
  exact h.D_plus N.R.view e

lemma wedge_plus : Ev (∀ x, x + tx N.P 0 ∈ N.wedge ↔ x ∈ N.wedge) := by
  filter_upwards [h.periodic] with i p x
  exact h.D_plus N.view (p x)

lemma move_subset : Ev (∀ l n p, |l - N.rim.lo| ≤ 2 → N.move l n p ⊆ N.wedge) := by
  filter_upwards [h.rho_nn] with i hp l n p hl x hx
  exact (N.rim.mem_D ..).mpr ⟨hx.1, fun hr => lt_of_lt_of_le (hx.2 hr)
    (Mold.bar_le (h.built.level_le (by norm_num) hl) _ _ (hp x))⟩

lemma locus_wedge : Ev (N.τ.setup.locus ⊆ N.wedge) := by
  obtain ⟨_, hp, _, hl⟩ := h.locus
  filter_upwards [hl] with i hl x hx
  have hy := hl N.rim.lo .tip 0 (by simp) le_rfl x hx (by rw [zero_mul]; exact hp.le)
  rwa [move, Mold.moving_zero] at hy

omit [Cusp.Engine] [Tracks] h in
private lemma shift {P : ℝ} {S : Set (V 4)} (hp : ∀ x, x + tx P 0 ∈ S ↔ x ∈ S)
    (n : ℤ) (x : V 4) : x + tx (n * P) 0 ∈ S ↔ x ∈ S := by
  have hp' : Function.Periodic (fun x => x ∈ S) (tx P 0) := fun x => propext (hp x)
  have e : tx (n * P) 0 = (n • tx P 0 : V 4) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
  rw [e]
  exact (hp'.zsmul n x).to_iff

lemma wedge_shift : Ev (∀ (n : ℤ) (x : V 4), x + tx (n * N.P) 0 ∈ N.wedge ↔ x ∈ N.wedge) :=
  h.wedge_plus.mono shift

lemma region_shift (n : ℤ) (x : V 4) :
    x + tx (n * N.P) 0 ∈ N.region ↔ x ∈ N.region :=
  shift h.region_plus n x

lemma persists [MoldAPI] {x : V 4} {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    (x ∈ N.region → Ev (y ∈ N.wedge)) ∧
    (Ev (y ∈ closure N.wedge) → x ∈ closure N.region) := by
  apply h.built.persists (by norm_num) (by norm_num) h.close (k := 0)
  simpa [dist_eq_norm] using near_nhds_iff.mp hy

lemma wedge_mem [MoldAPI] {x : Hy (V 4)} (hx : Here N.region x) :
    Ev (x ∈ N.wedge) :=
  let ⟨_, hx, hy⟩ := hx; (h.persists hy).1 hx

/-! ## Domination -/

variable [MoldAPI]

lemma closed_cap_sub {u : ℝ} (hu : |u| ≤ 2) : closure (N.rim.cap u) ⊆ N.R.chamber := by
  obtain ⟨_, _, f⟩ := h.built.fit
  intro x hx
  have ht := ((f.closed_cap hu _).mp hx).trans (le_trans (le_abs_self _) hu)
  exact ⟨rad_nonneg _, (h.built.inside _ ht).le⟩

lemma wedge_cl_sub : Ev (closure N.wedge ⊆ N.R.chamber) :=
  .of_forall <| fun hx => h.closed_cap_sub (by norm_num) <|
    closure_mono (show N.wedge ⊆ N.cap from fun _ hx => hx.1) hx

lemma step_wedge : Ev (∀ x ∈ closure N.wedge, PDE.PastStep N.τ.I (closure N.wedge) x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    h.built.step_D h.close (.of_forall (by intro; norm_num)) (.of_forall (by intro; norm_num))
      hx (fun _ => h.honed hx)

lemma step_cap {u : ℝ} (hu : |u| ≤ 2) :
    Ev (∀ x ∈ closure (N.rim.cap u), PDE.PastStep N.τ.I (closure (N.rim.cap u)) x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    h.built.step_cap (.of_forall hu) hx (fun _ =>
      h.chamber (hx.mono fun hx => h.closed_cap_sub hu hx))

lemma step_move : Ev (∀ l n p x,
    |l - N.rim.lo| ≤ 2 → 0 ≤ p → p * Real.exp (N.R.r.κ * x 0) ≤ N.rim.d₀ →
    x ∈ closure (N.move l n p) → PDE.PastStep N.τ.I (closure (N.move l n p)) x) := by
  refine ev_forall.mpr fun l => ev_forall.mpr fun n => ev_forall.mpr fun p =>
    ev_forall.mpr fun x => ev_imp.mpr fun hl => ev_imp.mpr fun hp =>
    ev_imp.mpr fun hd => ev_imp.mpr fun hx => ?_
  apply h.built.step_moving h.close (.of_forall (by intro; norm_num))
    (.of_forall (by intro; norm_num))
    hl hp _ hx
  · intro _
    apply h.honed
    filter_upwards [h.move_subset, hl, hx] with i hs hl hx
    exact closure_mono (hs l n p hl) hx
  · filter_upwards [h.rates_view, hd] with i e hd
    rwa [e]

lemma lifetime {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, Ev (∀ x y, δ ≤ N.R.h.gap x →
      (Lor.ofSlice N.τ.I).Causal N.R.chamber x y → y 0 - x 0 ≤ T) := by
  obtain ⟨T, _, _, l⟩ := h.ok.lifetime hδ (.of_forall (by intro; exact Set.Subset.rfl))
    (fun _ hx => h.chamber hx)
  exact ⟨T, l.mono fun e x y a b => (e x y a b).2⟩

lemma spent :
    ∃ n : ℕ, Ev (∀ x y, (Lor.ofSlice N.τ.I).Causal N.R.chamber x y →
      n * N.P ≤ y 0 - x 0 → x ∈ N.rim.cap (-2)) := by
  obtain ⟨δ, p, m⟩ := h.built.margin
  obtain ⟨T, l⟩ := h.lifetime p
  obtain ⟨n, hn⟩ := exists_nat_gt (T / N.P)
  refine ⟨n, l.mono fun e x y hx ht => m x (le_of_not_gt fun hδ => ?_)⟩
  exact ((div_lt_iff₀ h.pos).mp hn).not_ge (ht.trans (e x y hδ.le hx))

lemma tip_move : Ev (∀ l n p, |l - N.rim.lo| ≤ 2 → 0 ≤ p →
    ∀ t, N.tip t ∈ closure (N.move l n p)) := by
  obtain ⟨_, _, f⟩ := h.fit
  filter_upwards [h.tip_coord, h.tip_cap, f] with i e c f l n p hl hp t
  refine ((f.moving (by norm_num) (by norm_num) hl hp).closed _).mpr
    ⟨le_trans (le_of_lt (c t)) (by norm_num), fun _ => ?_⟩
  simp [View.v, View.ρ, e, Frame.Rates.rho, Mold.bar]

end Theater.Stage

/-! ## Equation properties -/

open Branching.WJ SmoothBranching.WJ

@[expose] def complexLC {ι : Type} [Fintype ι] : LC ι ℝ →L[ℝ] LC ι ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_add _ _)
      (Matrix.ext fun _ _ => Complex.ofReal_add _ _))
    map_smul' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_mul _ _)
      (Matrix.ext fun _ _ => Complex.ofReal_mul _ _)) }

namespace Theater

variable {e : Cal.Env} {N : Theater e}

lemma real_symbol [UIdx] (x : V 4) :
    (N.real x).a = Gear.symbol (N.τ.I x) :=
  Reduced.psym_decode _

namespace Stage

variable [Cusp.Engine] [Tracks] (h : N.Stage)
include h

lemma reg : Dual.Reg N.ω (e.θ.S + 2000) N.eqn N.region :=
  fun y hy => ((h.reg_real y hy).map complexLC).congr <|
    h.wave.mono fun e => .of_forall e

lemma eqn_per : Ev (Function.Periodic N.eqn (tx N.P 0)) := by
  filter_upwards [h.wave, h.real_per] with i e p x
  rw [e, e, p x]

lemma symbol : Ev (∀ x, (N.eqn x).a = Gear.symbol (N.τ.I x)) := by
  filter_upwards [h.wave] with i e x
  rw [e]
  exact real_symbol _

lemma sliced : Ev (∀ x ∈ N.R.chamber, Sliced (N.τ.I x)) :=
  h.basic.mono fun a _ hx => (Reduced.sliced_decode _).mpr <|
    a.studio.good _ _ (h.mem_chamber.mp hx)

lemma ref_sliced {x : V 4} (hx : x ∈ N.R.chamber) : Sliced (N.R.g x) :=
  (h.ok.setting.setup.reg x (by rw [Geometry.tube_univ]; exact hx)).sliced

lemma good : Ev (∀ x ∈ N.R.chamber, (N.eqn x).good) := by
  filter_upwards [h.symbol, h.sliced] with i e s x hx
  rw [LC.good, e]
  exact Gear.symbol_good (s x hx)

lemma good_real : Ev (∀ x ∈ N.R.chamber, (N.real x).good) := by
  filter_upwards [h.sliced] with i s x hx
  rw [LC.good, real_symbol]
  exact Gear.symbol_good (s x hx)

lemma chamber_limit {x : V 4} {y : Hy (V 4)} (hy : Near (𝓝 x) y)
    (hx : x ∈ N.R.chamber) (hc : Ev (y ∈ N.R.chamber)) :
    Near (𝓝 (N.R.g x)) (N.τ.I y) := by
  apply (hy.map_nhds (h.ok.setting.cd _ hx).continuousAt).trans_dist
  apply near_zero_iff.mpr
  simpa only [dist_comm (N.R.g _) _, dist_eq_norm] using (h.chamber hc).close

lemma symbol_limit [MoldAPI] {x : V 4} {y : Hy (V 4)}
    (hx : x ∈ N.region) (hy : Near (𝓝 x) y) :
    Near (𝓝 (Gear.symbol (N.R.g x))) (N.eqn y).a :=
  ((h.chamber_limit hy (h.region_sub hx)
    ((hy.open h.region_open hx).mono fun e => h.region_sub e)).map_nhds
    (Gear.symbol_cd (n := 0) (h.ref_sliced (h.region_sub hx))).continuousAt).congr
    (h.symbol.mono fun e => (e _).symm)

end Stage
end Theater

/-! ## State bookkeeping -/

namespace Theater

variable {e : Cal.Env}

abbrev Affordable (N : Theater e) := Take.Affordable N.poly N.τ

variable [Tracks]
abbrev Funded (N : Theater e) := Take.Funded N.poly N.τ

variable {N : Theater e} {x y : Hy (State e.θ)} {j k : ℝ}

namespace High

variable [StateAPI]
lemma zero : N.High 0 j := st_valid.evValid.zero

lemma down (h : N.High x j) (le : k ≤ j) : N.High x k :=
  h.map (.of_forall fun _ e => st_down e le)

lemma add (h : N.High x j) (g : N.High y j) : N.High (x + y) j :=
  st_valid.evValid.add h g

lemma sub (h : N.High x j) (g : N.High y j) : N.High (x - y) j :=
  st_valid.evValid.sub h g

lemma smul (h : N.High x j) {c : Hy ℝ} (hc : c ≲[N.poly] 1) : N.High (c • x) j := by
  simpa only [mul_one] using st_valid.evValid.smul hc h

omit [StateAPI] in
lemma slot [Cusp.Engine] [LawAPI] (h : N.High x j) : ‖x.slots‖ ≲[N.poly] 1 :=
  gbound_ofNorm_iff.mp (h.map (.of_forall fun _ e => (LawAPI.st_iff.mp e).2))

omit [StateAPI] in
lemma pair [Cusp.Engine] [LawAPI] (h : N.High x j) :
    x.pair ≲g[N.poly, Ground.Phase.gauge j] 1 :=
  h.map (.of_forall fun _ e => (LawAPI.st_iff.mp e).1.2)

end High

namespace Stage
open scoped SmoothBranching.Ultra.UPar

variable [Cusp.Engine] (h : N.Stage)
include h

lemma till_level : e.θ.Level e.θ.roof (till e.θ) := by
  unfold Turf.Level till
  upar at h.valid.tower

variable [StateAPI]

lemma A (hj : e.θ.Level e.θ.roof j) (hx : N.High x j) : N.High (N.τ.A x) j := by
  simpa only [mul_one] using (h.priced.A_bound hj).apply hx

lemma kick (hj : e.θ.Level e.θ.roof j) {d : Hy Drive} (hd : N.Affordable N.interval j d) :
    N.High (N.τ.kick d) j := by
  obtain ⟨R, r, hd⟩ := hd
  have hz : d ≲g[N.poly, N.τ.vol j N.τ.slab R] 1 := by
    apply hd.map
    filter_upwards [h.period] with i e
    rw [Take.slab, e]
    exact fun _ h => h
  simpa only [mul_one] using (h.priced.kick_bound hj r).apply hz

lemma step {s : Hy (Song e.θ)} (hs : Ev (N.τ.FlowOn true N.interval s)) :
    Ev (N.τ.slice N.P s = N.τ.A (N.τ.slice 0 s) + N.τ.kick s.drive) := by
  filter_upwards [hs, h.period, h.ready] with i hs e v
  rw [interval, ← e] at hs
  rw [← e]
  exact v.step hs

end Stage
end Theater

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
