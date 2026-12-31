module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.LabelProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Koba
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Working in the rendered chamber

Here we start building packets in a rendered geometry. Cf. Hc, Hk5
and [V] K1/H5.

* `Crew`: inputs to the construction, including the wedge regularity
  and jet approximation of comoving coordinates in the past.
* We work in these coordinates already before selecting lane width.
  The main comparison is `drift`: compare the arrival maps themselves,
  on blocks of bounded (here, infinitesimal) size about an arbitrary
  deep past time. There is convergence with all derivatives, to a fixed
  invertible map, at the page rate. The argument uses contact in the
  limiting label (established in LabelProof), and wedge tail control;
  we also use this control to obtain actual smoothness of the fixed map.
* `Drift` calculus: the conclusions, with error estimates for all jets,
  transfer to inverses.
* `Wake`: basic geometry of the past tail, including tangency to the
  horizon direction hyperplane along the source.
* Also, inner mold properties (always covering the past half, and
  covering segments up to endpoints in the mold).

Here `Slip`, `Drift`, `Deep`, `Wake` are used within the construction;
see Core for the outputs like `Fleet.Core` and Tail for `Fleet.Trip`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open _root_.Set _root_.Filter Branching.Stab.Port SmoothBranching.Stab.Port Cal SmoothBranching.Cyl _root_.Frame SmoothBranching.Frame SmoothBranching.Bichar SmoothBranching.Geometry Branching.Wedge SmoothBranching.Wedge SmoothBranching.Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {θ : Turf}

abbrev order (φ : Farm) := φ.θ.S / 10^15

/-- Tail control from wedge regularity. -/
def Glides (s : Show θ) : Prop :=
  ∀ {e : Phase}, 0 < e.2 0 → sp e.1 ≠ 0 →
  ∀ {t : Hy ℝ} {l : Hy Phase}, Near atBot t → Near (𝓝 e) l →
    Koba.TailJet s.site.i s.rates s.ref.s (s.rates.gain θ.a) t l

section
variable (φ : Farm) (R : ℝ) (s : Show φ.θ)
local notation "S" => s.site.shell

/-- Inputs from rendering and site geometry for building ray packets. -/
structure Crew : Prop extends Atlas φ R S where
  turf : φ.θ.Valid
  framed : s.Framed
  compass : Compass S s.rates s.ref.s
  red (t) : Bichar.normed (s.ref.s t).ray = (S).red t
  coord_zero (x) : s.view.coord x = 0 ↔ x ∈ source S
  echo : Cyl.Echo (S).p (S).g
  clean : (S).dirty ⊆ {x | radius x < φ.rho}
  periodic_dirty : Function.Periodic (· ∈ (S).dirty) (tx (S).P 0)
  mold : ∃ M : Mold, M.Built s.ref ∧ ∀ x ∈ M.D s.view 2 2,
    ContDiffAt ℝ ∞ s.site.i x
  three : 3 ≤ order φ
  high : Cyl.IsCd (order φ + 10) (S).g
  glides : Glides s
  slots : ContDiff ℝ ∞ s.ref.s

end

lemma crew [SiteCore] [SiteData] [HeaderFace] [BeamAPI]
    [ReadingAPI] [ZoomAPI] [Sheet.LabelAPI] [Sheet.ZoomGentleAPI]
    [Stage] [StoryAPI] [Cusp.Engine] [Gear.Climate] [Tracks] [Wedge.StageAPI] [RegularityAPI]
    {e : Env} {laser : Bool} {s : Show e.θ}
    (h : Rendered e laser s) (g : Glides s) :
    Crew e.farm (cap laser) s := by
  obtain ⟨_, hv⟩ := h.exists_vocal.exists
  obtain ⟨_, hv⟩ := hv.exists
  obtain ⟨M, v, -⟩ := hv _ zero_lt_one
  have hs := h.bare.story
  have h := hs.posture.header
  have al := hs.framed.aligned
  rw [← hs.framed.period] at al
  refine {
    toAtlas := Atlas.of_header h
    turf := h.farm.turf
    framed := hs.framed
    compass := .of_match (h.matched al hs.framed.red hs.framed.high) h.setting.valid
    red := hs.ray_eq
    coord_zero := hs.coord_zero_iff
    echo := h.echo
    clean := h.clean
    periodic_dirty := h.periodic_dirty
    mold := ⟨M, v.built, fun _ => v.smooth_i⟩
    three := by unfold order; upar at h.farm.turf.tower
    high := ⟨hs.display.at_zero, fun hx => (hs.display.contDiffAt hx).of_le ?_⟩
    glides := g
    slots := v.sounds.smooth_slots.fst }
  exact_mod_cast show order e.farm + 10 ≤ e.θ.display by
    unfold order Turf.display Turf.xt
    upar at h.farm.turf.tower

variable {φ : Farm} {R : ℝ} {s : Show φ.θ}

local notation "S" => s.site.shell

variable {x y : V 4} {z : Sky}

lemma per_tick {s : Shell} {α : Type*} {f : V 4 → α} (hf : Function.Periodic f (tx s.P 0))
    (k : ℤ) : Function.Periodic f (tick s k) := by
  have := hf.zsmul k
  rwa [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at this

namespace Crew

variable (h : Crew φ R s)
include h

lemma period_eq : (S).P = s.P := h.framed.period

lemma aligned : Aligned (S).P s.site.i s.rates s.ref.s :=
  h.period_eq.symm ▸ h.framed.aligned

lemma rates : s.rates.Valid φ.θ.a := h.aligned.valid

lemma weights : s.rates.Weights := h.rates.weights

lemma ok (t) : (s.ref.s t).OK := (h.aligned.good t).ok

lemma periodic : Function.Periodic s.site.i (tx (S).P 0) :=
  h.aligned.periodic_g

lemma source_per (x : V 4) (k : ℤ) :
    x + tick S k ∈ source S ↔ x ∈ source S := by
  simp only [source, mem_ofPred_eq, tick, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  rw [← zsmul_eq_mul, h.per_red.zsmul k]

lemma slot_per (t) (k : ℤ) : s.ref.s (t + k * (S).P) = s.ref.s t := by
  rw [← zsmul_eq_mul, h.aligned.periodic.zsmul k]

lemma coord_per (x) (k : ℤ) :
    s.view.coord (x + tick S k) = s.view.coord x := by
  change (s.ref.s _).inv _ = (s.ref.s _).inv _
  rw [sp_add, tick, sp_tx, add_zero, Pi.add_apply, tx_zero, h.slot_per]

lemma coord_cd : ContDiff ℝ ∞ s.view.coord :=
  contDiff_iff_contDiffAt.mpr fun _ => Slot.cd_inv
    (h.slots.comp (contDiff_apply ℝ ℝ 0)).contDiffAt contDiff_sp.contDiffAt (h.ok _)

omit h in lemma order_le : (order φ + 10 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma high_i (x) : ContDiffAt ℝ (order φ + 10) s.site.i x :=
  contDiffAt_back order_le (h.high.contDiffAt (place_ne _ _))

lemma regular (hx : x ∈ chamber) : Regular s.site.i x :=
  ⟨(h.high_i x).of_le ((by decide : (2 : ℕ∞ω) ≤ 10).trans le_add_self),
    (open_chamber.eventually_mem hx).mono fun _ hy =>
      h.base.sliced_i (le_trans (le_of_lt hy) (by norm_num))⟩

variable {M : Mold} {u w : ℝ} (b : M.Built s.ref)

include b

lemma in_D (hu : |u| ≤ 2) (hw : |w| ≤ 2)
    (hx : (S).sheet.gap x ≤ 0) (hne : x ∉ source S) :
    x ∈ M.D s.view u w :=
  M.D_subset h.weights (abs_le.mp hu).1 (abs_le.mp hw).1
    (b.covers x hx ((h.coord_zero x).not.mpr hne))

lemma D_per (hx : x ∈ M.D s.view u w) (k : ℤ) :
    x + tick S k ∈ M.D s.view u w := by
  have hp : Function.Periodic M.f (tx (S).P 0) := h.period_eq.symm ▸ b.periodic
  simp only [M.mem_D, View.v, View.ρ, Mold.cap, mem_ofPred_eq] at hx ⊢
  rwa [h.coord_per, per_tick hp k]

lemma D_away (hx : x ∈ M.D s.view u w) : x ∉ source S := by
  rw [← h.coord_zero]
  intro he
  have hn : ‖s.view.coord x‖ ≤ M.rad := by simpa [he] using b.rad_pos.le
  have := ((M.mem_D ..).mp hx).2 hn
  simp [View.v, View.ρ, he] at this

omit b

lemma smooth_gap (hx : (S).sheet.gap x ≤ 0) (hne : x ∉ source S) :
    ContDiffAt ℝ ∞ s.site.i x := by
  obtain ⟨M, b, d⟩ := h.mold
  exact d x (h.in_D b (by norm_num) (by norm_num) hx hne)

lemma tube_props (hx : radius x < 0.001) :
    x ∈ chamber ∧ (S).sheet.gap x < 0 ∧ x ∉ source S := by
  refine ⟨hx.trans (by norm_num),
    sub_neg.mpr (hx.trans ((by norm_num : (0.001 : ℝ) < 0.0995).trans (h.band _ _).1)), ?_⟩
  intro he
  rw [radius, he] at hx
  exact (hx.trans ((by norm_num : (0.001 : ℝ) < 0.0995).trans (h.red_band _).1)).false

lemma smooth_tube (hx : radius x < 0.001) : ContDiffAt ℝ ∞ s.site.i x :=
  h.smooth_gap (h.tube_props hx).2.1.le (h.tube_props hx).2.2

lemma good {j : Node} (v : j.Valid s.site.i) (hr : radius j.event < 0.001) :
    j.Good s.site.i :=
  ⟨v, ((isOpen_lt cont_radius continuous_const).eventually_mem hr).mono fun _ hx =>
    ⟨h.smooth_tube hx, (h.regular (h.tube_props hx).1).sliced⟩⟩

include b in
lemma tube_D (hu : |u| ≤ 2) (hw : |w| ≤ 2) (hx : radius x < 0.001) :
    x ∈ M.D s.view u w :=
  h.in_D b hu hw (h.tube_props hx).2.1.le (h.tube_props hx).2.2

end Crew

section
variable {U : Set (V 4)} {g : Met}

lemma via_causal [Lor.PathCalc] (hx : Via g U z x) (hy : Via g U z y) (ht : x 0 ≤ y 0) :
    (Lor.ofSlice g).Causal univ x y := by
  rw [← at_via hx, ← at_via hy]
  have seg {t} (ht : t ∈ Icc (x 0) (y 0)) :=
    (via_segment hx hy (Icc_subset_uIcc ht)).through.lives
  refine .of_deriv ht (fun t ht => (seg ht).base_deriv.differentiableAt)
    (mapsTo_univ _ _) (fun t hu => ?_)
  have r : Lives g z.t z.phase t := seg hu
  rw [show deriv (atTime g z) t = _ from r.base_deriv.deriv]
  exact tang_causal r.finish.1.sliced r.finish.2

end

namespace Nav

section
variable {s : Shell} (h : Nav φ R s z)
include h

lemma misses_via (hx : Via s.i chamber z x) :
    x ∉ source s :=
  h.misses (h.via_iff.mp hx).1

lemma past_via {t} (ht : t ≤ z.t) : Via s.i chamber z (atTime s.i z t) :=
  have hx := via_at (h.vi.past ht)
  h.chamber_iff.mpr ⟨hx, (h.gap_small (h.gap_past hx ht).le).trans (by norm_num)⟩

end

variable (h : Nav φ R s.site.shell z) (c : Crew φ R s)
include h c

lemma past_smooth (hx : Via (S).i chamber z x) (ht : x 0 ≤ z.t) :
    ContDiffAt ℝ ∞ s.site.i x :=
  c.smooth_gap (h.gap_past (h.chamber_iff.mp hx).1 ht).le (h.misses_via hx)

variable {M : Mold} (b : M.Built s.ref) {u w : ℝ}
include b

lemma past_D (hu : |u| ≤ 2) (hw : |w| ≤ 2) (hx : Via (S).i chamber z x) (ht : x 0 ≤ z.t) :
    x ∈ M.D s.view u w :=
  c.in_D b hu hw (h.gap_past (h.chamber_iff.mp hx).1 ht).le (h.misses_via hx)

lemma segment_D [MoldAPI] [Lor.PathCalc] (hu : |u| ≤ 2) (hw : |w| ≤ 2)
    (hx : Via (S).i chamber z x) (hd : x ∈ M.D s.view u w)
    {t} (ht : t ∈ uIcc z.t (x 0)) :
    atTime (S).i z t ∈ M.D s.view u w := by
  have hy := via_at (z := z) (hx.through.sub ht)
  by_cases le : t ≤ z.t
  · exact h.past_D c b hu hw hy le
  exact b.past_D hu hw (via_causal hy hx ((le_max_iff.mp ht.2).resolve_left le)) hd

end Nav

abbrev address (s : Show θ) := token s.site.i s.rates s.ref.s

/-! ### Smoothness of limiting addresses -/

section
variable {a : ℕ} (r : Rates) (σ : ℝ → Slot a) (t : ℝ) (e : Phase) (h : (σ t).OK)
include h

private lemma cd_comoving : ContDiffAt ℝ ∞ (comoving r σ t) e :=
  let d := Slot.cd_inv contDiffAt_const (x := Prod.fst) (z := e) contDiffAt_fst h
  (contDiffAt_const.mul d).prodMk (contDiffAt_const.mul
    ((Slot.cd_DX contDiffAt_const d).matrix_transpose.matrix_mulVec contDiffAt_snd))

private lemma ofComoving_comoving :
    ofComoving r σ t (comoving r σ t e) = e := by
  have d (η : Phase) : r.dilPhase t (r.dilPhase (-t) η) = η := by
    simp only [Rates.dilPhase, ← mul_assoc, ← r.dil_add,
      ← mul_inv, add_neg_cancel, r.dil_zero, inv_one, one_mul, Prod.mk.eta]
  rw [ofComoving, comoving, d]
  simp only [Slot.push, Slot.back, h.X_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (h.unit_DX _), Matrix.transpose_one, Matrix.one_mulVec,
    Prod.mk.eta]

end

namespace Crew

variable (c : Crew φ R s) (n : Nav φ R s.site.shell z)
include c n

lemma cd_past {t} (ht : t ≤ z.t) :
    ContDiffAt ℝ ∞ (fun w : Sky => ray s.site.i w.t w.phase t) z := by
  have l := (n.past_via ht).through.lives
  exact (l.cd (by decide) (by decide) (fun u hu =>
    let le := (uIcc_of_ge ht ▸ hu).2
    n.past_smooth c (n.past_via le) le)).comp z
      (f := fun w : Sky => (w.t, w.phase, t))
      (cd_z.fst.contDiffAt.prodMk (cd_z.snd.contDiffAt.prodMk contDiffAt_const))

lemma cd_address : ContDiffAt ℝ ∞ (address s) z := by
  refine contDiffAt_infty.mpr fun k => ?_
  have m := c.compass.mark n
  let invMove (p : ℝ × Phase) :=
    Frame.label s.site.i s.rates s.ref.s p.1 (ofComoving s.rates s.ref.s p.1 p.2)
  let F (w : Sky) t := comoving s.rates s.ref.s t (ray s.site.i w.t w.phase t)
  have ex : ∀ᶠ t in atBot,
      ContDiffAt ℝ k (fun p => invMove p - p.2) (t, F z t) := by
    rw [eventually_iff_near]
    intro t ht
    have ht' : Near (𝓝 (address s z)) (F z t) := m.label.tendsto.comp ht.tendsto
    exact ((c.glides m.label.pos m.angle_ne ht ht').label_est k).cd
  obtain ⟨t, d, ht⟩ := (ex.and (eventually_le_atBot z.t)).exists
  have d' : ContDiffAt ℝ k invMove (t, F z t) := by
    simpa only [sub_add_cancel] using d.add contDiffAt_snd
  have dF : ContDiffAt ℝ ∞ (fun w => F w t) z :=
    (cd_comoving _ _ _ _ (c.ok _)).comp z (c.cd_past n ht)
  apply (d'.comp z (contDiffAt_const.prodMk (contDiffAt_infty.mp dF k))).congr_of_eventuallyEq
  have hz := cd_z.continuous.continuousAt (x := z)
  filter_upwards [hz.eventually (c.compass.zoom.labelFacts m.label).eventually_hasLabel,
    (hz.fst.prodMk (hz.snd.prodMk continuousAt_const)).eventually
      (n.past_via ht).through.lives.eventually] with w hw hl
  dsimp [Function.comp, invMove, F]
  rw [ofComoving_comoving _ _ _ _ (c.ok _)]
  exact ((c.compass.zoom.labelFacts hw.spec).shift hl).label_eq.symm

end Crew

/-! ### Perturbed coordinate charts

We use a fixed infinitesimal error scale and compare chart jets at
all standard orders. Recall that all jets here include order zero.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Comparison with a fixed chart, on the halo of a point. -/
structure Slip (ε : Hy ℝ) (f : Hy (E → F)) (f₀ : E → F) (x : E) : Prop where
  small : ε ≺ 1
  chart : Switch ∞ f₀ x
  err {u : Hy E} (hu : Near (𝓝 x) u) : AllJetAt .base ε (f - f₀) u

omit [NormedSpace ℝ E] in
lemma germ_of_near {u : Hy E} {x : E} (hu : Near (𝓝 x) u) (P : Hy (E → Prop))
    (h : ∀ v : Hy E, Near (𝓝 x) v → Ev (P v)) : Ev (∀ᶠ w in 𝓝 u, P w) := by
  obtain ⟨A, hA, B, hB, e⟩ := mem_prod_iff.mp ((eventually_prod_near P).mpr h)
  filter_upwards [hA, hu.eventually (eventually_eventually_nhds.mpr hB)] with i a b
  exact b.mono fun w hw => @e (i,w) ⟨a, hw⟩

namespace Slip

variable {ε : Hy ℝ} {f : Hy (E → F)} {f₀ : E → F} {x : E} (h : Slip ε f f₀ x)
include h

lemma tends : TendsCAt ∞ uf @f f₀ x := by
  have z : TendsCAt ∞ uf (fun _ => f - f₀) 0 x := by
    refine .infty fun n => .of_near_jet contDiffAt_const fun u hu =>
      ⟨(h.err hu n).cd, fun k _ => ?_⟩
    rw [iteratedFDeriv_zero, Pi.zero_apply, near_nhds_iff]
    simp only [dist_zero_right]
    exact (Budget.bound_base.mp ((h.err hu k).iter (.of_forall le_rfl))).trans_strict h.small
  simpa only [Pi.sub_apply, Pi.zero_apply, zero_add, sub_add_cancel] using z.add h.chart.cd.tendsCAt

lemma near {u : Hy E} (hu : Near (𝓝 x) u) : Near (𝓝 (f₀ x)) (f u) :=
  h.tends.near hu

lemma jets {u : Hy E} (hu : Near (𝓝 x) u) : AllJetAt .base 1 f u :=
  fun _ => Koba.jet_of_tends (h.tends.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hu

variable [FiniteDimensional ℝ E]

lemma invertible : (fderiv ℝ f₀ x).IsInvertible :=
  ⟨(LinearEquiv.ofBijective _ h.chart.full).toContinuousLinearEquiv, rfl⟩

lemma injective {u v : Hy E} (hu : Near (𝓝 x) u) (hv : Near (𝓝 x) v) :
    Ev (f u = f v → u = v) := by
  obtain ⟨D, d, e⟩ := h.tends.eventually_injOn (by decide) h.invertible
  filter_upwards [hu.mem d, hv.mem d, e] with _ a b i
  exact i a b

lemma onto {P : Hy (F → Prop)} (hp : ∀ u : Hy E, Near (𝓝 x) u → Ev (P (f u)))
    {v : Hy F} (hv : Near (𝓝 (f₀ x)) v) : Ev (P v) := by
  let := FiniteDimensional.complete ℝ E
  apply (eventually_prod_near P).mp _ v hv
  rw [← h.tends.map_eq (by decide) h.invertible, eventually_map]
  exact (eventually_prod_near (P ∘ f)).mpr hp

variable {g : Hy (F → E)} {g₀ : F → E}
  (left : ∀ u : Hy E, Near (𝓝 x) u → Ev (g (f u) = u))
include left

lemma right {v : Hy F} (hv : Near (𝓝 (f₀ x)) v) : Ev (f (g v) = v) :=
  h.onto (P := fun v => f (g v) = v)
    (fun _ hu => (left _ hu).mono fun e => congrArg _ e) hv

lemma inverse (a : ∀ᶠ u in 𝓝 x, g₀ (f₀ u) = u) : Slip ε g g₀ (f₀ x) := by
  let := FiniteDimensional.complete ℝ E
  have t : TendsCAt ∞ uf @g g₀ (f₀ x) :=
    h.tends.inverse (by decide) h.invertible
      ((eventually_prod_near (fun w => g (f w) = w)).mpr left) a
  have d := t.contDiffAt
  refine ⟨h.small, ⟨by decide, d, ?_⟩, ?_⟩
  · have e : (fderiv ℝ g₀ (f₀ x)).comp (fderiv ℝ f₀ x) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp _ (d.differentiableAt (by decide)) h.chart.diff,
        (show g₀ ∘ f₀ =ᶠ[𝓝 x] id from a).fderiv_eq, fderiv_id]
    apply (h.chart.full.of_comp_iff _).mp
    rw [← ContinuousLinearMap.coe_comp, e]
    exact Function.bijective_id
  intro v hv
  have u : Near (𝓝 x) (g v) := a.self_of_nhds ▸ t.near hv
  have j : AllJetAt .base 1 g v := fun _ =>
    Koba.jet_of_tends (t.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hv
  have m := j.comp_left (h.err u)
  have r := m.comp_sub_of_near (j.comp_left (h.jets u))
    (j.comp_left (.of_near h.chart.cd u))
    d (h.near u) (u.map_nhds h.chart.cd.continuousAt)
  refine r.neg.congr ?_
  refine germ_of_near hv _ (fun w hw => ?_)
  have tw := t.near hw
  rw [a.self_of_nhds] at tw
  filter_upwards [h.right left hw, tw.eventually a] with _ hw' hw''
  simp only [Pi.sub_apply, hw', hw'', neg_sub]

end Slip
end

/-- Far past in a chart, with fixed limiting spatial coordinate. -/
structure Deep (a : V 3) (y : Hy (V 4)) : Prop where
  time : Near atBot (y 0)
  space : Near (𝓝 a) (sp y)

def offset (t : ℝ) (f : V 4 → V 4) (y : V 4) : V 4 :=
  f (tx t 0 + y) - tx t 0

structure Drift (m : ℝ → ℝ) (f f₀ : V 4 → V 4) (a : V 3) : Prop where
  slip {t : Hy ℝ} : Near atBot t → Slip (m t) (offset t f) f₀ (tx 0 a)
  time (y : V 4) : f y 0 = y 0
  static (t) : offset t f₀ = f₀
  time₀ (y : V 4) : f₀ y 0 = y 0

section
variable {a b : V 3} {xs ys zs : Hy (V 4)} {t : Hy ℝ}

lemma Deep.near (h : Deep a ys) : Near (𝓝 (tx 0 a)) (ys - tx (ys 0) 0) := by
  have hz := h.space.map_nhds (continuous_const.tx continuous_id').continuousAt (f := tx 0)
  refine hz.congr (.of_forall ?_)
  exact (eq_sub_iff_add_eq.mpr (by rw [← tx_add, zero_add, add_zero, tx_sp]))

lemma deep (ht : Near atBot t) (hy : Near (𝓝 (tx 0 a)) ys) :
    Deep a (tx t 0 + ys) := by
  constructor
  · exact ht.tendsto.atBot_add (hy.apply 0).tendsto
  · simpa only [sp_add, sp_tx, zero_add] using hy.map_nhds continuous_sp.continuousAt

namespace Drift

variable {m : ℝ → ℝ} {f f₀ : V 4 → V 4} (d : Drift m f f₀ a)
include d

lemma tx_eq : tx 0 (sp (f₀ (tx 0 a))) = f₀ (tx 0 a) := by
  simpa only [d.time₀, tx_zero] using tx_sp (f₀ (tx 0 a))

lemma deep (hy : Deep a ys) : Deep (sp (f₀ (tx 0 a))) (f ys) := by
  have h := (d.slip hy.time).near hy.near
  simp only [offset, add_sub_cancel] at h
  exact ⟨by simpa only [d.time] using hy.time,
    by simpa only [sp_sub, sp_tx, sub_zero] using h.map_nhds continuous_sp.continuousAt⟩

lemma inj (hx : Deep a xs) (hy : Deep a ys) (he : Ev (f xs = f ys)) :
    Ev (xs = ys) := by
  have ht : Ev (xs 0 = ys 0) :=
    he.mono fun e => by rw [← d.time xs, e, d.time]
  have hn : Near (𝓝 (tx 0 a)) (ys - tx (xs 0) 0) :=
    hy.near.congr (ht.mono fun e => by rw [e])
  filter_upwards [(d.slip hx.time).injective hx.near hn, he] with _ h e
  simpa only [offset, add_sub_cancel, e, sub_left_inj, true_implies] using h

omit d in
private lemma deep_near_neg (hy : Deep a ys) : Near (𝓝 (tx 0 a)) (-tx (ys 0) 0 + ys) := by
  simpa only [sub_eq_neg_add] using hy.near

lemma err (hy : Deep a ys) : AllJetAt .base (m (ys 0)) (f - f₀) ys := by
  have h := AllJetAt.comp_add_left _ ((d.slip hy.time).err (deep_near_neg hy))
  refine h.congr (.of_forall (.of_forall fun w => ?_))
  dsimp only [Pi.sub_apply]
  conv_rhs => rw [← d.static (ys 0)]
  simp only [offset, add_neg_cancel_left, sub_sub_sub_cancel_right]

lemma sp_jets (hy : Deep a ys) : AllJetAt .base 1 (sp ∘ f) ys := by
  have h := AllJetAt.comp_add_left _ ((d.slip hy.time).jets (deep_near_neg hy))
  have hs := (h.map (txCLE 3).symm.toContinuousLinearMap).snd
  change AllJetAt _ _ (fun y => sp (offset _ f (_ + y))) _ at hs
  simpa only [offset, add_neg_cancel_left, sp_sub, sp_tx, sub_zero, Function.comp_def] using hs

lemma fderiv_near (hy : Deep a ys) :
    Near (𝓝 (fderiv ℝ f₀ (tx 0 a))) (fderiv ℝ f ys) := by
  refine (((d.slip hy.time).tends.fderiv_right (m := 0) (by decide)).near hy.near).congr
    (.of_forall ?_)
  intro i
  unfold offset
  rw [fderiv_sub_const, fderiv_comp_add_left, add_sub_cancel]

lemma onto {P : Hy (V 4 → Prop)} (hp : ∀ y : Hy (V 4), Deep a y → Ev (P (f y)))
    (hz : Deep (sp (f₀ (tx 0 a))) zs) : Ev (P zs) := by
  have hv := hz.near
  rw [d.tx_eq] at hv
  have := (d.slip hz.time).onto (P := fun z => P (tx (zs 0) 0 + z))
    (fun y hy => by
      simp only [offset, add_sub_cancel]
      exact hp _ (Ray.deep hz.time hy)) hv
  simpa only [add_sub_cancel] using this

lemma inverse {g g₀ : V 4 → V 4}
    (left : ∀ y : Hy (V 4), Deep a y → Ev (g (f y) = y))
    (left₀ : ∀ᶠ y in 𝓝 (tx 0 a), g₀ (f₀ y) = y)
    (time : ∀ z, g z 0 = z 0) (static : ∀ t, offset t g₀ = g₀)
    (time₀ : ∀ z, g₀ z 0 = z 0) :
    Drift m g g₀ (sp (f₀ (tx 0 a))) := by
  refine ⟨fun {t} ht => ?_, time, static, time₀⟩
  rw [d.tx_eq]
  refine (d.slip ht).inverse (fun v hv => ?_) left₀
  filter_upwards [left _ (Ray.deep ht hv)] with _ e
  simp only [offset, add_sub_cancel, e, add_sub_cancel_left]

end Drift
end

abbrev Label.flat (l : Ray.Label) : V 3 := tx l.1 l.2

@[simp] lemma Label.unpack_add (t) (y) :
    Label.unpack (tx t 0 + y) = Label.unpack y := by
  simp only [Label.unpack, sp_add, sp_tx, zero_add]

section
variable (s : Show θ) (A : Ray.Label → Sky)

abbrev pageSpot := index s.site.i s.rates s.ref.s A

def arrival (y : V 4) : V 4 :=
  unwind s.toTake (atTime s.site.i (A (Label.unpack y)) (y 0))

def arrival₀ (y : V 4) : V 4 :=
  tx (y 0) (pageSpot s A (Label.unpack y))

@[simp] lemma arrival_time (y : V 4) : arrival s A y 0 = y 0 := rfl

def pace (t : ℝ) := s.rates.d 0 t ^ (0.4 * θ.α)

lemma pace_eq (t) : pace s t = Real.exp (t * s.rates.gain θ.a) := by
  rw [pace, Rates.d_eq, ← Real.exp_mul]
  congr 1
  rw [Rates.gain]
  change _ = _ * (_ * θ.α * _)
  ring

lemma pace_add (t u) : pace s (t + u) = pace s t * pace s u := by
  simp only [pace_eq, add_mul, Real.exp_add]

lemma pace_shift {u : Hy ℝ} (hu : Near (𝓝 0) u) (t : Hy ℝ) :
    pace s (t + u) ≲ pace s t := by
  have : ContinuousAt (pace s) 0 := by
    simp_rw [show pace s = _ from funext (pace_eq s)]
    exact (continuousAt_id.mul continuousAt_const).rexp
  have e : pace s u ≲ 1 := by
    obtain ⟨C, _, h⟩ := (hu.map_nhds this).bounded
    exact bound_one_iff.mpr ⟨C, h.mono fun a => a.le⟩
  simpa only [mul_one, ← pace_add] using (Ultra.Bound.refl (pace s t)).mul e

lemma sp_unwind (x) :
    sp (unwind s.toTake x) = s.rates.dil (-x 0) * s.view.coord x := by
  funext i
  simp only [sp, unwind, Function.comp_apply, Rates.unroll_apply, Frame.unchart_zero,
    zero_sub]
  change _ * tx _ _ i.succ = _
  rw [tx_succ]
  rfl

lemma sp_unwind_ray (t : ℝ) (e : Phase) :
    sp (unwind s.toTake (tx t e.1)) = (comoving s.rates s.ref.s t e).1 := by
  rw [sp_unwind, tx_zero]
  change _ * (s.ref.s (tx t e.1 0)).inv _ = _
  rw [tx_zero, sp_tx]
  rfl

end

namespace Crew

variable (c : Crew φ R s)
include c

lemma pace_small {t : Hy ℝ} (ht : Near atBot t) : pace s t ≺ 1 := by
  have hp : 0 < s.rates.gain φ.θ.a :=
    mul_pos (mul_pos (by norm_num) (common_pos _)) c.rates.κ_pos
  simp_rw [← near_zero_iff, pace_eq]
  exact Real.tendsto_exp_atBot.comp (ht.tendsto.atBot_mul_const hp)

/-- Exact position formula using the propagated label. -/
lemma sp_arrival (A : Ray.Label → Sky) (y : V 4) (n : Nav φ R S (A (Label.unpack y)))
    (le : y 0 ≤ (A (Label.unpack y)).t) :
    sp (arrival s A y) = (comoving s.rates s.ref.s (y 0) (ofLabel s.site.i s.rates s.ref.s
      (y 0) (address s (A (Label.unpack y))))).1 := by
  have q := c.compass.zoom
  have e := (q.labelFacts (c.compass.mark n).label).shift (n.past_via le).through.lives
  rw [at_time] at e
  rw [show ofLabel _ _ _ _ _ = _ from (q.labelFacts e).ofLabel_eq]
  exact sp_unwind_ray ..

variable {A : Ray.Label → Sky} {l : Ray.Label} (h : Spray φ R s.site.shell A l)
include h

lemma spot : Switch ∞ (pageSpot s A) l :=
  ⟨by decide, ((c.cd_address h.toNav).comp l h.nozzle.cd).fst,
    ((c.compass.mark h.toNav).switch h.nozzle).full⟩

lemma straight : Switch ∞ (arrival₀ s A) (l.pack 0) := by
  have d := c.spot h
  rw [← Label.unpack_pack l 0] at d
  apply Switch.make rfl (by decide)
    ((contDiff_apply ℝ ℝ 0).contDiffAt.tx (d.cd.comp _ Label.cd_unpack.contDiffAt))
  intro v e
  have t := HasTan.id (l.pack 0) v
  have u : HasTan _ _ Label.unpack (Label.unpack v) :=
    (t.sp.eval 0).prod t.sp.sp
  have ez := (((t.eval 0).tx (u.comp (HasTan.of_diff d.diff))).eq).symm.trans e
  have a : v 0 = 0 := congrFun ez 0
  have b : Label.unpack v = 0 := d.full.injective (by
    rw [map_zero]
    simpa only [sp_tx, sp_zero] using congrArg sp ez)
  rw [← Label.pack_unpack v, a, b]
  simp [Label.pack]

lemma drift : Drift (pace s) (arrival s A) (arrival₀ s A) l.flat := by
  refine ⟨fun {t} ht => ⟨c.pace_small ht, c.straight h, ?_⟩, arrival_time _ _, ?_, fun _ => rfl⟩
  · intro y hy
    -- On the slot of a deep shot, compare positions by the tail estimate.
    let q := address s ∘ A ∘ Label.unpack
    have dq : ContDiffAt ℝ ∞ q (l.pack 0) :=
      ((Label.unpack_pack l 0).symm ▸ (c.cd_address h.toNav).comp l h.nozzle.cd).comp _
        Label.cd_unpack.contDiffAt
    have hq : Near (𝓝 (address s (A l))) (q y) := by
      have hy' : Near (𝓝 (l.pack 0)) y := hy
      simpa only [q, Function.comp_apply, Label.unpack_pack] using hy'.map_nhds dq.continuousAt
    have m := c.compass.mark h.toNav
    have hh := c.glides m.label.pos m.angle_ne (Ray.deep ht hy).time hq
    -- Pull back by time and label, including all jets.
    let F (p : ℝ × Phase) :=
      (comoving s.rates s.ref.s p.1 (ofLabel s.site.i s.rates s.ref.s p.1 p.2) - p.2).1
    have j : AllJetAt .base (pace s t) (fun p : ℝ × Phase => F ((t,0) + p)) (y 0, q y) := by
      refine .comp_add_left _ ?_
      simp only [Prod.mk_add_mk, zero_add]
      refine hh.back_est.fst.mono (Budget.bound_base.mpr ?_)
      simp only [Pi.add_apply, tx_zero, ← pace_eq]
      exact pace_shift s (by simpa only [tx_zero] using hy.apply 0) t
    have jc := (AllJetAt.of_near
      ((contDiff_apply ℝ ℝ 0).contDiffAt.prodMk dq) hy).comp_left j
    apply ((AllJetAt.zero.prodMk jc).map (txCLE 3).toContinuousLinearMap).congr
    refine germ_of_near hy _ (fun w hw => ?_)
    have hl : Near (𝓝 l) (Label.unpack w) := by
      rw [← Label.unpack_pack l 0]
      exact hw.map_nhds (Label.cd_unpack (m := ∞)).continuous.continuousAt
    have ha := hl.map_nhds h.nozzle.cd.continuousAt
    have le := (Ray.deep ht hw).time
    obtain ⟨r, hr⟩ := exists_lt (A l).t
    filter_upwards [hl.eventually h.near, le.eventually (eventually_le_atBot r),
      (ha.fst.apply 0).eventually (le_mem_nhds hr)] with i p h₁ h₂
    have n : Nav φ R S (A (Label.unpack (tx t 0 + w))) := by
      rw [Label.unpack_add]
      exact p.toNav
    have e := c.sp_arrival A (tx t 0 + w) n (by rw [Label.unpack_add]; exact h₁.trans h₂)
    rw [Label.unpack_add] at e
    change (_ - tx t 0) - tx _ _ = tx 0 (F ((t, 0) + (w 0, q w)))
    rw [← tx_sp (arrival s A _), arrival_time, e, ← tx_sub, ← tx_sub,
      Pi.add_apply, tx_zero, add_sub_cancel_left, sub_self, sub_zero, Prod.mk_add_mk, zero_add]
    rfl
  · intro t
    funext y
    rw [offset, arrival₀, arrival₀, Label.unpack_add, ← tx_sub, sub_zero, Pi.add_apply,
      tx_zero, add_sub_cancel_left]

end Crew

/-! ### Wakes

In deep readings, aligned coordinates go to zero. Conversely,
closeness in these coordinates is equivalent to closeness to
the source. We record also the approach of bounded comoving
regions tangentially to the characteristic hyperplane.
-/

def delta (s : Shell) (x : V 4) : V 3 :=
  sp x - (s.red (x 0)).1

def tilt (s : Shell) (x : V 4) : ℝ :=
  (s.red (x 0)).2 ⬝ᵥ delta s x

namespace Atlas
open SmoothBranching.Ultra.Extensions

variable {s : Shell} (h : Atlas φ R s)
include h

lemma stamp_near (t : Hy ℝ) :
    ∃ k : Hy ℤ, ∃ r : ℝ, Near (𝓝 r) (t + k * s.P) := by
  let e (u : ℝ) := existsUnique_add_zsmul_mem_Ico h.period u 0
  let k : Hy ℤ := fun [_] => (e t).exists.choose
  have hk : Ev (t + k * s.P ∈ Icc 0 s.P) := .of_forall
    (by intro i; simpa [k] using Ico_subset_Icc_self ((e t).exists.choose_spec))
  obtain ⟨r, -, hr⟩ := isCompact_Icc.exists_near hk
  exact ⟨k, r, hr⟩

lemma red_per (t) (k : ℤ) : s.red (t + k * s.P) = s.red t := by
  rw [← zsmul_eq_mul, h.per_red.zsmul k]

lemma delta_per (x) (k : ℤ) : delta s (x + tick s k) = delta s x := by
  simp only [delta, tick, Pi.add_apply, sp_add, tx_zero, sp_tx, add_zero, h.red_per]

lemma tilt_per (x) (k : ℤ) : tilt s (x + tick s k) = tilt s x := by
  rw [tilt, h.delta_per, tick, Pi.add_apply, tx_zero, h.red_per, tilt]

lemma delta_cont : Continuous (delta s) :=
  continuous_sp.sub ((h.cont_red.comp (continuous_apply 0)).fst)

lemma near_source (u : Hy (V 4)) (hu : Near (𝓝 0) (delta s u)) :
    ∃ k : Hy ℤ, ∃ x ∈ source s, Near (𝓝 x) (u + tick s k) := by
  obtain ⟨k, t, ht⟩ := h.stamp_near (u 0)
  have hr := (ht.map_nhds h.cont_red.continuousAt).fst
  have hs := hu.add hr
  simp only [delta, h.red_per, zero_add, sub_add_cancel] at hs
  refine ⟨k, tx t (s.red t).1, by simp [source], ?_⟩
  apply ((ht.prodMk hs).map_nhds (continuous_fst.tx continuous_snd).continuousAt).congr
  exact .of_forall (by
    intro i
    rw [← tx_sp (u + _), tick, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero])

end Atlas

private def bias (s : Show θ) (b : ℝ) (x : V 4) :=
  (s.view.v x + b * s.view.ρ x - (s.ref.s (x 0)).normal 0 ⬝ᵥ sp x) /
    rad ((s.ref.s (x 0)).normal 0)

namespace Crew

variable (c : Crew φ R s) {u : Hy (V 4)}
include c

lemma v_zero {x} (hx : x ∈ source S) : s.view.v x = 0 := by
  simp [View.v, (c.coord_zero _).mpr hx]

lemma rho_zero {x} (hx : x ∈ source S) : s.view.ρ x = 0 := by
  simp [View.ρ, (c.coord_zero _).mpr hx]

lemma coord_near : Near (𝓝 0) (s.view.coord u) ↔ Near (𝓝 0) (delta S u) := by
  constructor
  · intro hu
    obtain ⟨k, t, ht⟩ := c.stamp_near (u 0)
    have hc : Continuous (fun p : ℝ × V 3 => (s.ref.s p.1).X p.2) :=
      continuous_iff_continuousAt.mpr fun _ =>
        (Slot.cd_X ((c.slots.comp contDiff_fst).contDiffAt) contDiffAt_snd).continuousAt
    have he := ((ht.prodMk hu).map_nhds hc.continuousAt).sub
      (ht.map_nhds c.cont_red.continuousAt).fst
    have hy : (s.ref.s t).X 0 = ((S).red t).1 := congrArg Prod.fst (c.red t)
    simp only [hy, sub_self, c.slot_per, c.red_per] at he
    exact he.congr (.of_forall (congrArg₂ _ ((c.ok _).X_inv _) rfl))
  · intro hu
    obtain ⟨k, _, hx, he⟩ := c.near_source u hu
    simpa only [(c.coord_zero _).mpr hx, c.coord_per] using
      he.map_nhds c.coord_cd.continuous.continuousAt

private lemma rn (t) : 0 < rad ((s.ref.s t).normal 0) :=
  rad_pos_iff.mpr ((c.ok t).normal_ne _)

private lemma db (b x) : ContDiffAt ℝ 1 (bias s b) x := by
  have hc := (c.coord_cd.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).contDiffAt (x := x)
  have hn : ContDiffAt ℝ 1 (fun x : V 4 => (s.ref.s (x 0)).normal 0) x :=
    Slot.cd_normal ((c.slots.comp (contDiff_apply ℝ ℝ 0)).of_le (by decide)).contDiffAt
      contDiffAt_const (c.ok _)
  exact (((((contDiff_apply ℝ ℝ 0).contDiffAt).comp x hc).add
    (contDiffAt_const.mul (c.weights.contDiff_rho.contDiffAt.comp x
      (contDiff_sp.contDiffAt.comp x hc)))).sub
    (hn.dotProduct contDiff_sp.contDiffAt)).div
      ((contDiffAt_rad ((c.ok _).normal_ne _)).comp (g := rad) x hn) (c.rn _).ne'

private lemma db_sp (b) (t) (x) :
    fderiv ℝ (bias s b) (tx t ((S).red t).1) (tx 0 x) = 0 := by
  let k := s.ref.s t
  rw [← c.red]
  obtain ⟨v, rfl⟩ : ∃ v, k.DX 0 *ᵥ v = x :=
    ⟨(k.DX 0)⁻¹ *ᵥ x, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((c.ok t).unit_DX _),
        Matrix.one_mulVec]⟩
  have ha : HasTan 0 v k.X (k.DX 0 *ᵥ v) := by
    rw [Slot.DX, jacmat_mulVec]
    exact .of_diff (k.diff_X _)
  change fderiv ℝ _ (tx t (k.X 0)) _ = 0
  rw [← (((HasTan.const 0 v t).tx ha).comp
    (.of_diff ((c.db b _).differentiableAt one_ne_zero))).eq]
  have e : (fun y => bias s b (tx t (k.X y))) =
      fun y => (y 0 + b * s.rates.rho (sp y) - k.normal 0 ⬝ᵥ k.X y) / rad (k.normal 0) := by
    funext y
    have e : s.view.coord (tx t (k.X y)) = y := by
      change (s.ref.s _).inv _ = _
      rw [tx_zero, sp_tx]
      exact (c.ok t).inv_X y
    rw [bias, View.v, View.ρ, e, sp_tx]
    rfl
  have i := HasTan.id 0 v
  have r : HasTan (sp (0 : V 3)) (sp v) s.rates.rho 0 := by
    rw [sp_zero]
    refine ⟨c.weights.differentiable_rho _, ?_⟩
    rw [c.weights.hasFDerivAt_rho_zero.fderiv]
    rfl
  rw [e, ((((i.eval 0).add ((HasTan.const _ _ b).mul (i.sp.comp r))).sub
    ((HasTan.const _ _ (k.normal 0)).dot ha)).div_const _).eq]
  have hx := (c.ok t).normal_dot 0 v
  rw [sp_zero] at hx
  simp [hx, k]

private lemma bias_delta (b x) :
    let t := x 0
    bias s b x - bias s b (tx t ((S).red t).1) =
      (s.view.v x + b * s.view.ρ x) / rad ((s.ref.s t).normal 0) - tilt S x := by
  dsimp only
  have hx : tx (x 0) ((S).red (x 0)).1 ∈ source S := by simp [source]
  have he : ((S).red (x 0)).2 = dir ((s.ref.s (x 0)).normal 0) :=
    congrArg Prod.snd (c.red _).symm
  rw [bias, bias, tx_zero, sp_tx, c.rho_zero hx, c.v_zero hx, tilt, delta, he,
    dir, smul_dotProduct, smul_eq_mul, dotProduct_sub]
  ring

private lemma bias_near {x : V 4} (hx : x ∈ source S) (hu : Near (𝓝 x) u)
    (b : ℝ) {e : ℝ} (he : 0 < e) :
    Ev (|(s.view.v u + b * s.view.ρ u) / rad ((s.ref.s (u 0)).normal 0) - tilt S u|
      ≤ e * ‖delta S u‖) := by
  let w : Hy (V 4) := tx (u 0) ((S).red (u 0)).1
  have f : Continuous (fun t => tx t ((S).red t).1) := continuous_id.tx c.cont_red.fst
  have hw := (hu.apply 0).map_nhds f.continuousAt
  have ee : tx (x 0) ((S).red (x 0)).1 = x := by rw [← hx, tx_sp]
  rw [ee] at hw
  filter_upwards [(hu.prodMk hw).eventually
    (((c.db b x).hasStrictFDerivAt one_ne_zero).isLittleO.bound he)] with i hi
  have d : fderiv ℝ (bias s b) x (tx 0 (delta S u)) = 0 :=
    ee ▸ c.db_sp _ _ _
  have a : u - w = tx 0 (delta S u) := by
    nth_rw 1 [← tx_sp u]
    rw [← tx_sub, sub_self, delta]
  change ‖bias s b u - bias s b _ - fderiv ℝ _ x (u - w)‖ ≤ e * ‖u - w‖ at hi
  rwa [a, c.bias_delta, d, sub_zero, Real.norm_eq_abs, norm_tx, norm_zero,
    max_eq_right (norm_nonneg _)] at hi

/-- Aligned longitudinal bound implies tangential approach to the red ray. -/
lemma tilt_small (hu : Near (𝓝 0) (s.view.coord u)) {b : ℝ}
    (hb : Ev (|s.view.v u| ≤ b * s.view.ρ u))
    {e : ℝ} (he : 0 < e) :
    Ev (|tilt S u| ≤ e * ‖delta S u‖) := by
  obtain ⟨k, x, hx, hn⟩ := c.near_source u (c.coord_near.mp hu)
  let v : Hy (V 4) := u + tick S k
  have ha : Ev (|s.view.v v| ≤ b * s.view.ρ v) := by
    simpa only [v, View.v, View.ρ, c.coord_per]
  suffices Ev (|tilt S v| ≤ e * ‖delta S v‖) by
    simpa only [v, c.delta_per, c.tilt_per]
  filter_upwards [ha, c.bias_near hx hn b he, c.bias_near hx hn (-b) he] with i hi hm hp
  have r := (c.rn (v 0)).le
  have lo := div_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hi).1) r
  have h' : s.view.v v + -b * s.view.ρ v ≤ 0 := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonpos.mpr (abs_le.mp hi).2
  have up := div_nonpos_of_nonpos_of_nonneg h' r
  have bounds {x y z t : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0)
      (a : |x - z| ≤ t) (b : |y - z| ≤ t) : |z| ≤ t :=
    abs_le.mpr ⟨by linarith only [hx, (abs_le.mp a).2], by linarith only [hy, (abs_le.mp b).1]⟩
  exact bounds lo up hm hp

end Crew

lemma tx_unwind (s : Show θ) (x) :
    unwind s.toTake x = tx (x 0) (s.rates.dil (-x 0) * s.view.coord x) := by
  rw [← sp_unwind]
  exact (tx_sp _).symm

lemma coord_unwind (s : Show θ) (x) :
    s.view.coord x = s.rates.dil (x 0) * sp (unwind s.toTake x) := by
  rw [sp_unwind, ← mul_assoc, ← s.rates.dil_add, add_neg_cancel, s.rates.dil_zero, one_mul]

namespace Crew

variable (c : Crew φ R s)
include c

lemma rewind_unwind (x) : rewind s.toTake (unwind s.toTake x) = x := by
  rw [rewind, unwind, Function.comp_apply, Function.comp_apply, Rates.roll_unroll]
  exact Frame.chart_unchart (c.ok _)

lemma unwind_rewind (x) : unwind s.toTake (rewind s.toTake x) = x := by
  rw [rewind, unwind, Function.comp_apply, Function.comp_apply,
    Frame.unchart_chart, Rates.unroll_roll]
  exact c.ok _

lemma cd_rewind : ContDiff ℝ ∞ (rewind s.toTake) :=
  (contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_chart c.slots.contDiffAt).comp
    (s.rates.contDiff_roll 0)

lemma d_small {t : Hy ℝ} : s.rates.d 0 t ≺ 1 ↔ Near atBot t := by
  rw [← near_zero_iff]
  simp only [Rates.d_eq, sub_zero]
  exact Real.tendsto_exp_comp_nhds_zero.trans (tendsto_mul_const_atBot_of_pos c.rates.κ_pos)

lemma dil_small {t : Hy ℝ} (ht : Near atBot t) : Near (𝓝 0) (s.rates.dil t) :=
  near_pi.mpr fun i =>
    Real.tendsto_exp_atBot.comp (ht.tendsto.atBot_mul_const (c.rates.speed_pos i))

lemma unwrap (x) :
    let z := sp (unwind s.toTake x)
    let d := s.rates.d 0 (x 0)
    s.view.v x = d * z 0 ∧ s.view.ρ x = d * s.rates.rho (sp z) := by
  intro z d
  constructor
  · rw [View.v, coord_unwind]
    unfold d
    rw [Rates.d_eq, sub_zero]
    rfl
  · have e : s.rates.dil (x 0) = s.rates.scale d := by
      rw [show d = _ from s.rates.d_eq (0 : ℝ) (x 0), sub_zero, c.weights.scale_exp]
    rw [View.ρ, coord_unwind, e]
    exact c.weights.rho_scale (s.rates.d_pos _ _) _

end Crew

/-- Wake of an incoming family. -/
structure Wake (s : Show θ) (a : V 3) (u : Hy (V 4)) : Prop
    extends Deep a (unwind s.toTake u) where
  angle : sp a ≠ 0

lemma bounded_unit {q : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) q) (ha : a ≠ 0) : q ≐ 1 := by
  obtain ⟨C, _, b⟩ := h.bounded
  refine ⟨bound_one_iff.mpr ⟨C, b.mono fun r => r.le⟩, ?_⟩
  by_contra e
  exact ha (h.unique (near_zero_iff.mpr e))

namespace Wake

variable {u : Hy (V 4)} {a : V 3} (w : Wake s a u) (c : Crew φ R s)
include w c

lemma coord : Near (𝓝 0) (s.view.coord u) := by
  simp_rw [coord_unwind]
  simpa only [zero_mul] using (c.dil_small (t := u 0) w.time).mul w.space

lemma scale : s.view.ρ u ≐ s.rates.d 0 (u 0) := by
  simp_rw [(c.unwrap _).2]
  have e := bounded_unit
    ((w.space.map_nhds continuous_sp.continuousAt).map_nhds
      c.weights.continuous_rho.continuousAt)
    (c.weights.rho_pos w.angle).ne'
  simpa only [mul_one] using (SameOrder.refl (s.rates.d 0 (u 0))).mul e

lemma ratio {b : ℝ} (hb : |a 0| < b * s.rates.rho (sp a)) :
    Ev (|s.view.v u| < b * s.view.ρ u) := by
  filter_upwards [w.space.open (isOpen_lt ((continuous_apply _).abs)
    (continuous_const.mul (c.weights.continuous_rho.comp continuous_sp))) hb] with _ e
  rw [(c.unwrap u).1, (c.unwrap u).2, abs_mul, abs_of_pos (s.rates.d_pos _ _), mul_left_comm b]
  exact mul_lt_mul_of_pos_left e (s.rates.d_pos _ _)

lemma tangent {e : ℝ} (he : 0 < e) :
    Ev (|tilt S u| ≤ e * ‖delta S u‖) := by
  obtain ⟨b, hb⟩ := exists_gt (|a 0| / s.rates.rho (sp a))
  have h := w.ratio c ((div_lt_iff₀ (c.weights.rho_pos w.angle)).mp hb)
  exact c.tilt_small (w.coord c) (h.mono fun hx => hx.le) he

end Wake

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
