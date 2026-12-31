module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RetakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.StabRegRelay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickEst
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Making takes

* `SignalAPI`: linear rate signal and its compatibility with variation
  of both metric and field. We can identify the corresponding derivatives
  of the rate readings using the linear periodic response equation.
  (See Frame Lemma mechanism V.F1, Hc; rate rows for shooting.)
* `TipMakeAPI`: preserving the tip and footprint conditions by openness
  and compactness. Cf. Hc4.
* `RetakeAPI`: reconstruction of slots; both in a near-standard
  regime and in laser arguments. See Hc4, Hf4. The pre-take uses the
  frame continuation (`Frame.PickAPI`), leaving wave slots dummy.
  Lens comparison (tip jets) with the reference, followed by casting,
  gives completion with the full slot law. Estimates also on cubes via
  `Frame.PickAPI` and `Cusp.SolveBoxAPI`.
* Also a few utilities gathering data for estimates at fixed live
  takes: `Rerecord.prepared`, `sleeve`, `u_iso`, `s_iso`, `q_mem`.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar

section
namespace Signal
open SmoothBranching

open _root_.Set _root_.Filter SmoothBranching.Bichar Branching.Frame SmoothBranching.Frame Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Frame.PickEst
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise ENat
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

/-! ## Continuing on paths -/

section

variable [ReadingAPI] {ι : Type} {l : Filter ι} {gi : ι → ℝ → Met} {ei : ι → Phase}
  {a : ℕ} {P : ℝ} {g : ℝ → Met} {r : Rates} {s : ℝ → Slot a} {dg : Met}

theorem variation (h : Scan a (a + 3) l gi ei P g r s)
    (hg : ∀ z, HasDerivAt (fun x => g x z) (dg z) 0) :
    ∃ w, Response P (g 0) r s dg (deriv (fun x => pick a P (g x) (seam s)) 0) w := by
  let R (x : ℝ) := pick a P (g x) (seam s)
  let S (x : ℝ) := pickSlots a P (g x) (seam s) (s 0).norms
  have hd : HasDerivAt R (deriv R 0) 0 :=
    ((h.rates (k := 1) (by omega)).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have ha : ∀ᶠ x in 𝓝 0, Aligned P (g x) (R x) (S x) :=
    h.holds0.mono fun _ p => (p _ (h.aligned.good 0).ok.normsOK).aligned
  have er : R 0 = r := h.aligned.pick_eq
  have es : S 0 = s := h.aligned.pickSlots_eq
  have hw : ∃ w, Response P (g 0) (R 0) (S 0) dg (deriv R 0) w := by
    refine ⟨_, frame_variation ha ?_ ?_ (fun _ => .of_forall hg) hd⟩
    · intro t
      exact (h.slots (k := 2) (by omega) tendsCAt_fixed t).contDiffAt
    · intro t
      have ht := (h.facts.plot_all t).tends.contDiffAt
      rw [h.aligned.locate_eq, ← h.aligned.facts.pt] at ht
      rw [es]
      exact ht.of_le (Nat.cast_le.mpr (by omega))
  rwa [er, es] at hw

theorem path {e : ℝ → Phase} {r' : ℝ → Rates}
    (h : Scan a (a + 3) (pure ()) (fun _ => g) (fun _ => seam s) P g r s)
    (he : e 0 = seam s) (hc : ContinuousAt e 0)
    (hr : ∀ᶠ x in 𝓝 0, Red a P (g x) (e x) (r' x)) :
    HasDerivAt r' (deriv (fun x => pick a P (g x) (seam s)) 0) 0 := by
  have ht : Tendsto e (𝓝 0) (𝓝 (seam s)) := he ▸ hc.tendsto
  refine ((h.rates (k := 1) (by omega)).contDiffAt.differentiableAt
    (by simp)).hasDerivAt.congr_of_eventuallyEq ?_
  have hu := (tendsto_const_pure.prodMk (tendsto_id.prodMk_nhds ht)).eventually h.unique
  filter_upwards [hr, hu] with x hx hu
  simp only [id_eq] at hu
  rw [pick, ← hu.2 hx.toFixed, hx.facts.read_eq]

end

/-! ## Metric and its tangent -/

variable {θ : Turf} {k : ℕ∞} {τ : Take θ} {v w : Field}
  [Cusp.Engine] (h : τ.Live k)
include h

theorem large : θ.a + 3 + 1 ≤ θ.xt / 1000 := by
  unfold Turf.xt
  upar at h.valid.tower

theorem cd_u (z : V 4) : ContDiffAt ℝ (θ.a + 3 : ℕ) τ.u.uncurry z :=
  (h.smooth.at (mem_univ _)).of_le (Nat.cast_le.mpr (by have := large h; omega))

theorem cd_audible (hv : τ.Audible v) (z : V 4) :
    ContDiffAt ℝ (θ.a + 3 : ℕ) v.uncurry z := by
  obtain ⟨_, hv⟩ := hv.2
  exact (Ground.Iso_class (Ground.Iso_of_le hv (large h)) isOpen_univ).at (mem_univ _)

theorem cd_dI (hv : τ.Audible v) (z : V 4) :
    ContDiffAt ℝ (θ.a + 3 : ℕ) (τ.dI v) z := by
  have hd : ContDiffAt ℝ (θ.a + 3 : ℕ) (fderiv ℝ Reduced.decode) (τ.u.uncurry z) :=
    (Reduced.decode_cd contDiffAt_id).fderiv_right le_rfl
  exact (hd.comp z (cd_u h z)).clm_apply (cd_audible h hv z)

theorem period_dI (hv : τ.Audible v) :
    Function.Periodic (τ.dI v) (tx τ.P 0) := by
  intro z
  change fderiv ℝ Reduced.decode (τ.u.uncurry _) (v.uncurry _) = _
  rw [period_uncurry h.period, period_uncurry hv.1]
  rfl

local notation "line" => fun x : ℝ => τ.I + x • τ.dI v

theorem linear (hv : τ.Audible v) :
    Scan θ.a (θ.a + 3) (pure ()) (fun _ => line) (fun _ => τ.red)
      τ.P (line) τ.rates τ.frame := by
  have hp (x : ℝ) : Function.Periodic (τ.I + x • τ.dI v) (tx τ.P 0) :=
    h.aligned.periodic_g.add fun z => congrArg (x • ·) (period_dI h hv z)
  have hs (x : ℝ) (z) : (τ.I z + x • τ.dI v z).IsSymm := by
    have hd : (τ.dI v z).IsSymm := by
      change (fderiv ℝ Reduced.decode (τ.u.uncurry _) (v.uncurry _)).IsSymm
      rw [Reduced.fderiv_decode]
      exact (isSymm_mat _).smul _
    exact (Reduced.decode_sym _).add (hd.smul _)
  refine ⟨by omega, by simpa using h.aligned, hp, .of_forall fun _ => hp, hs,
    .of_forall fun _ => hs, fun t _ => ?_, tendsto_const_nhds⟩
  have hd : ContDiffAt ℝ (θ.a + 3 : ℕ) τ.I ((τ.frame t).pt t) :=
    Reduced.decode_cd (cd_u h _)
  exact ((hd.comp ((0 : ℝ), (τ.frame t).pt t) (f := Prod.snd) contDiffAt_snd).add
    (contDiffAt_fst.smul ((cd_dI h hv _).comp _ contDiffAt_snd))).tendsCAt

omit [Cusp.Engine] h in
theorem deriv_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F) :
    HasDerivAt (fun x : ℝ => a + x • b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a

/-! ## Linearity of the reading variation -/

variable [ReadingAPI]

theorem response_raw (hv : τ.Audible v) :
    ∃ S, Response τ.P τ.I τ.rates τ.frame (τ.dI v) (τ.rawSignal v) S := by
  obtain ⟨S, hS⟩ := variation (linear h hv) (fun z => deriv_line _ (τ.dI v z))
  simp only [zero_smul, add_zero] at hS
  exact ⟨S, hS⟩

omit [ReadingAPI] in
theorem cd_low (hv : τ.Audible v) (z : V 4) : ContDiffAt ℝ θ.a (τ.dI v) z :=
  (cd_dI h hv z).of_le (Nat.cast_le.mpr (by omega))

variable [InstantAPI]

theorem add (hv : τ.Audible v) (hw : τ.Audible w) :
    τ.Audible (v + w) ∧ τ.rawSignal (v + w) = τ.rawSignal v + τ.rawSignal w := by
  have ha : τ.Audible (v + w) := ⟨hv.1.add hw.1, Ground.Iso_valid.add_mem hv.2 hw.2⟩
  obtain ⟨_, hS⟩ := response_raw h ha
  obtain ⟨X, hX⟩ := response_raw h hv
  obtain ⟨Y, hY⟩ := response_raw h hw
  have h2 := (by decide : 2 ≤ 100).trans h.aligned.valid.large
  refine ⟨ha, (hS.rate_unique (v := X + Y) ?_ ?_).symm⟩
  · simpa only [zero_add] using hX.periodic.add hY.periodic 0
  · intro t
    rw [map_add, Pi.add_apply, lin_add h2 (h.aligned.good t) (cd_low h hv _) (cd_low h hw _)]
    exact (hX.lin_eq t).add (hY.lin_eq t)

theorem smul (c : ℝ) (hv : τ.Audible v) :
    τ.Audible (c • v) ∧ τ.rawSignal (c • v) = c • τ.rawSignal v := by
  have ha : τ.Audible (c • v) := ⟨per_smul hv.1 c, Ground.Iso_valid.smul_mem c hv.2⟩
  obtain ⟨_, hS⟩ := response_raw h ha
  obtain ⟨X, hX⟩ := response_raw h hv
  have h2 := (by decide : 2 ≤ 100).trans h.aligned.valid.large
  refine ⟨ha, (hS.rate_unique (v := c • X) ?_ ?_).symm⟩
  · simpa only [zero_add] using per_smul hX.periodic c 0
  · intro t
    rw [map_smul, Pi.smul_apply, lin_smul h2 (h.aligned.good t) (cd_low h hv _)]
    exact (hX.lin_eq t).const_smul c

theorem eq (hv : τ.Audible v) : τ.signal v = τ.rawSignal v :=
  Ha.total_eq (fun _ _ => add h) (fun c _ => smul h c) hv

public theorem response (hv : τ.Audible v) :
    ∃ S, Response τ.P τ.I τ.rates τ.frame (τ.dI v) (τ.signal v) S := by
  rw [eq h hv]
  exact response_raw h hv

/-! ## Adjusting the field -/

variable {u d : Hy Field} {e : Hy Phase}

omit [ReadingAPI] [InstantAPI] in
theorem decoded (hv : τ.Audible v)
    (hu : ∀ z, TendsCAt (θ.a + 3 : ℕ) uf (fun _ => u.uncurry) τ.u.uncurry z)
    (hd : ∀ z, TendsCAt (θ.a + 3 : ℕ) uf (fun _ => d.uncurry) v.uncurry z)
    (pu : Ev (Function.Periodic u τ.P)) (pd : Ev (Function.Periodic d τ.P))
    (he : Near (𝓝 τ.red) e) :
    Scan θ.a (θ.a + 3) uf (fun _ (x : ℝ) => Ha.met (u + x • d)) (@e)
      τ.P (fun x => Ha.met (τ.u + x • v)) τ.rates τ.frame := by
  refine scan_met (wi := fun (_ : UIdx) x => u + x • d) (w := fun x => τ.u + x • v)
    (by omega) (by simpa [Take.I] using h.aligned) (fun x => h.period.add (per_smul hv.1 x))
    ?_ (fun t _ => ?_) he
  · filter_upwards [pu, pd] with i pu pd using fun x => pu.add (per_smul pd x)
  · exact ((hu _).snd').add (tendsCAt_fst.smul ((hd _).snd'))

/-- The rate derivative can also be taken along a line of fields rather than metrics. -/
theorem along (hv : τ.Audible v) :
    deriv (fun x : ℝ => τ.adjust (τ.u + x • v)) 0 = τ.signal v := by
  have hp := decoded h hv (fun z => (cd_u h z).tendsCAt)
    (fun z => (cd_audible h hv z).tendsCAt) (.of_forall h.period) (.of_forall hv.1)
    (Near.const τ.red)
  have hg (z) : HasDerivAt (fun x : ℝ => Ha.met (τ.u + x • v) z) (τ.dI v z) 0 := by
    let y := τ.u.uncurry z
    let b := v.uncurry z
    change HasDerivAt (fun x : ℝ => Reduced.decode (y + x • b)) (fderiv ℝ Reduced.decode y b) 0
    have hc : ContDiffAt ℝ 1 Reduced.decode (y + (0 : ℝ) • b) :=
      Reduced.decode_cd contDiffAt_id
    have hd := hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 (deriv_line y b)
    simp only [zero_smul, add_zero] at hd
    exact hd
  obtain ⟨_, X⟩ := variation hp hg
  simp only [zero_smul, add_zero] at X
  obtain ⟨_, Y⟩ := response h hv
  exact Y.rate_unique (by simpa only [zero_add] using X.periodic 0) X.lin_eq

omit [Cusp.Engine] [ReadingAPI] [InstantAPI] h in
public theorem tends_of_iso {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n m : ℕ} {u : Hy (Ground F)} {v : Ground F} {z : V 4}
    (hm : n + 1 ≤ m) (hu : u - v ≺₀g[Ground.Iso m univ] 1)
    (hv : ContDiffAt ℝ n v.uncurry z) :
    TendsCAt n uf (fun _ => u.uncurry) v.uncurry z := by
  have hd : TendsCAt n uf (fun _ y => u.uncurry y - v.uncurry y) 0 z :=
    iso_tends hm hu z
  simpa only [sub_add_cancel, Pi.zero_apply, zero_add] using hd.add hv.tendsCAt

local notation "I" => Ground.Iso (θ.xt/1000) univ

omit [InstantAPI] in
theorem tends_rate (hv : τ.Audible v)
    (hu : u - τ.u ≺₀g[I] 1) (hd : d - v ≺₀g[I] 1)
    (pu : Ev (Function.Periodic u τ.P)) (pd : Ev (Function.Periodic d τ.P))
    (he : Near (𝓝 τ.red) e) :
    TendsCAt 1 uf (fun _ (x : ℝ) => pick θ.a τ.P (Ha.met (u + x • d)) e)
      (fun x => τ.adjust (τ.u + x • v)) 0 :=
  (decoded h hv (fun z => tends_of_iso (large h) hu (cd_u h z))
    (fun z => tends_of_iso (large h) hd (cd_audible h hv z)) pu pd he).rates (k := 1) (by omega)

theorem secant {w : Hy Field} {δ : Hy ℝ} (hv : τ.Audible v)
    (pu : Ev (Function.Periodic u τ.P)) (pw : Ev (Function.Periodic w τ.P))
    (hp : Ev (0 < δ)) (hδ : δ ≺₀ 1)
    (hu : u - τ.u ≺₀g[I] 1) (hd : δ⁻¹ • (w - u) - v ≺₀g[I] 1) :
    ‖δ⁻¹ • (τ.adjust w - τ.adjust u) - τ.signal v‖ ≺₀ 1 := by
  let d : Hy Field := δ⁻¹ • (w - u)
  have pd : Ev (Function.Periodic d τ.P) := by
    filter_upwards [pu, pw] with i pu pw using per_smul (pw.sub pu) _
  have ht := tends_rate h hv hu hd pu pd (Near.const τ.red)
  have hv₀ : Near (𝓝 1) (δ⁻¹ • (δ - 0)) := by
    refine (Near.const 1).congr ?_
    filter_upwards [hp] with i hp; simp [hp.ne']
  have hδ₀ : Near (𝓝 0) δ := PickEst.near_zero_iff_norm.mpr (by ugrow [hδ])
  rw [← along h hv, ← near_iff]
  have hc : Near (𝓝 (deriv (fun x : ℝ => τ.adjust (τ.u + x • v)) 0))
      (δ⁻¹ • (τ.adjust (u + δ • d) - τ.adjust (u + (0 : ℝ) • d))) :=
    ht.tendsto_smul_sub (c := fun _ => δ⁻¹) tendsto_const_nhds hδ₀.tendsto hv₀.tendsto
  refine hc.congr ?_
  filter_upwards [hp] with i hp
  simp [d, hp.ne']

theorem tendsto {σ : Hy (Take θ)} (hσ : Ev (∃ k', σ.Live k'))
    (hp : Ev (σ.P = τ.P)) (he : ‖σ.red - τ.red‖ ≺₀ 1)
    (hu : σ.u - τ.u ≺₀g[I] 1) (hv : τ.Audible v)
    (pd : Ev (Function.Periodic d τ.P)) (hd : d - v ≺₀g[I] 1) :
    ‖σ.signal d - τ.signal v‖ ≺₀ 1 := by
  have pu : Ev (Function.Periodic σ.u τ.P) := by
    filter_upwards [hp, hσ] with i hp hσ
    rw [← hp]
    exact hσ.choose_spec.period
  have ht := tends_rate h hv hu hd pu pd (near_iff.mpr he)
  rw [← along h hv, ← near_iff]
  refine ((ht.deriv_right (m := 0) (by simp)).near (Near.const 0)).congr ?_
  filter_upwards [hp, hσ, pd, hd.mem] with i hp hσ pd hd
  have ha : σ.Audible d :=
    ⟨hp.symm ▸ pd, by simpa using Ground.Iso_valid.add_mem hd hv.2⟩
  rw [← along hσ.choose_spec ha, ← hp]
  rfl

omit h in
public theorem api : SignalAPI where
  signal_eq h := eq h
  path h hv he hc hr := by
    rw [eq h hv]
    exact path (linear h hv) he hc hr
  adjust_self h := h.aligned.pick_eq
  secant h := secant h
  tendsto h := tendsto h

end Signal
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Signal.api

section
namespace TipMake
open SmoothBranching

open _root_.Set _root_.Filter SmoothBranching.Bichar Branching.Frame SmoothBranching.Frame Branching.Cusp SmoothBranching.Cusp Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Frame.PickEst
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise ENat
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {θ : Turf}

theorem buf (h : θ.Valid) : θ.a + 2 ≤ buffer θ := by
  unfold buffer N
  upar at h.tower

theorem frame_period {τ : Take θ} {P : ℝ} (hp : τ.tip.Periodic P) :
    Function.Periodic τ.frame P :=
  fun _ => congrArg Cusp.Slots.frame (hp.q _)

theorem aligned [Engine] [LocatorAPI] {τ : Take θ} (h : θ.Valid)
    (hp : 0 < τ.P) (hw : τ.tip.Periodic τ.P)
    (hr : τ.tip.Reg τ.cut univ) (hl : τ.tip.Law univ) :
    Aligned τ.P τ.I τ.rates τ.frame := by
  refine ⟨hp, period_met hw.u, hr.bright.valid, frame_period hw, fun t => ?_,
    fun t => hl.framed ⟨hr.toFine, hr.base⟩ h t (mem_univ _)⟩
  have hc := hr.base.u.at (z := τ.tip.tip t) (mem_univ _)
  have hg : ContDiffAt ℝ (θ.a + 2 : ℕ) τ.I (τ.tip.tip t) :=
    Reduced.decode_cd (hc.of_le (Nat.cast_le.mpr (buf h)))
  have hs := hc.continuousAt.eventually
    (Reduced.isOpen_good.eventually_mem (hr.good t (mem_univ _)))
  exact ⟨hr.ok t (mem_univ _), ⟨hg.of_le (by exact_mod_cast Nat.le_add_left 2 θ.a),
    hs.mono fun _ => (Reduced.sliced_decode _).mpr⟩, hg⟩

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem periodic_j1 {f : V 4 → F} {p} (hp : Function.Periodic f p) :
    Function.Periodic (j1 f) p := by
  intro z
  refine Prod.ext (hp z) (funext fun i => ?_)
  change pd i f (z + p) = pd i f z
  rw [pd, pd, ← fderiv_comp_add_right, funext hp]

theorem near_j1 {f : Hy (V 4 → F)} {g : V 4 → F} {x : Hy (V 4)} {z : V 4}
    (h : TendsCAt 1 uf @f g z) (hx : Near (𝓝 z) x) :
    Near (𝓝 (j1 g z)) (j1 f x) :=
  (h.near hx).prodMk (near_pi.mpr fun _ =>
    ((h.fderiv_right (m := 0) (by simp)).near hx).clm_apply (Near.const _))

omit [NormedSpace ℝ F] in
theorem near_add {x y : Hy F} {z : F} (he : ‖y - x‖ ≺₀ 1) (hx : Near (𝓝 z) x) :
    Near (𝓝 z) y := by
  simpa using (near_zero_iff_norm.mpr he).add hx

end

/-! ## Tip and damping -/

local notation "Test" => V 4 → Mat 4 4 × Mat 4 4

structure At (i : Input θ) (e : Test) (t : ℝ) : Prop where
  ok : (i.frame t).OK
  good : Reduced.Good (i.u.uncurry (i.tip t))
  cd : ContDiffAt ℝ 1 e (i.tip t)
  damped : Reduced.Damped (i.s.uncurry (i.tip t))
    (Reduced.body (i.u.uncurry (i.tip t))) (i.constraint (i.tip t)) (j1 e (i.tip t))

variable {e : Test}

theorem of_shift {i : Input θ} {t p : ℝ} (hp : i.Periodic p)
    (he : Function.Periodic e (tx p 0)) (h : At i e (t + p)) :
    At i e t := by
  have hf : i.frame (t + p) = i.frame t := congrArg Cusp.Slots.frame (hp.q t)
  have ht : i.tip (t + p) = i.tip t + tx p 0 := by rw [Input.tip, hf, pt_add]; rfl
  have hs := period_uncurry hp.s
  have hu := period_uncurry hp.u
  rcases h with ⟨o, g, c, d⟩
  rw [hf] at o
  rw [ht] at g c d
  rw [hu] at g
  rw [hs, hu, Input.constraint, Input.env,
    periodic_j1 hu, periodic_j1 hs, periodic_j1 he] at d
  refine ⟨o, g, ?_, d⟩
  rw [← funext he]
  exact c.comp (f := fun y => y + tx p 0) _ (contDiffAt_id.add contDiffAt_const)

theorem At.persist {j : Hy (Input θ)} {i : Input θ} {t : Hy ℝ} {r : ℝ}
    (h : At i e r) (ht : Near (𝓝 (i.tip r)) (j.tip t))
    (hf : Near (𝓝 (i.frame r)) (j.frame t))
    (hu : Near (𝓝 (j1 i.u.uncurry (i.tip r))) (j1 j.u.uncurry (j.tip t)))
    (hs : Near (𝓝 (j1 i.s.uncurry (i.tip r))) (j1 j.s.uncurry (j.tip t))) :
    Ev (At j e t) := by
  have he := near_j1 h.cd.tendsCAt ht
  have hp : Near (𝓝 (i.env (i.tip r))) (j.env (j.tip t)) := hs.prodMk (Near.const _)
  have hc : Near (𝓝 (i.constraint (i.tip r))) (j.constraint (j.tip t)) :=
    (hp.prodMk hu).map_nhds
      (Reduced.C_cd (n := 0)
        (x := (i.env (i.tip r), j1 i.u.uncurry (i.tip r))) contDiffAt_id h.good).continuousAt
  have hb := hu.fst.map_nhds (Reduced.body_cd (n := 0) contDiffAt_id).continuousAt
  have hd := (hs.fst.prodMk (hb.prodMk (hc.prodMk he))).open Reduced.isOpen_damped h.damped
  filter_upwards [hf.mem h.ok.eventually, hu.fst.open Reduced.isOpen_good h.good,
    ht.mem (h.cd.eventually (by simp)), hd] with _ o g c d
  exact ⟨o, g, c, d⟩

variable [Engine] [ReadingAPI]
  {τ : Take θ} {σ : Hy (Take θ)} {k : ℕ∞}
  (h : τ.Live k) (c : τ.CloseTip σ) (p : Ev (σ.tip.Periodic τ.P))
include h c

theorem frame {t : Hy ℝ} {r : ℝ} (ht : Ev (t ∈ Icc 0 τ.P)) (hn : Near (𝓝 r) t) :
    Near (𝓝 (τ.frame r)) (σ.frame t) :=
  near_add (c.frame t ht) (hn.map_nhds h.aligned.facts.cd.continuous.continuousAt)

theorem fund_tip {t : Hy ℝ} {r : ℝ} (ht : Ev (t ∈ Icc 0 τ.P)) (hn : Near (𝓝 r) t)
    (he : At τ.tip e r) : Ev (At σ.tip e t) := by
  have hc : ContinuousAt (fun x => (x.1 : Slot θ.a).pt x.2) (τ.frame r, r) :=
    (Slot.cd_pt (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
  have hf := frame h c ht hn
  have hz := (hf.prodMk hn).map_nhds hc
  have hb : 1 ≤ ((buffer θ : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by have := buf h.valid; omega : 1 ≤ buffer θ)
  have hs := (h.reg.base.s.at (z := τ.tip.tip r) (mem_univ _)).of_le hb
  have hu := (h.reg.base.u.at (z := τ.tip.tip r) (mem_univ _)).of_le hb
  obtain ⟨m, hm, ha⟩ := c.setup
  have hs' := Signal.tends_of_iso (n := 1) (by omega) ha.localS hs
  refine he.persist hz hf ?_ (near_j1 hs' hz)
  have hd := c.j1 t ht
  simp only [Ground.uncurry_j1] at hd
  refine near_add hd (near_j1 hu.tendsCAt ?_)
  exact ((hn.map_nhds h.aligned.facts.cd.continuous.continuousAt).prodMk hn).map_nhds hc

include p in
theorem fine : Ev (σ.tip.Fine univ ∧ σ.tip.Damped τ.P) := by
  obtain ⟨e, pe, he⟩ := h.damped
  have ha : Ev (∀ t, At σ.tip e t) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨n, ht, r, -, hn⟩ := fund h.pos t
    have har : At τ.tip e r :=
      ⟨h.reg.ok r trivial, h.reg.good r trivial, (he r).1, (he r).2⟩
    filter_upwards [p, fund_tip h c ht hn har] with _ p ht
    refine of_shift ⟨p.s.zsmul n, p.u.zsmul n, p.q.zsmul n⟩ ?_ ht
    have hx : tx (n • τ.P) (0 : V 3) = n • tx τ.P 0 := by
      simpa using! map_zsmul (txCLE 3) n (τ.P, 0)
    rw [hx]
    exact pe.zsmul n
  filter_upwards [ha, (near_iff.mpr c.rates).mem h.reg.bright.eventually] with _ ha hb
  exact ⟨⟨hb, fun t _ => (ha t).ok, fun t _ => (ha t).good⟩,
    e, pe, fun t => ⟨(ha t).cd, (ha t).damped⟩⟩

/-! ## Footprint -/

omit [ReadingAPI] in
theorem avoid {z : Hy (V 4)} {x : V 4} (n : Hy ℤ)
    (hz : Near (𝓝 x) (z + tx (n • τ.P) 0)) (hx : x ∉ τ.setup.locus) :
    Ev (z ∉ σ.setup.locus) := by
  obtain ⟨_, _, ht⟩ := h.studio.setup.timed
  obtain ⟨r, hr, ha⟩ := Metric.isOpen_iff.mp ht.isClosed_locus.isOpen_compl x hx
  obtain ⟨_, _, hc⟩ := c.setup
  filter_upwards [hz.mem (Metric.ball_mem_nhds _ (half_pos hr)), hc.upper _ (half_pos hr)]
    with _ hz hu
  intro he
  obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp (hu.locus he)
  have hy' : y + tx (n • τ.P) 0 ∈ τ.setup.locus := by
    rw [zsmul_eq_mul]
    exact (h.studio.setup.periodic.locus n).mpr hy
  refine ha (Metric.mem_ball.mpr ((dist_triangle _ (z + tx (n • τ.P) 0) x).trans_lt ?_)) hy'
  rw [dist_add_right, dist_comm y]
  exact (add_lt_add hd hz).trans_eq (add_halves r)

omit [ReadingAPI] c in
theorem pulse {t : Hy ℝ} {n : Hy ℤ} {r : ℝ}
    (ht : Near (𝓝 r) (t + n • τ.P)) (hr : r ∉ tsupport τ.damp.pulse) :
    Ev (t ∉ tsupport τ.damp.pulse) := by
  filter_upwards [ht.open (isClosed_tsupport _).isOpen_compl hr] with _ ht
  have hm : MapsTo (· + n • τ.P) (Function.support τ.damp.pulse)
      (Function.support τ.damp.pulse) := by
    intro s hs
    change τ.damp.pulse (s + _) ≠ 0
    rw [h.studio.damp.pp.zsmul n]
    exact hs
  exact fun he => ht (hm.closure (continuous_id.add continuous_const) he)

include p in
theorem foot :
    Ev (∀ t, ∀ x ∈ σ.tip.footprint σ.cut t,
      x ∈ Metric.ball 0 0.12 ∧ rad x < 0.12 ∧ tx t x ∉ σ.setup.locus ∧
      (t ∉ tsupport σ.damp.pulse ∨ x ∉ tsupport σ.damp.pad)) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨y, hy⟩ := ev_exists.mp hx
  obtain ⟨n, ht, r, -, hn⟩ := fund h.pos t
  have hyc : Ev (y ∈ Metric.closedBall 0 τ.cut) := by
    filter_upwards [hy, c.cut] with _ hy hc
    rw [← hc]
    exact hy.1
  obtain ⟨w, hw, hwy⟩ := (isCompact_closedBall _ _).exists_near hyc
  let z := (τ.frame r).X w
  have hz : z ∈ τ.tip.footprint τ.cut r := ⟨_, hw, rfl⟩
  have hzx : Near (𝓝 z) x := by
    have hf : Near (𝓝 (τ.frame r)) (σ.frame t) :=
      (frame h c ht hn).congr (p.mono fun hp => (frame_period hp).zsmul n t)
    exact ((hf.prodMk hwy).map_nhds
      (Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt).congr
        (hy.mono fun hy => hy.2)
  have htx : Near (𝓝 (tx r z)) (tx t x + tx (n • τ.P) 0) := by
    simp only [← tx_add, add_zero]
    exact (hn.prodMk hzx).map_nhds (txCLE 3).continuous.continuousAt
  obtain ⟨hr, hl, hd⟩ := h.foot _ trivial _ hz
  have hd' : Ev (t ∉ tsupport τ.damp.pulse ∨ x ∉ tsupport τ.damp.pad) := by
    refine ev_or.mpr (hd.imp (pulse h hn) ?_)
    exact fun hp => hzx.open (isClosed_tsupport _).isOpen_compl hp
  filter_upwards [hzx.open Metric.isOpen_ball (h.reg.small r trivial hz),
    (hzx.map_nhds continuous_rad.continuousAt).mem (gt_mem_nhds hr),
    avoid h c n htx hl, c.damp, hd'] with _ hb hr hl hc hd
  rw [hc]
  exact ⟨hb, hr, hl, hd⟩

omit h c in
public theorem api [LocatorAPI] : TipMakeAPI where
  align h hp hw hr hl :=
    let ha := aligned h hp hw hr hl
    ⟨ha, ha.facts.red⟩
  safe {θ k τ σ} c h p base := by
    have p : Ev (σ.tip.Periodic τ.P) := by
      filter_upwards [p, c.period] with _ p e
      rwa [← e]
    filter_upwards [fine h c p, foot h c p, c.period, c.cut, base]
      with _ ht hf hp hc hb
    rw [hp]
    exact ⟨⟨⟨ht.1, hc.symm ▸ h.reg.pos, fun t _ x hx => (hf t x hx).1⟩, hb⟩, ht.2,
      fun t _ x hx => (hf t x hx).2⟩

end TipMake
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.TipMake.api

section
namespace Rerecord
open SmoothBranching

open _root_.Set _root_.Filter SmoothBranching.Bichar Branching.Frame SmoothBranching.Frame Branching.Cusp SmoothBranching.Cusp Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open Take.Retake
open scoped _root_.ContDiff ENat Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped Cusp.Fast FastGround
sb_fix_matrix

variable {θ : Turf}
local notation "Film" => Ground (Ten ℝ)

local notation "Pct" => θ.pct 90
local notation "Smo" => (θ.xt / 10 : ℕ)
local notation "M" => (θ.xt / 11 : ℕ)
local notation "Kf" => (θ.xt / 15 : ℕ)
local notation "Kq" => (θ.xt / 20 : ℕ)
local notation "J" => (θ.xt / 50 : ℕ)

structure Room : Prop where
  wires : Smo ≤ Pct
  aim : M ≤ Smo
  pick : θ.a + Kf + 32 + 8 ≤ M
  tip : buffer θ ≤ Kf
  lens : focus θ ≤ buffer θ
  jet : 1 ≤ buffer θ
  pay : buffer θ + 1 ≤ Pct
  baseline : 3 ≤ Kq
  law : Kq + depth θ ≤ Kf
  cast : Kq + buffer θ ≤ M
  relay : J < Kq
  dim : 32 ≤ θ.B
  period : Smo + 1 ≤ θ.xt
  spatial : Smo + 3 ≤ θ.xlo

theorem room (h : θ.Valid) : Room (θ := θ) := by
  constructor
  all_goals
    try simp only [Turf.xt, Turf.pct, Turf.xlo, depth, focus, buffer, N]
    upar at h.tower

/-! ## At the reference -/

public theorem periodic_cube_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {P : ℝ} {n : ℕ} (hc : ContDiff ℝ n f)
    (hp : Function.Periodic f P) (hP : 0 < P) :
    (Gauge.ofNorm.cube n univ).mem f := by
  let g x (k : Fin (n + 1)) := iteratedFDeriv ℝ k f x
  have hg : Continuous g := continuous_pi fun k =>
    hc.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  have pg : Function.Periodic g P := by
    intro x; funext k
    simp only [g, ← iteratedFDeriv_comp_add_right, funext hp]
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := 0) (b := 0 + P)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 C, ?_⟩
  rw [Gauge.cube_ofNorm_iff, axBound_iff_of_contDiffOn zero_lt_one zero_lt_one
    convex_univ (.inl isOpen_univ) hc.contDiffOn]
  refine ⟨le_max_left .., fun k hk x _ => ?_⟩
  rw [iteratedFDerivWithin_univ, one_pow, div_one]
  obtain ⟨y, hy, he⟩ := (pg.image_Icc hP 0).superset (mem_range_self x)
  exact (norm_le_pi_norm (g x) ⟨k, Nat.lt_succ_iff.mpr hk⟩).trans
    ((he ▸ hC y hy).trans (le_max_right ..))

variable {τ : Take θ} {k : ℕ∞}

section

variable [Engine] (h : τ.Live k)
include h

theorem cd : ContDiff ℝ Smo τ.u.uncurry :=
  contDiff_iff_contDiffAt.mpr fun _ => h.smooth.at trivial

public theorem u_iso : (Iso Smo univ).mem τ.u :=
  Ha.Profile.iso ⟨cd h, fun _ => h.per _ trivial⟩ h.period h.pos

public theorem s_iso {m : ℕ} (hm : m ≤ k) : (Iso m univ).mem τ.tip.s :=
  (h.studio.setup.smooth.localS.of_le hm).iso h.periodic.s h.pos

public theorem q_mem : (Gauge.ofNorm.cube Kq univ).mem τ.tip.q :=
  periodic_cube_mem (contDiff_iff_contDiffAt.mpr fun t => h.slots t trivial) h.periodic.q h.pos

public theorem sleeve (B : Hy Box) : Sleeve B univ τ.cut τ.tip :=
  h.reg.sleeve_univ (h.slots.of_le (Nat.zero_le _)) h.pos h.periodic B

public theorem prepared : τ.tip.Prepared τ.P where
  toBase := h.reg.baseReg
  fclass := (h.slots.of_le (le_trans (by decide) (room h.valid).baseline)).fclass
  framed t _ := h.aligned.hasDerivAt t
  pos := h.pos
  periodic := h.periodic
  damped := h.damped

theorem retake_self [ReadingAPI] [CastAPI] : τ.retake τ.red τ.norms = τ := by
  have he : τ.pretake τ.red τ.norms = { τ with slots := fun t => (τ.frame t, 0) } := by
    rw [Take.pretake, Take.red, Take.norms, h.aligned.pick_eq, h.aligned.pickSlots_eq]
  rw [Take.retake, he]
  change { τ with slots := (τ.tip.cast τ.P).q } = _
  rw [(prepared h).cast_eq h.valid h.law]
  rfl

end

/-! ## Common pointwise hypothesis -/

structure Ready [Engine] (b : Budget) (k : ℕ∞) (τ : Take θ)
    (σ : Hy (Take θ)) (e : Hy Phase) (c : Hy Rates) : Prop extends Core τ σ where
  ref : τ.Live k
  setup : Ha.Setup.Approx (θ.pct 90) τ.setup σ.setup
  studio : Ev (Ha.StudioI σ.scene σ.damp σ.k σ.u ⊤ σ.P)
  smooth : Ev (σ.u.Class (θ.xt / 10) univ)
  adm : ∃ tc : Hy (Take θ),
    Aim b τ.P (θ.xt / 11) τ.u τ.rates τ.frame tc.u tc.rates tc.frame ∧
    Admissible b τ.P (θ.xt / 11) tc.u tc.frame σ.u e c

variable {b : Budget}
local notation "Low" => Phi.Low θ θ.xlo univ

section
variable {tc σ : Hy (Take θ)} {e : Hy Phase} {c : Hy Rates}

theorem approx {m : ℕ} {s : Ha.Setup} {t : Hy Ha.Setup} (h : Ev (t = s)) :
    Ha.Setup.Approx m s t where
  keys := by
    filter_upwards [h] with _ he
    rw [he]; exact .refl _
  wires := Ha.Setup.iso_valid.evValid.zero.congr (by
    filter_upwards [h] with _ he
    rw [he, sub_self])
  upper _ hp := by
    filter_upwards [h] with _ he
    rw [he]; exact .refl hp

theorem Room.space (r : Room (θ := θ)) : ((Smo + 1 : ℕ) : ℝ) + 2 ≤ θ.xlo := by
  exact_mod_cast r.spatial

theorem small [RegAPI] {u : Hy Film} (r : Room (θ := θ))
    (h : u ≺₀g[b, Low] 1) :
    u ≺₀g[b, Iso (Smo + 1) univ] 1 :=
  (h.ws_tri.tri_of_le r.space r.period).tri_iso

section
variable [Engine] [RegAPI]

theorem ready (h : τ.Live k) (core : Core τ σ)
    (smooth : Ev (tc.u.Class Smo univ))
    (aim : Aim b τ.P M τ.u τ.rates τ.frame tc.u tc.rates tc.frame)
    (setup : Ha.Setup.Approx Pct τ.setup σ.setup)
    (studio : Ev (Ha.StudioI σ.scene σ.damp σ.k σ.u ⊤ σ.P))
    (hu : σ.u - tc.u ≺₀g[b, Low] 1)
    (he : ‖e - tc.red‖ ≺₀[b] 1) (hc : ‖c - tc.norms‖ ≺₀[b] 1) :
    Ready b k τ σ e c := by
  have hd := small (room h.valid) hu
  refine ⟨core, h, setup, studio, ?_, tc, aim, ?_,
    hd.iso_of_le ((room h.valid).aim.trans (Nat.le_succ _)), he, hc⟩
  · filter_upwards [smooth, hd.mem] with _ hs hm
    obtain ⟨_, hm⟩ := hm
    simpa using (Iso_class hm isOpen_univ).add hs
  · filter_upwards [core.period, core.per] with _ hp hu
    rwa [← hp]

theorem laser (h : τ.Live ⊤) (a : K b τ tc σ e c) : Ready b ⊤ τ σ e c :=
  ready h a.toCore a.smooth a.aim (approx a.setup) a.studio a.u a.seed a.norms

theorem ordinary [Ha.ThermostatAPI] (h : τ.Live k) (a : Ordinary τ σ c) :
    Ready .base k τ σ τ.red c := by
  have r := room h.valid
  refine ready h a.toCore (.of_forall h.smooth) (.self h.period h.aligned
    (fun _ _ => ((cd h).of_le (Nat.cast_le.mpr r.aim)).contDiffAt))
    a.setup ?_ a.u (by rw [Budget.little_base]; simp; exact .zero)
    (Budget.little_base.mpr a.norms)
  have hf : Ha.Feeling τ.u σ.u Ha.ki := by
    intro t x _
    rw [← Budget.little_base]
    apply (gbound_ofNorm_iff (R := Budget.base.Little)).mp
    refine (small r a.u).map (.of_forall fun _ hu => ?_)
    have hx := Gauge.cube_apply hu (x := tx t x) trivial
    rw [uncurry_tx] at hx
    exact hx
  have hs : Ev (σ.setup.RightI ⊤ τ.P) := by
    filter_upwards [a.period, a.right] with _ hp hs
    rwa [← hp]
  have hi := h.studio.persistI (cd h).continuous h.period hf hs a.freq
  filter_upwards [a.shrink, a.damp, a.period, hi] with _ h1 h2 h3 h4
  rwa [h1, h2, h3]

end

/-! ## Tip jets -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Twin (n : ℕ) (x y : Hy (V 4)) (g f : Hy (V 4 → E)) : Prop where
  left : Ev (ContDiffAt ℝ n g x)
  right : Ev (ContDiffAt ℝ n f y)
  jet : ∀ j : ℕ, j ≤ n →
    Near (𝓝 0) (iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j f y)

namespace Twin

variable {n : ℕ} {x y : Hy (V 4)} {g f : Hy (V 4 → E)}
  {v u : Hy (V 4 → F)} (h : Twin n x y g f)
include h

theorem pds_near (l : List (Fin 4)) (hl : l.length ≤ n) :
    Near (𝓝 0) (pds l g x - pds l f y) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ => V 4) E
    (fun i => Pi.single (l.get i) 1)
  have hm := (h.jet l.length hl).map_nhds L.continuous.continuousAt
  rw [map_zero] at hm
  refine hm.congr ?_
  filter_upwards [h.left, h.right] with _ hg hf
  rw [map_sub, pds_eq_iteratedFDeriv (hg.of_le (Nat.cast_le.mpr hl)),
    pds_eq_iteratedFDeriv (hf.of_le (Nat.cast_le.mpr hl))]
  rfl

theorem j1 (hn : 1 ≤ n) : Near (𝓝 0) (WJ.j1 g x - WJ.j1 f y) :=
  (h.pds_near [] (Nat.zero_le _)).prodMk (near_pi.mpr fun i => h.pds_near [i] hn)

theorem jar_pair (hv : Twin n x y v u) {m : ℕ} (hm : m ≤ n) :
    Near (𝓝 0) (jar m (fun z => (g z, v z)) x - jar m (fun z => (f z, u z)) y) := by
  refine near_pi.mpr fun s => ?_
  let l := s.val.toList
  have hl : l.length ≤ n := by simpa [l] using (Taylor.mem_through.mp s.property).trans hm
  refine ((h.pds_near l hl).prodMk (hv.pds_near l hl)).congr ?_
  filter_upwards [h.left, h.right, hv.left, hv.right] with _ hg hf hv hu
  have hd : (l.length : ℕ∞ω) ≤ n := Nat.cast_le.mpr hl
  change _ = pds l (fun z => (g z, v z)) x - pds l (fun z => (f z, u z)) y
  rw [pds_prodMk (hg.of_le hd) (hv.of_le hd), pds_prodMk (hf.of_le hd) (hu.of_le hd)]
  rfl

end Twin
end

/-! ## Making the pre-take

Work with a fixed period throughout both pre-take and cast. -/

def pre (τ σ : Take θ) := ({ σ with P := τ.P }).pretake
def out [Engine] (τ σ : Take θ) := ({ σ with P := τ.P }).retake

namespace Ready

variable [Engine] (a : Ready b k τ σ e c)
include a

local notation "A" => pre τ σ e c
local notation "D" => out τ σ e c

theorem eq : Ev (D = σ.retake e c) := by
  filter_upwards [a.period] with _ he
  rw [out, ← he]

theorem levels : Room (θ := θ) := room a.ref.valid

theorem pickable : Pickable θ.a b τ.P M σ.u e c :=
  let ⟨_, h, h'⟩ := a.adm
  ⟨_, _, _, _, _, _, h, h'⟩

theorem studio' : Ev (Ha.StudioI σ.scene σ.damp σ.k σ.u ⊤ τ.P) := by
  filter_upwards [a.period, a.studio] with _ he h
  rwa [← he]

theorem base : Ev ((A).tip.Class Kf univ) := by
  filter_upwards [a.smooth, a.studio] with _ hu hs
  exact ⟨fun _ _ _ => (hs.setup.smooth.localS.of_le le_top).cd.contDiffAt,
    hu.of_le (by have := a.levels.pick; have := a.levels.aim; omega)⟩

variable [PickAPI]

theorem found :
    Ev (Aligned τ.P (A).I (A).rates (A).frame) ∧
    Ev ((A).norms = c) ∧
    Ev (ContDiff ℝ Kf (A).frame) ∧
    PickClose .base Kf (A).u (A).rates (A).frame τ.u τ.rates τ.frame := by
  obtain ⟨_, h, h'⟩ := a.adm
  have s := h.strike (k := Kf) (by have := a.levels.pick; omega) h'
  exact ⟨s.aligned, s.norms, s.cd, s.ref⟩

theorem periodic : Ev ((A).tip.Periodic τ.P) := by
  filter_upwards [a.studio', a.period, a.per, a.found.1] with _ hs he hu ha
  rw [he] at hu
  exact ⟨hs.setup.periodic.localS, hu, fun t => Prod.ext (ha.periodic t) rfl⟩

variable {t : Hy ℝ}

theorem u_tip (t : Hy ℝ) :
    Twin (buffer θ) ((A).tip.tip t) (τ.tip.tip t) (A).u.uncurry τ.u.uncurry where
  left := a.base.mono fun h => (h.of_le a.levels.tip).u.at trivial
  right := .of_forall (a.ref.reg.base.u.at trivial)
  jet j hj := PickEst.near_zero_iff_norm.mpr (Budget.little_base.mp
    (a.found.2.2.2.jet j (hj.trans a.levels.tip) t))

theorem frame (t : Hy ℝ) : Near (𝓝 0) ((A).frame t - τ.frame t) :=
  PickEst.near_zero_iff_norm.mpr (Budget.little_base.mp (gbound_ofNorm_iff.mp
    (a.found.2.2.2.slots.cube_apply (x := t) (.of_forall trivial))))

theorem rates : ‖(A).rates - τ.rates‖ ≺₀ 1 := Budget.little_base.mp a.found.2.2.2.rates

theorem close : τ.CloseTip A where
  setup := ⟨_, (by have := a.levels.baseline; have := a.levels.wires; omega : 3 ≤ Pct), a.setup⟩
  period := .of_forall rfl
  damp := a.damp
  cut := a.cut
  rates := a.rates
  frame t _ := PickEst.near_zero_iff_norm.mp (a.frame t)
  j1 t _ := by
    simp only [uncurry_j1]
    exact PickEst.near_zero_iff_norm.mp ((a.u_tip t).j1 a.levels.jet)

theorem s_tip (ht : Ev (t ∈ Icc 0 τ.P)) :
    Twin (buffer θ) ((A).tip.tip t) (τ.tip.tip t) (A).tip.s.uncurry τ.tip.s.uncurry where
  left := a.base.mono fun h => (h.of_le a.levels.tip).s.at trivial
  right := .of_forall (a.ref.reg.base.s.at trivial)
  jet j hj := by
    obtain ⟨r, _, hn⟩ := isCompact_Icc.exists_near ht
    have hc : ContinuousAt (fun x => (x.1 : Slot θ.a).pt x.2) (τ.frame r, r) :=
      (Slot.cd_pt (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
    have hz : Near (𝓝 (τ.frame r)) (τ.frame t) :=
      hn.map_nhds (a.ref.slots r trivial).fst.continuousAt
    have hy : Near (𝓝 (τ.frame r)) ((A).frame t) := by simpa using (a.frame t).add hz
    have hs := a.ref.reg.base.s.at (z := τ.tip.tip r) trivial
    have hs' := Signal.tends_of_iso (v := τ.tip.s) a.levels.pay a.setup.localS hs
    have hj' : (0 : ℕ∞ω) + j ≤ buffer θ := by rwa [zero_add, Nat.cast_le]
    simpa only [sub_self] using!
      ((hs'.iteratedFDeriv_right hj').near ((hy.prodMk hn).map_nhds hc)).sub
      ((hs.tendsCAt.iteratedFDeriv_right hj').near ((hz.prodMk hn).map_nhds hc))

theorem like : LikeFrame (Icc 0 τ.P) (A).tip τ.tip := by
  intro t ht
  apply PickEst.near_zero_iff_norm.mp
  have hw : Near (𝓝 (0 : WaveSlots θ)) (0 - 0) := by simp only [sub_self]; exact Near.const _
  exact (PickEst.near_zero_iff_norm.mpr a.rates).prodMk
    (((a.frame t).prodMk hw).prodMk ((a.s_tip ht).jar_pair (a.u_tip t) a.levels.lens))

variable [TipMakeAPI]

theorem ready : Ev ((A).tip.Prepared τ.P) := by
  have hs := a.close.safe a.ref a.periodic (a.base.mono fun h => h.of_le a.levels.tip)
  filter_upwards [hs, a.periodic, a.found.1, a.found.2.2.1] with _ hs hp ha hf
  have hd : 2 ≤ Kf := by have := a.levels.baseline; omega
  exact ⟨⟨hs.1.baseReg, fun _ _ => (hf.of_le (Nat.cast_le.mpr hd)).contDiffAt,
    fun t _ => ha.hasDerivAt t⟩, a.ref.pos, hp, hs.2.1⟩

theorem cast_like [SolveBoxAPI] : Like univ (D).tip τ.tip :=
  show Like univ ((A).tip.cast τ.P) τ.tip from
  SolveBoxAPI.cast_like (j := (A).tip) a.ref.valid (prepared a.ref) a.ref.law a.ready a.like

variable [FlowAPI] [CastAPI] [SolveBoxAPI]

theorem ok_fixed : Ok τ c D where
  live := by
    have hc := a.close
    have hc' : τ.CloseTip D :=
      ⟨hc.setup, hc.period, hc.damp, hc.cut, hc.rates, hc.frame, hc.j1⟩
    refine hc'.mkLive a.ref ?_
    filter_upwards [a.studio', a.shrink, a.smooth, a.canon, a.ready, a.base]
      with _ hs he hu hc hp hb
    obtain ⟨hp, hl⟩ := hp.cast a.ref.valid
    refine ⟨hs, he, hu, hc.1, hc.2, hp.periodic, hp.reg, ?_, hl⟩
    have hb' : ((A).tip.cast τ.P).Class Kf univ := ⟨hb.s, hb.u⟩
    have hq := FlowAPI.regular a.ref.valid hp.toFine (hb'.of_le a.levels.law) hl
    rw [interior_univ] at hq
    exact hq.of_le (Nat.le_succ _)
  norms := a.found.2.1
  red := Budget.little_base.mp a.found.2.2.2.seam
  rates := a.rates
  like := a.cast_like

theorem ok : Ok τ c (σ.retake e c) := by
  have h := a.ok_fixed
  refine ⟨?_, ?_, Bound.trans_little (.of_ev_eq ?_) h.red,
    Bound.trans_little (.of_ev_eq ?_) h.rates,
    fun _ ht => Bound.trans_little (.of_ev_eq ?_) (h.like _ ht)⟩
  · filter_upwards [h.live, a.eq] with _ h he; rwa [← he]
  · filter_upwards [h.norms, a.eq] with _ h he; rwa [← he]
  all_goals filter_upwards [a.eq] with _ he; rw [he]

end Ready

end

variable {B : Hy Box}

/-! ## Cubes -/

section
variable [Engine]

structure Pack (b : Budget) (k : ℕ∞) (τ : Take θ) (B : Hy Box)
    (σ : HC (Take θ)) (e : HC Phase) (c : HC Rates) : Prop where
  ref : τ.Live k
  dim : Ev (B.dim ≤ 32)
  ready : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
    Ready b k τ (vertex i σ) (vertex i e) (vertex i c)
  u : σ.u ≲g[b, (Iso (θ.xt / 11) univ).box B] 1
  s : σ.setup.localS ≲g[b, (Iso (θ.pct 90) univ).box B] 1
  seeds : B.N e ≲[b] 1
  norms : B.N c ≲[b] 1

variable {σ : HC (Take θ)} {e : HC Phase} {c : HC Rates}

namespace Pack

variable [PickAPI] (a : Pack b k τ B σ e c)
include a

local notation "A" => pre τ σ e c
local notation "D" => out τ σ e c

theorem picks : PickBounds b 0 B (A).rates (A).frame := by
  have hu := a.u.vertex (s := ∅) (.of_forall (fun h => (Finset.notMem_empty _ h).elim))
  refine PickAPI.cube (P := τ.P) (v := σ.u) (e := e) (c := c) (m := M)
    (by have := (room a.ref.valid).pick; omega)
    a.dim (fun i hi => (a.ready i hi).pickable) ?_ a.norms a.seeds (fun i hi => ?_)
  · exact (Iso_evValid.box B).sub a.u (hu.const_box Iso_evValid B)
  · simp
    ugrow []

omit [PickAPI] in
theorem eq : Ev (B.At (D = σ.retake e c)) :=
  ev_at.mpr fun i hi => (a.ready i hi).eq

variable [TipMakeAPI] [SolveBoxAPI]

theorem full :
    (σ.retake e c).slots ≲g[b, (Gauge.ofNorm.cube Kq univ).box B] 1 := by
  have r := room a.ref.valid
  have hl : Load b B univ (Kq + buffer θ) (A).tip 1 :=
    ⟨(gbound_box_ofNorm_iff ((Budget.PowClosed.const _).of_le a.dim)).mpr a.picks.rates,
      a.s.box_iso_of_le (r.cast.trans (r.aim.trans r.wires)), a.u.box_iso_of_le r.cast⟩
  have hcast : (D).slots ≲g[b, (Gauge.ofNorm.cube (Kq + 1) univ).box B] 1 :=
    SolveBoxAPI.cast a.ref.valid (a.dim.mono fun hd => hd.trans r.dim)
      (prepared a.ref) a.ref.law (j := (A).tip) (ev_at.mpr fun i hi => (a.ready i hi).ready)
      (fun i hi => (a.ready i hi).like) hl a.picks.slots
  refine GBound.box_congr (x := (D).slots) ?_
    (a.eq.mono fun he _ hi => by have h := congrArg Take.slots (he hi); exact h)
  exact hcast.map (.of_forall fun _ h f hf => Gauge.cube_of_le (h f hf) (Nat.le_succ _))

theorem bounds [CastAPI] [FlowAPI] : Bounds b B τ (σ.retake e c) where
  red := a.picks.seam.N_congr
    (a.eq.mono fun he _ hi => by have h := congrArg Take.red (he hi); exact h)
  rates := a.picks.rates.N_congr
    (a.eq.mono fun he _ hi => by have h := congrArg Take.rates (he hi); exact h)
  slots := a.full.map (.of_forall fun _ h f hf => Gauge.cube_of_le (h f hf) (by omega))
  sleeve := (sleeve a.ref B).of_like (fun i hi => (a.ready i hi).ok.like)

end Pack

variable [RegAPI]

omit [Engine] in
theorem boxed {u : HC Film} (r : Room (θ := θ)) (hu : u ≲g[b, (Low).box B] 1) :
    u ≲g[b, (Iso M univ).box B] 1 :=
  (hu.box_ws_tri.box_tri_of_le r.space r.period).box_tri_iso.box_iso_of_le
    (r.aim.trans (Nat.le_succ _))

theorem ordPack [Ha.ThermostatAPI] (h : τ.Live k) (hd : Ev (B.dim ≤ 32))
    (a : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Ordinary τ (vertex i σ) (vertex i c))
    (hu : σ.u ≲g[(Low).box B] 1)
    (hw : σ.setup.wires ≲g[(Ha.Setup.iso Pct).box B] 1)
    (hc : B.N c ≲ 1) :
    Pack .base k τ B σ τ.red c where
  ref := h
  dim := hd
  ready i hi := ordinary h (a i hi)
  u := boxed (room h.valid) hu
  s := (Ha.Wiring.iso_box_iff.mp hw 0).1
  seeds := by simp only [Box.N_const, Budget.bound_base]; exact .const _
  norms := Budget.bound_base.mpr hc

theorem laserPack (h : τ.Live ⊤) (hd : Ev (B.dim ≤ 16))
    (a : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      ∃ tc, K b τ tc (vertex i σ) (vertex i e) (vertex i c))
    (hu : σ.u ≲g[b, (Low).box B] 1) (he : B.N e ≲[b] 1) (hc : B.N c ≲[b] 1) :
    Pack b ⊤ τ B σ e c where
  ref := h
  dim := hd.mono fun hd => hd.trans (by decide)
  ready i hi := laser h (a i hi).choose_spec
  u := boxed (room h.valid) hu
  s := by
    obtain ⟨_, hs⟩ := s_iso (m := Pct) h le_top
    have hs : τ.setup.localS ≲g[b, Iso Pct univ] 1 :=
      ⟨_, .of_forall hs, b.of_bound (.const _)⟩
    refine (hs.const_box Iso_evValid B).box_congr (ev_at.mpr fun i hi => ?_)
    exact (a i hi).choose_spec.setup.mono fun he => congrArg Ha.Setup.localS he.symm
  seeds := he
  norms := hc

end

/-! ## Ordinary convergence of slots

We have order-zero infinitesimal control by the lens comparison.
For any one variation in the ordinary regime, we can also bound
through full order (singleton box, using the reference bounds).
Thus interpolate.
-/

variable [Engine] [RegAPI] [Ha.ThermostatAPI]
  {σ : Hy (Take θ)} {c : Hy Rates}

theorem single (h : τ.Live k) (hm : Pct ≤ k) (a : Ordinary τ σ c) :
    Pack .base k τ (Box.unit ∅) σ τ.red c := by
  have r := room h.valid
  have hu : σ.u ≲g[Iso M univ] 1 := by
    have hd := (small r a.u).iso_of_le (Nat.le_succ Smo)
    have hb := Iso_valid.bound_const (u_iso h)
    simpa using (Iso_evValid.add hd.bound hb).iso_of_le r.aim
  have hs : σ.setup.localS ≲g[Iso Pct univ] 1 := by
    have hb : τ.setup.localS ≲g[Iso Pct univ] 1 := Iso_valid.bound_const (s_iso h hm)
    simpa using Iso_evValid.add a.setup.localS.bound hb
  refine ⟨h, .of_forall (by simp [Box.dim]), fun _ _ => ordinary h a, hu.const_box Iso_evValid _,
    hs.const_box Iso_evValid _, ?_, ?_⟩
  · simp only [Box.N_const, Budget.bound_base]
    exact .const _
  · simp only [Box.N_const, Budget.bound_base]
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add ..)))
      (a.norms.bound.add (.const _))

variable [PickAPI] [TipMakeAPI] [SolveBoxAPI] [FlowAPI] [CastAPI]

theorem okOrd (h : τ.Live k) (hm : Pct ≤ k) (a : Ordinary τ σ c) :
    OkOrd τ c (σ.retake τ.red c) := by
  have ho := (ordinary h a).ok
  have hv : (Gauge.ofNorm.cube Kq univ : Gauge (ℝ → Slots θ)).Valid :=
    Gauge.ofNorm_valid.cube _ _
  refine ⟨ho, GBound.relay_negligible ?_ (room h.valid).relay convex_univ convex_univ
    (fun _ _ => subset_univ _) (fun t ht => (PickEst.near_zero_iff_norm.mpr (ho.like t ht)).snd.fst)⟩
  exact hv.evValid.sub (single h hm a).full.of_const_box (hv.bound_const (q_mem h))

public theorem api [ReadingAPI] : RetakeAPI where
  retake_self h := retake_self h
  ordinary := okOrd
  laser h a := (laser h a).ok
  ordinary_cube h _ hd a hu hs hc := (ordPack h hd a hu hs hc).bounds
  laser_cube h hd a hu he hc := (laserPack h hd a hu he hc).bounds

end Rerecord
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Rerecord.api

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
