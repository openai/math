module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Conversion.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Conversion

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Proof of conversion for ordinary shrinking spectral obstruction tests

Cf. IV, `iv:Hf3.4` (comparison of augmented and Eulerian returns).
Here we need only a transfer for the pinning argument. We keep the
paper's key point about conversion at intermediate regularity giving
dense image. Rather than intertwine spectral projections on scales of
different regularities, we directly convert slab **faults**. This
works also with external controls and does not require a separate
argument excluding a kernel carried on slots.

* Fix an augmented problem and an ordinary one, on the same shrinking
  chamber `ki`, with matching raw wave operator there. Any augmented
  solution ("song") gives an ordinary one by forgetting all but its
  Eulerian field: see `ordinary`. In particular, whole-line solutions
  with prescribed drives yield whole-line solutions with just the
  corresponding wave forces (`global`).

* **Density.** Consider zero-drive augmented solutions. The initial
  augmented state consists of a remainder pair (field, time derivative)
  and slots. The initial ordinary state (`raw` here at time 0) is the
  remainder pair plus the initial pair of cusp play. We want to target
  any value of `L` on ordinary states (continuous finite-dimensional
  linear reading at level 32), with arbitrarily regular augmented states.

  First, smoothing an ordinary state to arbitrarily high regularity can
  preserve finitely many continuous linear readings (`smooth`, by
  density of the higher chamber state and closedness of its image in
  finite dimensions). Moreover when starting at level `spine θ`, it
  can preserve blankness, i.e. vanishing of the tip jets up to depth
  plus 2 (depth plus 1 for velocity). Just add the jet to the readings.

  Second, if we set the slots to zero and use a blank remainder pair,
  then the ordinary pair equals the remainder one (`raw_blank`). In
  fact, the pair contributed by cusp play is always blank by
  `Voiced.blank`, so the ordinary pair here is also blank. Since the
  field solves the homogeneous equation, blankness gives vanishing
  even for the spacetime jet at the tip (`Backend.recover`). But the
  cusp contribution with slots and drive zero vanishes if this jet
  does (`dcusp_pair` and linearity).

  Now set slots zero and target `L` of the remainder pair as desired
  (with high regularity, by smoothing). Solve on the slab. In converting
  to the ordinary pair there's a discrepancy, the cusp contribution;
  it's blank and lies in the chamber state at `spine θ`. Smooth this
  discrepancy preserving blankness and `L`, and correct the augmented
  datum by subtracting it from the remainder pair. By the second point,
  this corrects the value of `L` exactly as desired (`density`).

* **Fault.** Over the complexification, prescribe the same augmented
  datum as a desired fault: z times the initial datum minus the endpoint
  after one period. Suppose it is attainable, using some regular drive
  which twists by z (the one-period shift sends the drive to z times
  itself). Take such a solution through two periods. Subtracting its
  shift from z times the solution gives, on the first period, another
  solution with the chosen initial datum and zero drive, so density
  identifies the ordinary fault's reading. Therefore we can attain this
  reading by an ordinary fault, using only the wave force of the same
  drive. See `Step` for the two faults' ingredients, `proof` for assembly.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open Stabilization.Branching

open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast SmoothBranching.Cx

variable {θ : Turf}

local notation "H" => Phase (Ten ℝ)

open Stabilization.Branching.Stab.Slab

variable {τ : Take θ} {x : Return SymIx} {r : ℝ}

lemma spine_big : (32 : ℝ) ≤ spine θ := by
  exact_mod_cast (show 32 ≤ spine θ from le_trans (by decide) spine_min)

section Ordinary

variable [Cusp.Engine] [RegAPI] [He.DampAPI] [DelayAPI] [RunAPI] [LabelAPI]

/-- On a compact aligned slab, a tune solves the ordinary machine
at ample regularity, with no smallness condition on the kick. -/
lemma ordinary (basic : τ.Basic) (base : x.Base r) (h : Matched τ x)
    {a b : ℝ} (hab : a < b) (ha : x.m.Aligned a)
    {s : Song θ} (hs : τ.TuneOn true (Icc a b) s) (hf : s.force.Per (Icc a b)) :
    x.m.Sol x.c (spine θ) (Icc a b) s.force s.u := by
  have hT := Span.Icc hab
  have h2 := hs.voiced.two basic
  refine ⟨?_, h.shop ▸ hs.fits, h2, ?_⟩
  · have h1 := toOne h2
    obtain ⟨_, hi⟩ := hs.smooth.mem_iso_compact hs.per hT isCompact_Icc
    obtain ⟨_, _, hg⟩ := Iso_tri (E := Ten ℝ) (spine θ)
    have ht := hg (Iso_of_le hi (spine_room basic.valid)) hs.per
    exact ⟨_, Wave_iff.mpr ⟨h1, Tri_ws_zero ht, Tri_ws_zero (Tri_dt ht h1 hT)⟩⟩
  · intro t ht
    have hr := base.post.ready.mono (subset_univ (Icc a b))
    have hw := Delay.window_Icc (z := b) ha
    have per := (op_tor hr base.est.layout.choice hw hT h2
      (tune_wave hs basic hT isCompact_Icc) ht).1
    have eq : EqOn (x.m.op s.u t) (s.force t) ki := by
      rw [hr.op_eq hw h2 ht]
      exact (h.raw _ _).trans (hs.eqn t ht)
    rw [h.shop]
    exact (copies_eqOn per (hf t ht) eq).mono
      (subset_closure.trans (le_of_eq closure_ballI))

lemma global [Tracks] [LawAPI] (basic : τ.Basic) (base : x.Base r) (h : Matched τ x)
    {s : Song θ} (hs : τ.Flows s) (hf : s.force.Per univ) :
    x.Global 32 s.force s.u := by
  intro a b hab
  obtain ⟨a', haa, ha, -⟩ := base.post.ready.window_univ a trivial
  have hv := ordinary basic base h (haa.trans_lt hab) ha
    ((hs.tune basic).mono (subset_univ _)) (fun t _ => hf t trivial)
  exact (hv.of_le spine_big).mono (Icc_subset_Icc_left haa)

end Ordinary

section Lift

open Filter Topology

/-- Smoothing preserving any finite list of continuous linear readings. -/
lemma smooth [Ha.StateAPI] (base : x.Base r)
    {s : ℝ} (hs : 20 ≤ s)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : H →ₗ[ℝ] F)
    (hL : ∀ {f : ℕ → H} {y}, (x.X s).Tendsto f atTop y →
      Tendsto (fun n => L (f n)) atTop (𝓝 (L y)))
    {y} (hy : (x.X s).mem y) (t : ℝ) :
    ∃ z, (x.X t).mem z ∧ L z = L y := by
  obtain ⟨st, hst⟩ := base.stencil
  let D (n : ℕ) : Drum := ⟨1, st, n, 1⟩
  have hD (n) : (D n).Good x.c := ⟨zero_lt_one, hst.out, hst.inner 0⟩
  have hu := StateAPI.low_tendsto base.fit.shop (hD 0) hs hy
  have valid : (x.X t).Valid := Shop.state_valid
  change L y ∈ valid.dom.map L
  exact (valid.dom.map L).closed_of_finiteDimensional.mem_of_tendsto
    (hL hu) (Eventually.of_forall fun n =>
      ⟨_, StateAPI.low_state (D := D n) base.fit.shop (hD n) hy _, rfl⟩)

lemma pass {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Gauge H} {f : ℕ → H} {y} (hf : p.Tendsto f atTop y)
    {L : H →ₗ[ℝ] F} (C : ℝ) (hL : ∀ {v A}, p v A → ‖L v‖ ≤ C * A) :
    Tendsto (fun n => L (f n)) atTop (𝓝 (L y)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (|C|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hf δ hd] with n hn
  rw [dist_eq_norm, ← map_sub]
  exact (hL hn).trans_lt (calc
    C * δ < (|C|+1) * δ :=
      mul_lt_mul_of_pos_right (by linarith [le_abs_self C]) hd
    _ = ε := mul_div_cancel₀ _ (by positivity))

lemma passL {s : ℝ} (hs : 32 ≤ s) {n : ℕ} {L : H →ₗ[ℝ] V n}
    (hL : ((x.X 32).op Gauge.ofNorm).mem L)
    {f : ℕ → H} {y} (hf : (x.X s).Tendsto f atTop y) :
    Tendsto (fun k => L (f k)) atTop (𝓝 (L y)) :=
  let ⟨C, _, h⟩ := hL
  pass hf C fun hv => h (Shop.state_of_le hv hs)

open SmoothBranching.Micro Stabilization.Branching.Micro

def jet (π : H →ₗ[ℝ] (V 3 → Ten ℝ)) (k : ℕ) (w : V 3) :
    H →ₗ[ℝ] (∀ i : Fin (k+1), ContinuousMultilinearMap ℝ (fun _ : Fin i.val => V 3) (Ten ℝ)) :=
  LinearMap.pi fun i =>
    (total (fun f => ContDiffAt ℝ (i.val : WithTop ℕ∞) f w)
      (fun f => iteratedFDeriv ℝ i.val f w)).comp π

lemma jet_eq {π k w y} (hy : ContDiffAt ℝ (k : ℕ) (π y) w) (i : Fin (k+1)) :
    jet π k w y i = iteratedFDeriv ℝ i.val (π y) w := by
  rw [jet, LinearMap.pi_apply, LinearMap.comp_apply]
  apply total_eq
  · intro _ _ h g; exact ⟨h.add g, iteratedFDeriv_add_apply h g⟩
  · intro a _ h; exact ⟨h.const_smul a, iteratedFDeriv_const_smul_apply h⟩
  · exact hy.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))

lemma jet_pass {p : Gauge H} {π : H →ₗ[ℝ] (V 3 → Ten ℝ)} {k : ℕ} {w : V 3}
    {s : ℝ} (hs : k + ((3:ℕ):ℝ) / 2 < s)
    (h : ∀ {u A}, p u A → TorBall (sob s) (π u) A)
    {f : ℕ → H} {y} (hf : p.Tendsto f atTop y) :
    Tendsto (fun n => jet π k w (f n)) atTop (𝓝 (jet π k w y)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  refine pass (L := (LinearMap.proj i).comp (jet π k w)) hf (jetEmbedC 3 k s) ?_
  intro v _ hv
  change ‖jet π k w v i‖ ≤ _
  rw [jet_eq ((h hv).contDiff hs).contDiffAt]
  exact (h hv).norm_iteratedFDeriv_le hs (Nat.le_of_lt_succ i.isLt) _

lemma jet_match {π k w y z} (hy : ContDiffAt ℝ (k : ℕ) (π y) w)
    (hz : ContDiffAt ℝ k (π z) w) (e : jet π k w y = jet π k w z) :
    EqJet k (π y) (π z) w := by
  refine ⟨hy, hz, fun i hi => ?_⟩
  have h := congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
  rw [jet_eq hy, jet_eq hz] at h
  exact h

lemma smooth_blank [Ha.StateAPI] (base : x.Base r)
    {n : ℕ} {L : H →ₗ[ℝ] V n} (hL : ((x.X 32).op Gauge.ofNorm).mem L)
    {y} (hy : (x.X (spine θ)).mem y) (hb : Blank τ 0 y)
    {t : ℝ} (ht : spine θ ≤ t) :
    ∃ z, (x.X t).mem z ∧ L z = L y ∧ Blank τ 0 z := by
  have fd (m : ℕ) :
      FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m => V 3) (Ten ℝ)) := by
    induction m with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ (V 3)
        (Ten ℝ)).symm.toLinearEquiv.finiteDimensional
    | succ m ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => V 3)
        (Ten ℝ)).symm.toLinearEquiv.finiteDimensional
  let a := Cusp.depth θ + 2
  let b := Cusp.depth θ + 1
  have ha : a + ((3:ℕ):ℝ)/2 < spine θ := by
    unfold a spine; push_cast; linarith
  have hd : b + ((3:ℕ):ℝ)/2 < spine θ - (1:ℝ) := by
    unfold b spine; push_cast; linarith
  let J := jet (LinearMap.fst ..) a (loc τ 0)
  let K := jet (LinearMap.snd ..) b (loc τ 0)
  obtain ⟨z, hz, e⟩ := smooth base ((show (20 : ℝ) ≤ 32 by norm_num).trans spine_big)
    (L.prod (J.prod K)) (by
      intro f u hf
      have hj : Tendsto (fun i => J (f i)) atTop (𝓝 (J u)) :=
        jet_pass (p := x.X (spine θ)) (π := LinearMap.fst ..) ha (fun h => h.2.1) hf
      have hk : Tendsto (fun i => K (f i)) atTop (𝓝 (K u)) :=
        jet_pass (p := x.X (spine θ)) (π := LinearMap.snd ..) hd (fun h => h.2.2) hf
      exact (passL spine_big hL hf).prodMk_nhds (hj.prodMk_nhds hk)) hy t
  change (L z, J z, K z) = (L y, J y, K y) at e
  rw [Prod.mk.injEq, Prod.mk.injEq] at e
  obtain ⟨_, hs⟩ := Shop.state_mem_of_le hz ht
  exact ⟨z, hz, e.1,
    (jet_match (hs.2.1.contDiff ha).contDiffAt hb.1.left e.2.1).trans hb.1,
    (jet_match (hs.2.2.contDiff hd).contDiffAt hb.2.left e.2.2).trans hb.2⟩

end Lift

/-! ## Density of raw pairs for zero drive -/

section Density

variable [Cusp.Engine] [Tracks]
variable [LawAPI] [Cusp.EmitAPI]

def raw (θ : Turf) (t : ℝ) : Song θ →ₗ[ℝ] H :=
  State.pair.comp (rawData t)

lemma slice_raw {s : Song θ} (basic : τ.Basic) (pos : 0 < τ.P)
    (hs : τ.TuneOn true τ.slab s) :
    (τ.slice 0 s).pair = raw θ 0 s - (τ.dcusp s).pair 0 := by
  have ht : (0 : ℝ) ∈ τ.slab := left_mem_Icc.mpr pos.le
  rw [hs.voiced.slice_sub basic ht, map_sub, hs.voiced.drift_pair basic ht]
  rfl

variable [CabinetAPI] [RunAPI] [RegAPI] [He.DampAPI] [Cusp.LocatorAPI] [Cusp.FlowAPI]

lemma raw_blank {s : Song θ} (basic : τ.Basic) (pos : 0 < τ.P)
    (hs : τ.TuneOn true τ.slab s) (hd : s.drive = 0)
    {y} (hb : Blank τ 0 y) (e : τ.slice 0 s = State.mk y 0) :
    raw θ 0 s = y := by
  have ht : (0 : ℝ) ∈ τ.slab := left_mem_Icc.mpr pos.le
  have hq : s.slots 0 = 0 := by rw [← LawAPI.slice_slots τ, e]; rfl
  have eq : raw θ 0 s = y + (τ.dcusp s).pair 0 :=
    sub_eq_iff_eq_add.mp (by rw [← slice_raw basic pos hs, e]; rfl)
  have blank : Blank τ 0 (s.u.pair 0) := by
    rw [← hs.voiced.raw_pair basic ht]
    change Blank τ 0 (raw θ 0 s)
    rw [eq]
    have hd' := hs.voiced.blank basic (.Icc pos) ht
    exact ⟨by simpa only [Pi.zero_apply, zero_add] using! hb.1.add hd'.1,
      by simpa only [Pi.zero_apply, zero_add] using! hb.2.add hd'.2⟩
  obtain ⟨_, b⟩ := Backend.from_basic basic
  have hu := b.recover pos .zero hs (congrArg Drive.force hd) blank
  have hv := dcusp_pair (s' := 0) basic (congrArg Drive.rates hd) hu hq
    (congrArg Drive.tape hd) hs.law Cusp.Input.DLaw.zero ht
  rw [eq, hv, map_zero, Ground.pair_zero, add_zero]

variable [LabelAPI] [DelayAPI] [Ha.StateAPI]

lemma density (basic : τ.Basic) (ready : τ.Ready) (base : x.Base r) (h : Matched τ x)
    {n : ℕ} {L : H →ₗ[ℝ] V n} (hL : ((x.X 32).op Gauge.ofNorm).mem L)
    {y} (hy : (x.X 32).mem y) (ℓ : ℝ) :
    ∃ e, (stGauge θ ℓ).mem e ∧
      ∀ ⦃s : Song θ⦄, τ.FlowOn true τ.slab s → s.drive = 0 → τ.slice 0 s = e →
        L y = L (raw θ 0 s) := by
  let t := max (spine θ : ℝ) (max θ.bottom ℓ)
  have ht : spine θ ≤ t := le_max_left _ _
  have lift {u j} (hu : (x.X t).mem u) (hj : j ≤ t) :
      (stGauge θ j).mem (State.mk u 0) := by
    obtain ⟨_, hu⟩ := Shop.state_mem_of_le hu hj
    exact ⟨_, LawAPI.st_iff.mpr
      ⟨h.shop ▸ hu, by rw [State.slots_mk, norm_zero]; exact Shop.state_valid.nonneg hu⟩⟩
  obtain ⟨z, hz, hzy⟩ := smooth base (by norm_num : (20 : ℝ) ≤ 32)
    L (passL le_rfl hL) hy t
  obtain ⟨v, hv, vd, v0⟩ := ready.ivp (fb := true) ready.pos .zero ready.bottom
    zero_lt_one Take.vol_valid.zero_mem (lift hz ((le_max_left ..).trans (le_max_right ..)))
  have tune := hv.tune basic .zero
  have sol := ordinary basic base h ready.pos Machine.aligned_zero tune
    (by rw [show v.force = 0 from congrArg Drive.force vd]; exact fun _ _ _ _ => rfl)
  have h0 := left_mem_Icc.mpr ready.pos.le
  have hr : (x.X (spine θ)).mem (raw θ 0 v) := by
    change (x.X _).mem ((rawData 0 v).pair)
    rw [tune.voiced.raw_pair basic h0]
    exact sol.pair_mem h0
  have hd : Blank τ 0 (raw θ 0 v - z) := by
    have e := slice_raw basic ready.pos tune
    rw [v0, State.pair_mk] at e
    rw [e, sub_sub_cancel]
    exact tune.voiced.blank basic (.Icc ready.pos) h0
  obtain ⟨w, hw, e, hb⟩ := smooth_blank base hL
    (Shop.state_valid.sub_mem hr (Shop.state_mem_of_le hz ht)) hd ht
  refine ⟨_, lift (Shop.state_valid.sub_mem hz hw)
    ((le_max_right ..).trans (le_max_right ..)), ?_⟩
  intro s hs sd s0
  have hu : τ.FlowOn true τ.slab (v - s) := Submodule.sub_mem _ hv hs
  have diff := raw_blank basic ready.pos (hu.tune basic .zero)
    (by rw [map_sub, vd, sd, sub_self]) hb (by
      rw [map_sub, v0, s0]
      apply State.ext <;> rw [map_sub] <;> simp)
  rw [map_sub] at diff
  rw [← diff, map_sub, map_sub] at e
  exact hzy.symm.trans (sub_right_injective e).symm

end Density

/-! ## Fault step -/

variable {f : Ground (Ten ℝ)} {a b : ℝ}

lemma prof (hf : Profile ⊤ f) (k : ℕ) (T) : f.Class k T :=
  fun _ _ _ => (hf.cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma iso (hf : Profile ⊤ f) (hab : a < b) (k : ℕ) :
    (Iso k (Icc a b)).mem f := by
  have h : f.Class k (Icc a b) :=
    prof hf k _
  exact h.mem_iso_compact (fun t _ => hf.per t) (.Icc hab) isCompact_Icc

variable [RegAPI]

lemma reg (hf : Profile ⊤ f) (hab : a < b) (r : ℝ) :
    (WS r 0 (Icc a b)).mem f := by
  obtain ⟨k, hk⟩ := exists_nat_ge r
  obtain ⟨_, hi⟩ := iso hf hab (k+1)
  obtain ⟨_, _, h⟩ := Iso_tri (E := Ten ℝ) k
  exact ⟨_, WS_of_le (Tri_ws_zero (h hi (fun t _ => hf.per t))) hk le_rfl⟩

lemma vol {d : Drive} (hp : τ.Spool d.tape) (hf : Profile ⊤ d.force)
    (hab : a < b) (r : ℝ) :
    ∃ R, 0 < R ∧ (τ.vol r (Icc a b) R).mem d := by
  obtain ⟨R, hR, c, hc⟩ := hp
  obtain ⟨u, hu⟩ := iso hf hab (θ.S * 98 / 100)
  obtain ⟨w, hw⟩ := reg hf hab (r-1)
  exact ⟨R, hR, max (max w u) (max c ‖d.rates‖),
    ⟨WS_valid.mono hw (le_sup_of_le_left le_sup_left),
     Iso_valid.mono hu (le_sup_of_le_left le_sup_right)⟩,
    (Cusp.tape_valid ..).mono hc (le_sup_of_le_right le_sup_left),
    le_sup_of_le_right le_sup_right⟩

variable [Tracks] [Stab.StateAPI]

lemma ivp (ready : τ.Ready)
    {d : Cx Drive} {v} (hp : ∀ w, τ.Spool (d w).tape)
    (hf : ∀ w, Profile ⊤ (d w).force)
    (hv : (stGauge θ θ.bottom).cx.mem v)
    (hb : 0 < b) :
    ∃ s : Cx (Song θ), ∀ w,
      τ.FlowOn true (Icc 0 b) (s w) ∧ (s w).drive = d w ∧ τ.slice 0 (s w) = v w := by
  have get (w) (hw : (stGauge θ θ.bottom).mem (v w)) :
      ∃ s, τ.FlowOn true (Icc 0 b) s ∧ s.drive = d w ∧ τ.slice 0 s = v w := by
    obtain ⟨_, hr, hd⟩ := vol (hp w) (hf w) hb θ.bottom
    exact ready.ivp (fb := true) hb .zero ready.bottom hr hd hw
  obtain ⟨s, hs, ds, zs⟩ := get 1 (st_valid.cx_mem.mp hv).1
  obtain ⟨t, ht, dt, zt⟩ := get (-Complex.I) (st_valid.cx_mem.mp hv).2
  refine ⟨Cx.pair s t, fun w => ?_⟩
  rw [Cx.pair_apply]
  exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hs) (Submodule.smul_mem _ _ ht),
    by rw [map_sub, map_smul, map_smul, ds, dt]; exact (Cx.formula ..).symm,
    by rw [map_sub, map_smul, map_smul, zs, zt]; exact (Cx.formula ..).symm⟩

variable [Cusp.Engine] [LawAPI] [Take.LawMajor]
variable [He.DampAPI] [DelayAPI] [RunAPI] [LabelAPI]

/-- Shift of a two-period song: record both returns. -/
structure Step (τ : Take θ) (x : Return SymIx) (s t : Song θ) : Prop where
  here : τ.FlowOn true τ.slab s
  there : τ.FlowOn true τ.slab t
  slice : τ.slice 0 t = τ.A (τ.slice 0 s) + τ.kick s.drive
  mem : (x.X 32).mem (raw θ 0 s)
  mem' : (x.X 32).mem (raw θ 0 t)
  eq : raw θ 0 t = x.A (raw θ 0 s) + x.kick s.force

lemma step (basic : τ.Basic) (ready : τ.Ready)
    (base : x.Base r) (h : Matched τ x)
    {s : Song θ} (hs : τ.FlowOn true (Icc 0 (τ.P + τ.P)) s)
    (hp : τ.Spool s.tape) (hf : Profile ⊤ s.force) :
    Step τ x s (Song.shift τ.P 1 s) := by
  have h0 := left_mem_Icc.mpr ready.pos.le
  have here : τ.FlowOn true (Icc 0 τ.P) s :=
    ready.restrict hs (Icc_subset_Icc_right (le_add_of_nonneg_right ready.pos.le)) .zero .zero
  have hb : τ.FlowOn true (Icc (0 + ((1:ℤ):ℝ)*τ.P) (τ.P + ((1:ℤ):ℝ)*τ.P)) s := by
    rw [zero_add]
    apply ready.restrict hs _ .zero (ready.start 1).stage
    rw [Int.cast_one, one_mul]
    exact Icc_subset_Icc_left ready.pos.le
  have there := Take.LawMajor.shift basic ready.pos .zero hb
  have tune := here.tune basic .zero
  have sol := (ordinary basic base h ready.pos Machine.aligned_zero tune
    (fun t _ => hf.per t)).of_le spine_big
  rw [← h.period] at sol
  have e : raw θ 0 s = s.u.pair 0 := tune.voiced.raw_pair basic h0
  have e' : raw θ 0 (Song.shift τ.P 1 s) = s.u.pair x.P :=
    ((there.tune basic .zero).voiced.raw_pair basic h0).trans (by
      rw [h.period]
      exact (pair_advance (((1:ℤ):ℝ)*τ.P) s.u 0).trans (by rw [Int.cast_one, one_mul, zero_add]))
  refine ⟨here, there, ?_, ?_, ?_, ?_⟩
  · rw [Take.LawMajor.slice_shift basic ready.pos .zero hb hp h0,
      Int.cast_one, one_mul, zero_add]
    exact ready.step here
  · rw [e]
    exact sol.pair_mem (left_mem_Icc.mpr base.pos.le)
  · rw [e']
    rw [Return.X, ← base.periodic.state 32 0, zero_add]
    exact sol.pair_mem (right_mem_Icc.mpr base.pos.le)
  · rw [e, e']
    exact (base.post.ready.mono (subset_univ _)).endpoint base.pos Machine.aligned_zero
      (sol.of_le (by norm_num)) rfl

public theorem proof
    [Ha.StateAPI] [CabinetAPI] [Cusp.LocatorAPI] [Cusp.EmitAPI] [Cusp.FlowAPI] :
    API where
  song := by
    intro _ _ h _ _ b m _ s f
    exact global h b m s f
  fault := by
    intro θ τ basic ready x r base h n L hL y hy ℓ
    have valid : (x.X 32).Valid := Shop.state_valid
    obtain ⟨hre, him⟩ := valid.cx_mem.mp hy
    obtain ⟨p, hp, getp⟩ := density basic ready base h hL hre ℓ
    obtain ⟨q, hq, getq⟩ := density basic ready base h hL him ℓ
    refine ⟨Cx.pair p q, st_valid.cx_mem.mpr (by rw [Cx.pair_re, Cx.pair_im]; exact ⟨hp, hq⟩), ?_⟩
    intro z d v ht hs hf hv fault
    obtain ⟨u, hu⟩ := ivp ready hs hf hv (add_pos ready.pos ready.pos)
    let g := z • u - Cx.map (Song.shift τ.P 1) u
    have step' (w) := step basic ready base h (hu w).1
      (by change τ.Spool (u w).drive.tape; rw [(hu w).2.1]; exact hs w)
      (by change Profile ⊤ (u w).drive.force; rw [(hu w).2.1]; exact hf w)
    have flow (w) : τ.FlowOn true τ.slab (g w) :=
      Submodule.sub_mem _ (step' (w*z)).here (step' w).there
    have zero (w) : (g w).drive = 0 := by
      simp only [g, Cx.sub_apply, Cx.smul_apply, Cx.map_apply, map_sub, sub_eq_zero, Song.drive_shift,
        (hu w).2.1, (hu (w*z)).2.1]
      exact congrArg (fun a : Cx Drive => a w) ht.symm
    have e (w) : τ.slice 0 (g w) = Cx.pair p q w := by
      rw [← fault]
      simp only [g, Cx.sub_apply, Cx.smul_apply, Cx.map_apply, map_sub, (step' w).slice,
        (hu w).2.1, (hu w).2.2, (hu (w*z)).2.2]
      rfl
    have mem (w) : (x.X 32).mem (raw θ 0 (g w)) := by
      rw [show g w = u (w*z) - Song.shift τ.P 1 (u w) from rfl, map_sub]
      exact valid.sub_mem (step' _).mem (step' w).mem'
    refine ⟨Cx.map (raw θ 0) g, valid.cx_mem.mpr ⟨mem _, mem _⟩, ?_,
      Cx.map (raw θ 0) u, valid.cx_mem.mpr ⟨(step' _).mem, (step' _).mem⟩, ?_⟩
    · exact Cx.ext_pair
        (getp (flow 1) (zero _) ((e _).trans (Cx.pair_re ..)))
        (getq (flow _) (zero _) ((e _).trans (Cx.pair_im ..)))
    · apply Cx.ext; intro w
      simp only [g, Cx.sub_apply, Cx.smul_apply, Cx.map_apply, Cx.add_apply, map_sub,
        (step' w).eq, ← (hu w).2.1]
      rw [sub_add_eq_sub_sub, add_sub_cancel]

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Conversion.proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Conversion
