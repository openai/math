module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHL
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalGauge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeamAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.High -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Patch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI

-- internal

/-!
# Harmonic reduction: local existence and geometric uniqueness

[V] A6.4.

* Pure harmonic gauge wave reduction, with unscaled metric and
  cosmological term. Constraint propagation and completion of
  reduced wave data on the slice, local existence. Persistence
  near an endpoint under exact footprint assumptions via a net.
* Comparison by the wave uniqueness theorem applied to the
  reduced metrics (`Twin`); candidate local isometry `bridge`
  obtained by equating harmonic coordinates.
* APIs at end. Earliest obstruction and edge variants in
  `Extend` and `CrossAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false
open scoped Accelerate FastAdditive -- internal

noncomputable section

open Set Filter Topology

open ER Wave Wave.Energy -- internal

-- begin internal

section
/-!
## Harmonic reduction and local existence
-/

variable {Λ t : ℝ} {q : X 4} {x : X 3} {w w' : TenF} {S : Set (X 4)}
  {h k : X 3 → Mat 3} {J : ℕ∞}
  {g g' : Field4} {A A' : Harm} {l : ℕ∞}

lemma einstein_iff (hr : CAt 2 w q) (ht : Temporal (tensor w q))
    (hc : ∀ᶠ z in 𝓝 q, (pureGauge Λ).C w z = 0) :
    Einstein Λ (tensor w) q ↔ (pureGauge Λ).F w q = 0 := by
  refine (Frozen.vacuum_iff_unscaled hr ht (.const _) .rfl rfl rfl hc.self_of_nhds ?_).symm
  funext i
  exact (pd_congr i (show (pureGauge Λ).C w =ᶠ[𝓝 q] fun _ => 0 from hc)).trans (pd_const ..)

lemma subsidiary (hr : CAt 3 w q) (ht : Temporal (tensor w q))
    (hf : ∀ᶠ z in 𝓝 q, (pureGauge Λ).F w z = 0) :
    (pureGauge Λ).cF w ((pureGauge Λ).C w) q = 0 :=
  Frozen.propagate_unscaled hr (.const _) ht .rfl
    (.of_forall fun _ => rfl) .rfl hf

lemma qreg (Λ : ℝ) {v : Ten ℝ} (ht : Temporal (unpack v)) :
    (pureGauge Λ).qeq.Reg J q v :=
  Frozen.qeq_reg (Frozen.data_cAt (.const _) (.const _) (.const _)) ht

lemma Ready.reg2 (h : Ready Λ w q) : CAt 2 w q := h.reg.lower (by decide)

lemma acceleration (Λ : ℝ) (hr : CAt 2 w q) (ht : Temporal (tensor w q)) :
    (pureGauge Λ).F w q = 0 ↔
      pds [0, 0] w q = (pureGauge Λ).qeq.acc w q := by
  rw [Frozen.F_eq_acc _ ht hr, sub_eq_zero]; rfl

lemma Ready.eq (h : Ready Λ w q) : (pureGauge Λ).F w q = 0 :=
  (acceleration Λ h.reg2 h.temp).mpr h.wave

lemma Ready.vacuum (h : Ready Λ w q)
    (hc : ∀ᶠ z in 𝓝 q, (pureGauge Λ).C w z = 0) :
    Einstein Λ (tensor w) q :=
  (einstein_iff h.reg2 h.temp hc).mpr h.eq

lemma reduced_quiet (h : ∀ z ∈ S, Ready Λ w z)
    (h' : ∀ z ∈ S, Ready Λ w' z) :
    Quiet (wpOf ∘ tensor w) (w-w') (pd 0 (w-w')) S :=
  quiet_sub (Q := (pureGauge Λ).qeq)
    (fun z hz => (h z hz).reg2)
    (fun z hz => (h' z hz).reg2)
    (fun z hz => (qreg Λ (h z hz).temp).wp)
    (fun z hz => wp_good (h z hz).temp)
    (fun z hz => (qreg Λ (h z hz).temp).low _ rfl)
    (fun z hz => by rw [(h z hz).wave, (h' z hz).wave, sub_self, sub_self])

lemma subsidiary_quiet
    (red : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, Ready Λ w y) :
    Quiet (wpOf ∘ tensor w) ((pureGauge Λ).C w) (pd 0 ((pureGauge Λ).C w)) S := by
  let s := pureGauge Λ
  have h z hz := (red z hz).self_of_nhds
  have ht z hz : Temporal (unpack (w z)) := (h z hz).temp
  have coeff z hz : CAt 1 (s.cWave w) z :=
    Frozen.cWave_cAt (h z hz).reg2 (ht z hz) (.const _)
  have cg z hz : CAt 2 (s.C w) z := Frozen.C_cAt (h z hz).reg (ht z hz) (.const _)
  refine Quiet.of_linear (A := s.cWave w)
    ⟨fun z hz => (coeff z hz).fst,
      fun z hz => wp_good (ht z hz)⟩
    (fun z hz => (coeff z hz).continuousAt.snd.continuousWithinAt)
    cg (fun z hz => sub_eq_zero.mp ?_)
  exact (s.cF_eq_acc (ht z hz) (cg z hz)).symm.trans
    (subsidiary (h z hz).reg (ht z hz) ((red z hz).mono fun _ hy => hy.eq))

/-! ### Data completion and regularity -/

lemma value_temporal (hp : (h x).PosDef) :
    Temporal (unpack (value h x)) :=
  temporal_pack_adm _ one_pos hp

lemma value_high (hJ : 100 ≤ J) (hh : HLAt J h x) :
    HLAt J (value h) x := by
  have c (b) : CAt ⊤ (fun b : Mat 3 => pack (Mat.adm 1 0 b)) b :=
    pack_adm_cAt (.const _) (.const _) contDiffAt_id
  exact hh.post (le_trans (by decide) hJ) (Eventually.of_forall c)

lemma vel_high (hJ : 100 ≤ J) (hh : HLAt J h x) (hk : HLAt (J-1) k x)
    (hp : (h x).PosDef) : HLAt (J-1) (vel h k) x := by
  have h0 := value_high hJ hh
  have e : J - 1 + 1 ≤ J := (tsub_add_cancel_of_le (le_trans (by decide) hJ)).le
  have hd : HLAt (J-1) (fun y i => pd i (value h) y) x :=
    hlAt_pi.mpr (h0.pd (le_trans (by decide) hJ) e)
  let T (z : Ten ℝ × (Fin 3 → Ten ℝ) × Mat 3) := velocity z.1 z.2.1 z.2.2 0
  have low : (3 : ℕ∞) + 4 ≤ J - 1 :=
    le_trans (by decide) (tsub_le_tsub_right hJ 1)
  refine ((h0.of_le tsub_le_self).prodMk (hd.prodMk hk)).post (g := T) low ?_
  refine (continuousAt_fst.eventually (temporal_eventually (value_temporal hp))).mono fun z hz => ?_
  exact velocity_cAt contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd (.const _) hz

lemma Right.gauge (r : Right l g t A q) (Λ : ℝ) :
    (pureGauge Λ).C A.w q = 0 :=
  (Frozen.C_zero_iff (r.wave2.lower (by decide)) r.temp.metricAt.det rfl).mpr r.trace

lemma ready_of_right (r : ∀ᶠ z in 𝓝 q, Right l g t A z) (hv : Einstein Λ g (A.F q)) :
    Ready Λ A.w q := by
  have rq := r.self_of_nhds
  exact ⟨rq.wave20.lower (by decide), rq.temporal,
    (acceleration Λ rq.wave2 rq.temporal).mp
      ((einstein_iff rq.wave2 rq.temporal (r.mono fun _ r => r.gauge Λ)).mp (rq.vacuum hv))⟩

/-- After fixing the canonical initial lapse and shift, setting the
coordinate-time velocity to `vel` is equivalent to inducing
the prescribed data together with the harmonic constraint. -/
lemma velocity_iff (Λ : ℝ)
    (hr : CAt 1 w (X.cons t x))
    (hv : ∀ᶠ y in 𝓝 x, w (X.cons t y) = value h y)
    (hp : (h x).PosDef) (hs : (k x).Symm) :
    pd 0 w (X.cons t x) = vel h k x ↔
      (induced (X.cons t) (tensor w)).eval x = (h x, k x) ∧
      (pureGauge Λ).C w (X.cons t x) = 0 := by
  have h1 : (induced (X.cons t) (tensor w)).1 x = h x := by
    change pullMetric _ _ _ = _
    rw [pullMetric_cons, tensor, hv.self_of_nhds, value, unpack_adm _ _ hp.symm, Mat.slice_adm]
  simp only [CData.eval, Prod.mk.injEq, h1, true_and]
  exact sliceVelocity_iff_unscaled hr rfl (value_temporal hp) hs hv rfl

lemma slice_eq (e : data g t x = (h x, k x)) :
    (g (X.cons t x)).slice = h x :=
  (pullMetric_cons ..).symm.trans (congrArg Prod.fst e)

lemma data_pos (ht : Temporal (g (X.cons t x)))
    (e : data g t x = (h x, k x)) : (h x).PosDef :=
  slice_eq e ▸ ht.slice_posDef

lemma Right.value_eq (r : Right l g t A (X.cons t x))
    (e : data g t x = (h x, k x)) :
    A.w (X.cons t x) = Loc.value h x := by
  rw [Loc.value, ← slice_eq e, ← r.value rfl]
  exact (pack_unpack _).symm

lemma prepared_of_right
    (hr : ∀ᶠ y in 𝓝 x, Right l g t A (X.cons t y))
    (he : ∀ᶠ y in 𝓝 x, data g t y = (h y, k y)) :
    Prepared A.w t h k x := by
  have hv := (hr.and he).mono fun _ h => h.1.value_eq h.2
  have r := hr.self_of_nhds
  have hi := (induced_cons r.temporal).trans (r.slice_data.trans he.self_of_nhds)
  have hp := data_pos (r.orig rfl).temporal he.self_of_nhds
  have e2 : (induced (X.cons t) A.H).2 x = k x := congrArg Prod.snd hi
  have hs : (k x).Symm := e2 ▸ induced_symm _ (smooth_cons t).contDiffAt r.temp1.metricAt
  exact ⟨hv.self_of_nhds, (velocity_iff 0 (r.wave2.lower (by decide)) hv hp hs).mpr
    ⟨hi, r.gauge _⟩⟩

/-! ### Subsidiary system -/

def Initial (Λ t : ℝ) (w : TenF) (h k : X 3 → Mat 3) (x : X 3) : Prop :=
  Prepared w t h k x ∧ (h x).PosDef ∧ (k x).Symm ∧ ConstraintsAt Λ h k x

lemma initial_data (hr : Ready Λ w (X.cons t x))
    (hi : ∀ᶠ y in 𝓝 x, Initial Λ t w h k y) :
    (induced (X.cons t) (tensor w)).eval x = (h x, k x) ∧
      (pureGauge Λ).C w (X.cons t x) = 0 := by
  obtain ⟨hp, pos, sym, _⟩ := hi.self_of_nhds
  exact (velocity_iff Λ (hr.reg.lower (by decide)) (hi.mono fun _ i => i.1.1) pos sym).mp hp.2

lemma cons_cont : ContinuousAt (X.cons t) x :=
  (smooth_cons (n := 1) t).continuous.continuousAt

lemma tail_tendsto : Tendsto X.tail (𝓝 (X.cons t x)) (𝓝 x) := by
  have h := X.continuous_tail.continuousAt (x := X.cons t x)
  rwa [ContinuousAt, X.tail_cons] at h

lemma cons_tail_of (e : q 0 = t) : X.cons t q.tail = q := e ▸ X.cons_tail q

structure Armed (Λ t : ℝ) (w : TenF) (h k : X 3 → Mat 3) (q : X 4) : Prop where
  ready : ∀ᶠ z in 𝓝 q, Ready Λ w z
  init : ∀ᶠ y in 𝓝 q.tail, Initial Λ t w h k y

/-- The geometric constraints also give zero initial velocity
for the subsidiary system. -/
lemma Armed.floor (a : Armed Λ t w h k q) (e : q 0 = t) :
    (pureGauge Λ).C w q = 0 ∧ pd 0 ((pureGauge Λ).C w) q = 0 := by
  have hr := (tendsto_cons e).eventually a.ready
  have r := hr.self_of_nhds
  have hi := (hr.and a.init.eventually_nhds).mono fun _ h => initial_data h.1 h.2
  rw [← cons_tail_of e]
  have hc := a.init.self_of_nhds.2.2.2.congr (hi.mono fun _ h => congrArg Prod.fst h.1)
    (hi.mono fun _ h => congrArg Prod.snd h.1)
  exact ⟨hi.self_of_nhds.2, Frozen.pd_C_zero_unscaled r.reg2 r.temp (.const _)
    (.of_forall fun _ => rfl) rfl rfl hc (hi.mono fun _ h => h.2) r.eq⟩

lemma evolve_single (hr : ∀ᶠ z in 𝓝 (X.cons t x), Ready Λ w z)
    (hi : ∀ᶠ y in 𝓝 x, Initial Λ t w h k y) :
    ∀ᶠ z in 𝓝 (X.cons t x), Einstein Λ (tensor w) z := by
  have hc := quiet_initial (x := X.cons t x) ordConnected_univ (mem_univ _)
    (Armed Λ t w h k)
    ((hr.eventually_nhds.and (tail_tendsto.eventually hi.eventually_nhds)).mono
      fun _ h _ => ⟨h.1, h.2⟩)
    (subsidiary_quiet fun _ a => a.ready) (fun _ a => a.floor)
  exact (hr.and hc.eventually_nhds).mono fun _ h =>
    h.1.vacuum (h.2.mono fun z hz => hz (mem_univ _))

lemma tensor_temporal (hr : CAt J w q) (ht : Temporal (tensor w q)) :
    TemporalAt J (tensor w) q :=
  .of_metricAt (tensor_metricAt hr ht.lorentz.det) ht

/-! ### Existence in high regularity -/

lemma safe (Λ : ℝ) {z : Option (Fin 4) → Ten ℝ} (ht : Temporal (unpack (z none))) :
    SafeAt J (pureGauge Λ).qeq q z where
  wp := (continuousAt_snd.eventually (temporal_eventually ht)).mono fun _ ht =>
    ⟨(qreg Λ ht).wp, wp_good ht⟩
  low := (((continuous_apply none).comp continuous_snd).continuousAt.eventually
    (temporal_eventually ht)).mono fun _ ht => (qreg Λ ht).low _ rfl

lemma launch_data (Λ t : ℝ) (hJ : 100 ≤ J) (hh : HLAt J h x) (hk : HLAt (J-1) k x)
    (hp : (h x).PosDef) :
    ∃ w, Strong J (pureGauge Λ).qeq w (X.cons t x) ∧
      ∀ᶠ y in 𝓝 x, Prepared w t h k y := by
  obtain ⟨w, hw, hv, hp⟩ := Energy.launch (x := X.cons t x) (d := (value h, vel h k))
    (le_trans (by decide) hJ)
    (by rw [X.tail_cons]; exact value_high hJ hh)
    (by rw [X.tail_cons]; exact vel_high hJ hh hk hp)
    (safe Λ (by rw [X.tail_cons]; exact value_temporal hp))
  rw [X.tail_cons, X.cons_zero] at hv hp
  exact ⟨w, hw, hv.and hp⟩

/-! ### Persistence on exact footprints -/

lemma near_floor (P : X 3 → Prop) (h : q 0 = t → ∀ᶠ y in 𝓝 q.tail, P y) :
    ∀ᶠ z in 𝓝 q, z 0 = t → P z.tail := by
  by_cases e : q 0 = t
  · exact (X.continuous_tail.continuousAt.eventually (h e)).mono fun _ h _ => h
  filter_upwards [(continuous_apply 0).continuousAt.eventually (eventually_ne_nhds e)]
    with _ h hh using (h hh).elim

def HighData (J : ℕ∞) (g : Field4) (t : ℝ) (x : X 3) : Prop :=
  HLAt J (fun y => (data g t y).1) x ∧
  HLAt (J-1) (fun y => (data g t y).2) x

def HighSlice (J : ℕ∞) (w : TenF) (t : ℝ) (x : X 3) : Prop :=
  HLAt J (slice w t) x ∧ HLAt (J-1) (slice (pd 0 w) t) x

lemma HighSlice.eventually (h : HighSlice J w t x) : ∀ᶠ y in 𝓝 x, HighSlice J w t y :=
  h.1.eventually.and h.2.eventually

lemma high_slice (hJ : 100 ≤ J)
    (hr : ∀ᶠ y in 𝓝 x, Right l g t A (X.cons t y)) (h : HighData J g t x) :
    HighSlice J A.w t x := by
  let a x := (data g t x).1
  let b x := (data g t x).2
  have e (x) : data g t x = (a x, b x) := rfl
  have ev := hr.eventually_nhds.mono fun _ hr => prepared_of_right hr (.of_forall e)
  have hp := data_pos (hr.self_of_nhds.orig rfl).temporal (e _)
  exact ⟨(value_high hJ h.1).congr (ev.mono fun _ e => e.1),
    (vel_high hJ h.1 h.2 hp).congr (ev.mono fun _ e => e.2)⟩

/-- The harmonic metric persists at high regularity to `q` if
the old metric induces the appropriate data regularity near the
slice cut of the causal footprint. -/
theorem Net.high (n : Net S A.H t q) (hq : t < q 0) (hJ : 100 ≤ J)
    (r : ∀ z ∈ S, Right l g t A z)
    (hv : ∀ z ∈ S, Einstein Λ g (A.F z))
    (hi : ∀ y, (ST.coord S A.H).LeIn (cut S t) y q →
      y 0 = t → HighData J g t y.tail) :
    HLAt J A.H q := by
  have hr z (hz : z ∈ S) := (n.open_set.eventually_mem hz).mono (fun z => r z)
  obtain ⟨b, K, U, hb, hp, hn, hu⟩ := n.catches (fun z => z 0 = t → HighSlice J A.w t z.tail) (by
    intro y hy
    refine (near_floor (HighSlice J A.w t) ?_).mono fun _ hz _ => hz
    intro e
    exact (high_slice hJ ((tendsto_cons e).eventually (hr y hy.left_mem.1)) (hi y hy e)).eventually)
  have sub : U ⊆ S := hp.sub.trans hp.chart
  obtain ⟨v, hv, e⟩ := hp.gains (Q := (pureGauge Λ).qeq) (u := A.w)
    (le_trans (by decide) hJ)
    (fun z hz => (r z (sub hz)).wave20.lower (by decide))
    (fun z hz => safe Λ (r z (sub hz)).temporal)
    (fun z hz => (ready_of_right (hr z (sub hz)) (hv z (sub hz))).wave) hu hn
  have eq := hp.open_rel q (hn.2 _ (.refl n.mem hn.1))
  have slab_mem : slab (Icc t b) ∈ 𝓝 q :=
    (continuous_apply 0).continuousAt (Icc_mem_nhds hq hb)
  rw [nhdsWithin_eq_nhds.mpr slab_mem] at eq
  rw [nhdsWithin_eq_nhds.mpr eq] at e
  exact (hv.high.congr (g := A.w) (e.mono fun _ h => congrFun h none)).clm unpackCLM

/-! ## Comparison of reduced metrics -/

/-- Pointwise input to reduced metric uniqueness: equation and
agreement of data at floor time. -/
structure Twin (Λ t : ℝ) (w w' : TenF) (q : X 4) : Prop where
  a : Ready Λ w q
  b : Ready Λ w' q
  init : q 0 = t → w q = w' q ∧ pd 0 w q = pd 0 w' q

lemma Twin.floor (h : Twin Λ t w w' q) (e : q 0 = t) :
    (w-w') q = 0 ∧ pd 0 (w-w') q = 0 := by
  change w q - w' q = 0 ∧ pd 0 (fun z => w z - w' z) q = 0
  rw [pd_sub _ (h.a.reg.diff (by decide)) (h.b.reg.diff (by decide)),
    sub_eq_zero, sub_eq_zero]
  exact h.init e

lemma twin_slice {I : Set ℝ} (hi : I.OrdConnected) (ht : q 0 ∈ I)
    (near : ∀ᶠ z in 𝓝 q, z 0 ∈ I → Twin Λ (q 0) w w' z) :
    ∀ᶠ z in 𝓝 q, z 0 ∈ I → tensor w z = tensor w' z :=
  (quiet_initial hi ht _ near (reduced_quiet (fun _ h => h.a) (fun _ h => h.b))
    (fun _ h => h.floor)).mono fun _ hz he => congrArg unpack (sub_eq_zero.mp (hz he))

lemma Net.twin (n : Net S (tensor w) t q)
    (near : ∀ y, (ST.coord S (tensor w)).LeIn (cut S t) y q →
      ∀ᶠ z in 𝓝 y, t ≤ z 0 → Twin Λ t w w' z) :
    ∀ᶠ z in 𝓝 q, t ≤ z 0 → tensor w z = tensor w' z :=
  (n.zero _ near (reduced_quiet (fun _ h => h.a) (fun _ h => h.b))
    (fun _ h => h.floor)).mono fun _ hz he => congrArg unpack (sub_eq_zero.mp (hz he))

lemma twin_right (r : ∀ᶠ z in 𝓝 q, Right l g t A z)
    (hv : Einstein Λ g (A.F q)) (b : Ready Λ w' q)
    (hi : q 0 = t → Prepared w' t h k q.tail ∧
      ∀ᶠ y in 𝓝 q.tail, data g t y = (h y, k y)) :
    Twin Λ t A.w w' q := by
  refine ⟨ready_of_right r hv, b, fun e => ?_⟩
  obtain ⟨hw, he⟩ := hi e
  have p := prepared_of_right ((tendsto_cons e).eventually r) he
  rw [← cons_tail_of e]
  exact ⟨p.1.trans hw.1.symm, p.2.trans hw.2.symm⟩

/-- Verify twinhood on the desired side `P` near `q`, via vacuum in
the old metrics. Only if `q` lies on the floor do we need to
provide data agreement. -/
lemma near_twin (P : X 4 → Prop)
    (r : ∀ᶠ z in 𝓝 q, Right l g t A z)
    (r' : ∀ᶠ z in 𝓝 q, Right l g' t A' z)
    (hv : ∀ᶠ z in 𝓝 q, P z → Einstein Λ g (A.F z) ∧ Einstein Λ g' (A'.F z))
    (hi : q 0 = t → ∀ᶠ y in 𝓝 q.tail, data g t y = data g' t y) :
    ∀ᶠ z in 𝓝 q, P z → Twin Λ t A.w A'.w z := by
  have h : ∀ᶠ z in 𝓝 q, z 0 = t → ∀ᶠ y in 𝓝 z.tail, data g t y = data g' t y :=
    near_floor (fun x => ∀ᶠ y in 𝓝 x, _) fun e => (hi e).eventually_nhds
  filter_upwards [r.eventually_nhds, r'.eventually_nhds, hv, h]
    with z r r' hv hi hp
  let a y := (data g' t y).1
  let b y := (data g' t y).2
  exact twin_right (h := a) (k := b) r (hv hp).1 (ready_of_right r' (hv hp).2)
    fun e => ⟨prepared_of_right ((tendsto_cons e).eventually r') (.of_forall fun _ => rfl), hi e⟩

/-- Two harmonic gauges along the same slice. -/
structure Pair (l : ℕ∞) (g g' : Field4) (t : ℝ) (A A' : Harm) (x : X 3) : Prop where
  a : ∀ᶠ z in 𝓝 (X.cons t x), GoodAt l g t A z
  b : ∀ᶠ z in 𝓝 (X.cons t x), GoodAt l g' t A' z

/-- We can choose both gauges independently along the slice. -/
lemma pair {N : ℕ} (hN : 35 ≤ N) (g g' : Field4) (t : ℝ) :
    ∃ A A', ∀ x, TemporalAt N g (X.cons t x) → TemporalAt N g' (X.cons t x) →
      Pair (rank N) g g' t A A' x := by
  obtain ⟨A, h⟩ := along hN g t
  obtain ⟨A', h'⟩ := along hN g' t
  exact ⟨A, A', fun x a b => ⟨h _ rfl a, h' _ rfl b⟩⟩

/-- Candidate identification, right to left. -/
def bridge (A A' : Harm) := A.F ∘ A'.Y

lemma right_tendsto (h : Right l g t A q) (e : q 0 = t) :
    Tendsto A.F (𝓝 q) (𝓝 q) := by
  simpa only [ContinuousAt, h.fixed e] using h.reg.continuousAt

namespace Pair
variable (H : Pair l g g' t A A' x)
include H

local notation "p" => (X.cons t x)

lemma reg : CAt l (bridge A A') p := by
  have hl := H.b.self_of_nhds.left
  exact ContDiffAt.comp _ (by rw [hl.fixed rfl]; exact H.a.self_of_nhds.right.reg)
    (hl.reg.lower le_self_add)

lemma fixed : ∀ᶠ y in 𝓝 x, bridge A A' (X.cons t y) = X.cons t y := by
  filter_upwards [cons_cont.eventually (H.a.and H.b)] with y ⟨a, b⟩
  rw [bridge, Function.comp_apply, b.left.fixed rfl, a.right.fixed rfl]

lemma tendsto_Y : Tendsto A'.Y (𝓝 p) (𝓝 p) := by
  have h := H.b.self_of_nhds.left
  simpa only [ContinuousAt, h.fixed rfl] using h.reg.continuousAt

lemma side :
    ∀ᶠ z in 𝓝 p, (t ≤ bridge A A' z 0 ↔ t ≤ z 0) ∧
      (t < bridge A A' z 0 ↔ t < z 0) := by
  filter_upwards [H.b, H.tendsto_Y.eventually H.a] with _ b a
  exact ⟨a.right.side.trans b.left.side, a.right.strict.trans b.left.strict⟩

lemma a_right : ∀ᶠ z in 𝓝 p, Right l g t A z := H.a.mono fun _ H => H.right

lemma b_right : ∀ᶠ z in 𝓝 p, Right l g' t A' z := H.b.mono fun _ H => H.right

lemma side_iso {I : Set ℝ} (hi : I = Ici t ∨ I = univ)
    (hv : ∀ᶠ z in 𝓝 p, z 0 ∈ I → Einstein Λ g z ∧ Einstein Λ g' z)
    (hd : ∀ᶠ y in 𝓝 x, data g t y = data g' t y) :
    ∀ᶠ z in 𝓝 p, z 0 ∈ I → Iso g' g (bridge A A') z := by
  have mem {s s' : ℝ} (e : t ≤ s ↔ t ≤ s') : s ∈ I → s' ∈ I := by
    rcases hi with rfl | rfl
    · exact e.mp
    · exact fun _ => mem_univ _
  have tI : I.OrdConnected ∧ t ∈ I := by
    rcases hi with rfl | rfl
    · exact ⟨ordConnected_Ici, mem_Ici.mpr le_rfl⟩
    · exact ⟨ordConnected_univ, mem_univ _⟩
  have eq := twin_slice (q := p) (Λ := Λ) tI.1 tI.2 <|
    near_twin _ H.a_right H.b_right (by
      filter_upwards [H.a_right, H.b_right,
        (right_tendsto H.a_right.self_of_nhds rfl).eventually hv,
        (right_tendsto H.b_right.self_of_nhds rfl).eventually hv]
        with _ a b v v' hz using ⟨(v (mem a.side.symm hz)).1, (v' (mem b.side.symm hz)).2⟩)
      (fun _ => by rw [X.tail_cons]; exact hd)
  filter_upwards [H.b, H.tendsto_Y.eventually H.a, H.tendsto_Y.eventually eq]
    with _ b a eq hz
  exact b.left.trans a.right (eq (mem b.left.side.symm hz)).symm

lemma iso
    (hv : ∀ᶠ z in 𝓝 p, Einstein Λ g z ∧ Einstein Λ g' z)
    (hd : ∀ᶠ y in 𝓝 x, data g t y = data g' t y) :
    ∀ᶠ z in 𝓝 p, Iso g' g (bridge A A') z :=
  (H.side_iso (.inr rfl) (hv.mono fun _ h _ => h) hd).mono fun _ h => h (mem_univ _)

lemma future
    (hv : ∀ᶠ z in 𝓝 p, t ≤ z 0 → Einstein Λ g z ∧ Einstein Λ g' z)
    (hd : ∀ᶠ y in 𝓝 x, data g t y = data g' t y) :
    ∀ᶠ z in 𝓝 p, t ≤ z 0 → Iso g' g (bridge A A') z :=
  H.side_iso (.inl rfl) hv hd

end Pair

end

-- end internal

/-! ## Cauchy problem -/

public section
variable {Λ : ℝ} {g h : Field4} {t : ℝ} {x : X 3}

/-- Local existence of the original regularity. -/
theorem exists_solution {J : ℕ∞} (hJ : 100 ≤ J)
    {h k : X 3 → Mat 3} (hh : HLAt J h x) (hk : HLAt (J-1) k x)
    (hc : ∀ᶠ y in 𝓝 x, (h y).PosDef ∧ (k y).Symm ∧ ConstraintsAt Λ h k y)
    (t : ℝ) :
    ∃ g : Field4, TemporalAt 40 g (X.cons t x) ∧ HLAt J g (X.cons t x) ∧
      (∀ᶠ y in 𝓝 x, data g t y = (h y, k y)) ∧
      (∀ᶠ q in 𝓝 (X.cons t x), Einstein Λ g q) := /-impl-/ by
  have hp := hc.self_of_nhds.1
  obtain ⟨w, hw, hi⟩ := launch_data Λ t hJ hh hk hp
  have h0 : Temporal (tensor w (X.cons t x)) := by
    rw [tensor, hi.self_of_nhds.1]
    exact value_temporal hp
  have ht : TemporalAt 40 (tensor w) (X.cons t x) :=
    tensor_temporal (hw.high.cAt (le_trans (by decide) hJ)) h0
  have hr : ∀ᶠ q in 𝓝 (X.cons t x), Ready Λ w q := by
    filter_upwards [ht.eventually_temporal, hw.eventually, hw.solves] with q ht hw hs
    exact ⟨hw.high.cAt (le_trans (by decide) hJ), ht, hs⟩
  have hi : ∀ᶠ y in 𝓝 x, Initial Λ t w h k y := hi.and hc
  refine ⟨_, ht, hw.high.clm unpackCLM, ?_, evolve_single hr hi⟩
  filter_upwards [cons_cont.eventually hr, hi.eventually_nhds] with y hr hi
  exact (induced_cons hr.temp).symm.trans (initial_data hr hi).1

/-- Geometric local uniqueness in the classical category. -/
theorem unique_solution (hg : TemporalAt 35 g (X.cons t x))
    (hh : TemporalAt 35 h (X.cons t x))
    (hd : ∀ᶠ y in 𝓝 x, data g t y = data h t y)
    (he : ∀ᶠ q in 𝓝 (X.cons t x), Einstein Λ g q ∧ Einstein Λ h q) :
    ∃ f : X 4 → X 4, CAt 2 f (X.cons t x) ∧
      (∀ᶠ y in 𝓝 x, f (X.cons t y) = X.cons t y) ∧
      (∀ᶠ q in 𝓝 (X.cons t x), Iso g h f q) := /-impl-/ by
  obtain ⟨A, B, hAB⟩ := pair (N := 35) le_rfl h g t
  have p := hAB x hh hg
  exact ⟨_, p.reg.of_le (by decide), p.fixed,
    p.iso (he.mono fun _ e => e.symm) (hd.mono fun _ e => e.symm)⟩

/-- Geometric local uniqueness, one-sided. -/
theorem unique_future {N : ℕ} (hN : 35 ≤ N)
    (hg : TemporalAt N g (X.cons t x)) (hh : TemporalAt N h (X.cons t x))
    (hd : ∀ᶠ y in 𝓝 x, data g t y = data h t y)
    (he : ∀ᶠ q in 𝓝 (X.cons t x), t ≤ q 0 → Einstein Λ g q ∧ Einstein Λ h q) :
    ∃ f : X 4 → X 4, CAt (↑(N-15 : ℕ)) f (X.cons t x) ∧
      (∀ᶠ y in 𝓝 x, f (X.cons t y) = X.cons t y) ∧
      (∀ᶠ q in 𝓝 (X.cons t x), (t ≤ f q 0 ↔ t ≤ q 0) ∧ (t ≤ q 0 → Iso g h f q)) := /-impl-/ by
  obtain ⟨A, B, hAB⟩ := pair hN h g t
  have p := hAB x hh hg
  have i := p.future (he.mono fun _ e h => (e h).symm) (hd.mono fun _ e => e.symm)
  exact ⟨_, p.reg, p.fixed, (p.side.and i).mono fun _ e => ⟨e.1.1, e.2⟩⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
