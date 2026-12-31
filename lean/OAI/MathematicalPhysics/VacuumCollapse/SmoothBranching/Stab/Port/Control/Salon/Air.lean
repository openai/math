module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon.Net
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Packet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon

open Stabilization

/-!
# Macro loop: physical pulses and forecasts

Patching the actual Green kernels into a smooth net and verifying
the tail series used to charge individual pulses.

The actual coupled solver (`Calibrated.solve`) and its hypothesis
for inputs built from passive sends.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Port
  Stabilization.Branching.Stab.Port.Control

/-!
## Patching Green kernels into the smooth net

Take a standard registered collection of ports (active and passive).
On neighborhoods of their centers use the exact effective kernels from
the rig. These are smooth: the only singular term nearby would be the
direct diagonal term, kept out of the cross-kernel. We cut to globally
smooth kernels for estimates and profile solving; the recovered plays
will only need the kernel formulas in those neighborhoods.
-/

section Patch

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization.Branching.Stab.Port.Control.Design Stabilization.Branching.Stab.Port.Control.Design.Rig

variable [Rig]

/-- Right center and aperture convention, via matching germs. -/
structure Chart (a : Node) (c : Desk → Sky) : Prop where
  eqn : c =ᶠ[𝓝 0] sky a
  ripe : Ripe c c

namespace Chart

lemma exists_of [OK] [Node.Theory] {a : Node} (h : Admitted shell O a) :
    ∃ c, Chart a c := by
  obtain ⟨_, d, k, e⟩ := cutoff ((cd_spot h).mono fun _ p => p.1)
  exact ⟨_, e, ripe_std d k⟩

variable {a : Node} {c : Desk → Sky}

lemma at_zero (h : Chart a c) : c 0 = port a 0 :=
  h.eqn.self_of_nhds

lemma center (h : Chart a c) : Tendsto c (𝓝 0) (𝓝 (port a 0)) :=
  h.at_zero ▸ h.ripe.smooth.continuous.tendsto 0

lemma test (h : Chart a c) (f : Sky → ℂ) :
    eye (f ∘ c) = fixedTest shell a f :=
  (eye_congr (h.eqn.fun_comp f)).trans rfl

end Chart

variable {U : Type}

namespace Kernels

open Classical in
/-- Cross kernel germ (receiver then sender). -/
def transmission (P : ℕ) (q : ℂ) (i j : U) (z w : Sky) : ℂ :=
  (if i = j then 0 else (K w z : ℂ)) + tail P q (w, z)

/-- Propagation geometry in a system of zones. -/
structure Zones (P : ℕ) (Z : U → Set Sky) : Prop where
  area (i) : Z i ⊆ O
  later (i j) {z w} : z ∈ Z i → w ∈ Z j → Later shell O P w z
  quiet {i j} : i ≠ j → ∀ {z w}, z ∈ Z i → w ∈ Z j → Quiet shell O w z

/-- Exact kernel formulas in zones. -/
structure Faithful (P : ℕ) (q : ℂ) (Z : U → Set Sky) (k : Kernels U) : Prop
    extends Zones P Z where
  owe (i j) {z} : z ∈ Z i → k.owe i j z = R.S z j
  leak (i s) {z} : z ∈ Z i → k.leak i s z = look (R.C z) (carry P q s)
  cross (i j) {z w} : z ∈ Z i → w ∈ Z j →
    k.cross i j (z, w) = transmission P q i j z w

/-! ### Testing -/

variable {P : ℕ} {q : ℂ} {Z : U → Set Sky} {k : Kernels U}

lemma voice_pair (d : k.Smooth) (a b : Node) {r s : Desk → Sky}
    (ca : Chart a r) (cb : Chart b s) (i j : U) (u : ℂ) :
    eye (k.voice i j (point s u) ∘ r) =
      pairTest b a (fun p => k.cross i j p.swap) * u := by
  let f := fun z => eye ((fun w => k.cross i j (z,w)) ∘ s)
  have v : k.voice i j (point s 1) = f :=
    funext fun z => mul_one _
  have df : ContDiff ℝ ∞ f := v ▸ (point_cd cb.ripe.smooth 1).lift (d.cross i j)
  have t : eye (f ∘ r) = pairTest b a (fun p => k.cross i j p.swap) :=
    (ca.test f).trans (congrArg (fixedTest shell a) (funext fun z => cb.test _))
  rw [show k.voice i j (point s u) ∘ r = u • (f ∘ r) from funext fun _ => mul_comm ..,
    ← t, mul_comm _ u]
  exact eyeAt_smul (df.comp ca.ripe.smooth) _ 0

section

variable [OK] [Node.Theory] {a : U → Node} {c : U → Desk → Sky}
    (h : Faithful P q Z k) (pos : 0 < P) (hq : Disk P q)
    (adm : ∀ i, Admitted shell O (a i)) (zone : ∀ i, Z i ∈ 𝓝 (port (a i) 0))
include h pos hq adm zone

lemma Faithful.pair (i j : U) :
    pairTest (a j) (a i) (fun p => k.cross i j p.swap) = pass P q (a j) (a i) := by
  have eq : (fun p : Sky × Sky => k.cross i j p.swap)
      =ᶠ[𝓝 (port (a j) 0, port (a i) 0)] (fun p => transmission P q i j p.2 p.1) := by
    filter_upwards [continuousAt_fst (zone j), continuousAt_snd (zone i)]
      with p u v using h.cross i j v u
  rw [pair_congr (adm _) (adm _) eq, pass]
  rcases eq_or_ne i j with rfl|ne
  · rw [direct_zero le_rfl, Complex.ofReal_zero, zero_add]
    simp only [transmission, ↓reduceIte, zero_add]
    rfl
  simp only [transmission, ite_eq_right ne]
  have mem (l) := mem_of_mem_nhds (zone l)
  have dir := cd_kernel (h.quiet ne (mem i) (mem j))
  have t : ContDiffAt ℝ ∞ (tail P q) (port (a j) 0, port (a i) 0) :=
    cdComp (cd_tail pos (h.later i j (mem i) (mem j)) (hq.wide pos))
      (contDiffAt_const.prodMk contDiffAt_id)
  exact (pair_add (adm j) (adm i) (Complex.ofRealCLM.contDiff.comp_contDiffAt _ dir) t).trans
    (congrArg (· + ringBack P q (a j) (a i)) (pair_map (adm j) (adm i) dir Complex.ofRealCLM))

lemma Faithful.model [Fintype U] (chart : ∀ i, Chart (a i) (c i)) (d : k.Smooth) :
    Model P q a c k where
  credit i z := by
    funext j
    change eye (k.owe i j ∘ c i) * z = z * _
    rw [(chart i).test, mul_comm z]
    refine congrArg (· * z) ?_
    let L : V Rig.d →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
    have e : k.owe i j =ᶠ[𝓝 (port (a i) 0)] fun w => L (R.S w) :=
      mem_of_superset (zone i) fun _ v => h.owe i j v
    exact (fixed_congr (adm i) e).trans
      (fixed_map (adm i) (OK.regS.smooth (admitted_port (adm i))) L)
  level s u i := by
    let v (j) := k.voice i j (point (c j) (u j)) ∘ c i
    have dv (j) : ContDiff ℝ ∞ (v j) :=
      ((point_cd (chart j).ripe.smooth (u j)).lift (d.cross i j)).comp (chart i).ripe.smooth
    have sv : ContDiff ℝ ∞ (∑ j, v j) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun j _ => dv j
    have aeq : k.air s (points c u) i ∘ c i = k.leak i s ∘ c i + ∑ j, v j := by
      funext x
      simp only [air, Function.comp_apply, Pi.add_apply, Finset.sum_apply]
      rfl
    rw [aeq, level, readout]
    refine (eyeAt_add ((d.leak i s).comp (chart i).ripe.smooth) sv 0).trans (congrArg₂ (· + ·) ?_ ?_)
    · let L := seen (carry P q s)
      have e : k.leak i s =ᶠ[𝓝 (port (a i) 0)] fun z => L (R.C z) :=
        mem_of_superset (zone i) fun _ v => h.leak i s v
      exact ((chart i).test _).trans ((fixed_congr (adm i) e).trans
        (fixed_map (adm i) (OK.regC.smooth (admitted_port (adm i))) L))
    · refine (eye_sum fun j _ => dv j).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact (voice_pair d _ _ (chart i) (chart j) _ _ _).trans
        (congrArg (· * u j) (h.pair pos hq adm zone i j))

end

/-! ### Building cut kernels -/

lemma Arrive.smooth {k : Hy (Kernels U)} {k₀} (h : Arrive k k₀) : k₀.Smooth :=
  ⟨fun i j => (h.owe i j).smooth, fun i s => (h.leak i (.const s)).smooth,
    fun i j => (h.cross i j).smooth⟩

private def lane (j : Fin d) : V d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

private lemma ripe_look {C : Sky → V d} (h : Ripe C C) {x : Hy State} {x₀} (hx : x ≈> x₀) :
    Ripe (fun z => look (C z) x) (fun z => look (C z) x₀) := by
  have e (s : State) : (fun z => look (C z) s) = ∑ j, s j • (lane j ∘ C) := by
    funext z
    rw [look_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ (s j)
  have eh : @Eq (Hy (Sky → ℂ)) (fun z => look (C z) x)
      (∑ j, x j • (lane j ∘ C)) :=
    funext fun _ => e x
  rw [eh, e x₀]
  exact .sum _ fun j => (h.map (lane j)).smul (hx.apply j)

private def cut (P : ℕ) (C S : U → Sky → V d) (T : U → U → ℂ × Sky × Sky → ℂ)
    (q : ℂ) : Kernels U where
  owe i j z := S i z j
  leak i := {
    toFun := fun s z => look (C i z) (carry P q s)
    map_add' := fun _ _ => funext fun _ => by rw [map_add, map_add]; rfl
    map_smul' := fun _ _ => funext fun _ => by rw [map_smul, map_smul]; rfl }
  cross i j p := T i j (q,p)

open Metric

omit [Rig] in
private lemma tight {X : Type} [PseudoMetricSpace X] {x : X} {f : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, f y) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ ball x r, f y := by
  obtain ⟨s, pos, e⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds pos)] with r le y hy
  exact e ((mem_ball.mp hy).trans_le le)

variable [OK] [Node.Theory] {a : U → Node}
    (pos : 0 < P) (ready : GroupReady shell O P a) {q₀ : ℂ} (disk : Disk P q₀)

include pos ready disk
local notation "pt" i:max => port (a i) 0

private def clear (P : ℕ) (i j : U) (z w : Sky) :=
  Later shell O P w z ∧ (i ≠ j → Quiet shell O w z)

private lemma germ (i j : U) : ∀ᶠ p in 𝓝 (q₀, pt i, pt j),
    clear P i j p.2.1 p.2.2 ∧
    ContDiffAt ℝ ∞ (fun v => transmission P v.1 i j v.2.1 v.2.2) p := by
  have ai := (ready.ready i).toAdmitted
  have aj := (ready.ready j).toAdmitted
  have base : clear P i j (pt i) (pt j) :=
    ⟨OK.dance.later_origin aj ai (ready.later j i),
      fun ne => OK.dance.quiet_origin aj ai (ready.quiet ne.symm)⟩
  have safe : ∀ᶠ v in 𝓝 (pt j, pt i), clear P i j v.2 v.1 := by
    apply (OK.dance.later_nhds base.1).and
    rcases eq_or_ne i j with rfl|ne
    · exact .of_forall fun _ e => (e rfl).elim
    · exact (OK.dance.quiet_nhds (base.2 ne)).mono fun _ q _ => q
  filter_upwards [((continuous_snd.snd.prodMk continuous_snd.fst).tendsto _).eventually safe,
    (continuous_fst.norm.tendsto _).eventually (gt_mem_nhds (disk.wide pos))] with p c b
  refine ⟨c, ContDiffAt.add ?_ (cdComp (cd_tail pos c.1 b)
    (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)))⟩
  split
  · exact contDiffAt_const
  · exact cdComp Complex.ofRealCLM.contDiff.contDiffAt
      (cdComp (cd_kernel (c.2 ‹_›)) (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst))

variable [Fintype U]

lemma patch :
    ∃ (κ : ℂ → Kernels U) (Z : U → Set Sky),
      (∀ i, Z i ∈ 𝓝 (port (a i) 0)) ∧
      (∀ q, (κ q).Smooth) ∧
      (∀ {q : Hy ℂ}, q ≈> q₀ → Arrive (κ q) (κ q₀)) ∧
      (∀ᶠ q in 𝓝 q₀, Faithful P q Z (κ q)) := by
  have mo (i) := OK.dance.isOpen.eventually_mem
    (admitted_port (ready.ready i).toAdmitted)
  choose C cd cc ce using fun i => cutoff ((mo i).mono fun _ => OK.regC.smooth)
  choose S sd sc se using fun i => cutoff ((mo i).mono fun _ => OK.regS.smooth)
  have g := germ pos ready disk
  choose T td tc te using fun i j => cutoff ((g i j).mono fun _ e => e.2)
  let κ := cut P C S T
  have arr {q : Hy ℂ} {y} (h : q ≈> y) : Arrive (κ q) (κ y) :=
    ⟨fun i j => (ripe_std (sd i) (sc i)).map (lane j),
      fun i _ _ n => ripe_look (ripe_std (cd i) (cc i))
        (h.smul ((Near.const (act P)).clm_apply n)),
      fun i j => (ripe_std (td i j) (tc i j)).slice h⟩
  have u := eventually_all.mpr fun i => tight ((mo i).and ((ce i).and (se i)))
  have v := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    tight ((g i j).and (te i j))
  obtain ⟨r, hr, uni, pair⟩ := (eventually_mem_nhdsWithin.and (u.and v)).exists

  refine ⟨κ, fun i => ball (pt i) r, fun _ => ball_mem_nhds _ hr,
    fun q => (arr (.const q)).smooth, fun h => arr h, ?_⟩
  filter_upwards [ball_mem_nhds q₀ (show 0 < r from hr)] with q hq
  have spec (i j) {z w} (hz : z ∈ ball (pt i) r) (hw : w ∈ ball (pt j) r) :=
    pair i j (q,z,w) (max_lt (mem_ball.mp hq) (max_lt (mem_ball.mp hz) (mem_ball.mp hw)))
  exact ⟨⟨fun i _ hz => (uni i _ hz).1,
    fun i j _ _ hz hw => (spec i j hz hw).1.1.1,
    fun ne _ _ hz hw => (spec _ _ hz hw).1.1.2 ne⟩,
    fun i j _ hz => congrArg (lane j) (uni i _ hz).2.2,
    fun i s _ hz => congrArg (seen (carry P q s)) (uni i _ hz).2.1,
    fun i j _ _ hz hw => (spec i j hz hw).2⟩

end Kernels

end Patch

/-!
## Echo charges for actual senders

A pulse's direct contribution (`tap`) and credit to the unstable
state (`cash`) generate the entire positive-delay echo series at
repeated receivers.

We identify these series with the integral of the smooth tail kernels
for both active and passive pulses, which are mixtures on compact
surfaces or volumes. Thus we can use the *same* smooth loop with
physical pulses and the repeated-wave formulas.
-/

section Bill

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization.Branching.Stab.Port.Control.Design Stabilization.Branching.Stab.Port.Control.Design.Rig MeasureTheory

variable [Rig]

structure Bill where
  cash : State
  tap : Sky → ℂ

namespace Bill

variable (b : Bill)

def fee (z : Sky) : ℂ :=
  b.tap z - look (R.C z) b.cash

def echoes (P : ℕ) (q : ℂ) (z : Sky) : ℂ :=
  limUnder atTop fun n => ∑ k ∈ Finset.range n,
    q^(k+1) * b.fee (z.shift (period ((k+1)*P)))

def invoice (P : ℕ) (q : ℂ) (z : Sky) := b.tap z + b.echoes P q z

variable {X : Type} [MeasureSpace X]

def sample (c : X → Sky) (ρ : X → ℂ) : Bill where
  cash := duo fun i => ∫ x, side i (ρ x) • R.S (c x)
  tap z := Design.pack fun i => ∫ x, side i (ρ x) * K (c x) z

lemma sample_congr {c c' : X → Sky} {ρ : X → ℂ}
    (e : Set.EqOn c c' (Function.support ρ)) :
    sample c ρ = sample c' ρ := by
  unfold sample
  congr 1
  · refine congrArg duo (funext fun i => integral_congr_ae (.of_forall fun x => ?_))
    by_cases h : ρ x = 0
    · simp [h]
    simp only [e h]
  · funext z
    refine congrArg Design.pack (funext fun i => integral_congr_ae (.of_forall fun x => ?_))
    by_cases h : ρ x = 0
    · simp [h]
    simp only [e h]

lemma tap_zero (c : X → Sky) (z) : (sample c 0).tap z = 0 := by
  apply side_ext
  simp [sample]

end Bill

/-! ### Exact accounting -/

namespace Kernels

open Classical in
structure Charges {U : Type} (P : ℕ) (q : ℂ) (Z : U → Set Sky)
    (k : Kernels U) (j : U) (L : Dispatch Sky) (b : Bill) : Prop where
  cash : k.credit j L = b.cash
  invoice (i) {z} : z ∈ Z i →
    k.voice i j L z + (if i = j then b.tap z else 0) = b.invoice P q z

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {ρ : X → ℂ} (s : Dispatch.Density ρ)
include s

section
open Ultra.Extensions
omit [Rig]

private lemma compact_int {E : Type} [NormedAddCommGroup E]
    {f : X → E} (df : ∀ x ∈ tsupport ρ, ContinuousAt f x) (zero : ∀ x, ρ x = 0 → f x = 0) :
    Integrable f := by
  have d : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x ∈ tsupport ρ
    · exact df x h
    refine continuousAt_const (y := 0) |>.congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy using (zero y hy).symm
  exact d.integrable_of_hasCompactSupport (.of_support_subset_isCompact s.compact.isCompact
    (fun x hx => subset_tsupport _ (fun h => hx (zero x h))))

private lemma pair_int {f : X → ℂ} (d : ∀ x ∈ tsupport ρ, ContinuousAt f x) :
    Integrable (fun x => f x * ρ x) :=
  compact_int s (fun x h => (d x h).mul s.cd.continuous.continuousAt)
    (fun _ h => by rw [h, mul_zero])

private lemma pair_lim {f : ℕ → X → ℂ} {g : X → ℂ}
    (df : ∀ n x, x ∈ tsupport ρ → ContinuousAt (f n) x)
    (dg : ∀ x ∈ tsupport ρ, ContinuousAt g x)
    (h : ∀ x ∈ tsupport ρ, Tendsto (Function.uncurry f) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x * ρ x) atTop (𝓝 (∫ x, g x * ρ x)) := by
  obtain ⟨A, hA⟩ := s.compact.isCompact.exists_bound_of_continuousOn (f := g)
    (fun x hx => (dg x hx).continuousWithinAt)
  have int : Integrable ρ := s.cd.continuous.integrable_of_hasCompactSupport s.compact
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (pair_int s (df n)).aestronglyMeasurable)
    ?_ (int.norm.const_mul (A+1)) (.of_forall fun l => ?_)
  · have e : ∀ᶠ n in atTop, ∀ l ∈ tsupport ρ, ‖f n l‖ ≤ A+1 := by
      refine eventually_iff_near.mpr fun n hn => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      obtain ⟨l, hl, nl⟩ := s.compact.isCompact.exists_near hx
      exact (hn.prod_filter nl).ev ((h l hl).norm.eventually
        (ge_mem_nhds ((hA l hl).trans_lt (lt_add_one _))))
    filter_upwards [e] with n en
    refine .of_forall fun l => ?_
    by_cases hl : l ∈ tsupport ρ
    · exact (norm_mul ..).trans_le (mul_le_mul_of_nonneg_right (en l hl) (norm_nonneg _))
    · simp [image_eq_zero_of_notMem_tsupport hl]
  · by_cases hl : l ∈ tsupport ρ
    · exact ((h l hl).comp (tendsto_id.prodMk tendsto_const_nhds)).mul_const _
    · simp [image_eq_zero_of_notMem_tsupport hl]

end

namespace Faithful

variable [OK] {U : Type} {P : ℕ} {Z : U → Set Sky} {q : ℂ} {k : Kernels U} {j : U}
    (h : Faithful P q Z k) {c : X → Sky} (dc : Continuous c)
    (send : Set.MapsTo c (tsupport ρ) (Z j))

omit s [OK] in
private def line (c : X → Sky) (ρ : X → ℂ) : X → State := fun x => ρ x • dye (R.S (c x))

include h dc send

private lemma int : Integrable (line c ρ) := by
  refine compact_int s (fun x hx => s.cd.continuous.continuousAt.smul
    (dye.continuous.continuousAt.comp
      ((OK.regS.smooth (h.area _ (send hx))).continuousAt.comp dc.continuousAt)))
      (fun _ e => by rw [line, e, zero_smul])

private lemma cash :
    (∫ x, line c ρ x) = (Bill.sample c ρ).cash := by
  apply probe_ext
  intro i
  rw [← (view _).integral_comp_comm (int s h dc send), Bill.sample, view_duo]
  simp only [line, view_smul_dye, part_probe]

private lemma credit : k.credit j (.via c ρ) = (Bill.sample c ρ).cash := by
  rw [← cash s h dc send]
  funext l
  refine Eq.trans ?_ ((ContinuousLinearMap.proj l (R := ℝ)).integral_comp_comm (int s h dc send))
  refine integral_congr_ae (.of_forall fun x => ?_)
  change k.owe j l (c x) * ρ x = ρ x * _
  by_cases z : ρ x = 0
  · simp [z]
  rw [h.owe _ _ (send (subset_tsupport _ z)), mul_comm]
  rfl

omit h dc send s [OK] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
private lemma tap {z : Sky} (u : Integrable (fun x => K (c x) z * ρ x)) :
    (∫ x, K (c x) z * ρ x) = (Bill.sample c ρ).tap z := by
  apply side_ext
  intro b
  rw [← (side b).integral_comp_comm u, Bill.sample, side_pack]
  exact integral_congr_ae (.of_forall fun _ => (side_mul ..).trans (mul_comm ..))

private lemma fee {z : Sky} (u : Integrable (fun x => K (c x) z * ρ x)) :
    (∫ x, remainder K R (c x) z * ρ x) = (Bill.sample c ρ).fee z := by
  let L := look (R.C z)
  rw [Bill.fee, ← tap u, ← cash s h dc send, ← L.integral_comp_comm (int s h dc send),
    ← integral_sub u (L.integrable_comp (int s h dc send))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [line, remainder, Complex.ofReal_sub, sub_mul, L, map_smul, look_dye]
  rw [smul_eq_mul, mul_comm (ρ x)]

omit h [OK] in
private lemma tap_int {z : Sky}
    (d : ∀ w ∈ Z j, ContDiffAt ℝ ∞ (Function.uncurry K) (w,z)) :
    Integrable (fun x => K (c x) z * ρ x) :=
  pair_int s fun _ hx => Complex.continuous_ofReal.continuousAt.comp
    ((d _ (send hx)).continuousAt.comp_of_eq (dc.continuousAt.prodMk continuousAt_const) rfl)

variable {i : U} {z : Sky} (hz : z ∈ Z i)
include hz

private lemma term_int (n : ℕ) :
    (∫ x, term P n q (c x, z) * ρ x) =
      q^(n+1) * (Bill.sample c ρ).fee (z.shift (period ((n+1)*P))) := by
  have u := tap_int s dc send (z := z.shift (period ((n+1)*P)))
    fun w hw => OK.sound.smooth (free_delayed (p := (w,z))
      (h.later _ _ hz hw) (Nat.succ_pos n))
  rw [← fee s h dc send u, ← integral_const_mul]
  simp only [term, delayed, mul_assoc]

variable (pos : 0 < P) (disk : Disk P q)
include pos disk

omit s [NormedSpace ℝ X] [MeasureSpace X]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
private lemma tail_ct (x) (hx : x ∈ tsupport ρ) :
    ContinuousAt (fun x => tail P q (c x, z)) x :=
  (cd_tail (p := (c x, z)) pos (h.later _ _ hz (send hx)) (disk.wide pos)).continuousAt.comp_of_eq
    (continuousAt_const.prodMk (dc.continuousAt.prodMk continuousAt_const)) rfl

private lemma echoes :
    (∫ x, tail P q (c x, z) * ρ x) = (Bill.sample c ρ).echoes P q z := by
  let f (n : ℕ) (x : X) := term P n q (c x, z)
  have t : Continuous (fun x => (q, c x, z)) := by fun_prop
  have ct (n x) (hx : x ∈ tsupport ρ) : ContinuousAt (f n) x :=
    ((cd_term (p := (c x, z)) (h.later _ _ hz (send hx)) q n).continuousAt.comp_of_eq
      t.continuousAt rfl)
  have lim := pair_lim s (f := fun N x => ∑ n ∈ Finset.range N, f n x)
    (fun _ x hx => tendsto_finsetSum _ fun n _ => ct n x hx)
    (tail_ct h dc send hz pos disk)
    (fun x hx => by
      have m : Tendsto (fun v : ℕ × X => (Finset.range v.1, q, c v.2, z))
          (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (q, c x, z)) :=
        (tendsto_finset_range.comp tendsto_fst).prodMk ((t.tendsto x).comp tendsto_snd)
      simpa only [Function.comp_def, Function.uncurry, f] using!
        (tailLimit (p := (c x, z)) pos (h.later _ _ hz (send hx)) (disk.wide pos)).tendsto.comp m)
  symm
  apply Tendsto.limUnder_eq
  refine lim.congr (fun N => ?_)
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun n _ => pair_int s (ct n))]
  exact Finset.sum_congr rfl fun n _ => term_int s h dc send hz n

omit hz in
lemma charges :
    Charges P q Z k j (.via c ρ) (Bill.sample c ρ) where
  cash := credit s h dc send
  invoice i z hz := by
    rw [Bill.invoice, ← echoes s h dc send hz pos disk]
    have v : k.voice i j (.via c ρ) z = ∫ x, transmission P q i j z (c x) * ρ x := by
      unfold voice Dispatch.via
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp
      by_cases hx : ρ x = 0
      · simp [hx]
      rw [h.cross _ _ hz (send (subset_tsupport _ hx))]
    rw [v]
    rcases eq_or_ne i j with rfl|ne
    · simp only [transmission, ↓reduceIte, zero_add]
      exact add_comm ..
    simp only [transmission, ite_eq_right ne, add_zero, add_mul]
    have u := tap_int s dc send fun w hw => cd_kernel (h.quiet ne hz hw)
    rw [integral_add u (pair_int s (tail_ct h dc send hz pos disk)), tap u]

end Faithful
end Kernels

end Bill

/-!
## Putting kernels to work

Insert real devices, with isolated self-kernel patched exactly as in
the local through-node lemma, and densities realizing passive inputs.
Get a solution ("air"): ledger and device demands against the physical
forecasts. Passive readings refer to those same forecasts whenever
the corresponding input is dark. Thus using passive measurements in
the scalar test did not require a model of the real singular *passive*
self-interaction.

We keep both the no-kernel solve for external offsets, and the
pure tests for limiting scores.
-/

section Air

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization.Branching.Stab.Port.Control.Design Pole Stabilization.Branching.Stab.Port.Control.Design.Rig Stabilization

variable {I : Type} {n : ℕ}

/-! ### Physical interface -/

abbrev Pen := Sky → ℝ

def Pen.ink (ρ : Pen) : Sky → ℂ := Complex.ofReal ∘ ρ

variable [Rig]

structure Stamp (a : Node) (u : ℂ) (ρ : Hy Pen) : Prop where
  density : Ev (Dispatch.Density ρ.ink)
  close {S : Set Sky} : S ∈ 𝓝 (port a 0) → Ev (tsupport ρ.ink ⊆ S)
  weak {c} : Chart a c → Dispatch.Weak (Dispatch.via id ρ.ink) (point c u)

structure Dial (I : Type) (n : ℕ) where
  δ : ℝ
  r : ℝ
  dev : I → Device
  h : I → ℝ
  q : ℂ
  pen : Passive n → Pen
  offset : I → Strip
  due : State

structure Record (I : Type) (n : ℕ) where
  x : State -- carried mode
  beam : I → Strip -- active pulses
  act : Fin n → ℂ -- actuator coefficients
  ear : Passive n → Sky → ℂ -- receiver profiles

namespace Record

variable (g : Game I n) (d : Dial I n) (r : Record I n)

def amp := fader r.act

def bill : Slots I n → Bill
  | .inl i => .sample (sky (g.nodes (.inl i))) (r.beam i)
  | .inr p => .sample id (r.amp p • (d.pen p).ink)

def cup (p : Passive n) : ℂ :=
  g.k.readScale p * fixedTest shell (g.nodes (.inr p)) (r.ear p)

def out : Park.Ports n :=
  (r.act, fun p => r.cup g (.win p))

variable [Fintype I]

/-- Predicted readings from state and repeated emissions. -/
def forecast (z : Sky) : ℂ :=
  look (R.C z) r.x + ∑ j, (r.bill g d j).invoice g.P d.q z

def hear (i : I) : Strip :=
  d.offset i + r.forecast g d ∘ sky (g.nodes (.inl i))

end Record

variable [Fintype I]

structure Air (g : Game I n) (Z : Slots I n → Set Sky)
    (d : Dial I n) (r : Record I n) : Prop where
  ledger : r.x = carry g.P d.q (r.x + d.due + ∑ i, (r.bill g d i).cash)
  sends (i : I) :
    Sends (d.dev i) (d.h i) d.δ d.r (r.beam i) (r.hear g d i)
  passive (p) : d.pen p = 0 → Set.EqOn (r.ear p) (r.forecast g d) (Z (.inr p))
  sensors : g.border = true → ∀ j, r.cup g (.sensor j) = g.entry.1 j
  unbordered : g.border = false → r.act = 0

structure Calibrated (β : Budget) (g : Game I n) (d : Hy (Dial I n)) : Prop where
  good : g.Good
  q : d.q ≈> g.test.2
  disk : Ev (Disk g.P d.q)
  small (i) : Ev (|d.h i| ≤ 8)
  gain (i) : d.h i ≈> g.k.intensity i g.test.1
  time : Narrow β d.δ
  angle : Narrow β d.r
  design (i) : Device.Design β (d.dev i) (g.k.base i) d.r
  stamp (p) : Stamp (g.nodes (.inr p)) (g.strength p) (d.pen p)
  setup (i) : Setup β (d.offset i)
  cost : ‖d.due‖ ≲[β] 1

def Dial.Empty (d : Dial I n) := d.offset = 0 ∧ d.due = 0

structure Concert (β : Budget) (g : Game I n)
    (Z : Slots I n → Set Sky) (d : Hy (Dial I n)) (r : Hy (Record I n)) : Prop where
  air : Ev (Air g Z d r)
  zones : Kernels.Zones g.P Z
  patch (i) : Z i ∈ 𝓝 (port (g.nodes i) 0)
  state : ‖r.x‖ ≲[β] 1
  pulses (i) : Tame β (r.beam i)
  cost : ‖r.act‖ ≲[β] 1
  pure : Ev d.Empty →
    g.Score (r.out g) ∧ ∀ p, Tame .base (r.ear p)

/-! ### Recovering exact forecasts from fitted nets -/

namespace Net

variable {g : Game I n} {c : Slots I n → Desk → Sky} (Z : Slots I n → Set Sky)
    (d : Dial I n) (a : Net (g.format c))

def record (w : Bid I n) (y : I → Strip) : Record I n where
  x := carry g.P a.q w.state
  beam i := (a.jack i).emit (y i)
  act := w.act
  ear p := a.wave w y (.inr p)

structure Fit : Prop where
  chart (j) : Chart (g.nodes j) (c j)
  kernels : Kernels.Faithful g.P d.q Z a.toKernels
  plug (i) : Plug (g.nodes (.inl i)) (d.dev i) (g.k.base i) (d.h i) d.δ d.r g.ε (a.jack i)
  map (i) : ∀ l ∈ duty d.δ d.r, c (.inl i) l = sky (g.nodes (.inl i)) l ∧ c (.inl i) l ∈ Z (.inl i)
  sender (p) : a.passive p = Dispatch.via id (d.pen p).ink
  density (p) : Dispatch.Density (d.pen p).ink
  close (p) : tsupport (d.pen p).ink ⊆ Z (.inr p)
  offset (i) : Set.EqOn (a.f i) (d.offset i) (duty d.δ d.r)
  empty : d.Empty → a.f = 0
  q : a.q = d.q
  due : a.r = d.due
  target : a.target = g.entry.1
  pos : 0 < g.P
  disk : Disk g.P d.q

variable {Z d a} {w : Bid I n} {y : I → Strip}

lemma out_record (chart : ∀ j, Chart (g.nodes j) (c j)) :
    (a.record w y).out g = a.out w y :=
  Prod.ext rfl (funext fun _ =>
    congrArg (fun v : ℂ => _ * v) ((chart _).test _).symm)

namespace Fit

local notation "r" => a.record w y

variable [OK] (h : a.Fit Z d) {M t : ℝ} (s : a.Suitable M t)
    (p : a.Plays w y) (unit : w.2 = 1)

include h s p
omit [OK] in
lemma beam (i) :
    Sends (d.dev i) (d.h i) d.δ d.r ((r).beam i) (y i) :=
  (h.plug i).send (s.ready i) (p.trial.cd i)

include unit

lemma charges (j) :
    Kernels.Charges g.P d.q Z a.toKernels j (a.actual w y j) ((r).bill g d j) := by
  rcases j with i | i
  · have z := h.beam s p i
    have e : Bill.sample (c (.inl i)) ((r).beam i) = (r).bill g d (.inl i) :=
      Bill.sample_congr (fun l hl => (h.map i l (z.support hl)).1)
    rw [← e]
    exact h.kernels.charges (s.density p.trial i) (h.chart (.inl i)).ripe.smooth.continuous
      (fun l hl => (h.map i l ((closure_minimal z.support (duty_compact ..).isClosed) hl)).2)
      h.pos h.disk
  · have e : w.amp i = (r).amp i := by
      rcases i with _ | _ | _
      · rfl
      · rfl
      · exact unit
    rw [actual, e, h.sender, ← Dispatch.via_smul]
    have sub : tsupport ((r).amp i • (d.pen i).ink) ⊆ tsupport (d.pen i).ink :=
      closure_mono fun _ hn hz => hn (by rw [Pi.smul_apply, hz, smul_zero])
    exact h.kernels.charges (j := .inr i) (ρ := (r).amp i • (d.pen i).ink)
      ⟨(h.density i).cd.const_smul ((r).amp i), (h.density i).compact.of_isClosed_subset
        (isClosed_tsupport _) sub⟩
      continuous_id (sub.trans (h.close i)) h.pos h.disk

lemma wave (i) {z} (hz : z ∈ Z i) :
    a.wave w y i z + ((r).bill g d i).tap z = (r).forecast g d z := by
  classical
  have leak := h.kernels.leak i w.state hz
  rw [← h.q] at leak
  simp only [Net.wave, Kernels.air, Pi.add_apply, leak, Finset.sum_apply, Record.forecast,
    ← fun j => (h.charges s p unit j).invoice i hz, Finset.sum_add_distrib,
    add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left rfl]
  exact fun _ _ ne => ite_eq_right (Ne.symm ne)

lemma hear (i) : Set.EqOn ((r).hear g d i) (y i) (duty d.δ d.r) := by
  intro l hl
  have e := congrFun (s.feedback p i) l
  rw [unit, one_smul] at e
  obtain ⟨eq, m⟩ := h.map i l hl
  have tap : (a.jack i).echo (y i) l = ((r).bill g d (.inl i)).tap (c (.inl i) l) := by
    rw [eq]
    exact (h.plug i).early (s.ready i).regular.cd (h.beam s p i).toPacket hl
  simp only [Record.hear, Pi.add_apply, Function.comp_apply, ← eq, e,
    ← h.wave s p unit _ m, tap, h.offset i hl, add_assoc]
  rfl

lemma air : Air g Z d (a.record w y) where
  ledger := by
    have e := p.balance
    rw [unit, one_smul, h.due, Kernels.payment] at e
    simp only [← fun i => (h.charges s p unit i).cash, ← h.q]
    exact congrArg (carry g.P a.q) e
  sends i :=
    ⟨(h.beam s p i).toPacket, fun b => ((h.beam s p i).demand b).congr
      (fun _ hl => congrArg _ (h.hear s p unit i hl).symm)⟩
  passive i dark z hz := by
    rw [← h.wave s p unit _ hz, Record.bill, dark,
      show Pen.ink 0 = 0 by funext _; exact Complex.ofReal_zero,
      smul_zero, Bill.tap_zero, add_zero]
    rfl
  sensors b j := by
    rw [Record.cup, ← (h.chart _).test, ← h.target]
    change a.cup w y _ = _
    rw [p.sensor b, unit, one_mul]
  unbordered := p.unbordered

end Fit

end Net
namespace Net

variable {β : Budget} {g : Game I n} {c : Slots I n → Desk → Sky}
    {Z : Slots I n → Set Sky} {d : Hy (Dial I n)} {a : Hy (Net (g.format c))}
    {w : Hy (Bid I n)} {y : Hy (I → Strip)}

lemma TunedPlay.concert [OK] (v : TunedPlay β a w y) (fit : Ev (a.Fit Z d))
    (patch : ∀ i, Z i ∈ 𝓝 (port (g.nodes i) 0)) :
    Concert β g Z d (a.record w y) where
  air := (fit.and v.plays).mono fun ⟨h, ⟨p,u⟩, _, _, s⟩ => h.air s p u
  zones := ev_const.mp (fit.mono fun h => h.kernels.toZones)
  patch := patch
  pulses := v.source
  state := carry_bound ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall ((norm_fst_le _).trans (norm_fst_le _)))).trans v.bound)
    (fit.mono fun h => h.q.symm ▸ h.disk)
  cost := (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_fst_le _))))).trans v.bound
  pure e := by
    obtain ⟨s, t⟩ := v.pure ((fit.and e).mono fun ⟨h,p⟩ => ⟨h.empty p, h.due.trans p.2⟩)
    have chart := ev_const.mp (fit.mono fun h => h.chart)
    simp only [out_record chart]
    exact ⟨s, fun i => t (.inr i)⟩

/-! ### Building a fit -/

omit [Rig] [Fintype I] in
private lemma spill {X : Type} {l : Filter X} [l.IsCountablyGenerated]
    (p : Hy (X → Prop)) (h : ∃ᶠ x in l, Ev (p x)) : ∃ x : Hy X, Near l x ∧ Ev (p x) := by
  by_contra! e
  obtain ⟨s, s₁, s₂⟩ := exists_set_of_near (fun x => ¬p x)
    (fun x hx => ev_not.mpr (e x hx))
  exact h (mem_of_superset s₁ fun x hx => ev_not.mp (s₂.mono fun r => r x hx))

private lemma stable (chart : ∀ j, Ripe (c j) (c j))
    {k₀} (arrive : Kernels.Arrive a.toKernels k₀)
    (smooth : Ev a.toKernels.Smooth)
    (ready : ∀ i, ∀ᶠ M in atTop, ∀ t : ℝ, 0 < t → Ev ((a.jack i).Ready M t)) :
    ∃ (M : ℝ) (t : Hy ℝ), t ≈> 0 ∧ Ev (a.board.Stable (Fintype.card I) M t) := by
  have reg (i j) : ∀ᶠ M in atTop, Ev (Regular (a.board.K i j) M) := by
    have rc := (chart (.inl i)).prodMap (chart (.inl j))
    obtain ⟨B, b⟩ := tame_std_cap ((arrive.cross (.inl i) (.inl j)).comp rc).toTame 6
    filter_upwards [eventually_ge_atTop B] with M le
    exact (smooth.and b).mono fun e =>
      ⟨pull_smoothB rc (e.1.cross _ _), fun x => (e.2 x).trans le⟩
  obtain ⟨M, m, rd, crosses⟩ := ((eventually_ge_atTop 1).and ((eventually_all.mpr ready).and
    (eventually_all.mpr fun i => eventually_all.mpr (reg i)))).exists
  refine ⟨M, spill _ ?_⟩
  refine Frequently.filter_mono (Eventually.frequently ?_) (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [Ioc_mem_nhdsGT
    (ceiling_pos (n := Fintype.card I) (zero_le_one.trans m))] with t ht
  filter_upwards [eventually_all.mpr fun i => rd i t ht.1,
    eventually_all.mpr fun i => eventually_all.mpr (crosses i)] with _ r k
  exact ⟨⟨fun i _ => r i, fun i _ j _ => k i j, fun _ _ j => j.elim, fun j => j.elim⟩, m, ht.1,
    (Finset.card_univ).le, ht.2⟩

end Net

namespace Calibrated

variable {β : Budget} {g : Game I n} {d : Hy (Dial I n)} (h : Calibrated β g d)
include h

private lemma data (i) : ∃ f : Hy Strip, Ev (SmoothB f) ∧ Tame β f ∧
    Ev (Set.EqOn f (d.offset i) (duty d.δ d.r)) ∧ Ev (d.Empty → f = 0) := by
  by_cases e : Ev d.Empty
  · exact ⟨0, .of_forall SmoothB.zero, Tame.zero,
      e.mono (fun z => by rw [z.1]; exact fun _ _ => rfl), .of_forall fun _ => rfl⟩
  obtain ⟨_, a, b, c⟩ := patch_input h.time h.angle (h.setup i)
  exact ⟨_, a, b, c, ev_imp.mpr fun v => (e v).elim⟩

/-- Physical forecast loop, tame pulses and pure passive games. -/
theorem solve [OK] [Node.Theory] : ∃ (Z : Slots I n → Set Sky) (r : Hy (Record I n)),
    Concert β g Z d r := by
  have W := h.good.works
  have adm (j) := (W.ready.ready j).toAdmitted
  choose c chart using fun j => Chart.exists_of (adm j)
  have disk : Disk g.P g.test.2 := h.good.tested.1.1.2
  obtain ⟨κ, Z, patch, smooth, ripe, faith⟩ := Kernels.patch W.pos W.ready disk
  have model := faith.self_of_nhds.model W.pos disk adm patch chart (smooth _)
  choose u tame plug ready using fun i =>
    patch_jack W.margin W.le (adm (.inl i)) (W.mild i)
      h.time h.angle (h.design i) (h.small i)
  choose f fd tf fo fe using h.data
  let a : Hy (Net (g.format c)) := {
    toKernels := κ d.q
    q := d.q
    jack := fun i => u i
    f := fun i => f i
    r := d.due
    target := g.entry.1
    passive := fun p => .via id (d.pen p).ink }
  have sm : Ev a.toKernels.Smooth := .of_forall (smooth _)
  have arr := ripe h.q
  obtain ⟨M, t, t0, stable⟩ := Net.stable (a := a) (fun j => (chart j).ripe) arr sm ready
  have tuned : Net.Tuned β a M t (κ g.test.2) := by
    have weak (p) := (h.stamp p).weak (chart _)
    refine ⟨h.good, h.q, fun i => ?_, fun i => (plug i).mono fun e => e.bias,
      t0, ?_, weak, .const _, model, arr, tame, tf, h.cost⟩
    · exact (((h.gain i).pow 4).mul (.const _)).congr ((plug i).mono fun e => e.gain.symm)
    filter_upwards [sm, eventually_all.mpr fun p => (weak p).regular,
      eventually_all.mpr fd, stable] with _ e r f s
    exact ⟨e, r, f, fun j => (chart j).ripe, s⟩
  obtain ⟨_, _, play⟩ := tuned.solve
  refine ⟨Z, _, play.concert ?_ patch⟩
  filter_upwards [h.q.ev faith, h.disk, eventually_all.mpr plug,
    eventually_all.mpr fun j => duty_event h.time h.angle ((chart j).eqn.and
      ((chart j).center.eventually (eventually_mem_set.mpr (patch j)))),
    eventually_all.mpr fun p => (h.stamp p).density,
    eventually_all.mpr fun p => (h.stamp p).close (patch _),
    eventually_all.mpr fo, eventually_all.mpr fe] with _ k disk j map density close offset empty
  exact ⟨chart, k, j, fun i => map _, fun _ => rfl, density, close, offset,
    fun e => funext fun i => empty i e, rfl, rfl, rfl, W.pos, disk⟩

end Calibrated

end Air

/-!
## Passive shots

A shot specifies the sky pen and its (smooth) effect on the macro
equations, suitable for the forecast loop. Here is why the weak source
hypothesis holds for such pens built from pigment packets.
-/

section Shot

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization.Branching.Stab.Port.Control.Design Pigment MeasureTheory SmoothBranching.EAlg Stabilization.Branching.EAlg Bichar

local notation "G" => Ground (Ten ℝ)

/-- A template for a passive port. -/
def Shot (σ : Laser.Scale) (g : Met) (Q : V 4 → Ten ℝ) (a : Node) (T : ℝ)
    (u : ℂ) (ρ : Hy Pen) (F : Hy G) :=
  ∃ c : Hy ℝ, Complex.ofReal c ≈> u ∧ Ink σ g a c ρ ∧ Ev (F = send g Q T ρ)

variable {σ : Laser.Scale} {g : Met} {Q : V 4 → Ten ℝ} {a : Node} {T : ℝ} {u : ℂ}
    {ρ : Hy Pen} {F : Hy G}

lemma Shot.zero : Shot σ g Q a T 0 0 0 := by
  refine ⟨0, ?_, ⟨Tame.zero, ?_, ?_⟩, .of_forall ?_⟩
  · simp only [Complex.ofReal_zero]; exact .const _
  · intro _ _
    exact .of_forall (by simp)
  · intro _ _
    simp only [Pi.zero_apply, zero_mul, integral_zero, sub_self]
    exact near_zero_iff.mp (.const _)
  · intro
    funext t x
    simp [Pigment.send, PDE.periodize4, smear, slide]

lemma Shot.of_packet {c : Hy ℝ} (h : RawPacket σ g Q a T c F)
    (n : Complex.ofReal c ≈> u) : ∃ ρ : Hy Pen, Shot σ g Q a T u ρ F :=
  h.imp fun _ e => ⟨_, n, e⟩

lemma Shot.fresh [Pigment.API] (s : Shot σ g Q a T u ρ F)
    (h : Stroke g Q (a.spot g 0) T) :
    Fresh σ (track g (a.spot g 0) T) F := by
  obtain ⟨_, -, ink, e⟩ := s
  exact Pigment.API.fresh h ⟨_, ink, e⟩

lemma Pen.support (ρ : Pen) : tsupport ρ.ink ⊆ tsupport ρ :=
  closure_mono fun _ hn hz => hn ((congrArg Complex.ofReal hz).trans Complex.ofReal_zero)

private lemma Pen.project {ρ : Pen} (d : Dispatch.Density ρ.ink)
    {f : Sky → ℂ} (df : ContDiff ℝ ∞ f) (L : ℂ →L[ℝ] ℝ) :
    L (Dispatch.via id ρ.ink f) = ∫ z, ρ z * L (f z) := by
  rw [Dispatch.via, ← L.integral_comp_comm (d.int contDiff_id df)]
  exact integral_congr_ae (.of_forall fun z =>
    (congrArg L (mul_comm (f z) (ρ z : ℂ))).trans (L.map_smul (ρ z) _))

open Stabilization.Branching.Stab.Port.Control.Design.Rig
variable [Rig]

lemma Chart.linear_test {c : Desk → Sky} (h : Chart a c)
    {f} (df : ContDiff ℝ ∞ f) (L : ℂ →L[ℝ] ℝ) :
    fixedTest shell a (L ∘ f) = L (eye (f ∘ c)) := by
  have cd : ContDiff ℝ ∞ (fun w => f (c (0,w))) :=
    (df.comp h.ripe.smooth).comp (contDiff_const.prodMk contDiff_id)
  refine Eq.trans ?_ (mixed_map cd.contDiffAt L)
  exact mixed_congr ((h.eqn.symm.fun_comp (L ∘ f)).comp_tendsto
    (tendsto_const_nhds.prodMk_nhds tendsto_id))

lemma Shot.stamp (s : Shot σ shell.i Q a T u ρ F) : Stamp a u ρ := by
  obtain ⟨t, tu, h, _⟩ := s
  have close {S} (hs : S ∈ 𝓝 (port a 0)) : Ev (tsupport ρ.ink ⊆ S) :=
    (h.support _ hs).mono fun hh => ρ.support.trans hh
  have d : Ev (Dispatch.Density ρ.ink) :=
    (h.tame.cd.and (close (Metric.closedBall_mem_nhds _ one_pos))).mono fun ⟨d, v⟩ =>
      ⟨Complex.ofRealCLM.contDiff.comp d, (isCompact_closedBall ..).of_isClosed_subset
        (isClosed_tsupport _) v⟩
  refine ⟨d, close, fun {c} hc => ⟨d.mono fun e => e.regular contDiff_id, ?_⟩⟩
  intro f f₀ rf
  let Δ : Hy ℂ := Dispatch.via id ρ.ink f - t • eye (f ∘ c)
  have line (L : ℂ →L[ℝ] ℝ) : L Δ ≈> 0 :=
    (near_zero_iff.mpr (h.test (L ∘ f) (fun z _ => (rf.map L).jets z))).congr
      ((d.and rf.cd).mono fun ⟨d, df⟩ => by
        rw [show Δ = _ - _ from rfl, map_sub, map_smul, ← hc.linear_test df L,
          Pen.project d df]; rfl)
  have n : Δ ≈> 0 := ((line Complex.reCLM).prodMk (line Complex.imCLM)).map_nhds
    Complex.equivRealProdCLM.symm.continuous.continuousAt
  have sig := n.add (tu.mul (rf.comp hc.ripe).eye)
  rw [zero_add, mul_comm u] at sig
  exact sig.congr (.of_forall (sub_add_cancel _ _))

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon
