module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlock
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

/-!
# Compiler implementation

Shared by:

* EBlockAPI (linearized block, correspondence of variations)
* EBlockCv (convergence)
* Secant (nonlinear correction).

First, some general Recipe API, including validity of its LF channels.
Then the compiler:

* Algebra of ports and drives. Support properties, in particular
  strictly delayed dependence. The constraint response within our
  formula for the forcing presents no problem: it just means two delays!
* The recipe can run as a smooth program of pointwise inputs,
  using the base settings only through pointwise `Data`.
* Correctness: reading, combining, and firing (including the
  constraint-response adjustment) yields exactly the settings' frozen
  coefficients. Hence also gives the correct residual and local
  linearization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

/-! ## Recipe tools -/

section
namespace Wave.Recipe
open Extensions
open Set _root_.Function _root_.Filter Topology

variable {ι χ : Type} [Fintype ι] [Fintype χ] {R : Recipe ι χ}
    {k : ℕ∞} {x : X 4} {K : Set (X 4 × (ι → ℝ))}
    {g : X 4 → ι → ℝ} {D : Set (X 4)}

local notation "J" => (Option (Fin 4) → ι → ℝ)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem refl_cAt (k : ℕ∞) (p : E) : CAt k (fun y => y) p :=
  contDiffAt_id

@[elab_without_expected_type]
theorem row_cAt {A : E → J →L[ℝ] ℝ} (h : CAt k A p) :
    CAt k (fun y => row (A y)) p :=
  CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ => h.clm_apply contDiffAt_const

@[elab_without_expected_type]
theorem column_cAt {A : E → (χ → ℝ) →L[ℝ] (ι → ℝ)} (h : CAt k A p) (j) :
    CAt k (fun y => column (A y) j) p :=
  h.clm_apply contDiffAt_const
end

/-- LF pairing decodes a row. -/
theorem row_dot (A : J →L[ℝ] ℝ) (v : J) :
    ∑ i, ∑ a, row A i a • v i a = A v := by
  classical
  have hv : ∑ i, ∑ a, v i a • (Pi.single i (Pi.single a 1) : J) = v := by
    funext i a
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [Pi.single_apply, ite_apply, -Fintype.sum_option]
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, row]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- LF forcing decodes a family of columns of a single map. -/
theorem force_columns (b : LinearBlock ι) (f : χ → LF ι) (A : (χ → ℝ) →L[ℝ] (ι → ℝ))
    (hc : b.channels = Finset.univ.toList.map f)
    (ha : ∀ j, (f j).act x = column A j) (u v) :
    b.force u v x = A (fun j => (f j).read u v) := by
  classical
  rw [LinearBlock.force, hc, List.map_map, Finset.sum_map_toList, Finset.sum_apply]
  rw [pi_eq_sum_univ' (fun j => (f j).read u v), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  funext i
  rw [Function.comp_apply, LF.force, ha]
  exact mul_comm ..

theorem jet_some (g : X 4 → ι → ℝ) (x : X 4) (i : Fin 4) :
    jet g (pd 0 g) x (some i) = pd i g x := by
  cases i using Fin.cases <;> rfl

theorem jet_cAt (hg : CAt (k+1) g x) :
    CAt k (jet g (pd 0 g)) x := by
  refine CAt.pi_iff.mpr ?_
  rintro (_ | i)
  · exact hg.lower le_self_add
  · simp only [jet_some]
    exact hg.pd i le_rfl

theorem cv_jet {x : ℋ (X 4)} {g : ℋ (X 4 → ι → ℝ)} {x₀ : X 4} {g₀ : X 4 → ι → ℝ}
    (hg : CvJet (k+1) g x g₀ x₀) :
    CvJet k (jet g (pd 0 g)) x (jet g₀ (pd 0 g₀)) x₀ := by
  refine CvJet.pi ?_
  rintro (_ | i)
  · exact hg.lower le_self_add
  · simp only [jet_some]
    exact hg.pd i le_rfl

/-! ### LF validity -/

theorem Reg.freeze (hr : R.Reg k K) {u} (hu : (x, u) ∈ K) (r) :
    (R.freeze r).Reg k x u where
  wp := hr.wp _ hu
  low j hj := (hr.low ((x, j), r) (show (x, j none) ∈ K from hj.symm ▸ hu)).left

theorem Reg.sensor_cAt (hr : R.Reg (k+1) K) (hg : CAt (k+1) g x)
    (hk : (x, g x) ∈ K) (j) : CAt k (R.lf g j).sensor x := by
  have s := CAt.pi_iff.mp (hr.sensor (x, jet g (pd 0 g) x) hk) j
  exact row_cAt (CAt.thenPost ((refl_cAt k x).prodMk (jet_cAt hg)) (s.fderiv_snd le_rfl))

theorem Reg.act_cAt (hr : R.Reg (k+1) K) (hg : CAt (k+1) g x)
    (hk : (x, g x) ∈ K) (j) : CAt k (R.lf g j).act x := by
  have s := hr.low ((x, jet g (pd 0 g) x), R.read g) hk
  exact column_cAt (CAt.thenPost
    (((refl_cAt k x).prodMk (jet_cAt hg)).prodMk (CAt.const (R.read g)))
    (s.fderiv_snd le_rfl)) j

omit [Fintype ι] [Fintype χ] in
theorem sensor_zero {j} (h : x ∉ R.supp j) (b : J) : R.sensor (x, b) j = 0 :=
  by_contra fun hm => h (subset_closure ⟨b, hm⟩)

section
omit [Fintype χ]

theorem lf_sensor_zero (g) {j} (h : x ∉ R.supp j) : (R.lf g j).sensor x = 0 := by
  funext i a
  simp only [lf, row, sensor_zero h, fderiv_const_apply, zero_apply, Pi.zero_apply]

theorem tsupport_lf_sensor (R : Recipe ι χ) (g) (j) :
    tsupport (R.lf g j).sensor ⊆ R.supp j :=
  closure_minimal (fun _ hm => by_contra fun h => hm (lf_sensor_zero g h)) isClosed_closure

theorem Quiet.act_zero (h : R.Quiet D) (hx : x ∈ D) (g j) :
    (R.lf g j).act x = 0 := by
  have eq (b : J) : (fun r => R.low ((x, b), r)) = (fun _ => R.low ((x, b), 0)) :=
    funext fun r => h x hx b r 0
  simp only [lf, column]
  rw [eq, fderiv_const_apply, zero_apply]
end

theorem dirZero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a b : E} (h : ∀ t : ℝ, f (a + t • b) = f a) :
    fderiv ℝ f a b = 0 := by
  by_cases hd : DifferentiableAt ℝ f a
  · refine (hd.along_line b).unique ?_
    simp only [h]
    exact hasDerivAt_const ..
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem Delay.act (g) {d} (h : R.Delay D d) (hx : x ∈ D)
    {j} (ha : (R.lf g j).act x ≠ 0) : ∀ y ∈ R.supp j, y 0 + d ≤ x 0 := by
  classical
  refine by_contra fun hm => ha ?_
  apply dirZero
  intro t
  exact h hx _ _ _ fun i hi => by
    have : i ≠ j := by rintro rfl; contradiction
    simp [this]

/-- Placement of all sensors. -/
structure Placed (R : Recipe ι χ) (D : Set (X 4)) : Prop where
  compact (j) : IsCompact (R.supp j)
  sub (j) : R.supp j ⊆ interior D

/-- Linearized channels can be used in a valid linear block. -/
theorem Reg.lf_valid (hr : R.Reg (k+1) K) (hs : R.Placed D)
    {d} (hd : 0 < d) (hl : R.Delay D d)
    (hg : COn (k+1) g D) (hk : ∀ x ∈ D, (x, g x) ∈ K) (j) :
    (R.lf g j).Valid k D where
  sensorCD := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases h : x ∈ R.supp j
    · have hx := interior_subset (hs.sub j h)
      exact hr.sensor_cAt (hg x hx) (hk x hx) j
    · exact CAt.congr (CAt.const 0)
        ((isClosed_closure.isOpen_compl.eventually_mem h).mono fun _ hy => lf_sensor_zero g hy)
  sensorCompact :=
    (hs.compact j).of_isClosed_subset (isClosed_tsupport _) (R.tsupport_lf_sensor g j)
  sensorSupp := (R.tsupport_lf_sensor g j).trans (hs.sub j)
  actCD x hx := hr.act_cAt (hg x hx) (hk x hx) j
  delay x hx y hy ha :=
    (lt_add_of_pos_right _ hd).trans_le (hl.act g hy ha x (R.tsupport_lf_sensor g j hx))

end Wave.Recipe
end

/-!
## Port properties

The carrier is a *fixed* upper bound (for fixed channels) on sensor support.
Unify all channel types: drives are regular, delayed w.r.t. carriers,
and mute off the channel region if scale actuators are locally constant.
Muting is only modulo the log-scale slot if there are scale channels,
since a constant log-scale increment is harmless when Lambda vanishes.
-/

namespace ER.Ports

open Wave Set Filter Topology

variable {s : Settings} {n : ℕ} {k : ℕ∞} {W D : Set (X 4)} {d : ℝ} {x : X 4}

theorem lower {g : TenF} {l : ℕ∞} (h : BlockOK k D s g) (hl : l ≤ k) :
    BlockOK l D s g := by
  obtain ⟨d, hd, hc⟩ := h.channels
  exact ⟨h.base.lower hl, ⟨_, hd, hc.lower hl⟩, h.field.lower hl, h.temporal⟩

theorem port_cases {P : Port → Prop}
    (hg : ∀ c ∈ s.gauge, P (gauge c))
    (hs : ∀ c ∈ s.scale, P (scale c))
    (hp : ∀ c ∈ s.cap, P (cap c))
    (hc : ∀ c ∈ s.constraint, P (constraint c))
    (hz : P ⟨0, 0, 0⟩)
    (j) : P (port s j) := by
  unfold port
  cases he : (ports s)[j]? with
  | none => exact hz
  | some p =>
    have hm := List.mem_of_getElem? he
    simp only [ports, List.mem_append, List.mem_map] at hm
    rcases hm with (((⟨c, h, rfl⟩ | ⟨c, h, rfl⟩) | ⟨c, h, rfl⟩) | ⟨c, h, rfl⟩)
    · exact hg _ h
    · exact hs _ h
    · exact hp _ h
    · exact hc _ h

def Port.carrier (p : Port) := tsupport p.m ∪ tsupport p.c

theorem Port.closed (p : Port) : IsClosed p.carrier :=
  (isClosed_tsupport _).union (isClosed_tsupport _)

/-- Drive sampled pointwise. -/
def send (b : Drive) (x : X 4) : Aux ℝ × ℝ × Ten ℝ :=
  (b.1 x, b.2.1 x, b.2.2 x)

/-- Scale actuators locally constant. -/
def Flat (s : Settings) (x : X 4) : Prop :=
  ∀ c ∈ s.scale, ∃ a : ℝ, c.act =ᶠ[𝓝 x] fun _ => a

/-- Zero drive at a point (modulo the log-scale slot if scale channels present). -/
def Mute (s : Settings) (b : Aux ℝ × ℝ × Ten ℝ) : Prop :=
  b.1 = 0 ∧ (s.scale = [] → b.2.1 = 0) ∧ b.2.2 = 0

structure PortGood (s : Settings) (k : ℕ∞) (W : Set (X 4)) (d : ℝ) (p : Port) : Prop where
  m : ContDiff ℝ k p.m
  c : ContDiff ℝ k p.c
  cd : ContDiff ℝ k (send p.drive)
  compact : IsCompact p.carrier
  sub : p.carrier ⊆ W
  delay (x : X 4) : ¬ (∀ y ∈ p.carrier, y 0 + d ≤ x 0) → send p.drive =ᶠ[𝓝 x] 0
  mute (x : X 4) : x ∉ W → Flat s x → ∀ᶠ y in 𝓝 x, Mute s (send p.drive y)

private theorem PortGood.of_local {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Channel ι E} (h : c.Good k W d)
    {p : Port} (hm : ContDiff ℝ k p.m) (hc : ContDiff ℝ k p.c)
    (hcd : ContDiff ℝ k (send p.drive)) (he : p.carrier = tsupport c.sensor)
    (hz : ∀ x, x ∉ tsupport c.act → send p.drive =ᶠ[𝓝 x] 0) :
    PortGood s k W d p := by
  refine ⟨hm, hc, hcd, he ▸ h.sensorCompact, he ▸ h.sensorSupp, fun x => ?_, ?_⟩
  · rw [he]
    exact fun hn => hz x fun hx => hn fun y hy => h.delay y hy x hx
  · intro x hx _
    refine (hz x fun ht => hx (h.actSupp ht)).mono fun y hy => ?_
    rw [hy]
    exact ⟨rfl, fun _ => rfl, rfl⟩

open Settings in
theorem portGood (h : s.Channels k W d) : ∀ j, PortGood s k W d (port s j) := by
  refine port_cases ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have hg := h.gauge c hc
    have hm : c.onAct gaugeAct ∈ s.auxCh := by
      rw [auxCh_def]
      exact List.mem_append_left _ (List.mem_map_of_mem hc)
    refine .of_local hg hg.sensorCD contDiff_const
      ((h.auxCh_on.actCD _ hm).prodMk (contDiff_const.prodMk contDiff_const))
      (by simp [Port.carrier, gauge]) (fun x hx => ?_)
    have hz := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (gaugeAct_ts _ ht))
    exact hz.prodMk .rfl
  · intro c hc
    have hg := h.scale c hc
    have hm : c.onAct scaleAct ∈ s.auxCh := by
      rw [auxCh_def]
      exact List.mem_append_right _ (List.mem_map_of_mem hc)
    have e : (scale c).carrier = tsupport c.sensor := by simp [Port.carrier, scale]
    refine ⟨hg.sensorCD, contDiff_const,
      (h.auxCh_on.actCD _ hm).prodMk ((h.scale_on.actCD _ hc).prodMk contDiff_const),
      e ▸ hg.sensorCompact, e ▸ hg.sensorSupp, fun x => ?_, ?_⟩
    · rw [e]
      intro hn
      have hx : x ∉ tsupport c.act := fun ht => hn fun y hy => hg.delay y hy x ht
      have hz := notMem_tsupport_iff_eventuallyEq.mp hx
      exact (scaleAct_zero hz).prodMk (hz.prodMk .rfl)
    · intro x _ hs
      obtain ⟨_, ha⟩ := hs _ hc
      exact (scaleAct_zero ha).mono fun _ ht => ⟨ht, fun he => by simp [he] at hc, rfl⟩
  · intro c hc
    have hg := h.cap c hc
    exact .of_local hg hg.sensorCD contDiff_const
      (contDiff_const.prodMk (contDiff_const.prodMk hg.actCD))
      (by simp [Port.carrier, cap]) fun x hx =>
        .prodMk .rfl (.prodMk .rfl (notMem_tsupport_iff_eventuallyEq.mp hx))
  · intro c hc
    have hg := h.constraint c hc
    refine .of_local hg contDiff_const hg.sensorCD
      (contDiff_const.prodMk (contDiff_const.prodMk hg.actCD.neg))
      (by simp [Port.carrier, constraint]) (fun x hx => ?_)
    have hz := (notMem_tsupport_iff_eventuallyEq.mp hx).neg
    rw [neg_zero] at hz
    exact .prodMk .rfl (.prodMk .rfl hz)
  · exact ⟨contDiff_const, contDiff_const, contDiff_const (c := 0),
      by simp [Port.carrier], by simp [Port.carrier], fun _ _ => .rfl,
      fun _ _ _ => Eventually.of_forall fun _ => ⟨rfl, fun _ => rfl, rfl⟩⟩

theorem supp_sub (s : Settings) (j : Fin n) : (s.recipe n).supp j ⊆ (port s j).carrier := by
  refine closure_minimal ?_ (port s j).closed
  rintro x ⟨b, hb⟩
  by_contra hx
  have hm : (port s j).m x = 0 :=
    by_contra fun h => hx (Or.inl (subset_closure h))
  have hc : (port s j).c x = 0 :=
    by_contra fun h => hx (Or.inr (subset_closure h))
  apply hb
  change sense s _ _ _ = 0
  simp [sense, senseRaw, hm, hc]

theorem placed (h : s.Channels k (interior D) d) (n) : (s.recipe n).Placed D where
  compact j := (portGood h j).compact.of_isClosed_subset isClosed_closure (supp_sub s j)
  sub j := (supp_sub s j).trans (portGood h j).sub

theorem send_drive (r : Fin n → ℝ) (x) :
    send (drive s r) x = ∑ j, r j • send (port s j).drive x := by
  let eval : Drive →ₗ[ℝ] Aux ℝ × ℝ × Ten ℝ :=
    ⟨⟨fun b => send b x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change eval (drive s r) = _
  rw [drive, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul eval _ _

/-!
## The pointwise program

Sensor and low term depend on base settings through pointwise base data:
the sensor is just `scan`; for the low term we need `data`, computed by merging
base data with the `gain` from the readings. We prove:

* support and delay properties. The only nonlocal effect in turning the drive
  into the gain is the constraint feedback; this too respects the delay.
* smooth dependence with fixed channels, and validity of the merge formula
  (splitting the gradient slot needs differentiability).
-/

open Wave.Recipe Function

abbrev Jet1 := Option (Fin 4) → Ten ℝ
abbrev Reads (n : ℕ) := Fin n → ℝ

def scan (s : Settings) (n : ℕ) (x : X 4) (p : Data ℝ) (b : Jet1) : Reads n :=
  fun j => senseRaw (port s j) x p.a b

theorem sensor (b : Jet1) :
    (s.recipe n).sensor (x, b) = scan s n x (s.base.data x) b := rfl

/-- Pointwise data entering Einstein's quasilinear symbol. -/
def data (s : Settings) (x : X 4) (r : Fin n → ℝ) : Data ℝ :=
  (frozen s (drive s r)).data x

theorem low (r : Fin n → ℝ) (b) : (s.recipe n).low ((x, b), r) =
    qsym.low (data s x r, b) := rfl

/-- The fixed (base-independent) input to merge with local data. -/
def gain (s : Settings) (x : X 4) (r : Fin n → ℝ) : Data ℝ :=
  let b := drive s r
  Data.mk (b.1 x) (grad4 b.1 x) (b.2.1 x) (b.2.2 x - s.law.ic (constraintGain b.1) x)

/-- Merge base data with gain; the latter uses the lambda slot for a log-scale increment. -/
def merge (p q : Data ℝ) : Data ℝ :=
  Data.mk (p.a + q.a) (p.da + q.da) (p.lam * Real.exp (2 * q.lam)) (p.f + q.f)

theorem ports_eq {t : Settings} (h : SameChannels s t) : ports s = ports t := by
  unfold ports; rw [h.gauge, h.scale, h.cap, h.constraint]

theorem portCount_eq {t : Settings} (h : SameChannels s t) : s.portCount = t.portCount :=
  congrArg List.length (ports_eq h)

theorem port_eq {t : Settings} (h : SameChannels s t) : port s = port t := by
  unfold port; rw [ports_eq h]

theorem scan_eq {t : Settings} (h : SameChannels s t) : scan s = scan t := by
  unfold scan; rw [port_eq h]

theorem gain_eq {t : Settings} (h : SameChannels s t) :
    gain (n := n) s = gain t := by
  have hi : s.law.ic = t.law.ic := by simp only [Settings.law, h.constraint]
  unfold gain drive; rw [port_eq h, hi]

/-- Readings whose sensors are available (w.r.t. carriers) determine the gain. -/
theorem gain_delay (h : s.Channels k W d) (hd : 0 ≤ d) {r t : Fin n → ℝ}
    (he : ∀ j : Fin n, (∀ y ∈ (port s j).carrier, y 0 + d ≤ x 0) → r j = t j) :
    gain s x r = gain s x t := by
  have hm (z : X 4) (hz : z 0 ≤ x 0) :
      send (drive s r) =ᶠ[𝓝 z] send (drive s t) := by
    have mute : ∀ᶠ y in 𝓝 z, ∀ j, r j ≠ t j → send (port s j).drive y = 0 :=
      eventually_all.mpr fun j => eventually_all.mpr fun hj =>
        (portGood h j).delay z fun he' => hj (he j fun y hy => (he' y hy).trans hz)
    refine mute.mono fun y hy => ?_
    rw [send_drive, send_drive]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : r j = t j
    · rw [hj]
    · simp [hy j hj]
  have ha (z : X 4) (hz : z 0 ≤ x 0) : (drive s r).1 =ᶠ[𝓝 z] (drive s t).1 :=
    (hm z hz).mono fun _ => congrArg Prod.fst
  have hi : s.law.ic (constraintGain (drive s r).1) x =
      s.law.ic (constraintGain (drive s t).1) x := by
    refine (h.constraint_on.germ_congr ?_).eq_of_nhds
    intro z hz
    unfold constraintGain
    rw [(ha z ((le_add_of_nonneg_right hd).trans hz.2)).eq_of_nhds]
  have e := (hm x le_rfl).eq_of_nhds
  simp only [send, Prod.mk.injEq] at e
  simp only [gain, e.1, grad4_congr (ha x le_rfl), e.2.1, e.2.2, hi]

/-! ### Muting off the actuator region -/

private theorem silent (h : s.Channels k W d) (hx : x ∉ W) (hs : Flat s x) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ r : Fin n → ℝ,
      (drive s r).1 =ᶠ[𝓝 y] 0 ∧
      (s.scale = [] → (drive s r).2.1 y = 0) ∧
      (drive s r).2.2 y = 0 ∧
      ∀ v, s.law.ic v y = 0 := by
  have m : ∀ᶠ y in 𝓝 x, ∀ r : Fin n → ℝ, Mute s (send (drive s r) y) := by
    have a := eventually_all.mpr fun j : Fin n => (portGood h j).mute x hx hs
    refine a.mono fun y hy r => ?_
    simp only [send_drive, Mute, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      (hy _).1, (hy _).2.2, smul_zero, Finset.sum_const_zero, and_true, true_and]
    intro he
    simp only [(hy _).2.1 he, smul_zero, Finset.sum_const_zero]
  have i : ∀ᶠ y in 𝓝 x, ∀ c ∈ s.constraint, y ∉ tsupport c.act :=
    (eventually_all_finite s.constraint.finite_toSet).mpr fun c hc =>
      (isClosed_tsupport _).isOpen_compl.eventually_mem (fun ht =>
        hx ((h.constraint _ hc).actSupp ht))
  filter_upwards [m, m.eventually_nhds, i] with y hy ha hi r
  exact ⟨ha.mono fun _ h => (h r).1, (hy r).2.1, (hy r).2.2,
    fun v => (response_zero_near v hi).eq_of_nhds⟩

/-- Off `W`, if scale actuators are locally constant (and their output
doesn't affect lambda), data reduce locally to base data, independently of readings. -/
private theorem data_quiet (h : s.Channels k W d) (hx : x ∉ W)
    (hs : Flat s x) (hl : s.scale = [] ∨ s.Lambda = 0) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ r : Fin n → ℝ, data s y r = s.base.data y := by
  refine (silent h hx hs n).mono fun y hy r => ?_
  obtain ⟨ha, hb, hc, hi⟩ := hy r
  refine Frozen.data_congr_at ?_ ?_ ?_
  · exact ha.mono fun _ hz => by simp [frozen, hz]
  · rcases hl with he | he
    · simp [frozen, hb he]
    · simp [frozen, Settings.base, he]
  · simp [frozen, hc, hi]

theorem act_quiet (h : s.Channels k W d) (hx : x ∉ W)
    (hs : Flat s x) (hl : s.scale = [] ∨ s.Lambda = 0)
    (g : TenF) (f) (hf : f ∈ (s.eBlock g).channels) :
    f.act =ᶠ[𝓝 x] 0 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
  filter_upwards [data_quiet h hx hs hl s.portCount] with y hy
  have hq : (s.recipe s.portCount).Quiet {y} := by
    rintro _ rfl b r t
    rw [low, low, hy r, hy t]
  exact hq.act_zero (mem_singleton _) g j

theorem block_internal (h : s.Channels k (interior D) d) (hs : s.scale = [])
    (g : TenF) : (s.eBlock g).Internal D := by
  intro f hf x hx
  by_contra hn
  have hm : x ∉ tsupport f.act :=
    notMem_tsupport_iff_eventuallyEq.mpr (act_quiet h hn (by simp [Flat, hs]) (.inl hs) g f hf)
  exact hm (closure_mono inter_subset_left hx)

theorem act_ends {t u : ℝ} (h : s.Channels k W d)
    (hw : ∀ y ∈ W, y 0 ∈ Ioo t u)
    (hl : s.Lambda = 0) (hs : s.ScaleEnds t u)
    (hx : x 0 = t ∨ x 0 = u)
    (g : TenF) (f) (hf : f ∈ (s.eBlock g).channels) :
    f.act =ᶠ[𝓝 x] 0 := by
  have ct : ContinuousAt (fun z => z 0) x := (continuous_apply 0).continuousAt
  refine act_quiet h (fun hx' => ?_) ?_ (.inr hl) g f hf
  · exact hx.elim (hw x hx').1.ne' (hw x hx').2.ne
  intro c hc
  obtain ⟨δ, hδ, ht, a, hu⟩ := hs c hc
  rcases hx with rfl | rfl
  · exact ⟨0, (ct.eventually (ge_mem_nhds (lt_add_of_pos_right _ hδ))).mono ht⟩
  · exact ⟨a, (ct.eventually (le_mem_nhds (sub_lt_self _ hδ))).mono hu⟩

/-- With no scale channels, the gain does nothing off the actuator region. -/
theorem merge_muted (h : s.Channels k W d) (hs : s.scale = []) (hx : x ∉ W)
    (r : Reads n) (p : Data ℝ) :
    merge p (gain s x r) = p := by
  obtain ⟨ha, hb, hc, hi⟩ := (silent h hx (by simp [Flat, hs]) n).self_of_nhds r
  have g : grad4 (drive s r).1 x = 0 := (grad4_congr ha).trans (funext fun _ => pd_const ..)
  simp only [gain, g, ha.eq_of_nhds, Pi.zero_apply, hb hs, hc, hi, sub_zero]
  change Data.mk (p.a + 0) (p.da + 0) (p.lam * Real.exp (2 * 0)) (p.f + 0) = p
  simp only [add_zero, mul_zero, Real.exp_zero, mul_one]
  funext i
  cases i <;> rfl

/-! ### Program calculus -/

section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

@[elab_without_expected_type]
theorem mk_cAt {a : E → Aux ℝ} {da : E → Four (Aux ℝ)}
    {l : E → ℝ} {f : E → Ten ℝ}
    (ha : CAt k a z) (hd : CAt k da z) (hl : CAt k l z) (hf : CAt k f z) :
    CAt k (fun y => Data.mk (a y) (da y) (l y) (f y)) z := by
  refine CAt.pi_iff.mpr ?_
  rintro (_ | _ | _ | _)
  · exact CAt.pi_iff.mp ha _
  · exact CAt.pi_iff.mp (CAt.pi_iff.mp hd _) _
  · exact hl
  · exact CAt.pi_iff.mp hf _

@[elab_without_expected_type]
theorem merge_cAt {p q : E → Data ℝ} (hp : CAt k p z) (hq : CAt k q z) :
    CAt k (fun y => merge (p y) (q y)) z := by
  refine CAt.pi_iff.mpr ?_
  intro i
  have t := (CAt.pi_iff.mp hp i).add (CAt.pi_iff.mp hq i)
  cases i with
  | lam =>
    exact (CAt.pi_iff.mp hp .lam).mul
      (((CAt.const 2).mul (CAt.pi_iff.mp hq .lam)).exp)
  | _ => exact t

@[elab_without_expected_type]
theorem rawC_cAt {b : E → Jet1} {p : E → Data ℝ}
    (hb : CAt k b z) (hp : CAt k p z) (ht : Temporal (unpack (b z none))) :
    CAt k (fun y => Raw.C (b y none) (invTen (b y none))
      (fun i => b y (some i)) (p y).a) z := by
  let f y := Inp.mk (b y none) (fun i => b y (some i)) 0 (p y)
  have hf : CAt k f z := by
    refine CAt.pi_iff.mpr ?_
    rintro (_ | _ | _ | _)
    · exact CAt.pi_iff.mp (CAt.pi_iff.mp hb _) _
    · exact CAt.pi_iff.mp (CAt.pi_iff.mp hb _) _
    · exact CAt.const _
    · exact CAt.pi_iff.mp hp _
  exact hf.thenPost ((Inp.localC_cAt (j := f z) ht.lorentz.det).lower le_top)

variable {y : E → X 4} {r : E → Reads n}

@[elab_without_expected_type]
theorem scan_cAt (n : ℕ) (h : s.Channels (k+1) W d) {b : E → Jet1} {p : E → Data ℝ}
    (hy : CAt k y z) (hp : CAt k p z) (hb : CAt k b z)
    (ht : Temporal (unpack (b z none))) :
    CAt k (fun v => scan s n (y v) (p v) (b v)) z := by
  refine CAt.pi_iff.mpr fun j => ?_
  have hm := hy.thenPost (CAt.lower (portGood h j).m.contDiffAt le_self_add)
  have hc := hy.thenPost (CAt.lower (portGood h j).c.contDiffAt le_self_add)
  have hC := rawC_cAt hb hp ht
  exact (ContDiffAt.sum fun i _ => (CAt.pi_iff.mp hm i).mul
    (CAt.pi_iff.mp (CAt.pi_iff.mp hb none) i)).add
    (ContDiffAt.sum fun i _ => (CAt.pi_iff.mp hc i).mul (CAt.pi_iff.mp hC i))

@[elab_without_expected_type]
private theorem send_cAt (h : s.Channels k W d) (hy : CAt k y z) (hr : CAt k r z) :
    CAt k (fun v => send (drive s (r v)) (y v)) z := by
  simp only [send_drive]
  exact ContDiffAt.sum fun j _ =>
    (CAt.pi_iff.mp hr j).smul (hy.thenPost (portGood h j).cd.contDiffAt)

private theorem ic_read (h : s.Channels k W d) {c} (hc : c ∈ s.constraint)
    (p : Reads n) :
    CAt k (fun q => c.read (constraintGain (drive s q).1)) p := by
  have cg := h.constraint c hc
  let f (q : Reads n) := c.test (constraintGain (drive s q).1)
  suffices IntJet k MeasureTheory.volume f p from this.1
  refine intJet_compact_support cg.sensorCompact (fun y _ => ?_) (Eventually.of_forall
    fun q _ hx => by_contra fun hm => hx (c.test_of_notMem _ hm))
  have ht := refl_cAt k (p, y)
  have cs := CAt.thenPost ht.snd cg.sensorCD.contDiffAt
  have ha := (send_cAt h ht.snd ht.fst).fst
  unfold uncurry f Channel.test
  refine ContDiffAt.sum fun i _ => (CAt.pi_iff.mp cs i).mul ?_
  exact (CAt.pi_iff.mp ha (.b i)).sub (contDiffAt_const.smul (CAt.pi_iff.mp ha (.z i)))

private theorem ic_cAt (h : s.Channels k W d) (hy : CAt k y z) (hr : CAt k r z) :
    CAt k (fun v => s.law.ic (constraintGain (drive s (r v)).1) (y v)) z := by
  simp only [Settings.law, response_sum, Finset.sum_apply, Pi.smul_apply]
  refine ContDiffAt.sum fun j _ => ?_
  have m := List.get_mem s.constraint j
  exact (hr.thenPost (ic_read h m _)).smul
    (hy.thenPost (h.constraint _ m).actCD.contDiffAt)

end Calculus

theorem gain_cAt (h : s.Channels (k+1) W d) (x) (r : Reads n) :
    CAt k (uncurry (gain s)) (x, r) := by
  have t := refl_cAt (k+1) (x, r)
  have u := send_cAt h t.fst t.snd
  have g : CAt k (fun v => grad4 (drive s v.2).1 v.1) (x, r) :=
    CAt.pi_iff.mpr fun i => CAt.pd_fst u.fst i le_rfl
  have v := u.lower (l := k) le_self_add
  exact mk_cAt v.fst g v.snd.fst
    (v.snd.snd.sub ((ic_cAt h t.fst t.snd).lower le_self_add))

theorem data_merge (h : s.Channels (k+1) W d)
    (ha : DifferentiableAt ℝ s.base.a x) (r : Reads n) :
    data s x r = merge (s.base.data x) (gain s x r) := by
  have b := CAt.diff (send_cAt h (refl_cAt _ x) (CAt.const r)).fst le_add_self
  have g : grad4 (s.base.a + (drive s r).1) x =
      grad4 s.base.a x + grad4 (drive s r).1 x := funext fun i => pd_add i ha b
  simp only [data, Frozen.data, frozen, g, Pi.add_apply, Pi.sub_apply, add_sub_assoc]
  rfl

theorem data_merge_eventually (h : s.Channels (k+1) W d)
    (hb : s.RegBase (k+1) D) (hx : x ∈ D) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ r : Reads n,
      data s y r = merge (s.base.data y) (gain s y r) :=
  ((base_a hb hx).lower (l := 1) le_add_self |>.ev (by decide)).mono fun _ ha =>
    data_merge h ha.diff1

theorem data_cAt (h : s.Channels (k+1) W d)
    (hb : s.RegBase (k+1) D) (hx : x ∈ D) (r : Reads n) :
    CAt k (uncurry (data s)) (x, r) := by
  have t := (refl_cAt k (x, r)).fst
  exact (merge_cAt (CAt.thenPost t (base_data hb hx)) (gain_cAt h x r)).congr
    ((t.continuousAt.eventually (data_merge_eventually h hb hx n)).mono fun _ e => e _)

/-- Admissible set for a compiler recipe. -/
def region (D : Set (X 4)) : Set (X 4 × Ten ℝ) :=
  {p | p.1 ∈ D ∧ Temporal (unpack p.2)}

theorem reg (hb : s.RegBase (k+1) D) (h : s.Channels (k+1) W d) (n) :
    (s.recipe n).Reg k (region D) where
  wp p hp := CAt.thenPost (refl_cAt k p).snd ((wp_cAt hp.2).lower le_top)
  low := by
    rintro ⟨⟨x, b⟩, r⟩ ⟨hx, ht⟩
    have t := refl_cAt k ((x, b), r)
    have v := CAt.thenPost (t.fst.fst.prodMk t.snd) (data_cAt h hb hx r)
    exact CAt.thenPost (v.prodMk t.fst.snd)
      (((qsym_reg ht (data s x r)).low b rfl).lower le_top)
  sensor := by
    rintro ⟨x, b⟩ ⟨hx, ht⟩
    have t := refl_cAt k (x, b)
    exact scan_cAt n h t.fst (CAt.thenPost t.fst (base_data hb hx)) t.snd ht

theorem delay (hb : s.RegBase (k+1) D) (h : s.Channels (k+1) W d) (hd : 0 ≤ d) :
    (s.recipe n).Delay D d := by
  intro x hx b r t he
  have eq := (data_merge_eventually h hb hx n).self_of_nhds
  rw [low, low, eq, eq, gain_delay h hd (r := r) (t := t) ?_]
  exact fun j hj => he j fun y hy => hj y (supp_sub s j hy)

/-!
## Compiler correctness

Expand the readings taken on a given metric and regroup the drive by
channel types (`drive_readings`). This step is unconditional: it doesn't
even use additivity of integration.

Next, account for the change in constraint from gauge and scale feedback.
For the resulting response law we do need regularity at constraint sensors
(`Ready`).
-/

def readings (s : Settings) (g : TenF) := (s.recipe s.portCount).read g

def measure (s : Settings) (g : TenF) (p : Port) :=
  ∫ x, sense s p x (jet g (pd 0 g) x)

def combine (s : Settings) (g : TenF) (l : List Port) : Drive :=
  (l.map fun p => measure s g p • p.drive).sum

variable (s) (g : TenF)

private theorem drive_combine :
    drive s (readings s g) = combine s g (ports s) := by
  unfold combine drive
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun j _ => ?_
  change measure s g (port s j) • _ = _
  rw [port, List.getElem?_eq_getElem j.isLt]
  rfl

private theorem measure_m (p : Port) (h : p.c = 0) :
    measure s g p = ∫ x, ∑ i, p.m x i * g x i := by
  simp [measure, sense, senseRaw, h, jet]

private theorem measure_c (p : Port) (h : p.m = 0) :
    measure s g p = ∫ x, ∑ i, p.c x i * s.base.C g x i := by
  simp only [measure, sense, senseRaw, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, jet_some]
  rfl

private theorem combine_cons (p l) :
    combine s g (p :: l) = measure s g p • p.drive + combine s g l := by simp [combine]

private theorem combine_append (l l') :
    combine s g (l ++ l') = combine s g l + combine s g l' := by simp [combine]

private theorem addDrive (a b c e f h) (r : ℝ) :
    r • ((a, b, c) : Drive) + (e, f, h) = (r • a + e, r • b + f, r • c + h) := rfl

open Settings

private theorem combine_gauge (l : List (Channel IdS (X 4))) :
    combine s g (l.map gauge) = (response (l.map (Channel.onAct gaugeAct)) g, 0, 0) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, combine_cons, ih, measure_m _ _ _ rfl,
      List.map_cons, response_cons]
    simp only [gauge, addDrive, smul_zero, add_zero]
    rfl

private theorem combine_scale (l : List (Channel IdS ℝ)) :
    combine s g (l.map scale) =
      (response (l.map (Channel.onAct scaleAct)) g, response l g, 0) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, combine_cons, ih, measure_m _ _ _ rfl,
      List.map_cons, response_cons, response_cons]
    simp only [scale, addDrive, smul_zero, add_zero]
    rfl

private theorem combine_cap (l : List (Channel IdS (Ten ℝ))) :
    combine s g (l.map cap) = (0, 0, response l g) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, combine_cons, ih, measure_m _ _ _ rfl, response_cons]
    simp only [cap, addDrive, smul_zero, add_zero]
    rfl

private theorem combine_constraint (l : List (Channel (Fin 4) (Ten ℝ))) :
    combine s g (l.map constraint) = (0, 0, -response l (s.base.C g)) := by
  induction l with
  | nil => rw [response_nil, neg_zero]; rfl
  | cons c l ih =>
    rw [List.map_cons, combine_cons, ih, measure_c _ _ _ rfl, response_cons]
    simp only [constraint, addDrive, smul_zero, add_zero, smul_neg, neg_add]
    rfl

theorem drive_readings :
    drive s (readings s g) =
      (s.law.ia g, s.law.ilog g, s.law.cap g - s.law.ic (s.base.C g)) := by
  simp only [drive_combine, ports, combine_append, combine_scale, combine_gauge, combine_cap,
    combine_constraint, Settings.law, auxCh_def, response_append, Prod.mk_add_mk,
    zero_add, add_zero, sub_eq_add_neg]

variable {s g}

theorem C_add (h : s.Channels k W d) (ht : Temporal (unpack (g x))) :
    s.law.C g x = s.base.C g x + constraintGain (s.law.ia g) x := by
  have e : s.law.ia g x = _ := h.auxCh_formula g x
  apply Raw.C_add_channel (invTen_isInv_temporal ht)
  · rw [e]; rfl
  · rw [e]; rfl

def Ready (s : Settings) (g : TenF) : Prop :=
  ∀ c ∈ s.constraint, ∀ y ∈ tsupport c.sensor,
    CAt 0 s.base.a y ∧ CAt 1 g y ∧ Temporal (unpack (g y))

private theorem ic_add (h : s.Channels k W d) (hr : Ready s g) :
    s.law.ic (s.law.C g) =
      s.law.ic (s.base.C g) + s.law.ic (constraintGain (s.law.ia g)) := by
  let gain := constraintGain (s.law.ia g)
  change response _ _ = response _ _ + response _ gain
  simp only [response_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul]
  let c := s.constraint.get j
  have hc := h.constraint c (List.get_mem _ _)
  have hg := hr c (List.get_mem _ _)
  have eq : c.read (s.law.C g) = c.read (s.base.C g + gain) :=
    c.read_congr fun _ hx => C_add h (hg _ hx).2.2
  rw [eq, Channel.read_add]
  · refine c.integrable_test hc.sensorCD.continuous hc.sensorCompact fun y hy => ?_
    obtain ⟨ha, hf, ht⟩ := hg _ hy
    exact (Frozen.C_cAt hf ht ha).continuousAt.continuousWithinAt
  · refine c.integrable_test hc.sensorCD.continuous hc.sensorCompact fun y hy => ?_
    have t : CAt k (s.law.ia g) y := (h.auxCh_on.cd g).contDiffAt
    have u : CAt k gain y :=
      CAt.pi_iff.mpr fun i =>
        (CAt.pi_iff.mp t (.b i)).sub (contDiffAt_const.smul (CAt.pi_iff.mp t (.z i)))
    exact u.continuousAt.continuousWithinAt

/-- Firing the actual drive yields precisely the law frozen at the field. -/
theorem frozen_eq (h : s.Channels k W d) (hr : Ready s g) :
    frozen s (drive s (readings s g)) = s.law.freeze g := by
  rw [drive_readings]
  simp only [frozen, Law.freeze, Law.pre, ic_add h hr, ← sub_add_eq_sub_sub,
    ← add_sub_assoc]
  rfl

theorem freeze_eq (h : s.Channels k W d) (hr : Ready s g) :
    (s.recipe s.portCount).freeze (readings s g) = (s.law.freeze g).qeq := by
  rw [← frozen_eq h hr]
  rfl

theorem resid_eq (h : s.Channels k W d) (hr : Ready s g)
    (hg : CAt 2 g x) (ht : Temporal (unpack (g x))) :
    (s.recipe s.portCount).resid g x = s.law.F g x := by
  change _ - ((s.recipe _).freeze (readings s g)).acc g x = _
  rw [freeze_eq h hr]
  exact ((s.law.freeze g).F_eq_acc ht hg).symm

theorem eqn_eq (h : s.Channels k W d) (hr : Ready s g)
    (hg : CAt 2 g x) (ht : Temporal (unpack (g x))) :
    ((s.recipe s.portCount).block g).eqn x = (s.eBlock g).eqn x := by
  change ((s.recipe _).freeze (readings s g)).linear g x = _
  rw [freeze_eq h hr]
  exact (s.law.freeze g).linear_eq ht hg

theorem ready (h : BlockOK k D s g) (hk : 1 ≤ k) : Ready s g := by
  obtain ⟨d, _, hc⟩ := h.channels
  intro c hm y hy
  have hx := interior_subset ((hc.constraint c hm).sensorSupp hy)
  exact ⟨(base_a h.base hx).lower zero_le, (h.field y hx).lower hk, h.temporal y hx⟩

/-- Smooth-program formula for the actual frozen data. Can use another settings
object for the channels, provided they agree. -/
theorem freeze_data {t : Settings} (he : SameChannels s t) (h : BlockOK (k+1) D s g)
    (hx : x ∈ D) :
    (s.law.freeze g).data =ᶠ[𝓝 x]
      fun y => merge (s.base.data y) (gain t y ((s.recipe t.portCount).read g)) := by
  obtain ⟨_, _, hc⟩ := h.channels
  rw [← portCount_eq he, ← gain_eq he, ← frozen_eq hc (ready h le_add_self)]
  exact (data_merge_eventually hc h.base hx _).mono fun y hy => hy _

theorem frozen_data_cAt (h : BlockOK (k+1) D s g) (hx : x ∈ D) :
    CAt k (s.law.freeze g).data x := by
  obtain ⟨d, _, hc⟩ := h.channels
  have c := (data_cAt hc h.base hx (readings s g)).left
  simpa only [uncurry, data, frozen_eq hc (ready h le_add_self)] using c

theorem valid (h : BlockOK (k+1+1) D s g) : (s.eBlock g).Valid k D where
  eqnCD x hx := Frozen.eWave_cAt
    ((h.field x hx).lower (by rw [add_assoc]; exact le_rfl))
    (h.temporal x hx) ((frozen_data_cAt h hx).lower le_self_add)
  good x hx := wp_good (h.temporal x hx)
  channels f hf := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨d, hd, hc⟩ := h.channels
    exact (reg h.base hc s.portCount).lf_valid (placed hc _) hd
      (delay h.base hc hd.le) (h.field.lower le_self_add)
      (fun x hx => ⟨hx, h.temporal x hx⟩) j

end ER.Ports

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
