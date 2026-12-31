module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console.SecondKernelMixer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTangent

/-!
# FIR moments

[V] I. To get a smooth error in a wave equation, we will use the
moment principle (`Mixer`). Here we build the moments that control
the nonlocal terms, on **any bounded clear patch**.

* A gauge read is the integral of a channel sensor against a test
  tensor in lab coordinates (the bodies are repeated with the
  station period).
* Similarly for a constraint read, but here paired against the
  *linearized constraint* on the test tensor. If all the gauges
  read zero, we can compute this locally (settings frozen). This
  first order operation has smooth coefficients.
* By integration by parts these are just ordinary sensor integrals.
  Then we transpose to aligned coordinates, and use that only
  finitely many echoes are relevant. The resulting moments have
  smooth densities vanishing on the lobby.
* Main consequence: if the moments vanish, the linearized wave
  operator on the test can be computed locally too (`sensors`).

The sensors here are FIR sensors (finite-memory feedback law). In these
lemmas the tensor tested against them will be a metric variation profile.
Later, we use the *wave operator* of that variation as an acceleration
test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped ER.PolyRel.Tactic

open Set Filter Topology ER Kernel Veil Weak MeasureTheory

/-! ## Sensor on jets → sensor on values -/

open ContinuousLinearMap

abbrev Panel := Ten ℝ × Four (Ten ℝ)
abbrev Wire := Ten ℝ →L[ℝ] ℝ

def scan (R : Panel →L[ℝ] ℝ) (i : Fin 4) : Wire :=
  R.comp ((inr _ _ _).comp (single ℝ (fun _ => Ten ℝ) i))

/-- Transfer derivatives from test to sensor. -/
def solder (R : Pt → Panel →L[ℝ] ℝ) (x : Pt) : Wire :=
  (R x).comp (inl _ _ _) - ∑ i, pd i (fun y => scan (R y) i) x

lemma panel_eval (R : Panel →L[ℝ] ℝ) (u v) :
    R (u, v) = R (u, 0) + ∑ i, scan R i (v i) := by
  have h : ((u, v) : Panel) = (u, 0) + ∑ i, (0, Pi.single i (v i)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  conv_lhs => rw [h, map_add, map_sum]
  rfl

variable {D : Set Pt} {R : Pt → Panel →L[ℝ] ℝ} {f : TenF}

lemma base_reg (hr : COn ⊤ R D) : COn ⊤ (fun x => (R x).comp (inl _ _ _)) D :=
  fun x hx => (hr x hx).clm_comp contDiffAt_const

lemma scan_reg (hr : COn ⊤ R D) (i) : COn ⊤ (fun x => scan (R x) i) D :=
  fun x hx => (hr x hx).clm_comp contDiffAt_const

lemma solder_reg (hr : COn ⊤ R D) : COn ⊤ (solder R) D :=
  fun x hx => (base_reg hr x hx).sub
    (ContDiffAt.sum fun i _ => (scan_reg hr i x hx).pd i le_top)

lemma solder_zero {x} (hr : R =ᶠ[𝓝 x] 0) : solder R x = 0 := by
  have h (i) : pd i (fun y => scan (R y) i) x = 0 := by
    have e : (fun y => scan (R y) i) =ᶠ[𝓝 x] 0 := hr.mono fun _ ey => by simp [ey, scan]
    simp [pd, e.fderiv_eq]
  simp [solder, h, hr.self_of_nhds]

lemma solder_pair (hr : COn ⊤ R D) (hf : Test D f) :
    (∫ x, R x (f x, grad4 f x)) = ∫ x, solder R x (f x) := by
  conv_lhs => arg 2; ext x; rw [panel_eval]
  simp only [solder, sub_apply, comp_apply, inl_apply, sum_apply]
  exact by_parts_sum volume (ContinuousLinearMap.id ℝ Wire) (fun x => R x (f x, 0))
    (g := fun _ => f) (fun _ => hf.compact) (fun _ => inter_subset_right)
    (fun i x hx => (scan_reg hr i x (hf.supp hx)).lower le_top)
    (fun _ x _ => (show CAt ⊤ f x from hf.smooth.contDiffAt).lower le_top)

/-! ### Application: a reading after an order-one operator -/

open scoped ContDiff
section Scan

variable {ι E : Type} [Fintype ι]

/-- Lab first-order differential operator on tensor fields. -/
abbrev Router (ι : Type) [Fintype ι] := Pt → Panel →L[ℝ] (ι → ℝ)

def send (M : Router ι) (g : TenF) (y : Pt) := M y (g y, grad4 g y)

def contact (u : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := dotProduct u
    map_add' := dotProduct_add u
    map_smul' := fun r v => by simp [dotProduct_smul] }

def grid (M : Router ι) (c : Channel ι E) (τ : ℝ) (y : Pt) : Panel →L[ℝ] ℝ :=
  (contact (shift (-τ) c.sensor y)).comp (M y)

variable {M : Router ι} {c : Channel ι E}

lemma grid_reg (hm : COn ⊤ M D) (hc : ContDiff ℝ ∞ c.sensor) (τ : ℝ) :
    COn ⊤ (grid M c τ) D := by
  have h : ContDiff ℝ ∞ (fun y => contact (shift (-τ) c.sensor y)) := by
    refine contDiff_clm_apply_iff.mpr fun v => contDiff_iff_contDiffAt.mpr fun y => ?_
    exact dot_reg (hc.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const)) contDiffAt_const
  exact fun x hx => h.contDiffAt.clm_comp (hm x hx)

lemma solder_grid_zero {τ y} (hy : y + X.cons (-τ) 0 ∉ tsupport c.sensor) :
    solder (grid M c τ) y = 0 := by
  apply solder_zero
  filter_upwards [(continuousAt_id.add continuousAt_const).tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hy)] with x hx
  change shift (-τ) c.sensor x = 0 at hx
  refine ContinuousLinearMap.ext fun z => ?_
  exact show shift (-τ) c.sensor x ⬝ᵥ _ = 0 from by rw [hx, zero_dotProduct]

lemma solder_grid_read (hm : COn ⊤ M D) (hc : ContDiff ℝ ∞ c.sensor) (hf : Test D f)
    (τ : ℝ) :
    c.read (shift τ (send M f)) = ∫ y, solder (grid M c τ) y (f y) := by
  rw [← solder_pair (grid_reg hm hc τ) hf, ← integral_add_right_eq_self _ (X.cons τ 0)]
  unfold Channel.read
  refine integral_congr_ae (.of_forall fun y => ?_)
  change _ = c.sensor (y + X.cons τ 0 + X.cons (-τ) 0) ⬝ᵥ _
  rw [tick_neg, add_neg_cancel_right]
  rfl

end Scan

/-! ## Sensor in lab → sensor in aligned -/

open Cyl Aug

variable {c : Source.Config} [c.Ready] {s : Station c}
local notation "o" => (s.orbit)
local notation "j" => (s.orbit.phi)

def brush (u : Wire) : Ten ℝ := fun a => u (Pi.single a 1)

/-- Transfer a lab sensor to aligned by change of variables. -/
def strip (s : Station c) (W : Pt → Wire) : TenF :=
  pullTenSensor s.orbit.phi (brush ∘ W)

variable (hs : s.Good) {W : Pt → Wire}
include hs

omit hs [c.Ready] in
lemma brush_eval (u : Wire) (t : Ten ℝ) : brush u ⬝ᵥ t = u t := by
  have h : ∑ a, t a • (Pi.single a 1 : Ten ℝ) = t := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← h]
  simp [dotProduct, brush, mul_comm]

lemma strip_reg (hw : COn ⊤ W (j '' D)) : COn ⊤ (strip s W) D := by
  intro x hx
  have h := hs.chart_full
  exact cAt_pullTenSensor (h.phi_reg _) (h.phi_det le_top _).ne'
    (contDiffAt_pi.mpr fun _ => (hw _ ⟨x, hx, rfl⟩).clm_apply contDiffAt_const)

omit hs [c.Ready] in
lemma strip_zero {x} (hw : W (j x) = 0) : strip s W x = 0 := by
  ext a
  simp [strip, pullTenSensor, pullSensor, hw, brush]

lemma strip_read (f : TenF) : meter (strip s W) f = ∫ y, W y (s.labForce f y) := by
  have h := hs.chart_full
  refine (read_pullTenSensor (c := (⟨brush ∘ W, 0⟩ : Channel IdS ℝ))
    (d := (⟨strip s W, 0⟩ : Channel IdS ℝ))
    (fun x => (h.phi_reg x).diff le_top) h.homeo.bijective
    (fun x => (h.phi_det le_top x).ne') rfl
    (fun x _ => (congrFun (hs.pull_lab f) x).symm)).trans ?_
  exact integral_congr_ae (.of_forall fun _ => brush_eval _ _)

/-! ## Finitely many moments -/

/-- Eventually for tests with finitely many moments cleared
(thus closed under finite conjunction). -/
def calm (D S : Set Pt) : Filter TenF where
  sets := {P | ∃ l, Sensors D S l ∧ ∀ f, Test D f → Quiet l f → f ∈ P}
  univ_sets := ⟨∅, ⟨finite_empty, by simp, by simp⟩, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨_, hs, h⟩ e => ⟨_, hs, fun f hf q => e (h f hf q)⟩
  inter_sets := by
    rintro A B ⟨l, h, e⟩ ⟨l', h', e'⟩
    refine ⟨l ∪ l', ⟨h.finite.union h'.finite, ?_, ?_⟩, ?_⟩
    · exact fun x hx => hx.elim (h.smooth x) (h'.smooth x)
    · exact fun x hx => hx.elim (h.van x) (h'.van x)
    · exact fun f hf q => ⟨e f hf (fun x hx => q x (.inl hx)),
        e' f hf (fun x hx => q x (.inr hx))⟩

section

variable {ι E : Type} [Fintype ι] {M : Router ι} {r : ℝ}

omit [c.Ready] in
lemma active {K : Set Pt} (hd : Bornology.IsBounded D) (hk : Bornology.IsBounded K) :
    Set.Finite {n : ℤ | ∃ x ∈ D, j x + X.cons (-(n*s.L)) 0 ∈ K} := by
  obtain ⟨a, ha⟩ := hd.subset_ball 0
  obtain ⟨b, hb⟩ := hk.subset_ball 0
  obtain ⟨z, hz⟩ := exists_int_gt ((a+b)/s.L)
  rw [div_lt_iff₀ hs.pos] at hz
  refine (finite_Icc (-z) z).subset ?_
  rintro n ⟨x, hx, h⟩
  have h₁ (t : Pt) (d : ℝ) (ht : t ∈ Metric.ball 0 d) : -d < t 0 ∧ t 0 < d :=
    abs_lt.mp ((norm_le_pi_norm t 0).trans_lt (by simpa [Metric.mem_ball] using ht))
  have h₂ := h₁ _ _ (hb h)
  rw [tick_time, Play.phi_time] at h₂
  have h₃ := h₁ _ _ (ha hx)
  have hu : -(z : ℝ) ≤ n ∧ (n : ℝ) ≤ z := by
    constructor <;> apply le_of_mul_le_mul_right _ hs.pos <;> linarith only [hz, h₂, h₃]
  exact_mod_cast hu

/-- One channel reads zero across all echoes if finitely many
moments are cleared (with the required lobby vanishing). -/
theorem one (hl : s.Lobby r) (hd : Bornology.IsBounded D) (hm : COn ⊤ M (j '' D))
    (a : Channel ι E) (ha : Test {x | r < rad x} a.sensor) :
    ∀ᶠ f in calm D (tube r), ∀ n : ℤ,
      a.read (shift (n*s.L) (send M (s.labForce f))) = 0 := by
  let sensor (n : ℤ) := strip s (solder (grid M a (n*s.L)))
  have off (n : ℤ) x (hx : j x + X.cons (-(n*s.L)) 0 ∉ tsupport a.sensor) : sensor n x = 0 :=
    strip_zero (solder_grid_zero hx)
  refine ⟨_, ⟨(active hs hd ha.compact.isBounded).image sensor, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, _, rfl⟩
    exact strip_reg hs (solder_reg (grid_reg hm ha.smooth _))
  · rintro _ ⟨n, _, rfl⟩ x ⟨-, hx⟩
    refine off n x fun h => ?_
    have hh := ha.supp h
    rw [(hl.phi_germ hs hx).self_of_nhds] at hh
    have more : r < rad x := by simpa [rad] using hh
    exact more.not_ge hx
  · intro f hf q n
    rw [solder_grid_read hm ha.smooth (hs.lab_test hf), ← strip_read hs]
    by_cases hit : ∃ x ∈ D, j x + X.cons (-(n*s.L)) 0 ∈ tsupport a.sensor
    · exact q _ ⟨n, hit, rfl⟩
    · have e : EqOn (sensor n) 0 D := fun x hx => off n x fun h => hit ⟨x, hx, h⟩
      exact (meter_congr e hf).trans (by simp [meter])

theorem many [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hl : s.Lobby r) (hd : Bornology.IsBounded D) (hm : COn ⊤ M (j '' D))
    {L : List (Channel ι E)} {δ} (hc : ChannelsOn ⊤ {x | r < rad x} δ L) :
    ∀ᶠ f in calm D (tube r), responseRep 0 s.L L (send M (s.labForce f)) = 0 := by
  have h : ∀ᶠ f in calm D (tube r), ∀ i, ∀ n : ℤ,
      (L.get i).read (shift (n*s.L) (send M (s.labForce f))) = 0 :=
    eventually_all.mpr fun i =>
      let hi := L.get_mem i
      one hs hl hd hm _ ⟨hc.sensorCD _ hi, hc.sensorCompact _ hi, hc.sensorSupp _ hi⟩
  filter_upwards [h] with f hf
  funext x
  simp only [responseRep, shiftBlock, response_sum,
    hf, zero_smul, Finset.sum_const_zero]
  rfl

end

/-! ## Router for the linearized constraint -/

omit hs

-- Only first jet and auxiliary `a` feed the constraint map.

private def truncate (g : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ) : Inp ℝ :=
  Inp.mk g p 0 (Data.mk a 0 0 0)

private def linSwitch : Panel →ₗ[ℝ] Inp ℝ where
  toFun v := Inp.mk v.1 v.2 0 0
  map_add' := by intro u v; funext i; cases i <;> simp [Inp.mk]
  map_smul' := by intro u v; funext i; cases i <;> simp [Inp.mk]

/-- First-order representation of frozen-settings linearized constraint. -/
def gate (m : Frozen) (g : TenF) (x : Pt) : Panel →L[ℝ] Pt :=
  let u := truncate (g x) (grad4 g x) (m.a x)
  (((u.linC_linear u.u).mk' _).comp linSwitch).toContinuousLinearMap

lemma gate_reg {m : Frozen} {g : TenF} (hd : IsOpen D) (hg : COn ⊤ g D)
    (hn : ∀ x ∈ D, (tensor g x).det ≠ 0) (ha : COn ⊤ m.a D) :
    COn ⊤ (gate m g) D := by
  suffices H : ContDiffOn ℝ ∞ (gate m g) D from
    fun _ hx => H.contDiffAt (hd.mem_nhds hx)
  refine contDiffOn_clm_apply.mpr fun v x hx => ContDiffAt.contDiffWithinAt ?_
  change CAt ⊤ (fun y =>
    (truncate (g y) (grad4 g y) (m.a y)).linC (invTen (g y)) (linSwitch v)) x
  unfold truncate
  have g₁ := hg x hx
  have g₂ := grad4_cAt (k := ⊤) g₁
  have a := ha x hx
  have u := (invTen_cAt (hn x hx)).comp x g₁
  polysmooth

local notation "g" => (s.orbit.g)

omit [c.Ready] in
lemma clear_lab {x} (hx : x ∈ s.clear) : j x ∈ (o).lab univ :=
  ⟨x, ⟨clear_subset_tube hx, trivial⟩, rfl⟩

include hs

lemma lab_smooth : COn ⊤ g (j '' s.clear) := by
  rw [← hs.lab_pull g]
  rintro _ ⟨x, hx, rfl⟩
  apply cAt_pullTen (hs.chart_full.psi_reg _)
  rw [hs.chart_full.psi_phi]
  exact clear_pull x hx

public lemma lab_aux : COn ⊤ (o).frozen.a (tube 1) := by
  obtain ⟨_, _, he⟩ := (hs.bg.piece .inner).seamed
  exact fun _ hx => (hs.host.settings.base.cOn_a _ hx).add (he.aux.cd g).contDiffAt

lemma lab_gate : COn ⊤ (gate (o).frozen g) (j '' s.clear) := by
  refine gate_reg (hs.chart_full.homeo.isOpenMap _ isOpen_clear) (lab_smooth hs) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hs.solves.sol.ok.temporal _ (clear_lab hx)).lorentz.det
  · rintro _ ⟨x, hx, rfl⟩
    exact lab_aux hs _ ((hs.chart_full.phi_tube (by norm_num)).mpr (clear_subset_tube hx))

/-! ## Silence -/

variable {r : ℝ}
local notation "p" => (s.orbit.par)
local notation "L" => (s.orbit.law)

omit hs in
lemma law {l : Law} {v : TenF}
    (cap : l.cap f = 0) (log : l.ilog f = 0)
    (ha : l.ia f = 0) (hc : l.ic ((l.freeze v).linC v f) = 0) :
    l.linF v f = (l.freeze v).linF v f := by
  have vp : l.varPre v f = 0 := by
    simp only [Law.varPre, ha, log, Pi.zero_apply, mul_zero, cap]; rfl
  have ce : l.linC v f = (l.freeze v).linC v f := by
    rw [Law.linC, vp]
    rfl -- constraint does not see f-slot
  have ve : l.varFreeze v f = 0 := by
    rw [Law.varFreeze, vp, ce, hc, cap, sub_zero]; rfl
  rw [Law.linF, ve]; rfl

/-- The full linearized wave law agrees with its counterpart at frozen
settings if finitely many moments vanish on the patch. -/
public theorem sensors (hl : s.Lobby r) (hd : D ⊆ s.clear) (hb : Bornology.IsBounded D) :
    ∃ l, Sensors D (tube r) l ∧
      ∀ f, Test D f → Quiet l f →
        (L).linF g (s.labForce f) = (o).frozen.linF g (s.labForce f) := by
  obtain ⟨δ, _, hsens⟩ := hl.channels
  change (p).Channels _ _ _ at hsens
  let I : Router IdS := fun _ => fst ℝ _ _
  have ha := many hs hl hb (M := I) (fun _ _ => contDiffAt_const) hsens.auxCh_on
  have hc := many hs hl hb
    (fun y hy => lab_gate hs y (image_mono hd hy)) hsens.constraint_on
  have cap f : (L).cap f = 0 := by
    change responseRep 0 _ (p).cap f = 0
    rw [show (p).cap = [] from hs.bg.setup.inner.cap]; rfl
  exact (ha.and hc).mono (fun _ h => law (cap _) rfl h.1 h.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console
