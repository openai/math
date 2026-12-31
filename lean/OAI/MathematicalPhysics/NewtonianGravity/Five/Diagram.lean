module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Thresholds
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Experiment
import OAI.MathematicalPhysics.NewtonianGravity.Four.Discrete
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import OAI.MathematicalPhysics.NewtonianGravity.Volume
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dichotomy
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Gravity

open MeasureTheory Set Function
open scoped FastNormed

/-- Constraints in physical units. The phase space itself can be laboratory
or centered. -/
inductive Kind (d : ℕ)
  | ambient
  | energy (e : ℝ)
  | joint (e : ℝ) (j : Biv d)

variable {ι : Type} [Fintype ι] {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Gravity ι d E)

def energy (w : E × E) : ℝ := ‖w.2‖ ^ 2 / 2 - P.system.pot w.1

def angular (w : E × E) : Biv d := P.mass.J (P.frame.pos w.1, P.frame.pos w.2)

section

variable [MeasurableSpace E] [BorelSpace E]

/-- Physical reference volume on mass-coordinate phase space `E × E`. -/
def physicalVol (k : Kind d) : Measure (E × E) :=
  let ν := match k with
    | .ambient => (volume : Measure (E × E))
    | .energy e => fiberVol P.energy e
    | .joint e j => fiberVol (fun w => (P.energy w, P.angular w)) (e, j)
  ν.restrict P.system.omega

end

/-- Ordinary regular locus of the physical level. -/
def physicalLocus (k : Kind d) : Set (E × E) :=
  let s := match k with
    | .ambient => univ
    | .energy e => regFiber P.energy e
    | .joint e j => regFiber (fun w => (P.energy w, P.angular w)) (e, j)
  s ∩ P.system.omega

/-- Multipliers into normalized units. -/
def eScale : ℝ := (P.mass.total * P.speed ^ 2)⁻¹
def jScale : ℝ := (P.mass.total * P.speed)⁻¹

/-- Level in normalized units. -/
def level (k : Kind d) : Level d :=
  if P.frame.centered then
    match k with
    | .ambient => .centered
    | .energy e => .energy (P.eScale • e)
    | .joint e j => .joint (P.eScale • e) (P.jScale • j)
  else
    match k with
    | .ambient => .lab
    | .energy e => .labEnergy (P.eScale • e)
    | .joint e j => .labJoint (P.eScale • e) (P.jScale • j)

omit [FiniteDimensional ℝ E] in
theorem isLab_level (k : Kind d) : (P.level k).isLab = !P.frame.centered := by
  cases k <;> cases h : P.frame.centered <;> simp [level, h, Level.isLab]

namespace Reference

variable {P} {m : Mass ι} (R : P.Reference m)

section
include R

omit [FiniteDimensional ℝ E] in
private theorem scale_apply (i) : P.mass i = P.mass.total * m i :=
  congrFun R.scale i

omit [FiniteDimensional ℝ E] in
theorem angular_read (w) :
    m.J (P.readPhase w) = P.jScale • P.angular w := by
  simp only [P.readPhase_apply, angular, Mass.J, map_smul]
  rw [Mass.form_apply, Mass.form_apply]
  simp only [R.scale_apply, mul_smul, ← Finset.smul_sum]
  rw [← mul_smul P.jScale]
  have h : P.jScale * P.mass.total = P.speed⁻¹ := by
    rw [jScale, mul_inv_rev, inv_mul_cancel_right₀ P.total_pos.ne']
  rw [h]

theorem energy_read (w) :
    m.H (P.readPhase w) = P.eScale • P.energy w := by
  have hU (q : Config ι d) : P.mass.U q = P.mass.total ^ 2 * m.U q := by
    rw [Mass.U, Mass.U, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [R.scale_apply, R.scale_apply, mul_mul_mul_comm, ← mul_div_assoc, sq]
  have hI (v) : ‖v‖ ^ 2 = P.mass.total * m.inertia (P.frame.pos v) := by
    rw [← real_inner_self_eq_norm_sq, ← P.frame.pairing_pos, Mass.inertia,
      Mass.pairing_apply, Mass.pairing_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [R.scale_apply, mul_assoc]
  simp only [Mass.H, Mass.K, P.readPhase_apply, energy, smul_eq_mul]
  rw [Mass.inertia_smul, hI, P.pot, hU, eScale, inv_pow,
    show P.speed ^ 2 = _ from Real.sq_sqrt (mul_pos P.G_pos P.total_pos).le]
  field_simp [P.total_pos.ne', P.G_pos.ne']

end

set_option synthInstance.maxSize 512

variable [MeasurableSpace E] [BorelSpace E]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]

variable (i : X →L[ℝ] Phase ι d)

private def coordsVol (P : Gravity ι d E) (m : Mass ι) (k : Kind d) : Measure X :=
  match k with
  | .ambient => volume
  | .energy e => fiberVol (m.H ∘ i) (P.eScale • e)
  | .joint e j => fiberVol (m.HJ ∘ i) (P.eScale • e, P.jScale • j)

private def coordsFiber (P : Gravity ι d E) (m : Mass ι) (k : Kind d) : Set X :=
  match k with
  | .ambient => univ
  | .energy e => regFiber (m.H ∘ i) (P.eScale • e)
  | .joint e j => regFiber (m.HJ ∘ i) (P.eScale • e, P.jScale • j)

variable (L : E × E →L[ℝ] X) (hL : Bijective L) (h : ∀ w, i (L w) = P.readPhase w)
include h hL

private theorem changeVol {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y]
    [(volume : Measure Y).IsAddHaarMeasure]
    {f : E × E → Y} {g : X → Y} {b : Y}
    (A : Y ≃L[ℝ] Y) (hA : ∀ w, g (L w) = A (f w)) :
    (∀ w, L w ∈ regFiber g (A b) ∩ (i ⁻¹' ordinary) ↔
      w ∈ regFiber f b ∩ P.system.omega) ∧
    ∃ r : ℝ, 0 < r ∧ (fiberVol g (A b)).restrict (i ⁻¹' ordinary) =
      ENNReal.ofReal r • Measure.map L ((fiberVol f b).restrict P.system.omega) := by
  constructor
  · intro w
    rw [mem_inter_iff, mem_inter_iff, mem_preimage, h, ← P.omega_read]
    refine and_congr ?_ Iff.rfl
    rw [← regFiber_comp_iff (regularSet_of_linear hL.2)]
    exact regFiber_affine_iff (A := A.toContinuousLinearMap) A.bijective
      (.of_forall fun y => by rw [Function.comp_apply, hA, map_sub]; rfl)
  have him : L '' P.system.omega = i ⁻¹' ordinary := by
    have e : P.system.omega = L ⁻¹' (i ⁻¹' ordinary) :=
      Set.ext fun w => (P.omega_read w).trans (by rw [← h]; rfl)
    rw [e, image_preimage_eq _ hL.2]
  have hp : 0 < jac A.toContinuousLinearMap := jac_pos.mpr A.bijective
  have hr := div_pos (jac_pos.mpr hL) hp
  refine ⟨_, hr, ?_⟩
  rw [← him, ← Measure.map_smul (hf := L.continuous.measurable.aemeasurable),
    ← Measure.restrict_smul]
  exact (carries_fiberVol_smul P.system.isOpen_omega L.contDiff.contDiffOn hL.1.injOn hr
    (fun w _ => by rw [L.fderiv, div_mul_cancel₀ _ hp.ne']) hp
    (fun w _ => by rw [hA, map_sub]; rfl)).map_restrict.symm

include R

private theorem coords (k : Kind d) :
    (∀ w, L w ∈ coordsFiber i P m k ∩ (i ⁻¹' ordinary) ↔ w ∈ P.physicalLocus k) ∧
    ∃ r : ℝ, 0 < r ∧ (coordsVol i P m k).restrict (i ⁻¹' ordinary) =
      ENNReal.ofReal r • Measure.map L (P.physicalVol k) := by
  have he : P.eScale ≠ 0 := inv_ne_zero (mul_ne_zero P.total_pos.ne' (pow_ne_zero _ P.speed_pos.ne'))
  have hj : P.jScale ≠ 0 := inv_ne_zero (mul_ne_zero P.total_pos.ne' P.speed_pos.ne')
  let A : ℝ ≃L[ℝ] ℝ := Units.mk0 _ he • .refl ..
  let B : Biv d ≃L[ℝ] Biv d := Units.mk0 _ hj • .refl ..
  have hA (w) : m.H (i (L w)) = A (P.energy w) := by
    rw [h]
    exact R.energy_read w
  cases k with
  | ambient =>
    have := changeVol i L hL h (f := 0) (g := 0) (b := 0) (.refl ℝ (Fin 0 → ℝ)) (fun _ => rfl)
    simp only [fiberVol_zeroDim] at this
    refine ⟨?_, this.2⟩
    intro w
    simp only [coordsFiber, physicalLocus, univ_inter, mem_preimage, h]
    exact (P.omega_read w).symm
  | energy e =>
    exact changeVol i L hL h (f := P.energy) (g := m.H ∘ i) (b := e) A hA
  | joint e j =>
    exact changeVol i L hL h (f := fun w => (P.energy w, P.angular w))
      (g := m.HJ ∘ i) (b := (e,j)) (A.prodCongr B) fun w =>
        Prod.ext (hA w) (show m.J (i (L w)) = B (P.angular w) from
          (congrArg m.J (h w)).trans (R.angular_read w))

private theorem viaCoords (k : Kind d) {c : ℝ} (hc : 0 < c)
    (hvol : m.vol (P.level k) = ENNReal.ofReal c •
      Measure.map i ((coordsVol i P m k).restrict (i ⁻¹' ordinary)))
    (hl : ∀ x, i x ∈ m.locus (P.level k) ↔ x ∈ coordsFiber i P m k ∩ (i ⁻¹' ordinary)) :
    (∀ w, P.readPhase w ∈ m.locus (P.level k) ↔ w ∈ P.physicalLocus k) ∧
    ∃ r : ℝ, 0 < r ∧ m.vol (P.level k) =
      ENNReal.ofReal r • Measure.map P.readPhase (P.physicalVol k) := by
  obtain ⟨he, r, hr, hv⟩ := coords R i L hL h k
  refine ⟨fun w => ?_, ?_⟩
  · rw [← h, hl, he]
  refine ⟨_, mul_pos hc hr, ?_⟩
  rw [hvol, hv, Measure.map_smul (hf := i.continuous.measurable.aemeasurable),
    Measure.map_map i.continuous.measurable L.continuous.measurable, ENNReal.ofReal_mul hc.le,
    mul_smul, show i ∘ L = ⇑P.readPhase from funext h]

end

include R

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem com_readPhase (h : P.frame.centered) (w) : m.com (P.readPhase w) = 0 := by
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  apply R.positive.com_eq_zero.mpr
  simp only [P.readPhase_apply, ← R.cm_mass, map_smul, P.frame.cm_pos h, smul_zero, and_self]

private theorem both (k : Kind d) :
    (∀ w, P.readPhase w ∈ m.locus (P.level k) ↔ w ∈ P.physicalLocus k) ∧
    ∃ r : ℝ, 0 < r ∧ m.vol (P.level k) =
      ENNReal.ofReal r • Measure.map P.readPhase (P.physicalVol k) := by
  classical
  have hi := LeftInverse.injective P.embed_read
  by_cases hc : P.frame.centered
  · obtain ⟨j⟩ := Jacobi.nonempty_of_card (ι := ι) (κ := Fin (Fintype.card ι - 1)) (by
      rw [Fintype.card_fin]; have := P.count; omega)
    have hj (w) := j.write_read_of_com_zero R.positive (R.com_readPhase hc w)
    refine viaCoords R (j.write m) ((j.read m).comp P.readPhase) ⟨?_, ?_⟩ hj k one_pos ?_ ?_
    · intro v w h
      apply hi
      rw [← hj v, ← hj w]
      exact congrArg (j.write m) h
    · intro y
      refine ⟨P.embedPhase (j.write m y), ?_⟩
      have hy := R.compatible (fun _ => j.com_write R.positive y)
      unfold Compatible at hy
      rw [ContinuousLinearMap.comp_apply, hy, j.read_write R.positive]
    · rw [level.eq_def, ite_eq_left hc, ENNReal.ofReal_one, one_smul]
      cases k with
      | ambient => exact j.vol_centered R.positive d
      | energy e => exact j.vol_energy R.positive d _
      | joint e k => exact j.vol_joint R.positive _ _
    · intro x
      rw [level.eq_def, ite_eq_left hc]
      cases k with
      | ambient =>
        rw [j.write_mem_locus_centered R.positive, coordsFiber, univ_inter]
        rfl
      | energy e => exact j.write_mem_locus_energy R.positive x _
      | joint e k => exact j.write_mem_locus_joint R.positive x _ _
  · have hp : 0 < ∏ i, m i ^ d :=
      Finset.prod_pos fun i _ => pow_pos (R.positive i) d
    have hs : Surjective P.readPhase := fun z =>
      ⟨_, R.compatible (fun h => (hc h).elim)⟩
    refine viaCoords R (.id ..) _ ⟨hi, hs⟩ (fun _ => rfl) k hp ?_ ?_
    · rw [level.eq_def, ite_eq_right hc,
        show ⇑(ContinuousLinearMap.id ℝ (Phase ι d)) = id from rfl, Measure.map_id]
      cases k with
      | ambient =>
        have hv : fiberVol (m.integrals (.lab (d := d))) Level.lab.value = MeasureTheory.volume :=
          fiberVol_zeroDim _ _
        simp only [Mass.vol, hv, preimage_id]
        rfl
      | energy => rfl
      | joint => rfl
    · intro x
      rw [level.eq_def, ite_eq_right hc]
      cases k with
      | ambient =>
        rw [m.locus_lab, coordsFiber, univ_inter]
        rfl
      | energy => rfl
      | joint => rfl

/-- The Paper I volume in reference units agrees with the physical volume
transported to Paper I phase space, up to a positive constant. -/
theorem volume (k : Kind d) :
    ∃ r : ℝ, 0 < r ∧ m.vol (P.level k) =
      ENNReal.ofReal r • Measure.map P.readPhase (P.physicalVol k) :=
  (R.both k).2

/-- The ordinary regular loci themselves match as well. -/
theorem locus (k : Kind d) :
    m.locus (P.level k) = P.readPhase '' P.physicalLocus k := by
  apply Subset.antisymm
  · intro z hz
    have e : P.readPhase (P.embedPhase z) = z := by
      refine R.compatible fun hc => m.com_of_mem_locus _ hz ?_
      rw [P.isLab_level, hc]; rfl
    exact ⟨_, ((R.both k).1 _).mp (e.symm ▸ hz), e⟩
  · rintro _ ⟨_, hw, rfl⟩
    exact ((R.both k).1 _).mpr hw

end Reference

theorem mem_physicalLocus_energy (w : E × E) (e) :
    w ∈ P.physicalLocus (.energy e) ↔ w ∈ P.system.omega ∧ P.energy w = e := by
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  rintro ⟨hw, rfl⟩
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  have R := P.reference_normalized
  apply ((R.both _).1 w).mp
  rw [level.eq_def]
  split
  · rename_i hc
    exact R.positive.mem_locus_energy.mpr
      ⟨(P.omega_read _).mp hw, R.com_readPhase hc w, R.energy_read w⟩
  · exact R.positive.mem_locus_labEnergy.mpr ⟨(P.omega_read _).mp hw, R.energy_read w⟩

end OAI.MathematicalPhysics.NewtonianGravity.Five.Gravity

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open MeasureTheory Filter Topology Set
open scoped NNReal
open scoped FastNormed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace System

variable (S : System E) (μ : ProbabilityMeasure (E × E)) (ψ : ℝ → State E)

/-- Here we use the product norm (max of position norm and momentum norm). -/
def detected (t r h : ℝ) : ℝ≥0 :=
  husimi h (S.evolve h t (ψ h)) (Metric.ball 0 r)

/-- Survival and detection probability. -/
def survivalDetection (t r : ℝ) : ℝ≥0 :=
  μ (S.vf.source t ∩ (S.vf.flow t) ⁻¹' Metric.ball 0 r)

structure Diagram (t : ℝ) : Prop where
  finite (r : ℝ) :
    Tendsto (S.detected ψ t r) (𝓝[>] 0) (𝓝 (S.survivalDetection μ t r))
  large : Tendsto (S.survivalDetection μ t) atTop (𝓝 (μ (S.vf.source t)))
  other (h : ℝ) : Tendsto (fun r => S.detected ψ t r h) atTop (𝓝 1)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma preimage_emb (t : ℝ) (u : Set (E × E)) :
    S.F t ⁻¹' (K.emb '' u) = S.vf.source t ∩ S.vf.flow t ⁻¹' u := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    by_cases hz : t ∈ S.vf.times z
    · rw [S.F_of_mem hz] at he
      obtain rfl := K.isOpenEmbedding_emb.injective he
      exact ⟨hz, hw⟩
    · exact (K.emb_ne_star w (he.trans (S.F_of_notMem hz))).elim
  · rintro ⟨hz, hw⟩
    exact ⟨_, hw, (S.F_of_mem hz).symm⟩

private lemma preimage_null (t : ℝ) {u : Set (E × E)} (hu : volume u = 0) :
    volume (S.F t ⁻¹' (K.emb '' u)) = 0 := by
  have hm : volume (S.vf.flow (-t) '' (u ∩ S.vf.source (-t))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (fun z hz => (S.vf.differentiableAt_flow_const hz.2).differentiableWithinAt)
      (measure_mono_null inter_subset_left hu)
  rw [S.preimage_emb]
  refine measure_mono_null ?_ hm
  rintro z ⟨hz, hw⟩
  obtain ⟨ht, he⟩ := S.vf.neg_pair hz
  exact ⟨_, ⟨hw, ht⟩, he⟩

private lemma null_frontier [Nontrivial E] (hac : μ.toMeasure ≪ volume) (t r : ℝ) :
    S.classical t μ (frontier (K.emb '' Metric.ball 0 r)) = 0 := by
  have ho : IsOpen (K.emb '' Metric.ball (0 : E × E) r) :=
    K.isOpenEmbedding_emb.isOpenMap _ Metric.isOpen_ball
  have sub : frontier (K.emb '' Metric.ball (0 : E × E) r) ⊆ K.emb '' Metric.sphere 0 r := by
    rw [ho.frontier_eq, ← Metric.closedBall_sdiff_ball]
    rintro z ⟨hc, hn⟩
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall ..).image K.continuous_emb).isClosed hc
    exact ⟨w, ⟨hw, fun hb => hn ⟨_, hb, rfl⟩⟩, rfl⟩
  rw [S.classical_apply t μ isClosed_frontier.measurableSet]
  simp only [ProbabilityMeasure.coeFn_def, hac (measure_mono_null (preimage_mono sub)
    (S.preimage_null t (volume.addHaar_sphere ..))), ENNReal.toNNReal_zero]

private lemma exhaust {X : Type} [NormedAddCommGroup X] [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (u : Set X) (f : X → X) :
    Tendsto (fun r => ν (u ∩ f ⁻¹' Metric.ball 0 r)) atTop (𝓝 (ν u)) := by
  have hm : Monotone (fun r => u ∩ f ⁻¹' Metric.ball 0 r) :=
    fun _ _ h => inter_subset_inter_right _ (preimage_mono (Metric.ball_subset_ball h))
  have hall : (⋃ r, u ∩ f ⁻¹' Metric.ball 0 r) = u := by
    refine (iUnion_subset fun _ => inter_subset_left).antisymm fun z hz => ?_
    obtain ⟨r, hr⟩ := exists_gt (dist (f z) 0)
    exact mem_iUnion.mpr ⟨r, hz, hr⟩
  have h := tendsto_measure_iUnion_atTop (μ := ν.toMeasure) hm
  rw [hall] at h
  exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp h

variable {S μ ψ} {t : ℝ}

theorem FiniteTheory.diagram [Nontrivial E] (hf : S.FiniteTheory)
    (hi : Tendsto (fun h => husimi h (ψ h)) (𝓝[>] 0) (𝓝 μ))
    (hac : μ.toMeasure ≪ volume)
    (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t) :
    S.Diagram μ ψ t where
  finite r := by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (hf.tendsto ⟨tendsto_id, hi⟩ hg tendsto_const_nhds).1 (null_frontier S μ hac t r)
    have hm : MeasurableSet (K.emb '' Metric.ball (0 : E × E) r) :=
      (K.isOpenEmbedding_emb.isOpenMap _ Metric.isOpen_ball).measurableSet
    rw [S.classical_apply t μ hm, S.preimage_emb] at h
    refine h.congr fun i => ?_
    rw [joint, K.push, ProbabilityMeasure.map_apply _ K.continuous_emb.measurable.aemeasurable hm,
      preimage_image_eq _ K.isOpenEmbedding_emb.injective]
    rfl
  large := exhaust _ _ _
  other h := by
    simpa only [detected, preimage_id, univ_inter, ProbabilityMeasure.coeFn_def,
      measure_univ, ENNReal.toNNReal_one] using
      exhaust (husimi h (S.evolve h t (ψ h))) univ id

end System

namespace Gravity

/-- Ambient case of classical collision nullity. -/
def CollisionNullity : Prop :=
  ∀ {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}, m.Pos → 2 ≤ Fintype.card ι → 2 ≤ d →
    ∀ s, volume {z : Phase ι d | m.Collision s z} = 0

section

variable {ι : Type} [Fintype ι] {d : ℕ} (P : Gravity ι d E)

set_option synthInstance.maxSize 512 in
private theorem lift_ae {s : Set (E × E)} (hs : MeasurableSet s)
    (h : ∀ᵐ z ∂volume, P.embedPhase z ∈ s) : ∀ᵐ w ∂volume, w ∈ s := by
  have hm := P.embedPhase.continuous.measurable
  have : (Measure.map P.embedPhase volume).IsAddLeftInvariant :=
    isAddLeftInvariant_map ⟨P.embedPhase, map_add P.embedPhase⟩ hm (fun w => ⟨_, P.embed_read w⟩)
  have hne := (Measure.map_eq_zero_iff (μ := volume) hm.aemeasurable).not.mpr (NeZero.ne _)
  exact ((ae_map_iff hm.aemeasurable hs).mpr h).filter_mono
    (absolutelyContinuous_of_isAddLeftInvariant _ _ hne).ae_le

theorem ae_regular : ∀ᵐ w ∂volume, w ∈ P.system.omega :=
  P.lift_ae P.system.isOpen_omega.measurableSet
    ((ae_mem_ordinary ι (zero_lt_two.trans_le P.dim)).mono fun z => (P.omega_embed z).mpr)

theorem physicalVol_ambient : P.physicalVol .ambient = volume :=
  Measure.restrict_eq_self_of_ae_mem P.ae_regular

omit [MeasurableSpace E] [BorelSpace E] in
private theorem collision_ref {m : Mass ι} (R : P.Reference m) (s z)
    (h : P.embedPhase z ∈ P.system.collision s) : m.Collision s z := by
  have := Fintype.one_lt_card_iff_nontrivial.mp P.count
  let z' := P.readPhase (P.embedPhase z)
  have e : P.embedPhase z' = P.embedPhase z := P.embed_read _
  have hc : P.Compatible z' := congrArg P.readPhase e
  rw [← e] at h
  have hf := mt (R.life_top hc s).mp h.2.1
  rcases R.positive.collision_or_explosive ((P.omega_embed _).mp h.1) hf with he | he
  · by_cases hcen : P.frame.centered
    · have eq : z' = P.mass.centralPhase z := by
        simp only [z', P.readPhase_apply, P.embedPhase_apply, map_smul,
          inv_smul_smul₀ P.speed_pos.ne', P.frame.pos_embed, ite_eq_left hcen]
        rfl
      rw [← P.frame.positive.galilean_centralPhase z, Mass.collision_galilean, ← eq]
      exact he
    · have eq : z' = z := R.compatible (fun hh => (hcen hh).elim)
      exact eq ▸ he
  · exact (disjoint_left.mp (P.system.disjoint_collision_explosion s) h
      ((R.explosion_bridge hc s).mpr he)).elim

theorem ae_no_collision (hn : CollisionNullity) (s) :
    ∀ᵐ w ∂volume, w ∈ (P.system.collision s)ᶜ := by
  apply P.lift_ae (P.system.measurableSet_collision s).compl
  have R := P.reference_normalized
  have h : ∀ᵐ z : Phase ι d ∂volume, ¬P.normalized.Collision s z := by
    simpa only [ae_iff, not_not] using hn R.positive P.count P.dim s
  exact h.mono fun z => mt (P.collision_ref R s z)

theorem ae_good (hn : CollisionNullity) :
    ∀ᵐ w ∂volume, ∀ t, w ∈ P.system.good t := by
  filter_upwards [P.ae_regular, P.ae_no_collision hn .past, P.ae_no_collision hn .future] with
    w hw hp hf t
  rcases le_total 0 t with ht | ht
  · exact P.system.good_of_notMem_collision .future w ⟨hw, hf⟩ t ht
  · simpa only [Side.time_past, neg_neg] using
      P.system.good_of_notMem_collision .past w ⟨hw, hp⟩ (-t) (neg_nonneg.mpr ht)

end

variable {n d : ℕ} (P : Gravity (Fin n) d E) (μ : ProbabilityMeasure (E × E))

/-- The initial law in reference coordinates. -/
def readLaw : ProbabilityMeasure (Phase (Fin n) d) :=
  μ.map P.readPhase

theorem embed_readLaw : P.embedLaw (P.readLaw μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [embedLaw, readLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map P.embedPhase.continuous.measurable P.readPhase.continuous.measurable,
    show P.embedPhase ∘ P.readPhase = id from funext P.embed_read, Measure.map_id]

variable {P μ} {ψ : ℝ → State E} {m : Mass (Fin n)} {k : Kind d}

/-- To apply both threshold results with physical volumes. -/
theorem setup_physical (R : P.Reference m) (hd : d = 2 ∨ d = 3)
    (hex : ¬(n = 2 ∧ d = 2 ∧ P.frame.centered ∧ ∃ e, k = .joint e 0))
    (hac : μ.toMeasure ≪ P.physicalVol k)
    (hi : Tendsto (fun h => husimi h (ψ h)) (𝓝[>] 0) (𝓝 μ)) :
    P.Setup m (P.level k) (P.readLaw μ) ψ := by
  have h : (P.readLaw μ : Measure _) ≪ m.vol (P.level k) := by
    obtain ⟨r, hr, e⟩ := R.volume k
    rw [readLaw, ProbabilityMeasure.toMeasure_map, e]
    exact (hac.map P.readPhase.continuous.measurable).trans
      (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hr).ne')
  have hx : ¬(n = 2 ∧ d = 2 ∧ ∃ e, P.level k = .joint e 0) := by
    rintro ⟨h₁, h₂, e, he⟩
    rw [level.eq_def] at he
    split at he
    · rename_i hc
      cases k <;> simp only [reduceCtorEq] at he
      rename_i u j
      have hj : P.jScale ≠ 0 := inv_ne_zero (mul_ne_zero P.total_pos.ne' P.speed_pos.ne')
      obtain rfl : j = 0 := (smul_eq_zero.mp (Level.joint.inj he).2).resolve_left hj
      exact hex ⟨h₁, h₂, hc, u, rfl⟩
    · cases k <;> cases he
  exact ⟨R, hd, P.isLab_level _, admissible_of_not_exception R hd h hx, h,
    by rwa [P.embed_readLaw]⟩

theorem reverse_ac_physical (R : P.Reference m) (hac : P.physicalVol k ≪ μ) :
    m.vol (P.level k) ≪ P.readLaw μ := by
  obtain ⟨r, _, e⟩ := R.volume k
  rw [readLaw, ProbabilityMeasure.toMeasure_map, e]
  exact Measure.smul_absolutelyContinuous.trans (hac.map P.readPhase.continuous.measurable)

open Four (PosDensity) in
/-- To apply results stated for positive continuous density on the regular locus.
This hypothesis transfers directly as well. -/
theorem posDensity_readLaw (R : P.Reference m)
    (h : PosDensity μ.toMeasure (P.physicalVol k) (P.physicalLocus k)) :
    PosDensity (P.readLaw μ).toMeasure (m.vol (P.level k)) (m.locus (P.level k)) := by
  obtain ⟨r, hr, e⟩ := R.volume k
  obtain ⟨f, hm, hc, hp, hf⟩ := h
  have hs : Set.MapsTo P.embedPhase (m.locus (P.level k)) (P.physicalLocus k) := by
    rw [R.locus k]
    rintro _ ⟨w, hw, rfl⟩
    rwa [P.embed_read]
  have hm' := hm.comp P.embedPhase.continuous.measurable
  refine ⟨fun z => f (P.embedPhase z) / r, hm'.div_const r,
    (hc.comp P.embedPhase.continuous.continuousOn hs).div_const _,
    fun z hz => div_pos (hp _ (hs hz)) hr, ?_⟩
  rw [readLaw, ProbabilityMeasure.toMeasure_map, hf, e, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  ext A hA
  have mg := P.readPhase.continuous.measurable
  rw [Measure.map_apply mg hA, withDensity_apply _ (mg hA), withDensity_apply _ hA,
    setLIntegral_map hA _ mg]
  · congr 1
    funext w
    change _ = ENNReal.ofReal r * ENNReal.ofReal (f (P.embedPhase (P.readPhase w)) / r)
    rw [P.embed_read, ← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  exact measurable_const.mul (hm'.div_const _).ennreal_ofReal

open Four (Rep Comp Oracle lower) in
/-- In normalized units with effective coordinates, the classical computability
hypothesis in the decoding/detector theorems can likewise be given on the launch law
in mass coordinates. -/
theorem comp_readLaw [Rep E] {o : Oracle} (hs : P.speed = 1)
    (he : Comp o ⇑P.frame.pos) (hμ : Comp o μ.toMeasure) :
    Comp o (P.readLaw μ).toMeasure := by
  have hc : Comp o ⇑P.readPhase := by
    simp only [funext P.readPhase_apply, hs, inv_one, one_smul]
    exact (Comp.prod_mk.comp (he.comp Comp.prod_fst)).apply (he.comp Comp.prod_snd)
  have hp : Comp o (fun s => P.readPhase ⁻¹' s) := by
    exact Comp.curry (Comp.prod_fst.apply (hc.comp Comp.prod_snd))
  have me := P.readPhase.continuous.measurable.measurableEmbedding
    (Function.LeftInverse.injective P.embed_read)
  change Comp o (fun s => lower (μ.toMeasure s)) at hμ
  change Comp o (fun s => lower ((P.readLaw μ).toMeasure s))
  simp only [readLaw, ProbabilityMeasure.toMeasure_map, me.map_apply]
  exact hμ.comp hp

variable (P μ ψ) in
/-- Introductory diagram, both paths and their comparison.
The other mass identities follow by `System.infinity_classical` and
`System.infinity_classical_explosion` applied to `good`; see also
`Gravity.Thresholds` with `setup_physical` for more conclusions in
dimensions two and three. -/
structure Diagram : Prop where
  good : ∀ᵐ w ∂μ.toMeasure, ∀ t, w ∈ P.system.good t
  paths (t : ℝ) : P.system.Diagram μ ψ t
  differs (hd : d = 2 ∨ d = 3) (hr : volume ≪ μ.toMeasure) {t : ℝ} (ht : 0 < t) :
    μ (P.system.vf.source t) ≠ 1 ↔ 6 ≤ n

theorem diagram (hn : CollisionNullity) (thresholds : Thresholds) (hf : P.system.FiniteTheory)
    (hac : μ.toMeasure ≪ volume)
    (hi : Tendsto (fun h => husimi h (ψ h)) (𝓝[>] 0) (𝓝 μ)) :
    P.Diagram μ ψ := by
  have := P.nontrivial
  have hg := (P.ae_good hn).filter_mono hac.ae_le
  refine ⟨hg, fun t => hf.diagram hi hac (hg.mono fun _ h => h t), ?_⟩
  intro hd hr t ht
  rw [← P.physicalVol_ambient] at hac hr
  have R := P.reference_normalized
  have h := thresholds (setup_physical R hd (by simp) hac hi)
  have he := (h.finite_mass .future ht.le).1
  rw [limitLaw, P.embed_readLaw, Side.time_future,
    (P.system.infinity_classical μ t).1] at he
  have hsum : μ (P.system.vf.source t) + μ (P.system.vf.source t)ᶜ = 1 := by
    simp only [ProbabilityMeasure.coeFn_def]
    rw [← ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl (P.system.vf.isOpen_source _).measurableSet,
      measure_univ, ENNReal.toNNReal_one]
  rw [← hsum, Ne, left_eq_add, he]
  constructor
  · exact fun hh => Nat.lt_of_not_ge fun hn => hh (h.defect_small .future hn t)
  · intro hn
    have hp := (h.strict .future hn (reverse_ac_physical R hr)).1
      self_mem_Ici (mem_Ici.mpr ht.le) ht
    rw [h.defect_zero] at hp
    exact hp.ne'

end Gravity
end OAI.MathematicalPhysics.NewtonianGravity.Five
