module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchAPI
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tame operators and orthogonal symmetries

Toolkit for the quartic computation on Schwartz space. Uses `[SchAPI]`.
See `Form` for operator definitions.

* `CRapOp`, `CRapObs`: combinators for the complex-linear maps.
* `UTame`: uniformly tame operator family of a fixed loss,
  i.e. bounds on seminorm # n in terms of # n + loss.
  Calculus of these and `TameOp`. This includes integration
  (`UTame.integrate`, `.integral`): an average of uniformly tame operators
  is tame with no additional loss.
* `Ortho` on Cartesian spaces: unsigned change of variables formula,
  Fourier transform, uniform seminorm bounds.
* `Twirl`: setup of projecting by averaging orthogonal substitutions
  with a character. Such projections are orthogonal, tame, Fourier-compatible.
* Temperate multipliers (`Lin.temp`, `Qua.temp`, `Bil.temp_comp`),
  `Lin.tame_field` for differentiating along a linear vector field.
* `RapAt` for smoothly varying pre/post composition.
* `ip2` consequences including tensor tests.

Optional scoped instance shortcuts `ADS.Tree.FastComplex`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

/- Optional speedups for operations on complex spaces in real calculus. Use
with `FastInstances`, when real + complex normed spaces are ubiquitous.
With matrices use only with the elementwise norm. May change instance
paths/introduced assumptions. -/

namespace FastComplex

@[reducible] scoped instance (priority := 1002) complexReal :
    NormedSpace ℝ ℂ := by infer_instance

@[reducible] scoped instance (priority := 1002) complexComplex :
    NormedSpace ℂ ℂ := by infer_instance

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

@[reducible] scoped instance (priority := 1002) piComplex
    {ι : Type} [Fintype ι] (X : ι → Type)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] :
    NormedSpace ℂ (∀ i, X i) := by infer_instance

@[reducible] scoped instance (priority := 1002) matrixComplex
    {ι κ : Type} [Fintype ι] [Fintype κ] :
    NormedSpace ℂ (Matrix ι κ E) := by infer_instance

variable [NormedSpace ℝ E]

scoped instance (priority := 1002) : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := 1002) : SMulCommClass ℝ ℂ E := by infer_instance

end FastComplex

open scoped FastComplex

attribute [local irreducible] spn

section
variable {E F G H J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace ℂ K]

/-! ## Complex-linear Schwartz operators -/

namespace CRapOp

variable {S T : (E → F) → G → H}

theorem comp {U : (J → K) → E → F} (hT : CRapOp T) (hU : CRapOp U) :
    CRapOp (fun f ↦ T (U f)) where
  toRapOp := hT.toRapOp.comp hU.toRapOp
  csmul c _ hf := by rw [hU.csmul c hf, hT.csmul c (hU.rapid hf)]

theorem congr (hS : CRapOp S) (he : ∀ ⦃f⦄, Rapid f → S f = T f) :
    CRapOp T where
  toRapOp := hS.toRapOp.congr he
  csmul c _ hf := by rw [← he (hf.smul c), ← he hf, hS.csmul c hf]

theorem op_add (hS : CRapOp S) (hT : CRapOp T) :
    CRapOp (fun f ↦ S f + T f) where
  toRapOp := hS.toRapOp.op_add hT.toRapOp
  csmul c _ hf := by rw [hS.csmul c hf, hT.csmul c hf, smul_add]

theorem op_smul (hS : CRapOp S) (a : ℂ) :
    CRapOp (fun f ↦ a • S f) where
  toRapOp := hS.toRapOp.op_smul a
  csmul c _ hf := by rw [hS.csmul c hf, smul_comm a]

theorem op_neg (hS : CRapOp S) :
    CRapOp (fun f ↦ -S f) := by
  simpa only [neg_one_smul] using hS.op_smul (-1)

theorem op_sub (hS : CRapOp S) (hT : CRapOp T) :
    CRapOp (fun f ↦ S f - T f) := by
  simpa only [sub_eq_add_neg] using hS.op_add hT.op_neg

theorem of_bound
    (hrap : ∀ ⦃f⦄, Rapid f → Rapid (T f))
    (hadd : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hsmul : ∀ (c : ℂ) ⦃f⦄, Rapid f → T (c • f) = c • T f)
    (hb : ∀ n, ∃ m A, ∀ ⦃f⦄, Rapid f → spn n (T f) ≤ A * spn m f) : CRapOp T := by
  refine ⟨RapOp.of_bound hrap hadd (fun r f hf ↦ ?_) hb, hsmul⟩
  rw [← IsScalarTower.algebraMap_smul ℂ r f, hsmul _ hf, IsScalarTower.algebraMap_smul]

end CRapOp

theorem cRapOp_zero : CRapOp (fun _ : E → F ↦ (0 : G → H)) :=
  ⟨rapOp_zero, fun _ _ _ ↦ (smul_zero _).symm⟩

theorem cRapOp_sum {ι : Type*} {s : Finset ι} {T : ι → (E → F) → G → H}
    (h : ∀ i ∈ s, CRapOp (T i)) : CRapOp (fun f ↦ ∑ i ∈ s, T i f) :=
  ⟨rapOp_sum (fun i hi ↦ (h i hi).toRapOp), fun c f hf ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i hi ↦ (h i hi).csmul c hf)⟩

namespace CRapObs

variable {S T : (E → F) → H}

theorem comp {U : (J → K) → E → F} (hT : CRapObs T) (hU : CRapOp U) :
    CRapObs (fun f ↦ T (U f)) where
  toRapObs := hT.toRapObs.comp hU.toRapOp
  csmul c _ hf := by rw [hU.csmul c hf, hT.csmul c (hU.rapid hf)]

theorem congr (hS : CRapObs S) (he : ∀ ⦃f⦄, Rapid f → S f = T f) :
    CRapObs T where
  toRapObs := hS.toRapObs.congr he
  csmul c _ hf := by rw [← he (hf.smul c), ← he hf, hS.csmul c hf]

theorem op_add (hS : CRapObs S) (hT : CRapObs T) :
    CRapObs (fun f ↦ S f + T f) where
  toRapObs := hS.toRapObs.op_add hT.toRapObs
  csmul c _ hf := by rw [hS.csmul c hf, hT.csmul c hf, smul_add]

theorem op_smul (hS : CRapObs S) (a : ℂ) :
    CRapObs (fun f ↦ a • S f) where
  toRapObs := hS.toRapObs.op_smul a
  csmul c _ hf := by rw [hS.csmul c hf, smul_comm a]

theorem op_neg (hS : CRapObs S) :
    CRapObs (fun f ↦ -S f) := by
  simpa only [neg_one_smul] using hS.op_smul (-1)

theorem op_sub (hS : CRapObs S) (hT : CRapObs T) :
    CRapObs (fun f ↦ S f - T f) := by
  simpa only [sub_eq_add_neg] using hS.op_add hT.op_neg

theorem of_bound
    (hadd : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hsmul : ∀ (c : ℂ) ⦃f⦄, Rapid f → T (c • f) = c • T f)
    (hb : ∃ m A, ∀ ⦃f⦄, Rapid f → ‖T f‖ ≤ A * spn m f) : CRapObs T := by
  refine ⟨RapObs.of_bound hadd (fun r f hf ↦ ?_) hb, hsmul⟩
  rw [← IsScalarTower.algebraMap_smul ℂ r f, hsmul _ hf, IsScalarTower.algebraMap_smul]

end CRapObs

theorem cRapObs_zero : CRapObs (fun _ : E → F ↦ (0 : H)) :=
  ⟨rapObs_zero, fun _ _ _ ↦ (smul_zero _).symm⟩

theorem cRapObs_sum {ι : Type*} {s : Finset ι} {T : ι → (E → F) → H}
    (h : ∀ i ∈ s, CRapObs (T i)) : CRapObs (fun f ↦ ∑ i ∈ s, T i f) :=
  ⟨rapObs_sum (fun i hi ↦ (h i hi).toRapObs), fun c f hf ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i hi ↦ (h i hi).csmul c hf)⟩

theorem cRapObs_eval (x : E) : CRapObs (fun f : E → F ↦ f x) :=
  ⟨rapObs_eval x, fun _ _ _ ↦ rfl⟩

/-! ## Uniformly tame families -/

variable {I : Type} {l k : ℕ}

/-- Uniformly tame family. No topology/data required on index `I`. -/
structure UTame (loss : ℕ) (T : I → (E → F) → G → H) : Prop where
  cOp (i : I) : CRapOp (T i)
  tame (n : ℕ) : ∃ A, 0 < A ∧ ∀ (i : I) ⦃f⦄, Rapid f →
    spn n (T i f) ≤ A * spn (n + loss) f

theorem TameOp.const {T : (E → F) → G → H} (hT : TameOp l T) :
    UTame l (fun _ : I ↦ T) := by
  refine ⟨fun _ ↦ hT.toCRapOp, fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := hT.tame n
  exact ⟨A, hA, fun _ ↦ h⟩

namespace UTame

variable {S T : I → (E → F) → G → H}

theorem op (h : UTame l T) (i : I) : TameOp l (T i) := by
  refine ⟨h.cOp i, fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := h.tame n
  exact ⟨A, hA, h i⟩

theorem rapid (h : UTame l T) (i : I) {f} (hf : Rapid f) :
    Rapid (T i f) := (h.cOp i).rapid hf

theorem pre {I' : Type} (h : UTame l T) (u : I' → I) :
    UTame l (fun i ↦ T (u i)) := by
  refine ⟨fun i ↦ h.cOp (u i), fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := h.tame n
  exact ⟨A, hA, fun i ↦ h (u i)⟩

theorem of_cRapOp (hT : ∀ i, CRapOp (T i))
    (hb : ∀ n, ∃ A, ∀ i ⦃f⦄, Rapid f → spn n (T i f) ≤ A * spn (n + l) f) :
    UTame l T := by
  refine ⟨hT, fun n ↦ ?_⟩
  obtain ⟨A, hA⟩ := hb n
  exact ⟨max 1 A, zero_lt_one.trans_le (le_max_left ..), fun i _ hf ↦
    (hA i hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..))⟩

theorem of_bound
    (hrap : ∀ i ⦃f⦄, Rapid f → Rapid (T i f))
    (hadd : ∀ i ⦃f g⦄, Rapid f → Rapid g → T i (f + g) = T i f + T i g)
    (hsmul : ∀ i (c : ℂ) ⦃f⦄, Rapid f → T i (c • f) = c • T i f)
    (hb : ∀ n, ∃ A, ∀ i ⦃f⦄, Rapid f → spn n (T i f) ≤ A * spn (n + l) f) :
    UTame l T := by
  refine .of_cRapOp (fun i ↦ .of_bound (hrap i) (hadd i) (hsmul i) (fun n ↦ ?_)) hb
  obtain ⟨A, hA⟩ := hb n
  exact ⟨n + l, A, hA i⟩

theorem mono (hT : UTame l T) (hle : l ≤ k) : UTame k T := by
  refine ⟨fun i ↦ (hT.cOp i), fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := hT.tame n
  exact ⟨A, hA, fun i _ hf ↦ (h i hf).trans
    (mul_le_mul_of_nonneg_left (hf.spn_mono (Nat.add_le_add_left hle _)) hA.le)⟩

theorem congr (hS : UTame l S) (he : ∀ i ⦃f⦄, Rapid f → S i f = T i f) :
    UTame l T := by
  refine ⟨fun i ↦ (hS.cOp i).congr (he i), fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := hS.tame n
  exact ⟨A, hA, fun i _ hf ↦ he i hf ▸ h i hf⟩

theorem comp {U : I → (J → K) → E → F} (hT : UTame l T) (hU : UTame k U) :
    UTame (l + k) (fun i f ↦ T i (U i f)) := by
  refine ⟨fun i ↦ (hT.cOp i).comp (hU.cOp i), fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := hT.tame n
  obtain ⟨B, hB, h'⟩ := hU.tame (n + l)
  refine ⟨A * B, mul_pos hA hB, fun i _ hf ↦ (h i (hU.rapid i hf)).trans ?_⟩
  rw [mul_assoc, ← add_assoc]
  exact mul_le_mul_of_nonneg_left (h' i hf) hA.le

theorem op_add (hS : UTame l S) (hT : UTame l T) :
    UTame l (fun i f ↦ S i f + T i f) := by
  refine ⟨fun i ↦ (hS.cOp i).op_add (hT.cOp i), fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := hS.tame n
  obtain ⟨B, hB, h'⟩ := hT.tame n
  refine ⟨A + B, add_pos hA hB, fun i _ hf ↦
    ((hS.rapid i hf).spn_add (hT.rapid i hf) _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h i hf) (h' i hf)

theorem op_smul_bdd (hS : UTame l S) {a : I → ℂ} {C : ℝ} (hC : ∀ i, ‖a i‖ ≤ C) :
    UTame l (fun i f ↦ a i • S i f) := by
  refine .of_cRapOp (fun i ↦ (hS.cOp i).op_smul _) (fun n ↦ ?_)
  obtain ⟨A, _, h⟩ := hS.tame n
  refine ⟨C * A, fun i f hf ↦ ?_⟩
  rw [(hS.rapid i hf).spn_smul, mul_assoc]
  exact mul_le_mul (hC i) (h i hf) (spn_nonneg ..) ((norm_nonneg _).trans (hC i))

theorem op_smul (hS : UTame l S) (c : ℂ) : UTame l (fun i f ↦ c • S i f) :=
  hS.op_smul_bdd (fun _ ↦ le_rfl)

theorem op_neg (hS : UTame l S) : UTame l (fun i f ↦ -S i f) := by
  simpa only [neg_one_smul] using hS.op_smul (-1)

theorem op_sub (hS : UTame l S) (hT : UTame l T) :
    UTame l (fun i f ↦ S i f - T i f) := by
  simpa only [sub_eq_add_neg] using hS.op_add hT.op_neg

theorem fam (h : UTame l T) {f : I → E → F} (hf : RapidFam f) :
    RapidFam (fun i ↦ T i (f i)) := by
  refine hf.of_le (fun i ↦ h.rapid i (hf.rapid i)) (fun n ↦ ?_)
  obtain ⟨A, hA, h⟩ := h.tame n
  exact ⟨n + l, A, hA.le, fun i ↦ h i (hf.rapid i)⟩

theorem fam_apply (h : UTame l T) {f} (hf : Rapid f) :
    RapidFam (fun i ↦ T i f) := h.fam (.const hf)

/-- Joint rapid continuity, given only pointwise convergence on one fixed input. -/
theorem lim [SchAPI] [FiniteDimensional ℝ G] [CompleteSpace H]
    {f : I → E → F} {L : Filter I} [L.NeBot] {g : E → F} {u : G → H}
    (h : UTame l T) (hf : RapLim f L g)
    (hp : ∀ x, Tendsto (fun i ↦ T i g x) L (𝓝 (u x))) :
    RapLim (fun i ↦ T i (f i)) L u := by
  have e : RapLim (fun i ↦ T i (f i - g)) L 0 := by
    refine ⟨rapid_zero, hf.eventually.mono (fun i hi ↦ h.rapid i (hi.sub hf.rapid)), fun n ↦ ?_⟩
    obtain ⟨A, _, hb⟩ := h.tame n
    have h0 := (hf.tends (n + l)).const_mul A
    rw [mul_zero] at h0
    simp_rw [sub_zero]
    exact squeeze_zero' (.of_forall fun _ ↦ spn_nonneg ..)
      (hf.eventually.mono fun i hi ↦ hb i (hi.sub hf.rapid)) h0
  have s := e.add ((h.fam_apply hf.rapid).lim hp)
  rw [zero_add] at s
  refine s.congr ?_
  filter_upwards [hf.eventually] with i hi
  rw [(h.cOp i).toRapOp.sub hi hf.rapid, sub_add_cancel]

theorem rapInt [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (h : UTame l T) {f} (hf : Rapid f)
    (hm : ∀ x, AEStronglyMeasurable (fun i ↦ T i f x) μ) :
    RapInt (fun i ↦ T i f) μ :=
  (h.fam_apply hf).rapInt hm

end UTame

/-! ## Tame calculus -/

namespace TameOp

variable {S T : (E → F) → G → H}

theorem of_cRapOp (hT : CRapOp T)
    (hb : ∀ n, ∃ A, ∀ ⦃f⦄, Rapid f → spn n (T f) ≤ A * spn (n + l) f) :
    TameOp l T := by
  refine ⟨hT, fun n ↦ ?_⟩
  obtain ⟨A, hA⟩ := hb n
  exact ⟨max 1 A, zero_lt_one.trans_le (le_max_left ..), fun _ hf ↦
    (hA hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..))⟩

theorem of_bound
    (hrap : ∀ ⦃f⦄, Rapid f → Rapid (T f))
    (hadd : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hsmul : ∀ (c : ℂ) ⦃f⦄, Rapid f → T (c • f) = c • T f)
    (hb : ∀ n, ∃ A, ∀ ⦃f⦄, Rapid f → spn n (T f) ≤ A * spn (n + l) f) :
    TameOp l T :=
  .of_cRapOp (.of_bound hrap hadd hsmul (fun n ↦ ⟨_, hb n⟩)) hb

theorem mono (hT : TameOp l T) (hle : l ≤ k) : TameOp k T :=
  (hT.const.mono hle).op ()

theorem congr (hS : TameOp l S) (he : ∀ ⦃f⦄, Rapid f → S f = T f) :
    TameOp l T :=
  (hS.const.congr (fun _ ↦ he)).op ()

theorem comp {U : (J → K) → E → F} (hT : TameOp l T) (hU : TameOp k U) :
    TameOp (l + k) (fun f ↦ T (U f)) :=
  (hT.const.comp hU.const).op ()

theorem op_add (hS : TameOp l S) (hT : TameOp l T) :
    TameOp l (fun f ↦ S f + T f) :=
  (hS.const.op_add hT.const).op ()

theorem op_smul (hS : TameOp l S) (c : ℂ) :
    TameOp l (fun f ↦ c • S f) :=
  (hS.const.op_smul c).op ()

theorem op_neg (hS : TameOp l S) : TameOp l (fun f ↦ -S f) :=
  hS.const.op_neg.op ()

theorem op_sub (hS : TameOp l S) (hT : TameOp l T) :
    TameOp l (fun f ↦ S f - T f) :=
  (hS.const.op_sub hT.const).op ()

end TameOp

theorem tame_id : TameOp 0 (fun f : E → F ↦ f) :=
  ⟨⟨rapOp_id, fun _ _ _ ↦ rfl⟩, fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by rw [one_mul, add_zero]⟩⟩

theorem tame_zero {l : ℕ} : TameOp l (fun _ : E → F ↦ (0 : G → H)) :=
  .of_cRapOp cRapOp_zero (fun _ ↦ ⟨0, fun _ _ ↦ by rw [zero_mul, spn_zero]⟩)

theorem tame_sum {l : ℕ} {ι : Type*} {s : Finset ι} {T : ι → (E → F) → G → H}
    (h : ∀ i ∈ s, TameOp l (T i)) :
    TameOp l (fun f ↦ ∑ i ∈ s, T i f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact tame_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).op_add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem tame_post (L : F →L[ℂ] H) :
    TameOp 0 (fun (f : E → F) x ↦ L (f x)) :=
  .of_cRapOp
    ⟨rapOp_post (L.restrictScalars ℝ), fun _ _ _ ↦ funext fun _ ↦ L.map_smul ..⟩
    (fun n ↦ ⟨_, fun _ hf ↦ hf.spn_post (L.restrictScalars ℝ) n⟩)

theorem tame_fderiv :
    TameOp 1 (fun f : E → F ↦ fderiv ℝ f) :=
  ⟨⟨rapOp_fderiv, fun c _ hf ↦ funext fun x ↦ fderiv_const_smul (hf.differentiable x) c⟩,
   fun n ↦ ⟨1, zero_lt_one, fun _ hf ↦ by rw [one_mul]; exact hf.spn_fderiv n⟩⟩

theorem tame_fderiv_apply (v : E) :
    TameOp 1 (fun (f : E → F) x ↦ fderiv ℝ f x v) := by
  let L : (E →L[ℝ] F) →L[ℂ] F :=
    { toFun := fun g ↦ g v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (ContinuousLinearMap.apply ℝ F v).continuous }
  exact (tame_post L).comp tame_fderiv

theorem tame_pi_iff {l : ℕ} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, NormedSpace ℂ (X i)]
    {T : (E → F) → G → ∀ i, X i} :
    TameOp l T ↔ ∀ i, TameOp l (fun f x ↦ T f x i) := by
  classical
  rw [← zero_add l]
  constructor
  · intro h i
    exact (tame_post (ContinuousLinearMap.proj i)).comp ((zero_add l) ▸ h)
  · intro h
    rw [zero_add] at h
    refine (tame_sum (s := Finset.univ) fun i _ ↦
      (tame_post (ContinuousLinearMap.single ℂ X i)).comp (h i)).congr (fun f _ ↦ ?_)
    funext x
    rw [Finset.sum_apply]
    exact Finset.univ_sum_single (T f x)

variable [SchAPI]

theorem tame_compCLE (L : G ≃L[ℝ] E) :
    TameOp 0 (fun (f : E → F) x ↦ f (L x)) :=
  .of_cRapOp ⟨rapOp_compCLE L, fun _ _ _ ↦ rfl⟩
    (fun n ↦ ⟨_, fun _ hf ↦ hf.spn_compCLE L n⟩)

theorem Lin.tame [FiniteDimensional ℝ G] {L : G → E}
    (hL : Lin L) (hi : Injective L) :
    TameOp 0 (fun (f : E → F) x ↦ f (L x)) := by
  obtain ⟨C, _, h⟩ := hL.linear.injective_iff_antilipschitz.mp hi
  have hb (x : G) : ‖x‖ ≤ C * ‖hL.clm x‖ := by
    change ‖x‖ ≤ C * ‖hL.linear x‖
    simpa only [_root_.map_zero, dist_zero_right] using h.le_mul_dist x 0
  exact .of_bound (fun _ hf ↦ hf.comp_inj (L := hL.clm) hi)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun n ↦ ⟨_, fun _ hf ↦ hf.spn_pre hL.clm hb n⟩)

theorem tame_swap :
    TameOp 0 (fun (f : E × G → F) (x : G × E) ↦ f x.swap) :=
  tame_compCLE (ContinuousLinearEquiv.prodComm ℝ G E)

theorem cRapOp_temp {p : E → ℂ} (h : p.HasTemperateGrowth) :
    CRapOp (fun (f : E → ℂ) x ↦ p x * f x) :=
  ⟨rapOp_mul_left h, fun c f _ ↦ funext fun x ↦ mul_left_comm (p x) c (f x)⟩

theorem tame_tensor_left {f : E → ℂ} (hf : Rapid f) :
    TameOp 0 (fun (g : G → ℂ) (x : E × G) ↦ f x.1 * g x.2) :=
  .of_cRapOp
    ⟨rapOp_tensor_mul_left hf, fun c g _ ↦ funext fun x ↦ mul_left_comm (f x.1) c (g x.2)⟩
    (fun n ↦ ⟨_, fun _ hg ↦ hf.spn_tensor_mul hg n⟩)

theorem tame_tensor_right {g : G → ℂ} (hg : Rapid g) :
    TameOp 0 (fun (f : E → ℂ) (x : E × G) ↦ f x.1 * g x.2) :=
  (tame_swap.comp (tame_tensor_left hg)).congr (fun _ _ ↦ funext fun _ ↦ mul_comm ..)

theorem CRapOp.inner [FiniteDimensional ℝ J] [FiniteDimensional ℝ E]
    [CompleteSpace F] [FiniteDimensional ℝ G] [CompleteSpace H]
    {T : (E → F) → G → H} (h : CRapOp T) :
    CRapOp (fun (f : J × E → F) (x : J × G) ↦ T (fun y ↦ f (x.1, y)) x.2) :=
  ⟨h.toRapOp.innerOp, fun c _ hf ↦ funext fun x ↦
    congrFun (h.csmul c (hf.slice x.1)) x.2⟩

theorem CRapObs.inner [FiniteDimensional ℝ J] [FiniteDimensional ℝ E]
    [CompleteSpace F] [CompleteSpace H]
    {T : (E → F) → H} (h : CRapObs T) :
    CRapOp (fun (f : J × E → F) x ↦ T (fun y ↦ f (x, y))) :=
  ⟨h.toRapObs.innerObs, fun c _ hf ↦ funext fun x ↦ h.csmul c (hf.slice x)⟩

section
variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem cRapObs_integral [CompleteSpace F] :
    CRapObs (fun f : E → F ↦ ∫ x, f x) :=
  ⟨rapObs_integral, fun c f _ ↦ integral_smul c f⟩

theorem cRapObs_ip2 {f : E → ℂ} (hf : Rapid f) : CRapObs (ip2 f) :=
  ⟨hf.rapObs_ip2, fun c g _ ↦ ip2_smul_right f g c⟩

/-- Varying the first slot instead. This one is antilinear. -/
theorem rapObs_ip2' {g : E → ℂ} (hg : Rapid g) : RapObs (fun f ↦ ip2 f g) :=
  (hg.rapObs_ip2.post Complex.conjCLE.toContinuousLinearMap).congr
    (fun _ _ ↦ ip2_conj ..)

end

section
variable [Cartesian E] [MeasureSpace E] [BorelSpace E] [CartesianVol E]

theorem tame_SFT : TameOp (Module.finrank ℝ E + 1) (fun f : E → ℂ ↦ SFT f) := by
  refine ⟨⟨rapOp_SFT, fun c f _ ↦ SFT_smul f c⟩, fun n ↦ ?_⟩
  rw [← add_assoc]
  exact spn_SFT_est n

theorem tame_iSFT : TameOp (Module.finrank ℝ E + 1) (fun f : E → ℂ ↦ iSFT f) := by
  refine ⟨⟨rapOp_iSFT, fun c f _ ↦ iSFT_smul f c⟩, fun n ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := tame_SFT.tame (E := E) n
  exact ⟨A, hA, fun _ hf ↦ (hf.sft.spn_reflect n).le.trans (h hf)⟩

end

/-! ## Integrating uniformly tame families -/

omit [NormedSpace ℂ F] in
theorem spn_integral_le [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    {f : I → E → F} (h : RapInt f μ)
    {n : ℕ} {C : ℝ} (hb : ∀ᵐ i ∂μ, spn n (f i) ≤ C) :
    spn n (fun x ↦ ∫ i, f i x ∂μ) ≤ μ.real Set.univ * C := by
  refine (h.spn_integral n).trans ?_
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono_ae (h.integrable_spn n) (integrable_const C) hb

omit [NormedSpace ℂ F] in
theorem spn_average_le [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace I] {μ : Measure I} [IsProbabilityMeasure μ]
    {f : I → E → F} (h : RapInt f μ)
    {n : ℕ} {C : ℝ} (hb : ∀ᵐ i ∂μ, spn n (f i) ≤ C) :
    spn n (fun x ↦ ∫ i, f i x ∂μ) ≤ C := by
  simpa using spn_integral_le h hb

variable [FiniteDimensional ℝ G] [CompleteSpace H]

theorem UTame.integrate {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : I × X → (E → F) → G → H}
    (h : UTame l T)
    (hm : ∀ i ⦃f⦄, Rapid f → ∀ y, AEStronglyMeasurable (fun x ↦ T (i, x) f y) μ) :
    UTame l (fun i f y ↦ ∫ x, T (i, x) f y ∂μ) := by
  have hr (i) {f} (hf : Rapid f) : RapInt (fun x ↦ T (i, x) f) μ :=
    (h.pre (Prod.mk i)).rapInt hf (hm i hf)
  refine .of_bound (fun i _ hf ↦ (hr i hf).rapid_integral) ?_ ?_ ?_
  · intro i f g hf hg
    funext y
    rw [Pi.add_apply, ← integral_add ((hr i hf).integrable_apply y)
      ((hr i hg).integrable_apply y)]
    exact integral_congr_ae (.of_forall fun x ↦ congrFun ((h.cOp _).add hf hg) y)
  · intro i c f hf
    funext y
    rw [Pi.smul_apply, ← integral_smul]
    exact integral_congr_ae (.of_forall fun x ↦ congrFun ((h.cOp _).csmul c hf) y)
  · intro n
    obtain ⟨A, _, hb⟩ := h.tame n
    refine ⟨μ.real Set.univ * A, fun i _ hf ↦ ?_⟩
    rw [mul_assoc]
    exact spn_integral_le (hr i hf) (.of_forall fun x ↦ hb _ hf)

theorem UTame.integral [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    {T : I → (E → F) → G → H} (h : UTame l T)
    (hm : ∀ ⦃f⦄, Rapid f → ∀ y, AEStronglyMeasurable (fun i ↦ T i f y) μ) :
    TameOp l (fun f y ↦ ∫ i, T i f y ∂μ) :=
  ((h.pre Prod.snd).integrate (fun _ ↦ hm)).op ()

end

/-! ## Orthogonal maps -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An orthogonal map on a Cartesian space. -/
structure Ortho (L : E → E) : Prop extends Lin L where
  map_pairing (x y) : pairing (L x) (L y) = pairing x y

section
variable (E)

def euclid : E ≃L[ℝ] EuclideanSpace ℝ (Cartesian.Idx E) :=
  Cartesian.coords.trans (EuclideanSpace.equiv _ _).symm

def orthoSize : ℝ :=
  max 1 (‖(euclid E).symm.toContinuousLinearMap‖ * ‖(euclid E).toContinuousLinearMap‖)

/-- A convenient seminorm bound for orthogonal pullbacks. -/
def orthoCost (n : ℕ) : ℝ := orthoSize E ^ n * orthoSize E ^ n

theorem one_le_orthoSize : 1 ≤ orthoSize E := le_max_left ..

theorem orthoSize_pos : 0 < orthoSize E := zero_lt_one.trans_le (one_le_orthoSize E)

theorem orthoCost_pos (n : ℕ) : 0 < orthoCost E n :=
  mul_pos (pow_pos (orthoSize_pos E) _) (pow_pos (orthoSize_pos E) _)

theorem norm_euclid (x : E) : ‖euclid E x‖ = √(pairing x x) := by
  rw [pairing_eq, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← sq, dotProduct]
  rfl

theorem norm_le_of_pairing_le {x y : E} (h : pairing x x ≤ pairing y y) :
    ‖x‖ ≤ orthoSize E * ‖y‖ := by
  have h₀ := (euclid E).symm.toContinuousLinearMap.le_opNorm (euclid E x)
  change ‖(euclid E).symm (euclid E x)‖ ≤ _ at h₀
  rw [ContinuousLinearEquiv.symm_apply_apply] at h₀
  refine h₀.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    ((euclid E).toContinuousLinearMap.le_opNorm y)) (norm_nonneg _)
  change ‖euclid E x‖ ≤ ‖euclid E y‖
  rw [norm_euclid, norm_euclid]
  exact Real.sqrt_le_sqrt h

end

namespace Ortho
open scoped RealArith

variable {L M : E → E}

protected theorem id : Ortho (fun x : E ↦ x) :=
  ⟨Lin.id, fun _ _ ↦ rfl⟩

theorem comp (h : Ortho L) (h' : Ortho M) :
    Ortho (fun x ↦ L (M x)) :=
  ⟨h.toLin.comp h'.toLin, fun _ _ ↦ (h.map_pairing ..).trans (h'.map_pairing ..)⟩

theorem of_self (h : Lin L) (hs : ∀ x, pairing (L x) (L x) = pairing x x) :
    Ortho L := by
  refine ⟨h, fun x y ↦ ?_⟩
  have s := hs (x + y)
  simp only [h.map_add, pairing_add, add_pairing, hs] at s
  rw [pairing_comm y x, pairing_comm (L y) (L x)] at s
  rarith [s]

theorem prod [Cartesian F] {N : F → F} (h : Ortho L) (h' : Ortho N) :
    Ortho (fun x : E × F ↦ (L x.1, N x.2)) :=
  ⟨(h.toLin.comp Lin.fst).prod (h'.toLin.comp Lin.snd),
    fun _ _ ↦ congrArg₂ (· + ·) (h.map_pairing ..) (h'.map_pairing ..)⟩

theorem swap : Ortho (fun x : E × E ↦ x.swap) :=
  ⟨Lin.snd.prod Lin.fst, fun _ _ ↦ add_comm ..⟩

attribute [local instance] Cartesian.fd

theorem injective (h : Ortho L) : Injective L := by
  intro x y he
  rw [← sub_eq_zero, ← pairing_self_eq_zero, ← h.map_pairing,
    h.toLin.map_sub, he, sub_self, pairing_zero]

theorem surjective (h : Ortho L) : Surjective L :=
  (LinearMap.injective_iff_surjective (f := h.toLin.linear)).mp h.injective

def equiv (h : Ortho L) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective h.toLin.linear ⟨h.injective, h.surjective⟩).toContinuousLinearEquiv

theorem equiv_apply (h : Ortho L) (x : E) : h.equiv x = L x := rfl

theorem symm (h : Ortho L) : Ortho h.equiv.symm := by
  refine ⟨Lin.of_linear h.equiv.symm.toLinearMap, fun x y ↦ ?_⟩
  rw [← h.map_pairing, ← h.equiv_apply, ← h.equiv_apply (h.equiv.symm y)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem continuous (h : Ortho L) : Continuous L := h.toLin.continuous

theorem norm_le (h : Ortho L) (x : E) : ‖L x‖ ≤ orthoSize E * ‖x‖ :=
  norm_le_of_pairing_le E (h.map_pairing x x).le

theorem norm_ge (h : Ortho L) (x : E) : ‖x‖ ≤ orthoSize E * ‖L x‖ :=
  norm_le_of_pairing_le E (h.map_pairing x x).ge

section
variable [MeasureSpace E] [BorelSpace E] [CartesianVol E]

theorem mp (h : Ortho L) : MeasurePreserving L := by
  let e := euclid E
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_toLp _).comp CartesianVol.mp
  have he' : MeasurePreserving e.symm :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he
  have hn (x) : ‖e (L (e.symm x))‖ = ‖x‖ := by
    rw [norm_euclid, h.map_pairing, ← norm_euclid,
      ContinuousLinearEquiv.apply_symm_apply]
  let I : EuclideanSpace ℝ (Cartesian.Idx E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Cartesian.Idx E) :=
    { toLinearEquiv := ((e.symm.trans h.equiv).trans e).toLinearEquiv
      norm_map' := hn }
  have H : e.symm ∘ I ∘ e = L := by
    funext x
    change e.symm (e (L (e.symm (e x)))) = L x
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact H ▸ he'.comp (I.measurePreserving.comp he)

theorem integral (h : Ortho L) (f : E → F) :
    ∫ x, f (L x) = ∫ x, f x :=
  h.mp.integral_comp h.equiv.toHomeomorph.measurableEmbedding f

theorem ip2_comp (h : Ortho L) (f g : E → ℂ) :
    ip2 (fun x ↦ f (L x)) (fun x ↦ g (L x)) = ip2 f g :=
  h.integral (fun x ↦ conj (f x) * g x)

theorem norm2_comp (h : Ortho L) (f : E → ℂ) :
    norm2 (fun x ↦ f (L x)) = norm2 f :=
  congrArg Real.sqrt (h.integral (fun x ↦ ‖f x‖ ^ 2))

theorem SFT_comp (h : Ortho L) (f : E → ℂ) :
    SFT (fun x ↦ f (L x)) = fun x ↦ SFT f (L x) := by
  funext ξ
  unfold SFT
  conv_rhs => rw [← h.integral]
  simp_rw [h.map_pairing]

end

variable [SchAPI]

theorem rapid (h : Ortho L) {f : E → F} (hf : Rapid f) :
    Rapid (fun x ↦ f (L x)) :=
  hf.compCLE h.equiv

theorem spn_comp (h : Ortho L) {f : E → F} (hf : Rapid f) (n : ℕ) :
    spn n (fun x ↦ f (L x)) ≤ orthoCost E n * spn n f := by
  refine (hf.spn_pre h.toLin.clm h.norm_ge n).trans ?_
  rw [max_eq_right (one_le_orthoSize E)]
  have hb : ‖h.toLin.clm‖ ≤ orthoSize E :=
    ContinuousLinearMap.opNorm_le_bound _ (orthoSize_pos E).le h.norm_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_orthoSize E) hb) n)
    (pow_nonneg (orthoSize_pos E).le n)) (spn_nonneg ..)

theorem tame (h : Ortho L) [NormedSpace ℂ F] :
    TameOp 0 (fun (f : E → F) x ↦ f (L x)) :=
  tame_compCLE h.equiv

end Ortho

theorem uTame_ortho [SchAPI] [NormedSpace ℂ F] {I : Type} {L : I → E → E}
    (h : ∀ i, Ortho (L i)) :
    UTame 0 (fun i (f : E → F) x ↦ f (L i x)) :=
  ⟨fun i ↦ (h i).tame.toCRapOp,
   fun n ↦ ⟨_, orthoCost_pos E n, fun i _ hf ↦ (h i).spn_comp hf n⟩⟩

/-! ## Averaging orthogonal actions

We want projectors on one leg and on pairs. Here are the arguments common
to both. The actions are orthogonal substitutions, times a phase scalar.
-/

variable {I : Type} [AddCommGroup I] [TopologicalSpace I] [MeasurableSpace I]

/-- `P` an average of the action `T`; invariant under shifting integration.
We will take `I` to be the one- and two-angle parameter spaces, with a
probability measure on the period domain. -/
structure Twirl (μ : Measure I) (T : I → (E → ℂ) → E → ℂ)
    (P : (E → ℂ) → E → ℂ) : Prop where
  repr (i : I) : ∃ (c : ℂ) (L : E → E), ‖c‖ = 1 ∧ Ortho L ∧
    T i = fun f x ↦ c * f (L x)
  add (i j : I) (f) : T (i + j) f = T i (T j f)
  cont ⦃f⦄ : Continuous f → ∀ x, Continuous (fun i ↦ T i f x)
  avg (f) (x) : P f x = ∫ i, T i f x ∂μ
  shift ⦃f⦄ : Continuous f → ∀ j x,
    ∫ i, T (i + j) f x ∂μ = ∫ i, T i f x ∂μ

namespace Twirl

variable {μ : Measure I} {T : I → (E → ℂ) → E → ℂ}
  {P : (E → ℂ) → E → ℂ} (h : Twirl μ T P) {f g : E → ℂ}
include h

theorem average (f) : P f = fun x ↦ ∫ i, T i f x ∂μ :=
  funext (h.avg f)

theorem invariant (hf : Continuous f) (j) : P (T j f) = P f := by
  funext x
  simp only [h.avg, ← h.add]
  exact h.shift hf j x

theorem fixed (hf : Continuous f) (j) : T j (P f) = P f := by
  funext x
  conv_rhs => rw [h.avg, ← h.shift hf j]
  have e (i) : T (i + j) f = T j (T i f) := by rw [add_comm, h.add]
  obtain ⟨c, L, _, _, he⟩ := h.repr j
  simp_rw [e, he, h.avg, integral_const_mul]

theorem eq_of_fixed [IsProbabilityMeasure μ]
    (hf : ∀ j, T j f = f) : P f = f := by
  funext x; simp [h.avg, hf]

theorem unitary [MeasureSpace E] [BorelSpace E] [CartesianVol E] (i) (f g) :
    ip2 (T i f) (T i g) = ip2 f g := by
  obtain ⟨c, L, hc, hL, e⟩ := h.repr i
  rw [e]
  change ip2 (c • (f ∘ L)) (c • (g ∘ L)) = _
  rw [ip2_smul_left, ip2_smul_right, ← mul_assoc, Complex.conj_mul', hc,
    Complex.ofReal_one, one_pow, one_mul]
  exact hL.ip2_comp f g

variable [SchAPI]

theorem sft_each [MeasureSpace E] [BorelSpace E] [CartesianVol E] (i) (f) :
    SFT (T i f) = T i (SFT f) := by
  obtain ⟨c, L, _, hL, e⟩ := h.repr i
  rw [e]
  change SFT (c • (fun x ↦ f (L x))) = _
  rw [SFT_smul, hL.SFT_comp]
  rfl

theorem uTame : UTame 0 T := by
  choose c L hc hL e using h.repr
  rw [funext e]
  exact (uTame_ortho hL).op_smul_bdd (fun i ↦ (hc i).le)

theorem spn_each (i) (hf : Rapid f) (n : ℕ) :
    spn n (T i f) ≤ orthoCost E n * spn n f := by
  obtain ⟨c, L, hc, hL, e⟩ := h.repr i
  rw [e]
  change spn n (c • (fun x ↦ f (L x))) ≤ _
  rw [(hL.rapid hf).spn_smul, hc, one_mul]
  exact hL.spn_comp hf n

attribute [local instance] Cartesian.fd

theorem continuous (hf : Rapid f) (i) :
    RapLim (fun j ↦ T j f) (𝓝 i) (T i f) :=
  (h.uTame.fam_apply hf).lim fun x ↦ (h.cont hf.continuous x).tendsto i

variable [OpensMeasurableSpace I] [IsProbabilityMeasure μ]

theorem rapInt (hf : Rapid f) : RapInt (fun i ↦ T i f) μ :=
  h.uTame.rapInt hf fun x ↦ (h.cont hf.continuous x).aestronglyMeasurable

theorem tame : TameOp 0 P := by
  apply (h.uTame.integral (μ := μ)
    (fun _ hf ↦ (h.rapInt hf).meas)).congr
  exact fun _ _ ↦ (h.average _).symm

theorem spn_le (hf : Rapid f) (n : ℕ) :
    spn n (P f) ≤ orthoCost E n * spn n f := by
  rw [h.average]
  exact spn_average_le (h.rapInt hf) (.of_forall fun i ↦ h.spn_each i hf n)

theorem comm {S : (E → ℂ) → E → ℂ} (hS : RapOp S) (hf : Rapid f)
    (hc : ∀ i, T i (S f) = S (T i f)) :
    P (S f) = S (P f) := by
  rw [h.average, h.average, hS.integral_apply (h.rapInt hf)]
  simp_rw [hc]

theorem obs [CompleteSpace F] {L : (E → ℂ) → F} (hL : RapObs L)
    (hf : Rapid f) (hc : ∀ i, L (T i f) = L f) :
    L (P f) = L f := by
  rw [h.average, hL.integral (h.rapInt hf)]
  simp [hc]

variable [MeasureSpace E] [BorelSpace E] [CartesianVol E]

theorem sft (hf : Rapid f) :
    P (SFT f) = SFT (P f) :=
  h.comm rapOp_SFT hf (fun i ↦ (h.sft_each i f).symm)

theorem ip_proj (hf : Rapid f) (hg : Rapid g) :
    ip2 (P f) (P g) = ip2 (P f) g := by
  refine h.obs (h.tame.rapid hf).rapObs_ip2 hg (fun i ↦ ?_)
  have hu := h.unitary i (P f) g
  rwa [h.fixed hf.continuous] at hu

theorem ip_eq (hf : Rapid f) (hg : Rapid g) :
    ip2 (P f) g = ip2 f (P g) := by
  rw [← h.ip_proj hf hg, ← ip2_conj, h.ip_proj hg hf, ip2_conj]

end Twirl

end

/-! ## Temperate multipliers and vector fields -/

section
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem Lin.temp [FiniteDimensional ℝ E] {f : E → F} (h : Lin f) :
    f.HasTemperateGrowth :=
  h.clm.hasTemperateGrowth

section
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem Bil.temp_comp {B : F → G → H} (h : Bil B)
    {f : E → F} {g : E → G} (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x ↦ B (f x) (g x)).HasTemperateGrowth :=
  h.bounded.toContinuousLinearMap.bilinear_hasTemperateGrowth hf hg

theorem Bil.temp {B : F → G → H} (h : Bil B) :
    (uncurry B).HasTemperateGrowth :=
  h.temp_comp Lin.fst.temp Lin.snd.temp

end

theorem Qua.temp [FiniteDimensional ℝ E] {q : E → F} (h : Qua q) :
    q.HasTemperateGrowth := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  exact hB.temp_comp Lin.id.temp Lin.id.temp

private theorem iter_linear (L : E →L[ℝ] F) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x ↦ L x) x‖ ≤ ‖L‖ * (1 + ‖x‖) ^ 1 := by
  match i with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, pow_one]
    exact (L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg L))
  | 1 =>
    rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]
    exact le_mul_of_one_le_right (norm_nonneg L) (by simp)
  | j + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x ↦ L x) = fun _ ↦ L
      from funext fun _ ↦ L.fderiv]
    simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero]
    positivity

variable [SchAPI]

section
variable [NormedSpace ℂ F] [NormedSpace ℂ H]

theorem cRapOp_bilin (B : G →L[ℝ] F →L[ℝ] H)
    (hB : ∀ (c : ℂ) x y, B x (c • y) = c • B x y)
    {v : E → G} (hv : v.HasTemperateGrowth) :
    CRapOp (fun (f : E → F) x ↦ B (v x) (f x)) :=
  ⟨rapOp_bilin_left B hv, fun _ _ _ ↦ funext fun _ ↦ hB ..⟩

theorem tame_bilin (B : G →L[ℝ] F →L[ℝ] H)
    (hB : ∀ (c : ℂ) x y, B x (c • y) = c • B x y)
    (L : E →L[ℝ] G) :
    TameOp 1 (fun (f : E → F) x ↦ B (L x) (f x)) :=
  .of_cRapOp (cRapOp_bilin B hB L.hasTemperateGrowth)
    (fun _ ↦ ⟨_, fun _ hf ↦ hf.spn_temp_bilin B L.contDiff (fun i _ ↦ iter_linear L i)⟩)

theorem Lin.tame_mul [FiniteDimensional ℝ E] {v : E → ℂ} (hv : Lin v) :
    TameOp 1 (fun (f : E → ℂ) x ↦ v x * f x) :=
  tame_bilin (ContinuousLinearMap.mul ℝ ℂ) (fun c x y ↦ mul_left_comm x c y) hv.clm

/-- Directional derivative at a varying vector `v x`. -/
theorem cRapOp_field {v : E → E} (hv : v.HasTemperateGrowth) :
    CRapOp (fun (f : E → F) x ↦ fderiv ℝ f x (v x)) :=
  (cRapOp_bilin (ContinuousLinearMap.apply ℝ F) (fun _ _ _ ↦ rfl) hv).comp
    tame_fderiv.toCRapOp

theorem Lin.tame_field [FiniteDimensional ℝ E] {v : E → E} (hv : Lin v) :
    TameOp 2 (fun (f : E → F) x ↦ fderiv ℝ f x (v x)) :=
  (tame_bilin (ContinuousLinearMap.apply ℝ F) (fun _ _ _ ↦ rfl) hv.clm).comp tame_fderiv

end

/-! ## Smoothly varying linear changes

Versions requiring global smoothness in the parameter. -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

theorem rapAt_temp_bilin {f : P → E → F} (hf : RapAt f p)
    (B : G →L[ℝ] F →L[ℝ] H) {v : P × E → G} (hv : v.HasTemperateGrowth) :
    RapAt (fun q x ↦ B (v (q, x)) (f q x)) p := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨_, (rapOp_bilin_left B hv).rapid hg, ?_⟩
  filter_upwards [e] with q eq
  rw [eq]

variable [FiniteDimensional ℝ P]

theorem rapAt_bilin [FiniteDimensional ℝ G]
    {f : P → E → F} (hf : RapAt f p)
    (B : G →L[ℝ] F →L[ℝ] H) {v : P → G} (hv : ContDiff ℝ ∞ v) :
    RapAt (fun q x ↦ B (v q) (f q x)) p := by
  have hf' : RapAt (fun q : P × G ↦ f q.1) (p, v p) :=
    hf.param_comp (.of_forall fun _ ↦ contDiff_fst.contDiffAt)
  have ht : (fun x : (P × G) × E ↦ x.1.2).HasTemperateGrowth :=
    (ContinuousLinearMap.snd ℝ P G).hasTemperateGrowth.comp
      (ContinuousLinearMap.fst ℝ (P × G) E).hasTemperateGrowth
  exact (rapAt_temp_bilin hf' B ht).param_comp (h := fun q ↦ (q, v q)) (p := p)
    (.of_forall fun _ ↦ (contDiff_id.prodMk hv).contDiffAt)

theorem rapAt_mul {f : P → E → ℂ} (hf : RapAt f p)
    {c : P → ℂ} (hc : ContDiff ℝ ∞ c) :
    RapAt (fun q x ↦ c q * f q x) p :=
  rapAt_bilin hf (ContinuousLinearMap.mul ℝ ℂ) hc

theorem rapAt_post [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {f : P → E → F} (hf : RapAt f p)
    {L : P → F → G} (hL : ∀ q, Lin (L q)) (hs : ∀ y, ContDiff ℝ ∞ (fun q ↦ L q y)) :
    RapAt (fun q x ↦ L q (f q x)) p :=
  rapAt_bilin hf (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
    (v := fun q ↦ (hL q).clm) (contDiff_clm_apply_iff.mpr hs)

theorem rapAt_pre [FiniteDimensional ℝ E]
    {f : P → F → G} (hf : RapAt f p)
    {L : P → E → F} (hL : ∀ q, Lin (L q)) (hs : ∀ x, ContDiff ℝ ∞ (fun q ↦ L q x))
    (hi : Injective (L p)) :
    RapAt (fun q x ↦ f q (L q x)) p := by
  have h : ContDiff ℝ ∞ (fun q ↦ (hL q).clm) :=
    contDiff_clm_apply_iff.mpr hs
  simpa only [add_zero, Lin.clm_apply] using hf.pre_affine (b := fun _ ↦ 0)
    (.of_forall fun _ ↦ h.contDiffAt)
    (.of_forall fun _ ↦ contDiff_const.contDiffAt) hi

/-! ## Inner product consequences -/

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
section
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {f g : E → ℂ}

theorem ip2_ext (hf : Rapid f) (hg : Rapid g)
    (h : ∀ ⦃u⦄, Rapid u → ip2 u f = ip2 u g) :
    f = g := by
  have hz : ip2 (f-g) (f-g) = 0 := by
    rw [(hf.sub hg).rapObs_ip2.sub hf hg, h (hf.sub hg), sub_self]
  rw [ip2_self, Complex.ofReal_eq_zero, sq_eq_zero_iff,
    (hf.sub hg).norm2_eq_zero, sub_eq_zero] at hz
  exact hz

theorem ip2_ext' (hf : Rapid f) (hg : Rapid g)
    (h : ∀ ⦃u⦄, Rapid u → ip2 f u = ip2 g u) :
    f = g :=
  ip2_ext hf hg (fun _ hu ↦ by rw [← ip2_conj, h hu, ip2_conj])

theorem norm2_le_of_ip (hf : Rapid f) (hg : Rapid g) (h : ip2 f f = ip2 f g) :
    norm2 f ≤ norm2 g := by
  rcases (norm2_nonneg f).eq_or_lt with hz|hp
  · exact hz ▸ norm2_nonneg g
  · apply le_of_mul_le_mul_left _ hp
    have hi := hf.ip2_le hg
    rwa [← h, ip2_self, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), sq] at hi

end

variable [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
  [Measure.IsAddHaarMeasure (volume : Measure (E × F))]

theorem ip2_tensor_ext {f g : E × F → ℂ}
    (hf : Rapid f) (hg : Rapid g)
    (h : ∀ ⦃a : E → ℂ⦄ ⦃b : F → ℂ⦄, Rapid a → Rapid b →
      ip2 (fun x ↦ a x.1 * b x.2) f = ip2 (fun x ↦ a x.1 * b x.2) g) :
    f = g :=
  ip2_ext hf hg ((rapObs_ip2' hf).ext_tensor (rapObs_ip2' hg) h)

end

variable {E F : Type} [MeasureSpace E] [MeasureSpace F]
  [SFinite (volume : Measure E)] [SFinite (volume : Measure F)]

theorem ip2_tensor
    (a b : E → ℂ) (c d : F → ℂ) :
    ip2 (fun x : E × F ↦ a x.1 * c x.2) (fun x ↦ b x.1 * d x.2) =
      ip2 a b * ip2 c d := by
  unfold ip2
  simp only [map_mul]
  rw [← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_mul_mul_comm ..)

theorem norm2_tensor (a : E → ℂ) (b : F → ℂ) :
    norm2 (fun x : E × F ↦ a x.1 * b x.2) = norm2 a * norm2 b := by
  apply (sq_eq_sq₀ (norm2_nonneg _) (mul_nonneg (norm2_nonneg _) (norm2_nonneg _))).mp
  rw [mul_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← ip2_self, ← ip2_self, ← ip2_self, ip2_tensor]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
