module

public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import OAI.MathematicalPhysics.NewtonianGravity.Geometry

/-!
# Loci and level volumes

Membership and rank conditions (in particular, energy is always submersive in
either setting). Basic properties: measurable and σ-finite, locally finite and
locally positive on the regular locus; lab level is just Liouville (and, for
positive dimension, ignoring collisions does not change this measure).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal FastNormed FastBox FastVolume

variable {d : ℕ}

lemma Level.surjective_proj (l : Level d) : Function.Surjective l.proj := by
  cases l <;> intro y
  · exact ⟨0, Subsingleton.elim ..⟩
  · exact ⟨(0, y, 0), rfl⟩
  · exact ⟨(0, y), rfl⟩
  · exact ⟨(y, 0), rfl⟩
  · exact ⟨(y.1, y.2, 0), rfl⟩
  · exact ⟨y, rfl⟩

namespace Mass

variable {ι : Type} [Fintype ι] (m : Mass ι) (l : Level d)
  {n : WithTop ℕ∞} {z : Phase ι d}

/-! ## Constraint maps -/

lemma contDiffAt_HJ (hz : z ∈ ordinary) : ContDiffAt ℝ n m.HJ z :=
  (m.contDiffAt_H hz).prodMk m.contDiff_J.contDiffAt

lemma contDiffAt_trunk (hz : z ∈ ordinary) : ContDiffAt ℝ n m.trunk z :=
  m.com.contDiff.contDiffAt.prodMk (m.contDiffAt_HJ hz)

lemma contDiffAt_integrals (hz : z ∈ ordinary) : ContDiffAt ℝ n (m.integrals l) z :=
  l.proj.contDiff.contDiffAt.comp z (m.contDiffAt_trunk hz)

lemma contDiffAt_HJ_joint (hz : z ∈ ordinary) :
    ContDiffAt ℝ n (fun p : Mass ι × Phase ι d => p.1.HJ p.2) (m, z) :=
  (m.contDiffAt_H_joint hz).prodMk contDiff_J_joint.contDiffAt

lemma contDiffAt_trunk_joint (hm : m.total ≠ 0) (hz : z ∈ ordinary) :
    ContDiffAt ℝ n (fun p : Mass ι × Phase ι d => p.1.trunk p.2) (m, z) :=
  (((m.contDiffAt_com hm).comp (f := Prod.fst) _ contDiffAt_fst).clm_apply contDiffAt_snd).prodMk
    (m.contDiffAt_HJ_joint hz)

lemma contDiffAt_integrals_joint (hm : m.total ≠ 0) (hz : z ∈ ordinary) :
    ContDiffAt ℝ n (fun p : Mass ι × Phase ι d => p.1.integrals l p.2) (m, z) :=
  l.proj.contDiff.contDiffAt.comp _ (m.contDiffAt_trunk_joint hm hz)

lemma fderiv_HJ_apply (hz : z ∈ ordinary) (w : Phase ι d) :
    fderiv ℝ m.HJ z w = (fderiv ℝ m.H z w, fderiv ℝ m.J z w) :=
  DFunLike.congr_fun ((m.differentiableAt_H hz).fderiv_prodMk (m.differentiable_J z)) w

lemma fderiv_trunk_apply (hz : z ∈ ordinary) (w : Phase ι d) :
    fderiv ℝ m.trunk z w = (m.com w, fderiv ℝ m.H z w, fderiv ℝ m.J z w) :=
  DFunLike.congr_fun (m.com.hasFDerivAt.prodMk ((m.differentiableAt_H hz).hasFDerivAt.prodMk
    (m.differentiable_J z).hasFDerivAt)).fderiv w

lemma fderiv_integrals_apply (hz : z ∈ ordinary) (w : Phase ι d) :
    fderiv ℝ (m.integrals l) z w = l.proj (fderiv ℝ m.trunk z w) :=
  DFunLike.congr_fun (l.proj.hasFDerivAt.comp z
    ((m.contDiffAt_trunk hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv w

/-! ## Loci -/

lemma mem_locus : z ∈ m.locus l ↔
    z ∈ ordinary ∧ m.integrals l z = l.value ∧
    Function.Surjective (fderiv ℝ (m.integrals l) z) :=
  ⟨fun h => ⟨h.2, h.1.2, h.1.1.2⟩,
    fun h => ⟨⟨⟨m.contDiffAt_integrals l h.1, h.2.2⟩, h.2.1⟩, h.1⟩⟩

lemma com_of_mem_locus (hz : z ∈ m.locus l) (h : l.isLab = false) :
    m.com z = 0 := by
  cases l
  · cases h
  · cases h
  · cases h
  · exact hz.1.2
  · exact (congrArg Prod.fst hz.1.2 :)
  · exact (congrArg Prod.fst hz.1.2 :)

lemma measurableSet_locus : MeasurableSet (m.locus l) :=
  (measurableSet_regFiber ..).inter isOpen_ordinary.measurableSet

lemma locus_lab (d : ℕ) : m.locus (.lab : Level d) = ordinary := by
  refine Subset.antisymm inter_subset_right fun z hz => ?_
  exact (m.mem_locus _).mpr ⟨hz, rfl, fun y => ⟨0, Subsingleton.elim ..⟩⟩

lemma mem_locus_labJoint {E : ℝ} {J : Biv d} :
    z ∈ m.locus (.labJoint E J) ↔
      z ∈ ordinary ∧ m.H z = E ∧ m.J z = J ∧ Function.Surjective (fderiv ℝ m.HJ z) := by
  rw [mem_locus]
  change (_ ∧ (m.H z, m.J z) = (E, J) ∧ _) ↔ _
  rw [Prod.mk.injEq, and_assoc]
  rfl

lemma mem_locus_joint {E : ℝ} {J : Biv d} :
    z ∈ m.locus (.joint E J) ↔ z ∈ ordinary ∧ m.com z = 0 ∧
      m.H z = E ∧ m.J z = J ∧ Function.Surjective (fderiv ℝ m.trunk z) := by
  rw [mem_locus]
  change (_ ∧ (m.com z, m.H z, m.J z) = (0, E, J) ∧ _) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq (m.H z), and_assoc, and_assoc]
  rfl

namespace Pos
variable {m} (hm : m.Pos)
include hm

lemma mem_locus_centered [Nonempty ι] :
    z ∈ m.locus .centered ↔ z ∈ ordinary ∧ m.com z = 0 := by
  rw [mem_locus]
  change (_ ∧ m.com z = 0 ∧ Function.Surjective (fderiv ℝ m.com z)) ↔ _
  rw [ContinuousLinearMap.fderiv, and_iff_left hm.surjective_com]

variable [Nontrivial ι]

lemma surjective_fderiv_com_H (hz : z ∈ ordinary) :
    Function.Surjective (fderiv ℝ (fun x => (m.com x, m.H x)) z) := by
  refine (regularSet_prod_scalar (regularSet_of_linear hm.surjective_com) (m.contDiffAt_H hz)
    (v := (m.central z.1, 0)) ?_ ?_).2
  · rw [ContinuousLinearMap.fderiv, hm.com_eq_zero]
    exact ⟨hm.cm_central z.1, map_zero _⟩
  · have h := m.pairing_accel (m.central z.1)
    rw [m.accel_central, m.U_central] at h
    rw [m.fderiv_H_apply hz]
    change m.pairing z.2 0 - m.pairing (m.accel z.1) (m.central z.1) ≠ 0
    rw [map_zero, m.pairing_comm, h, zero_sub, neg_neg]
    exact (hm.U_pos hz).ne'

lemma mem_locus_labEnergy {E : ℝ} :
    z ∈ m.locus (.labEnergy E) ↔ z ∈ ordinary ∧ m.H z = E := by
  rw [mem_locus]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hm.surjective_fderiv_H h.1⟩⟩

lemma mem_locus_energy {E : ℝ} :
    z ∈ m.locus (.energy E) ↔ z ∈ ordinary ∧ m.com z = 0 ∧ m.H z = E := by
  rw [mem_locus]
  change (_ ∧ (m.com z, m.H z) = (0, E) ∧ _) ↔ _
  rw [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hm.surjective_fderiv_com_H h.1⟩⟩

end Pos

/-! ## Volume -/

lemma scaling_lt_top (d : ℕ) : m.scaling d < ∞ := ENNReal.ofReal_lt_top

lemma Pos.scaling_pos {m : Mass ι} (hm : m.Pos) (d : ℕ) : 0 < m.scaling d :=
  ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => pow_pos (hm i) d)

lemma vol_apply (s : Set (Phase ι d)) :
    m.vol l s = m.scaling d * fiberVol (m.integrals l) l.value (s ∩ ordinary) := by
  rw [vol, Measure.smul_apply, Measure.restrict_apply' isOpen_ordinary.measurableSet, smul_eq_mul]

lemma ae_mem_locus : ∀ᵐ z ∂m.vol l, z ∈ m.locus l := by
  refine Measure.ae_smul_measure ((ae_restrict_iff' isOpen_ordinary.measurableSet).mpr ?_) _
  exact (ae_mem_regFiber ..).mono (fun _ hx hz => ⟨hx, hz⟩)

lemma vol_restrict_locus : (m.vol l).restrict (m.locus l) = m.vol l :=
  Measure.restrict_eq_self_of_ae_mem (m.ae_mem_locus l)

instance vol_sigmaFinite : SigmaFinite (m.vol l) := by
  rw [vol, scaling, ← withDensity_const]
  infer_instance

lemma Pos.vol_pos {m : Mass ι} {l : Level d} (hm : m.Pos) (hz : z ∈ m.locus l)
    {s : Set (Phase ι d)} (hs : s ∈ 𝓝 z) :
    0 < m.vol l s := by
  rw [vol_apply]
  exact ENNReal.mul_pos (hm.scaling_pos d).ne'
    (fiberVol_pos hz.1 (inter_mem hs (isOpen_ordinary.mem_nhds hz.2))).ne'

lemma vol_lt_top {s : Set (Phase ι d)} (hs : IsCompact s) (hs' : s ⊆ m.locus l) :
    m.vol l s < ∞ := by
  rw [vol_apply, inter_eq_self_of_subset_left (hs'.trans inter_subset_right)]
  exact ENNReal.mul_lt_top (m.scaling_lt_top d)
    (fiberVol_lt_top _ hs (fun _ hx => (hs' hx).1.1))

lemma vol_lab_restrict (d : ℕ) :
    m.vol (.lab : Level d) = m.scaling d • volume.restrict ordinary := by
  rw [vol, fiberVol_zeroDim]

end Mass

lemma ae_mem_ordinary (ι : Type) [Fintype ι] (hd : 0 < d) :
    ∀ᵐ z : Phase ι d ∂volume, z ∈ ordinary := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V d)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall (fun _ _ => h)
  let S : Submodule ℝ (Phase ι d) := {
    carrier := {z | z.1 i = z.1 j}
    zero_mem' := rfl
    add_mem' := fun h₁ h₂ => congrArg₂ (· + ·) h₁ h₂
    smul_mem' := fun c _ h => congrArg (c • ·) h }
  have hs : S ≠ ⊤ := by
    intro he
    have : (Pi.single i v, 0) ∈ S := by rw [he]; trivial
    change (Pi.single i v : Config ι d) i = (Pi.single i v : Config ι d) j at this
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h)] at this
    exact hv this
  refine measure_mono_null ?_ (volume.addHaar_submodule S hs)
  exact fun z hz => (Classical.not_imp.mp hz).1

namespace Mass

variable {ι : Type} [Fintype ι] (m : Mass ι)

lemma vol_lab (hd : 0 < d) : m.vol (.lab : Level d) = m.scaling d • volume := by
  rw [m.vol_lab_restrict, Measure.restrict_eq_self_of_ae_mem (ae_mem_ordinary ι hd)]

end Mass

end OAI.MathematicalPhysics.NewtonianGravity
