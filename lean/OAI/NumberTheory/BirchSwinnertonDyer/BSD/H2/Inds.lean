module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Central
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
## Indicator lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology CAT SharedCat

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]

lemma isClosed_ind [Loose X] : IsClosed {x : X | IsInd x} := by
  have : {x : X | IsInd x} =
    Icc 0 (shift 1 0) ∩ {x | dist 0 x ^ 2 = vol x} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2⟩,h.3⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [this]
  exact isClosed_Icc.inter (isClosed_eq (by fun_prop) continuous_vol)

namespace Inds

lemma val_injective : Function.Injective (val : Inds X → X) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[simp] lemma val_inj {u v : Inds X} : u.val = v.val ↔ u = v := val_injective.eq_iff

lemma nonneg (u : Inds X) : 0 ≤ (u:X) := u.isInd.nonneg
lemma le (u : Inds X) : (u:X) ≤ shift 1 0 := u.isInd.le
lemma bound (u : Inds X) : Bound 0 (u:X) := bound_ind u.isInd

instance : PartialOrder (Inds X) := PartialOrder.lift val val_injective

@[simp] lemma val_le {u v : Inds X} : u.val ≤ v.val ↔ u ≤ v := Iff.rfl
@[simp] lemma val_lt {u v : Inds X} : u.val < v.val ↔ u < v := Iff.rfl

variable [Loose X] [Based X]

instance : BoundedOrder (Inds X) where
  bot := ⟨0,isInd_zero⟩
  top := ⟨shift 1 0,isInd_top⟩
  bot_le u := u.nonneg
  le_top u := u.le

@[simp] lemma val_bot : (⊥ : Inds X).val = 0 := rfl
@[simp] lemma val_top : (⊤ : Inds X).val = shift 1 0 := rfl

variable [CAT0 X] [IsCone X]

instance : Lattice (Inds X) where
  __ := (inferInstance : PartialOrder (Inds X))
  sup u v := ⟨_,u.isInd.sup v.isInd⟩
  inf u v := ⟨_,u.isInd.inf v.isInd⟩
  le_sup_left _ _ := val_le.mp le_sup_left
  le_sup_right _ _ := val_le.mp le_sup_right
  sup_le _ _ _ h k := val_le.mp (sup_le (val_le.mpr h) (val_le.mpr k))
  inf_le_left _ _ := val_le.mp inf_le_left
  inf_le_right _ _ := val_le.mp inf_le_right
  le_inf _ _ _ h k := val_le.mp (le_inf (val_le.mpr h) (val_le.mpr k))

@[simp] lemma val_sup (u v : Inds X) : (u ⊔ v).val = u.val ⊔ v.val := rfl
@[simp] lemma val_inf (u v : Inds X) : (u ⊓ v).val = u.val ⊓ v.val := rfl

lemma isSize : IsSize (fun u : Inds X => vol u.val) where
  bot := vol_zero
  strictMono u v h := lt_of_le_of_ne (vol_mono (val_le.mpr h.le)) fun e =>
    h.ne (val_injective ((u.bound.symm.trans v.bound).eq_of_vol (val_le.mpr h.le) e))
  modular _ _ := vol_modular ..

instance : MetricSpace (Inds X) := isSize.metricSpace
instance : LengthLattice (Inds X) := isSize.lengthLattice

lemma size_eq_vol (u : Inds X) : size u = vol u.val := rfl
@[simp] lemma vol_val (u : Inds X) : vol u.val = size u := rfl
@[simp] lemma size_top : size (⊤ : Inds X) = mass X := by
  rw [size_eq_vol,val_top,vol_shift,vol_zero]; ring

lemma dist_sq_val (u v : Inds X) : dist u.val v.val ^ 2 = dist u v :=
  u.isInd.dist_sq_eq v.isInd

lemma isUniformEmbedding_val : IsUniformEmbedding (val : Inds X → X) := by
  refine Metric.isUniformEmbedding_iff.mpr ⟨val_injective,
    Metric.uniformContinuous_iff.mpr (fun ε he => ⟨ε^2, by positivity, fun _ _ h =>
      (sq_lt_sq₀ dist_nonneg he.le).mp ((dist_sq_val ..).trans_lt h)⟩),
    fun δ hd => ⟨√δ, by positivity, fun {u v} h => ?_⟩⟩
  rw [← dist_sq_val]
  exact (Real.lt_sqrt dist_nonneg).mp h

@[fun_prop] lemma continuous_val : Continuous (val : Inds X → X) :=
  isUniformEmbedding_val.uniformContinuous.continuous

lemma tendsto_iff {ι : Type*} {f : ι → Inds X} {l : Filter ι} {u : Inds X} :
    Tendsto f l (𝓝 u) ↔ Tendsto (fun i => (f i).val) l (𝓝 u.val) :=
  isUniformEmbedding_val.isEmbedding.tendsto_nhds_iff

lemma pair_val (u v : Inds X) :
    pair u.val v.val = size (u ⊓ v) :=
  u.isInd.pair_unit v.nonneg v.le

variable [CompleteSpace X]

instance : CompleteSpace (Inds X) := by
  apply isUniformEmbedding_val.isUniformInducing.completeSpace
  rw [show range (val : Inds X → X) = {x | IsInd x} by
    ext x
    exact ⟨by rintro ⟨u,rfl⟩; exact u.isInd, fun h => ⟨⟨x,h⟩,rfl⟩⟩]
  exact isClosed_ind.isComplete

instance : CompleteLattice (Inds X) := LengthLattice.completeLattice

end Inds
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
