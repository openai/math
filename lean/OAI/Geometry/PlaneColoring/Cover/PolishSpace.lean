module

public import OAI.Geometry.PlaneColoring.Cover.Topology
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.GDelta.MetrizableSpace
import OAI.Geometry.OnePoint
import OAI.Analysis.CircleDomains.Probability.GDeltaPolish
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Polish space of regular covers

We exhibit regular covers as a Gδ in a compactum, the product of 6 copies
of the Vietoris space of compacts of the one-point compactification of ℂ.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace
namespace OAI.Geometry.PlaneColoring.Cover

open OnePoint

namespace Code

attribute [local instance] OAI.Geometry.secondCountableTopology_onePoint

abbrev Ambient := Color → Compacts (OnePoint ℂ)

local instance : PolishSpace Ambient := by
  let := metrizableSpaceMetric Ambient
  infer_instance

def sets (c : Ambient) (a : Color) : Set ℂ :=
  OnePoint.some ⁻¹' (c a : Set (OnePoint ℂ))

lemma sets_closed (c : Ambient) (a : Color) : IsClosed (sets c a) :=
  (c a).isCompact.isClosed.preimage continuous_coe

lemma isClosed_mem_at (a : Color) (x : OnePoint ℂ) :
    IsClosed {c : Ambient | x ∈ c a} := by
  simpa using ((Compacts.isClosed_inter_nonempty_of_isClosed
    (isClosed_singleton (X := OnePoint ℂ) (x := x))).preimage
      (continuous_apply a : Continuous (fun c : Ambient => c a)))

lemma isClosed_mem (a : Color) (x : ℂ) : IsClosed {c : Ambient | x ∈ sets c a} :=
  isClosed_mem_at a x

lemma isOpen_hit (a : Color) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {c | (sets c a ∩ U).Nonempty} := by
  simpa [preimage, Set.Nonempty, sets] using
    ((Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_image_coe.mpr hU)).preimage
      (continuous_apply a : Continuous (fun c : Ambient => c a)))

def single (c : Ambient) (a : Color) : Set ℂ :=
  {x | ∀ b, x ∈ sets c b → b = a}

lemma single_open (c : Ambient) (a : Color) : IsOpen (single c a) :=
  isOpen_unique a (p := fun b x => x ∈ sets c b) (sets_closed c)

lemma isOpen_single (a : Color) (x : ℂ) : IsOpen {c | x ∈ single c a} :=
  isOpen_unique a (p := fun b c => x ∈ sets c b) (fun b => isClosed_mem b x)

/-- Infinitely many closed conditions and countably many implications
between open conditions. -/
def valid : Set Ambient := {c |
  (∀ a, ∞ ∈ c a) ∧
  (∀ x, ∃ a, x ∈ sets c a) ∧
  (∀ a x y, dist x y = 1 → ¬(x ∈ single c a ∧ y ∈ single c a)) ∧
  (∀ a (U : countableBasis ℂ), (sets c a ∩ U.1).Nonempty → ∃ x ∈ U.1, x ∈ single c a)}

lemma isGδ_valid : IsGδ valid := by
  unfold valid
  simp_rw [ofPred_and, ofPred_forall, ofPred_exists]
  refine IsGδ.inter ?_ (.inter ?_ (.inter ?_ ?_))
  · exact (isClosed_iInter fun a => isClosed_mem_at a ∞).isGδ
  · exact (isClosed_iInter fun x => isClosed_iUnion_of_finite fun a => isClosed_mem a x).isGδ
  · exact (isClosed_iInter fun a => isClosed_iInter fun x =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
        ((isOpen_single a x).inter (isOpen_single a y)).isClosed_compl).isGδ
  · have := (countable_countableBasis ℂ).to_subtype
    refine IsGδ.iInter fun a => .iInter fun U => ?_
    simp_rw [imp_iff_not_or, ofPred_or, ofPred_exists, ofPred_and]
    exact ((isOpen_hit a ((isBasis_countableBasis ℂ).isOpen U.2)).isClosed_compl.isGδ).union
      (isOpen_iUnion fun x => (isOpen_const).inter (isOpen_single a x)).isGδ

def encode (H : Cover) (a : Color) : Compacts (OnePoint ℂ) where
  carrier := insert ∞ (OnePoint.some '' H a)
  isCompact' := by
    apply IsClosed.isCompact
    rw [isClosed_iff_of_mem (mem_insert _ _)]
    convert H.closed a using 1
    ext; simp

lemma mem_encode (H : Cover) (a : Color) (x : OnePoint ℂ) :
    x ∈ encode H a ↔ x = ∞ ∨ x ∈ OnePoint.some '' H a := Iff.rfl

lemma sets_encode (H : Cover) (a : Color) : sets (encode H) a = H a := by
  ext; simp [sets, mem_encode]

lemma single_encode (H : Cover) (a : Color) : single (encode H) a = interior (H a) := by
  ext; simp [single, sets_encode, interior_criterion]

lemma valid_encode (H : Cover) : encode H ∈ valid := by
  simp only [valid, mem_ofPred_eq, sets_encode, single_encode]
  refine ⟨fun _ => mem_insert _ _, H.cover, fun a x y h he => H.proper he.1 he.2 h, ?_⟩
  rintro a U ⟨x, hx, hxU⟩
  rw [← H.regular a] at hx
  exact mem_closure_iff.mp hx U.1 ((isBasis_countableBasis ℂ).isOpen U.2) hxU

lemma continuous_encode : Continuous (encode : Cover → Ambient) := by
  let := TopologicalSpace.vietoris (OnePoint ℂ)
  refine continuous_pi fun a => Compacts.isEmbedding_coe.continuous_iff.mpr ?_
  rw [vietoris.continuous_iff]
  change (∀ U, IsOpen U → IsOpen {H : Cover | insert ∞ (OnePoint.some '' H.region a) ⊆ U}) ∧
    ∀ U, IsClosed U → IsClosed {H : Cover | insert ∞ (OnePoint.some '' H.region a) ⊆ U}
  simp_rw [insert_subset_iff, image_subset_iff]
  constructor
  · intro U hU
    by_cases hi : ∞ ∈ U
    · have hc := ((isOpen_iff_of_mem' hi).mp hU).1
      simpa [hi, disjoint_compl_right_iff_subset] using (isOpen_miss a hc)
    · simp [hi]
  · intro U hU
    by_cases hi : ∞ ∈ U
    · have hc := (hU.preimage continuous_coe).isOpen_compl
      simpa [hi, compl_ofPred, not_nonempty_iff_eq_empty,
        inter_compl_nonempty_iff] using (Cover.isOpen_hit a hc).isClosed_compl
    · simp [hi]

section Decode
variable (c : valid)

lemma closure_single (a : Color) : closure (single c.1 a) = sets c.1 a := by
  apply Subset.antisymm
  · apply closure_minimal _ (sets_closed _ _)
    intro x hx
    obtain ⟨b, hb⟩ := c.2.2.1 x
    exact hx b hb ▸ hb
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨V, hV, hxV, hsub⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open hxU hU
  obtain ⟨y, hyV, hy⟩ := c.2.2.2.2 a ⟨V, hV⟩ ⟨x, hx, hxV⟩
  exact ⟨y, hsub hyV, hy⟩

lemma interior_sets (a : Color) : interior (sets c.1 a) = single c.1 a := by
  apply Subset.antisymm
  · intro x hx b hb
    rw [← closure_single c b] at hb
    obtain ⟨y, hya, hyb⟩ := mem_closure_iff.mp hb _ isOpen_interior hx
    exact (hyb a (interior_subset hya)).symm
  · rw [← closure_single c a]
    exact interior_maximal subset_closure (single_open _ _)

def decode : Cover where
  region := sets c.1
  cover := c.2.2.1
  regular a := by rw [interior_sets, closure_single]
  unique := by
    intro x a b ha hb
    rw [interior_sets] at hb
    exact hb _ (interior_subset ha)
  proper := by
    intro x y a hx hy hu
    rw [interior_sets] at hx hy
    exact c.2.2.2.1 a x y hu ⟨hx, hy⟩

lemma encode_decode : encode (decode c) = c.1 := by
  funext a
  ext x
  cases x with
  | infty => simp [mem_encode, c.2.1]
  | coe x => simp [mem_encode, decode, sets]

lemma continuous_decode : Continuous decode := by
  refine continuous_iff_continuousAt.mpr fun c => tendsto_iff.mpr fun a B hB hd => ?_
  have ho := ((Compacts.isOpen_subsets_of_isOpen
    (hB.image continuous_coe).isClosed.isOpen_compl).preimage
      (show Continuous (fun c : valid => c.1 a) from (continuous_apply _).comp continuous_subtype_val))
  apply IsOpen.mem_nhds _ hd
  convert ho using 1
  ext c
  simp only [mem_preimage, mem_ofPred_eq]
  rw [subset_compl_comm, image_subset_iff, disjoint_right]
  rfl

end Decode

def equiv : Cover ≃ₜ valid where
  toFun H := ⟨encode H, valid_encode H⟩
  invFun := decode
  left_inv H := Cover.ext (sets_encode H)
  right_inv c := Subtype.ext (encode_decode c)
  continuous_toFun := continuous_encode.subtype_mk _
  continuous_invFun := continuous_decode

lemma polish : PolishSpace Cover := by
  have := CircleDomainRigidity.polishSpace_of_isGDelta isGδ_valid
  exact equiv.isClosedEmbedding.polishSpace

end Code

instance : PolishSpace Cover := Code.polish

end OAI.Geometry.PlaneColoring.Cover
