module

public import OAI.NumberTheory.Langlands.AdeleDecomposition
public import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.AdeleMixed
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.Place.Approximation

/-!
# Additive strong approximation at finite places, covering and lattice compactness
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Set

variable (K)

theorem ArchAdele.denseRange_algebraMap : DenseRange (algebraMap K (ArchAdele K)) :=
  Place.denseRange_pi _ (fun _ _ h => Place.infinite.inj h)

namespace FiniteAdele

/-- Ring of integral finite adeles. -/
@[expose] def integral : Subring (FiniteAdele K) where
  carrier := {x | ∀ v, x v ∈ v.toPlace.ring}
  zero_mem' _ := zero_mem _
  one_mem' _ := one_mem _
  add_mem' hx hy v := add_mem (hx v) (hy v)
  neg_mem' hx v := neg_mem (hx v)
  mul_mem' hx hy v := mul_mem (hx v) (hy v)

theorem mem_integral (x : FiniteAdele K) :
    x ∈ integral K ↔ ∀ v, ‖x v‖ ≤ 1 := Iff.rfl

theorem isOpen_integral : IsOpen (integral K : Set (FiniteAdele K)) :=
  RestrictedProduct.isOpen_forall_mem (fun v => v.toPlace.isOpen_ring)

theorem isCompact_integral : IsCompact (integral K : Set (FiniteAdele K)) :=
  RestrictedProduct.isCompact_box (fun v => integers.isCompact v.Comp)
    (Eventually.of_forall (fun _ => Subset.rfl))

theorem algebraMap_mem_integral (x : K) :
    algebraMap K _ x ∈ integral K ↔ x ∈ (algebraMap (𝓞 K) K).range := by
  simp only [mem_integral, algebraMap_apply, Place.norm_algebraMap, mem_ringOfIntegers_iff]

theorem denseRange_algebraMap : DenseRange (algebraMap K (FiniteAdele K)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V, hV, hx, he, h⟩ :=
    RestrictedProduct.exists_box (fun v => v.toPlace.isOpen_ring) hU
  let s : Set (FinPlace K) := {v | V v ≠ v.toPlace.ring}
  have : Finite s := finite_coe_iff.mpr he
  obtain ⟨a, ha, ha'⟩ := FinPlace.exists_strong (Subtype.val : s → _)
    Subtype.val_injective _ (fun v => hV v) (fun v => ⟨_, hx v⟩)
  refine ⟨_, h (fun v => ?_), a, rfl⟩
  by_cases hv : V v = v.toPlace.ring
  · rw [hv]
    change ‖algebraMap K v.Comp a‖ ≤ 1
    rw [Place.norm_algebraMap]
    exact ha' v (by rintro ⟨⟨_, h⟩, rfl⟩; exact h hv)
  · exact ha ⟨v, hv⟩

theorem exists_sub_mem_integral (x : FiniteAdele K) :
    ∃ a : K, x - algebraMap K _ a ∈ integral K := by
  obtain ⟨_, h, a, rfl⟩ := (denseRange_algebraMap K).inter_open_nonempty _
    ((isOpen_integral K).preimage (continuous_const.sub continuous_id))
    ⟨x, show x - x ∈ integral K from by simp⟩
  exact ⟨a, h⟩

end FiniteAdele

namespace Adele

open Langlands

/-- Standard compact box: integral at finite places, bounded at infinity. -/
@[expose] def body (R : ℝ) : Set (Adele K) :=
  {x | finPart K x ∈ FiniteAdele.integral K ∧ ‖archPart K x‖ ≤ R}

theorem mem_body {R : ℝ} (hR : 0 ≤ R) (x : Adele K) :
    x ∈ body K R ↔ (∀ v : FinPlace K, ‖x v.toPlace‖ ≤ 1) ∧
      ∀ v : InfinitePlace K, ‖x v.toPlace‖ ≤ R := by
  simp only [body, mem_ofPred, FiniteAdele.mem_integral, finPart_apply,
    pi_norm_le_iff_of_nonneg hR, archPart_apply]

theorem isCompact_body (R : ℝ) : IsCompact (body K R) := by
  have h := (parts K).toHomeomorph.isCompact_preimage.mpr
    ((FiniteAdele.isCompact_integral K).prod (isCompact_closedBall 0 R))
  convert h using 1
  ext x
  simp [body]

theorem body_mem_nhds {R : ℝ} (hR : 0 < R) : body K R ∈ 𝓝 0 :=
  inter_mem (((FiniteAdele.isOpen_integral K).preimage (finPart K).continuous).mem_nhds
      (show finPart K 0 ∈ FiniteAdele.integral K from by simp))
    (((archPart K).continuous.norm.tendsto 0) (ge_mem_nhds (by simpa using hR)))

theorem sub_mem_body {R S : ℝ} {x y : Adele K} (hx : x ∈ body K R) (hy : y ∈ body K S) :
    x - y ∈ body K (R + S) := by
  simp only [body, mem_ofPred, map_sub]
  exact ⟨sub_mem hx.1 hy.1, (norm_sub_le ..).trans (add_le_add hx.2 hy.2)⟩

theorem body_mono : Monotone (body K) := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩

@[simp] theorem finPart_algebraMap (x : K) :
    finPart K (algebraMap K _ x) = algebraMap K _ x :=
  AlgHomClass.commutes _ x

@[simp] theorem archPart_algebraMap (x : K) :
    archPart K (algebraMap K _ x) = algebraMap K _ x :=
  AlgHomClass.commutes _ x

theorem exists_body_cover :
    ∃ R, 0 < R ∧ ∀ x : Adele K, ∃ a : K, x - algebraMap K _ a ∈ body K R := by
  obtain ⟨R, hR, h⟩ := ArchAdele.exists_integer_sub_le K
  refine ⟨R, hR, fun x => ?_⟩
  obtain ⟨a, ha⟩ := FiniteAdele.exists_sub_mem_integral K (finPart K x)
  obtain ⟨b, hb⟩ := h (archPart K x - algebraMap K _ a)
  refine ⟨a + b, ?_⟩
  rw [map_add, ← sub_sub]
  simp only [body, mem_ofPred, map_sub, finPart_algebraMap, archPart_algebraMap]
  exact ⟨sub_mem ha ((FiniteAdele.algebraMap_mem_integral ..).mpr ⟨b, rfl⟩), hb⟩

private theorem compactSpace_quotient {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {H : AddSubgroup G} {S : Set G} (hs : IsCompact S) (h : ∀ x, ∃ y ∈ H, x - y ∈ S) :
    CompactSpace (G ⧸ H) := by
  have : (QuotientAddGroup.mk : G → G ⧸ H) '' S = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    obtain ⟨y, hy, hxy⟩ := h x
    exact ⟨_, hxy, (QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hy)).symm⟩
  exact ⟨this ▸ hs.image QuotientAddGroup.continuous_mk⟩

instance : CompactSpace (Adele K ⧸ lattice K) := by
  obtain ⟨R, -, h⟩ := exists_body_cover K
  refine compactSpace_quotient (isCompact_body K R) (fun x => ?_)
  obtain ⟨a, ha⟩ := h x
  exact ⟨_, ⟨a, rfl⟩, ha⟩

variable (ι : Type*)

/-- Lattice in vector space. -/
@[expose] def latticePi : AddSubgroup (ι → Adele K) :=
  AddSubgroup.pi univ (fun _ => lattice K)

theorem mem_latticePi_iff (x : ι → Adele K) : x ∈ latticePi K ι ↔ ∀ i, x i ∈ lattice K :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem mem_latticePi (x : ι → Adele K) :
    x ∈ latticePi K ι ↔ ∃ a : ι → K, algebraMap K _ ∘ a = x := by
  simp only [mem_latticePi_iff, mem_lattice, funext_iff, Function.comp_apply]
  exact Classical.skolem

/-- Lattice identification. -/
def latticePiEquiv : (ι → K) ≃+ latticePi K ι :=
  AddEquiv.ofBijective
    ({ toFun := fun a => ⟨_, (mem_latticePi K ι _).mpr ⟨a, rfl⟩⟩
       map_zero' := Subtype.ext (funext (fun _ => map_zero _))
       map_add' := fun _ _ => Subtype.ext (funext (fun _ => map_add _ _ _)) } :
      (ι → K) →+ latticePi K ι)
    ⟨fun _ _ h => funext fun i => (algebraMap K (Adele K)).injective
      (congrFun (congrArg Subtype.val h) i), by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := (mem_latticePi ..).mp hx
      exact ⟨a, rfl⟩⟩

@[simp] theorem latticePiEquiv_val (x : ι → K) :
    (latticePiEquiv K ι x).val = algebraMap K _ ∘ x := by rfl

instance [Finite ι] : DiscreteTopology (latticePi K ι) := by
  apply DiscreteTopology.of_continuous_injective
    (f := fun x => fun i => (⟨x.val i, x.property i trivial⟩ : lattice K))
  · exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  · exact fun _ _ h => Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i)))

instance : CompactSpace ((ι → Adele K) ⧸ latticePi K ι) := by
  obtain ⟨R, -, h⟩ := exists_body_cover K
  refine compactSpace_quotient (isCompact_univ_pi fun _ => isCompact_body K R) (fun x => ?_)
  choose a ha using fun i => h (x i)
  exact ⟨_, (mem_latticePi ..).mpr ⟨a, rfl⟩, fun i _ => ha i⟩

end Adele

end OAI.NumberTheory.Langlands
