module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KernelPart
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Split

/-!
# Partition by kernels

In a modular lattice `kerSet` of a `KernelPart` gives an anti-map from a
finite Boolean algebra. The co-singleton kernels (the “atoms”, not
necessarily nonzero or atoms of the lattice) detect order on stable cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L G H ι : Type*} [Lattice L] [Finite G] [Finite H]
variable {lo hi u v : L} {x : G → L} {i j : G} {s t : Set G}

@[simp] theorem le_kerSet_iff :
    u ≤ kerSet hi x s ↔ u ≤ hi ∧ ∀ i ∈ s, u ≤ x i := by
  simp [kerSet]

theorem le_kerSet (h : u ≤ hi) (hs : ∀ i ∈ s, u ≤ x i) : u ≤ kerSet hi x s :=
  le_kerSet_iff.mpr ⟨h, hs⟩

theorem kerSet_congr {y : G → L} (h : ∀ i ∈ s, x i = y i) :
    kerSet hi x s = kerSet hi y s :=
  fmeet_congr fun _ hi => h _ (Finite.mem_toFinset _ |>.mp hi)

theorem kerSet_mem {P : L → Prop} (h : ∀ u v, P u → P v → P (u ⊓ v))
    (hh : P hi) (hs : ∀ i ∈ s, P (x i)) :
    P (kerSet hi x s) :=
  fmeet_mem h hh fun _ hi => hs _ ((Finite.mem_toFinset _).mp hi)

section
variable (hi x)

@[simp] theorem kerSet_le_hi (s) : kerSet hi x s ≤ hi := fmeet_le_self ..

theorem kerSet_le (h : i ∈ s) : kerSet hi x s ≤ x i :=
  (le_kerSet_iff.mp le_rfl).2 i h

theorem kerSet_anti : Antitone (kerSet hi x) :=
  fun _ _ h => le_kerSet (kerSet_le_hi ..) fun _ hi => kerSet_le _ _ (h hi)

@[simp] theorem kerSet_empty : kerSet hi x ∅ = hi :=
  eq_of_forall_le_iff fun _ => by simp

theorem kerSet_insert (i s) :
    kerSet hi x (insert i s) = x i ⊓ kerSet hi x s :=
  eq_of_forall_le_iff fun _ => by
    rw [le_kerSet_iff, forall_mem_insert, le_inf_iff, le_kerSet_iff, and_left_comm]

theorem kerSet_singleton (i) : kerSet hi x {i} = x i ⊓ hi := by
  simpa using kerSet_insert hi x i ∅

theorem kerSet_union (s t) :
    kerSet hi x (s ∪ t) = kerSet hi x s ⊓ kerSet hi x t :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_kerSet_iff, mem_union, or_imp, forall_and, le_inf_iff]
    rw [and_and_and_comm, and_self]

theorem kerSet_image (f : H → G) (s) :
    kerSet hi x (f '' s) = kerSet hi (x ∘ f) s :=
  eq_of_forall_le_iff fun _ => by simp

theorem kerSet_coe (s : Finset G) : kerSet hi x s = fmeet hi s x :=
  eq_of_forall_le_iff fun _ => by simp

theorem kerSet_lower (u : L) (s) :
    kerSet (u ⊓ hi) (fun i => u ⊓ x i) s = u ⊓ kerSet hi x s :=
  eq_of_forall_le_iff fun _ => by
    rw [le_kerSet_iff, le_inf_iff, le_inf_iff, le_kerSet_iff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,fun i h => (c i h).trans inf_le_right⟩,
      fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,fun i h => le_inf a (c i h)⟩⟩

/-- Kernel for the complement of a singleton. -/
abbrev kerAtom (i : G) := kerSet hi x {i}ᶜ

theorem kerAtom_le (h : i ∉ s) : kerAtom hi x i ≤ kerSet hi x s :=
  kerSet_anti _ _ fun _ hj he => h ((mem_singleton_iff.mp he) ▸ hj)

end

namespace KerStable

theorem sup (hu : KerStable lo hi x u) (hv : KerStable lo hi x v) :
    KerStable lo hi x (u ⊔ v) :=
  ⟨⟨hu.mem.1.trans le_sup_left, sup_le hu.mem.2 hv.mem.2⟩,
    fun i => (hu.splits i).join (hv.splits i)⟩

theorem fjoin (hu : KerStable lo hi x u) {s : Finset ι} {f : ι → L}
    (hs : ∀ i ∈ s, KerStable lo hi x (f i)) :
    KerStable lo hi x (fjoin u s f) :=
  fjoin_mem (fun _ _ => sup) hu hs

theorem lower_kerSet (hu : KerStable lo hi x u) (s) :
    kerSet u (fun i => u ⊓ x i) s = u ⊓ kerSet hi x s := by
  simpa only [inf_eq_left.mpr hu.mem.2] using kerSet_lower hi x u s

theorem lower_iff (hu : KerStable lo hi x u) :
    KerStable lo u (fun i => u ⊓ x i) v ↔ KerStable lo hi x v ∧ v ≤ u := by
  constructor
  · intro hv
    refine ⟨⟨⟨hv.mem.1, hv.mem.2.trans hu.mem.2⟩, fun i => ?_⟩, hv.mem.2⟩
    have hh := hv.splits i
    rw [hu.lower_kerSet] at hh
    exact ((hu.splits i).meet_iff.mp hh).1
  · rintro ⟨hv,hle⟩
    refine ⟨⟨hv.mem.1, hle⟩, fun i => ?_⟩
    rw [hu.lower_kerSet]
    exact (hu.splits i).meet_iff.mpr ⟨hv.splits i, hle⟩

variable [IsModularLattice L]

theorem inf (hu : KerStable lo hi x u) (hv : KerStable lo hi x v) :
    KerStable lo hi x (u ⊓ v) :=
  ⟨⟨le_inf hu.mem.1 hv.mem.1, inf_le_left.trans hu.mem.2⟩,
    fun i => (hu.splits i).meet (hv.splits i)⟩

theorem fmeet (hu : KerStable lo hi x u) {s : Finset ι} {f : ι → L}
    (hs : ∀ i ∈ s, KerStable lo hi x (f i)) :
    KerStable lo hi x (fmeet u s f) :=
  fmeet_mem (fun _ _ => inf) hu hs

theorem kerSet (hu : KerStable lo hi x u) {s : Set H} {f : H → L}
    (hs : ∀ i ∈ s, KerStable lo hi x (f i)) :
    KerStable lo hi x (kerSet u f s) :=
  kerSet_mem (fun _ _ => inf) hu hs

end KerStable

namespace KernelPart

variable (h : KernelPart lo hi x)
include h

theorem mem_kerSet (s) : kerSet hi x s ∈ Icc lo hi :=
  ⟨h.univ.ge.trans (kerSet_anti _ _ (subset_univ _)), kerSet_le_hi ..⟩

theorem singleton (i) : kerSet hi x {i} = x i := by
  rw [kerSet_singleton, inf_eq_left.mpr (h.mem i).2]

theorem inf (i) : x i ⊓ kerAtom hi x i = lo := by
  rw [kerAtom, ← h.singleton i, ← kerSet_union, union_compl_self, h.univ]

theorem pair (i) : IsComplOn lo hi (x i) (kerAtom hi x i) :=
  ⟨h.inf i, h.sup i⟩

theorem stable_lo : KerStable lo hi x lo :=
  ⟨left_mem_Icc.mpr h.le, fun i => (h.pair i).splits_lo⟩

theorem stable_hi : KerStable lo hi x hi :=
  ⟨right_mem_Icc.mpr h.le, fun i => (h.pair i).splits_hi⟩

theorem kerSet_inf_atom (hi' : i ∈ s) : kerSet hi x s ⊓ kerAtom hi x i = lo := by
  classical
  rw [kerAtom, ← kerSet_union, show s ∪ {i}ᶜ = Set.univ from ?_, h.univ]
  exact eq_univ_of_forall fun j => if h : j = i then Or.inl (h ▸ hi') else Or.inr h

theorem lower (hu : KerStable lo hi x u) :
    KernelPart lo u (fun i => u ⊓ x i) where
  le := hu.mem.1
  mem i := ⟨le_inf hu.mem.1 (h.mem i).1, inf_le_left⟩
  univ := by rw [hu.lower_kerSet, h.univ, inf_eq_right.mpr hu.mem.1]
  sup i := by rw [hu.lower_kerSet]; exact (hu.splits i).sup

variable [IsModularLattice L]

theorem stable_kerSet (s) : KerStable lo hi x (kerSet hi x s) := by
  refine ⟨h.mem_kerSet s, fun i => ?_⟩
  by_cases hh : i ∈ s
  · exact .of_le_left ((h.inf _).le.trans (h.mem_kerSet _).1) (kerSet_le _ _ hh)
  · exact .of_right_le (kerAtom_le _ _ hh) ((kerSet_le_hi ..).trans (h.sup i).ge)

theorem stable (i) : KerStable lo hi x (x i) :=
  h.singleton i ▸ h.stable_kerSet {i}

/-- A stable cut is the join, above `lo`, of its components. -/
theorem le_of_atom (hu : KerStable lo hi x u) (hv : lo ≤ v)
    (ha : ∀ i, u ⊓ kerAtom hi x i ≤ v) : u ≤ v := by
  have hh : ∀ s, (u ⊓ kerSet hi x s ≤ v) → u ≤ v := by
    intro s
    induction s, s.toFinite using Finite.induction_on with
    | empty => rw [kerSet_empty, inf_eq_left.mpr hu.mem.2]; exact id
    | @insert i s _ _ ih =>
      intro hh
      apply ih
      apply ((hu.inf (h.stable_kerSet s)).splits i).le
      · rw [inf_assoc, inf_comm _ (x i), ← kerSet_insert]
        exact hh
      · exact (inf_le_inf inf_le_left le_rfl).trans (ha i)
  exact hh Set.univ (by rw [h.univ]; exact inf_le_right.trans hv)

/-- Boolean anti-map law. -/
theorem inter (s t) :
    kerSet hi x (s ∩ t) = kerSet hi x s ⊔ kerSet hi x t := by
  refine le_antisymm ?_ (sup_le (kerSet_anti _ _ inter_subset_left)
    (kerSet_anti _ _ inter_subset_right))
  have hlo := (h.mem_kerSet s).1.trans (le_sup_left (b := kerSet hi x t))
  apply h.le_of_atom (h.stable_kerSet _) hlo
  intro i
  by_cases his : i ∈ s
  · by_cases hit : i ∈ t
    · exact (h.kerSet_inf_atom (show i ∈ s ∩ t from ⟨his, hit⟩)).le.trans hlo
    · exact inf_le_right.trans ((kerAtom_le _ _ hit).trans le_sup_right)
  · exact inf_le_right.trans ((kerAtom_le _ _ his).trans le_sup_left)

theorem compl (s) :
    IsComplOn lo hi (kerSet hi x s) (kerSet hi x sᶜ) where
  inf := by rw [← kerSet_union, union_compl_self, h.univ]
  sup := by rw [← h.inter, inter_compl_self, kerSet_empty]

theorem splits (hu : KerStable lo hi x u) (s) :
    SplitsAt (kerSet hi x s) (kerSet hi x sᶜ) u := by
  apply (h.compl s).splits hu.mem
  have hlo := (le_inf hu.mem.1 (h.mem_kerSet s).1).trans
    (le_sup_left (b := u ⊓ kerSet hi x sᶜ))
  apply h.le_of_atom hu hlo
  intro i
  by_cases his : i ∈ s
  · exact (inf_le_inf le_rfl (kerAtom_le _ _ (notMem_compl_iff.mpr his))).trans le_sup_right
  · exact (inf_le_inf le_rfl (kerAtom_le _ _ his)).trans le_sup_left

theorem upper_kerSet (hu : KerStable lo hi x u) (s) :
    kerSet hi (fun i => u ⊔ x i) s = u ⊔ kerSet hi x s := by
  induction s, s.toFinite using Finite.induction_on with
  | empty => rw [kerSet_empty, kerSet_empty, sup_eq_right.mpr hu.mem.2]
  | @insert i s _ _ ih =>
    rw [kerSet_insert, kerSet_insert, ih, inf_comm (x i),
      (hu.splits i).sup_inf_left ((h.stable_kerSet s).splits i), inf_comm]

theorem upper (hu : KerStable lo hi x u) :
    KernelPart u hi (fun i => u ⊔ x i) where
  le := hu.mem.2
  mem i := ⟨le_sup_left, sup_le hu.mem.2 (h.mem i).2⟩
  univ := by rw [h.upper_kerSet hu, h.univ, sup_eq_left.mpr hu.mem.1]
  sup i := by rw [h.upper_kerSet hu]; exact ((h.pair i).upper (hu.splits i)).sup

theorem stable_upper_iff (hu : KerStable lo hi x u) :
    KerStable u hi (fun i => u ⊔ x i) v ↔ KerStable lo hi x v ∧ u ≤ v := by
  constructor
  · intro hv
    refine ⟨⟨⟨hu.mem.1.trans hv.mem.1, hv.mem.2⟩, fun i => ?_⟩, hv.mem.1⟩
    have hh := hv.splits i
    rw [h.upper_kerSet hu] at hh
    exact ((hu.splits i).join_iff.mp hh).1
  · rintro ⟨hv,hle⟩
    refine ⟨⟨hle, hv.mem.2⟩, fun i => ?_⟩
    rw [h.upper_kerSet hu]
    exact (hu.splits i).join_iff.mpr ⟨hv.splits i, hle⟩

end KernelPart

/-- To verify a cylinder formula for all sets one may verify on singletons. -/
theorem kerSet_preimage {y : H → L} (f : G → H)
    (he : ∀ j, kerSet hi x (f ⁻¹' {j}) = y j) (s) :
    kerSet hi x (f ⁻¹' s) = kerSet hi y s := by
  apply le_antisymm
  · apply le_kerSet (kerSet_le_hi ..)
    intro j hj
    rw [← he]
    exact kerSet_anti _ _ (preimage_mono <| singleton_subset_iff.mpr hj)
  · apply le_kerSet (kerSet_le_hi ..)
    intro i hi'
    exact ((kerSet_le hi y (mem_preimage.mp hi')).trans (he (f i)).ge).trans
      (kerSet_le _ _ (mem_preimage.mpr (mem_singleton _)))

section Coarsen

variable [IsModularLattice L] (h : KernelPart lo hi x) {y : H → L} (f : G → H)
  (he : ∀ j, kerSet hi x (f ⁻¹' {j}) = y j)
include h he

theorem KernelPart.coarsen : KernelPart lo hi y where
  le := h.le
  mem j := he j ▸ h.mem_kerSet _
  univ := by rw [← kerSet_preimage f he, preimage_univ, h.univ]
  sup j := by rw [← he, ← kerSet_preimage f he, preimage_compl]; exact (h.compl _).sup

theorem KernelPart.coarsen_stable (hu : KerStable lo hi x u) :
    KerStable lo hi y u where
  mem := hu.mem
  splits j := by rw [← he, ← kerSet_preimage f he, preimage_compl]; exact h.splits hu _

end Coarsen

end OAI.NumberTheory.BSD.RADCOM
