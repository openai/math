module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.ShaFiniteness.Direct.Project

/-!
# Standard sectors

For `X : ι → C.Obj`, standard sector decomposition of `C.pi X`:

* `maskHom X s` diagonal projector (`s : Set ι`).
* `sectors X : Blocks (C.pi X).Cut ι`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function HeckeWeil.AR

variable {C : Stage} {ι : Type} (X : ι → C.Obj)

section
variable [Finite ι]

open Classical in
/-- Projection to a subset of coordinates. -/
def maskHom (s : Set ι) : (C.pi X).End :=
  Hom.piMap (fun i => if i ∈ s then 1 else 0)

@[simp] lemma maskHom_apply_of_mem {s : Set ι} {i} (hi : i ∈ s) (x : C.pi X) :
    maskHom X s x i = x i := by simp [maskHom, hi]

@[simp] lemma maskHom_apply_of_notMem {s : Set ι} {i} (hi : i ∉ s) (x : C.pi X) :
    maskHom X s x i = 0 := by simp [maskHom, hi]

lemma maskHom_apply (s : Set ι) (x : C.pi X) (i : ι) [Decidable (i ∈ s)] :
    maskHom X s x i = if i ∈ s then x i else 0 := by
  by_cases h : i ∈ s <;> simp [h]

lemma maskHom_eq_piMap (s : Set ι) [DecidablePred (· ∈ s)] :
    maskHom X s = Hom.piMap (fun i => if i ∈ s then 1 else 0) := by
  ext x
  funext i
  by_cases h : i ∈ s <;> simp [h]

@[simp] lemma maskHom_empty : maskHom X ∅ = 0 := by
  ext x
  funext i
  exact maskHom_apply_of_notMem X (Set.notMem_empty i) x

@[simp] lemma maskHom_univ : maskHom X Set.univ = 1 := by
  ext x
  funext i
  simp

lemma maskHom_mul (s t : Set ι) :
    maskHom X s * maskHom X t = maskHom X (s ∩ t) := by
  classical
  ext x
  funext i
  by_cases h : i ∈ s <;> by_cases h' : i ∈ t <;> simp [h, h']

lemma maskHom_compl (s : Set ι) :
    maskHom X sᶜ = 1 - maskHom X s := by
  classical
  ext x
  funext i
  change _ = x i - maskHom X s x i
  by_cases h : i ∈ s <;> simp [h]

lemma maskHom_singleton [DecidableEq ι] (i : ι) :
    maskHom X {i} = (single X i).comp (eval X i) := by
  ext x
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

lemma ortho_maskHom : Ortho (fun i => maskHom X {i}) where
  sq _ := by simp [maskHom_mul]
  mul {i j} h := by
    have : ({i} : Set ι) ∩ {j} = ∅ := by
      ext k
      by_cases h' : k = i <;> simp [h', h]
    rw [maskHom_mul, this, maskHom_empty]

lemma sum_maskHom (s : Finset ι) :
    ∑ i ∈ s, maskHom X {i} = maskHom X s := by
  classical
  ext x
  funext i
  rw [Hom.sum_apply, ← eval_apply i (∑ _ ∈ s, _), map_sum]
  simp [maskHom_apply]

lemma mem_range_maskHom {s : Set ι} {x : C.pi X} :
    x ∈ (maskHom X s).range ↔ ∀ i ∉ s, x i = 0 := by
  rw [Hom.mem_range]
  constructor
  · rintro ⟨y,rfl⟩ i hi
    exact maskHom_apply_of_notMem X hi y
  · intro h
    refine ⟨x, ?_⟩
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, h i hi]

lemma range_maskHom (s : Set ι) [DecidablePred (· ∈ s)] :
    (maskHom X s).range = Cut.pi (fun i => if i ∈ s then ⊤ else ⊥) := by
  ext
  rw [mem_range_maskHom, Cut.mem_pi]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

end

lemma sum_maskHom_one [Fintype ι] : ∑ i, maskHom X {i} = 1 := by
  simp [sum_maskHom]

variable [C.Full] [Fintype ι]

/-- Standard blocks on an external direct sum. -/
def sectors : Blocks (C.pi X).Cut ι :=
  (ortho_maskHom X).blocks (sum_maskHom_one X)

lemma sectors_block (i) :
    (sectors X).block i = (maskHom X {i}).range := rfl

lemma sectors_mask (s : Set ι) :
    (sectors X).mask s = (maskHom X s).range := by
  classical
  have h := (ortho_maskHom X).blocks_mask (sum_maskHom_one X) s.toFinset
  rw [sum_maskHom, Set.coe_toFinset] at h
  exact h

lemma sectors_mask_pi (s : Set ι) [DecidablePred (· ∈ s)] :
    (sectors X).mask s = Cut.pi (fun i => if i ∈ s then ⊤ else ⊥) := by
  rw [sectors_mask, range_maskHom]

lemma mem_sectors_mask {s : Set ι} {x : C.pi X} :
    x ∈ (sectors X).mask s ↔ ∀ i ∉ s, x i = 0 := by
  rw [sectors_mask, mem_range_maskHom]

lemma mem_sectors_block {i} {x : C.pi X} :
    x ∈ (sectors X).block i ↔ ∀ j, j ≠ i → x j = 0 := by
  rw [sectors_block, mem_range_maskHom]
  rfl

lemma sectors_block_pi [DecidableEq ι] (i : ι) :
    (sectors X).block i = Cut.pi (fun j => if j = i then ⊤ else ⊥) := by
  ext
  rw [mem_sectors_block, Cut.mem_pi]
  apply forall_congr'
  intro j
  by_cases h : j = i <;> simp [h]

@[simp] lemma len_sectors_block (i : ι) :
    len ((sectors X).block i) = (X i).vol := by
  classical
  rw [sectors_block_pi, Cut.len_pi, Fintype.sum_eq_single i]
  · rw [ite_eq_left rfl]
    rfl
  · intro j h
    simp [h]

lemma sectors_block_single [DecidableEq ι] (i : ι) :
    (sectors X).block i = (single X i).range := by
  rw [sectors_block, maskHom_singleton]
  ext x
  simp only [Hom.mem_range, Hom.comp_apply, eval_apply]
  exact ⟨fun ⟨y,h⟩ => ⟨_,h⟩, fun ⟨y,h⟩ => ⟨single X i y,by simpa using h⟩⟩

variable {X}

lemma maskHom_apply_mem_block (s : Set ι) {x : C.pi X} {i}
    (hx : x ∈ (sectors X).block i) [Decidable (i ∈ s)] :
    maskHom X s x = if i ∈ s then x else 0 := by
  classical
  rw [mem_sectors_block] at hx
  split
  next hi =>
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp [hi]
    · simp [maskHom_apply, hx j h]
  next hi =>
    funext j
    change _ = 0
    rcases eq_or_ne j i with rfl | h
    · simp [hi]
    · simp [maskHom_apply, hx j h]

variable (X)

lemma sectors_proj (i : ι) :
    (sectors X).proj i = maskHom X {i} := by
  classical
  apply (sectors X).hom_ext
  intro j x hx
  rw [maskHom_apply_mem_block _ hx]
  simp only [Set.mem_singleton_iff]
  split
  · subst j
    exact (sectors X).proj_on hx
  · exact (sectors X).proj_off hx ‹_›

variable {κ : Type*} [Fintype κ]

lemma coarsen_proj (p : ι → κ) (k : κ) :
    ((sectors X).coarsen p).proj k = maskHom X {i | p i = k} := by
  classical
  apply (sectors X).hom_ext
  intro i x hx
  have hx' : x ∈ ((sectors X).coarsen p).block (p i) :=
    (sectors X).block_le_mask (s := {j | p j = p i}) (i := i) rfl hx
  rw [maskHom_apply_mem_block _ hx]
  by_cases h : p i = k
  · subst k
    simp [((sectors X).coarsen p).proj_on hx']
  · simp [((sectors X).coarsen p).proj_off hx' h, h]

lemma coarsen_split (p : ι → κ) (U : (C.pi X).Cut) :
    ((sectors X).coarsen p).Split U ↔ ∀ k, (maskHom X {i | p i = k}).Stable U := by
  simp only [Blocks.split_proj, coarsen_proj]

lemma sectors_split (U : (C.pi X).Cut) :
    (sectors X).Split U ↔ ∀ i, (maskHom X {i}).Stable U := by
  simp only [Blocks.split_proj, sectors_proj]

omit [C.Full] in
lemma stable_pi_maskHom (s : Set ι) (U : ∀ i, (X i).Cut) :
    (maskHom X s).Stable (Cut.pi U) := by
  classical
  apply Hom.map_le.mpr
  intro x hx i
  rw [eval_apply, maskHom_apply]
  split
  · exact hx i
  · exact (U i).zero_mem

lemma sectors_split_pi (U : ∀ i, (X i).Cut) :
    (sectors X).Split (Cut.pi U) :=
  (sectors_split X _).mpr (fun _ => stable_pi_maskHom X _ _)

lemma sectors_split_iff_pi (U : (C.pi X).Cut) :
    (sectors X).Split U ↔ U = Cut.pi (fun i => (eval X i).map U) := by
  classical
  constructor
  · intro h
    apply le_antisymm
    · exact fun _ hx i => (eval X i).map_mem hx
    intro x hx
    rw [← sum_single x]
    refine sum_mem fun i _ => ?_
    obtain ⟨y,hy,hyi⟩ := Hom.mem_map.mp (hx i)
    have hi := (sectors_split X U).mp h i
    rw [maskHom_singleton] at hi
    rw [← eval_apply i x, ← hyi]
    exact hi.mem hy
  · intro h
    rw [h]
    apply sectors_split_pi

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
