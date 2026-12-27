module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import Mathlib.Topology.Algebra.Ring.Real

/-!
Subobjects of a finite biproduct that are direct sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat FM

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type} [Finite I] {X Y : I → C}

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

/-- Direct sum of subobjects, as a subobject of the biproduct. -/
def directSum (S : ∀ i, Subobject (X i)) : Subobject (⨁ X) :=
  mk (biproduct.map (fun i => (S i).arrow))

lemma mem_directSum (S : ∀ i, Subobject (X i)) (x : El (⨁ X)) :
    x ∈ directSum S ↔ ∀ i, ap (biproduct.π X i) x ∈ S i := by
  rw [directSum, mem_mk]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [ap_π_map]
    exact arrow_mem _ _
  · intro h
    choose y hy using h
    exact ⟨tuple _ y, biproduct_ext fun i => by rw [ap_π_map, ap_π_tuple]; exact hy i⟩

@[simp] theorem tuple_mem_directSum (S : ∀ i, Subobject (X i)) (x : ∀ i, El (X i)) :
    tuple X x ∈ directSum S ↔ ∀ i, x i ∈ S i := by simp [mem_directSum]

lemma ap_ι_mem_directSum (S : ∀ i, Subobject (X i)) (i : I) (x : El (X i)) :
    ap (biproduct.ι X i) x ∈ directSum S ↔ x ∈ S i := by
  rw [mem_directSum]
  constructor
  · intro h
    simpa only [← ap_comp, biproduct.ι_π_self, ap_id] using h i
  · intro hx j
    rw [← ap_comp]
    by_cases hij : i = j
    · subst j; simpa only [biproduct.ι_π_self, ap_id] using hx
    · rw [biproduct.ι_π_ne _ hij, ap_zero]
      exact zero_mem _

lemma gc_directSum_pull_ι :
    GaloisConnection directSum (fun T => fun i => pull (biproduct.ι X i) T) := by
  let := Fintype.ofFinite I
  intro S T
  constructor
  · intro h i
    rw [FM.le_iff]
    exact fun {x} hx => (mem_pull ..).mpr (mem_of_le h ((ap_ι_mem_directSum ..).mpr hx))
  · intro h
    rw [FM.le_iff]
    intro x hx
    rw [mem_directSum] at hx
    rw [← ap_id x, ← biproduct.total, ap_sum]
    apply sum_mem
    intro i _
    rw [ap_comp]
    exact (mem_pull ..).mp (mem_of_le (h i) (hx i))

lemma gc_push_π_directSum :
    GaloisConnection (fun T => fun i => push (biproduct.π X i) T) directSum := by
  intro T S
  simp only [Pi.le_def, push_le_iff_le_pull]
  simp only [FM.le_iff, mem_directSum, mem_pull]
  exact ⟨fun h {_} hx i => h i hx, fun h i {_} hx => h hx i⟩

theorem directSum_inf (S T : ∀ i, Subobject (X i)) :
    directSum (fun i => S i ⊓ T i) = directSum S ⊓ directSum T :=
  gc_push_π_directSum.u_inf (b₁ := S) (b₂ := T)

theorem directSum_sup (S T : ∀ i, Subobject (X i)) :
    directSum (fun i => S i ⊔ T i) = directSum S ⊔ directSum T :=
  gc_directSum_pull_ι.l_sup (a₁ := S) (a₂ := T)

@[simp] theorem directSum_top :
    directSum (fun i => (⊤ : Subobject (X i))) = ⊤ :=
  gc_push_π_directSum.u_top

@[simp] theorem directSum_bot :
    directSum (fun i => (⊥ : Subobject (X i))) = ⊥ :=
  gc_directSum_pull_ι.l_bot

theorem directSum_iInf [SubobjectComplete C] {κ : Sort*}
    (S : κ → ∀ i, Subobject (X i)) :
    directSum (fun i => ⨅ k, S k i) = ⨅ k, directSum (S k) := by
  rw [← gc_push_π_directSum.u_iInf]
  exact congrArg directSum (funext fun _ => iInf_apply.symm)

theorem directSum_iSup [SubobjectComplete C] {κ : Sort*}
    (S : κ → ∀ i, Subobject (X i)) :
    directSum (fun i => ⨆ k, S k i) = ⨆ k, directSum (S k) := by
  rw [← gc_directSum_pull_ι.l_iSup]
  exact congrArg directSum (funext fun _ => iSup_apply.symm)

theorem directSum_mono {S T : ∀ i, Subobject (X i)} (h : ∀ i, S i ≤ T i) :
    directSum S ≤ directSum T :=
  gc_directSum_pull_ι.monotone_l h

@[simp] theorem pull_ι_directSum (S : ∀ i, Subobject (X i)) (i : I) :
    pull (biproduct.ι X i) (directSum S) = S i := by
  rw [FM.ext_iff]
  intro x
  exact (mem_pull ..).trans (ap_ι_mem_directSum ..)

@[simp] theorem push_π_directSum (S : ∀ i, Subobject (X i)) (i : I) :
    push (biproduct.π X i) (directSum S) = S i := by
  rw [FM.ext_iff]
  intro x
  rw [mem_push]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_directSum ..).mp hy i
  · intro hx
    exact ⟨_, (ap_ι_mem_directSum ..).mpr hx, ap_π_ι_self i x⟩

theorem directSum_le_directSum_iff {S T : ∀ i, Subobject (X i)} :
    directSum S ≤ directSum T ↔ ∀ i, S i ≤ T i := by
  rw [gc_directSum_pull_ι _ _]
  simp only [Pi.le_def, pull_ι_directSum]

theorem directSum_injective : Function.Injective (directSum (X := X)) := by
  intro S T h
  funext i
  exact le_antisymm (directSum_le_directSum_iff.mp h.le i)
    (directSum_le_directSum_iff.mp h.ge i)

theorem pull_map_directSum (f : ∀ i, X i ⟶ Y i) (S : ∀ i, Subobject (Y i)) :
    pull (biproduct.map f) (directSum S) = directSum (fun i => pull (f i) (S i)) := by
  rw [FM.ext_iff]
  intro
  simp [mem_directSum]

theorem push_map_directSum (f : ∀ i, X i ⟶ Y i) (S : ∀ i, Subobject (X i)) :
    push (biproduct.map f) (directSum S) = directSum (fun i => push (f i) (S i)) := by
  rw [FM.ext_iff]
  intro x
  simp only [mem_push, mem_directSum]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, hy i, (ap_π_map ..).symm⟩
  · intro h
    choose y hy hy' using h
    exact ⟨tuple X y, fun i => by simpa using hy i,
      biproduct_ext fun i => by rw [ap_π_map, ap_π_tuple]; exact hy' i⟩

end CategoryTheory.Subobject

namespace BSD.SharedCat

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

section

variable {J : Type} [Fintype J] {X : J → C}

theorem Len.size_directSum {M : Type*} [AddCommMonoid M] [PartialOrder M]
    (L : Len C M) (S : ∀ i, Subobject (X i)) :
    L.size (directSum S) = ∑ i, L.size (S i) := by
  rw [directSum, L.size_mk, L.len_biproduct]
  rfl

theorem size_directSum [Length C] (S : ∀ i, Subobject (X i)) :
    size (directSum S) = ∑ i, size (S i) :=
  (Length.std C).size_directSum S

theorem esize_directSum [LengthInf C] (S : ∀ i, Subobject (X i)) :
    esize (directSum S) = ∑ i, esize (S i) :=
  (LengthInf.std C).size_directSum S

variable {Y : J → C}

theorem Len.rk_biproduct_map {M : Type*} [AddCommMonoid M] [PartialOrder M]
    (L : Len C M) (f : ∀ i, X i ⟶ Y i) :
    L.rk (biproduct.map f) = ∑ i, L.rk (f i) := by
  rw [← L.size_imageSubobject, ← push_top, ← directSum_top,
      push_map_directSum, L.size_directSum]
  simp only [push_top, L.size_imageSubobject]

theorem rk_biproduct_map [Length C] (f : ∀ i, X i ⟶ Y i) :
    rk (biproduct.map f) = ∑ i, rk (f i) :=
  (Length.std C).rk_biproduct_map f

theorem erk_biproduct_map [LengthInf C] (f : ∀ i, X i ⟶ Y i) :
    erk (biproduct.map f) = ∑ i, erk (f i) :=
  (LengthInf.std C).rk_biproduct_map f

theorem dist_directSum [Length C] (S T : ∀ i, Subobject (X i)) :
    dist (directSum S) (directSum T) = ∑ i, dist (S i) (T i) := by
  simp only [LengthLattice.dist_eq, ← directSum_sup, ← directSum_inf,
    size_directSum, Finset.sum_sub_distrib]

end

theorem continuous_directSum [Length C] :
    Continuous (directSum (X := X)) := by
  let := Fintype.ofFinite I
  rw [continuous_iff_continuous_dist]
  simp only [dist_directSum]
  fun_prop

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
