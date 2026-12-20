module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Route

/-!
# Reindexing the tensor over a whole type

Basic API: isomorphism, naturality and action on rectangles.
For custom coherence calculations, use the `route_` lemmas:
see companion file UnivLaws.lean.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

open Arr Cut Finset

variable {C : Sheet} [C.Tensor]
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable {τ : κ → Type*} [∀ i, Fintype (τ i)]

theorem perm_reTen (e : κ ≃ ι) :
    univ.toList.Perm (univ.toList.map e) := by
  rw [List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).map e.injective)]
  simp [e.surjective _]

theorem perm_splitTen (e : κ ⊕ ν ≃ ι) :
    univ.toList.Perm (univ.toList.map (fun i => e (.inl i)) ++
      univ.toList.map (fun j => e (.inr j))) := by
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)]
  · intro x
    obtain ⟨_ | _,rfl⟩ := e.surjective x <;> simp
  refine List.nodup_append'.mpr ⟨(nodup_toList _).map (e.injective.comp Sum.inl_injective),
    (nodup_toList _).map (e.injective.comp Sum.inr_injective), ?_⟩
  intro _ hx hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hy
  cases e.injective eq

theorem perm_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    univ.toList.Perm (univ.toList.flatMap fun i => univ.toList.map fun j => e ⟨i,j⟩) := by
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)]
  · intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective x
    rw [List.mem_flatMap]
    apply iff_of_true (by simp)
    exact ⟨i, by simp, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    exact (nodup_toList _).map (fun x y h => by cases e.injective h; rfl)
  · apply (nodup_toList _).imp
    intro i j ne _ hx hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst (e.injective eq.symm))

theorem perm_groupTen (e : κ × ν ≃ ι) :
    univ.toList.Perm (univ.toList.flatMap fun i => univ.toList.map fun j => e (i,j)) :=
  perm_groupTen' ((Equiv.sigmaEquivProd _ _).trans e)

theorem groupTen_eq (X : ι → C.Ob) (e : κ × ν ≃ ι) :
    groupTen X e = groupTen' X ((Equiv.sigmaEquivProd _ _).trans e) := rfl

section

variable (X : ι → C.Ob) (e : κ ≃ ι)

theorem route_reTen :
    Route X univ.toList (univ.toList.map e)
      (reTen X e) :=
  route_weave X (perm_reTen e) (nodup_toList _)

@[simp, wt] theorem iso_reTen : (reTen X e).Iso :=
  (route_reTen X e).iso

variable {X}

theorem reTen_nat_on {Y : ι → C.Ob} {f : ι → C.Arr}
    (h : ∀ i, f i :ₒ X i ⟶ Y i) :
    reTen Y e ⊚ univ.ten f =
      univ.ten (fun i => f (e i)) ⊚ reTen X e := by
  simpa [reTen] using weave_nat_on (perm_reTen e) (nodup_toList _) (fun i _ => h i)

theorem reTen_nat (f : ι → C.Arr) :
    reTen (fun i => (f i).tgt) e ⊚ univ.ten f =
      univ.ten (fun i => f (e i)) ⊚
        reTen (fun i => (f i).src) e :=
  reTen_nat_on e fun _ => ⟨rfl, rfl⟩

variable [C.Rectangle] {U : ι → C.Cut}

theorem map_reTen (h : ∀ i, U i ≤ (X i).full) :
    (reTen X e).map (univ.ten U) =
      univ.ten (fun i => U (e i)) := by
  simpa [reTen] using map_weave (perm_reTen e) (nodup_toList _) (fun i _ => h i)

theorem comap_reTen (h : ∀ i, U i ≤ (X i).full) :
    (reTen X e).comap
      (univ.ten (fun i => U (e i))) = univ.ten U := by
  simpa [reTen] using comap_weave (perm_reTen e) (nodup_toList _) (fun i _ => h i)

end

section

variable (X : ι → C.Ob) (e : κ ⊕ ν ≃ ι)

theorem route_splitTen :
    Route X univ.toList (univ.toList.map (fun i => e (.inl i)) ++
    univ.toList.map (fun j => e (.inr j)))
      (splitTen X e) :=
  route_weave X (perm_splitTen e) (nodup_toList _)

@[simp, wt] theorem iso_splitTen : (splitTen X e).Iso :=
  (route_splitTen X e).iso

variable {X}

theorem splitTen_nat_on {Y : ι → C.Ob} {f : ι → C.Arr}
    (h : ∀ i, f i :ₒ X i ⟶ Y i) :
    splitTen Y e ⊚ univ.ten f =
      univ.ten (fun i => f (e (.inl i))) * univ.ten (fun j => f (e (.inr j))) ⊚ splitTen X e := by
  simpa [splitTen] using weave_nat_on (perm_splitTen e) (nodup_toList _) (fun i _ => h i)

theorem splitTen_nat (f : ι → C.Arr) :
    splitTen (fun i => (f i).tgt) e ⊚ univ.ten f =
      univ.ten (fun i => f (e (.inl i))) * univ.ten (fun j => f (e (.inr j))) ⊚
        splitTen (fun i => (f i).src) e :=
  splitTen_nat_on e fun _ => ⟨rfl, rfl⟩

variable [C.Rectangle] {U : ι → C.Cut}

theorem map_splitTen (h : ∀ i, U i ≤ (X i).full) :
    (splitTen X e).map (univ.ten U) =
      univ.ten (fun i => U (e (.inl i))) * univ.ten (fun j => U (e (.inr j))) := by
  simpa [splitTen] using map_weave (perm_splitTen e) (nodup_toList _) (fun i _ => h i)

theorem comap_splitTen (h : ∀ i, U i ≤ (X i).full) :
    (splitTen X e).comap
      (univ.ten (fun i => U (e (.inl i))) * univ.ten (fun j => U (e (.inr j)))) = univ.ten U := by
  simpa [splitTen] using comap_weave (perm_splitTen e) (nodup_toList _) (fun i _ => h i)

end

section

variable (X : ι → C.Ob) (e : κ × ν ≃ ι)

theorem route_groupTen :
    Route X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e (i,j))
      (groupTen X e) :=
  route_weave X (perm_groupTen e) (nodup_toList _)

@[simp, wt] theorem iso_groupTen : (groupTen X e).Iso :=
  (route_groupTen X e).iso

variable {X}

theorem groupTen_nat_on {Y : ι → C.Ob} {f : ι → C.Arr}
    (h : ∀ i, f i :ₒ X i ⟶ Y i) :
    groupTen Y e ⊚ univ.ten f =
      univ.ten (fun i => univ.ten (fun j => f (e (i,j)))) ⊚ groupTen X e := by
  simpa [groupTen] using weave_nat_on (perm_groupTen e) (nodup_toList _) (fun i _ => h i)

theorem groupTen_nat (f : ι → C.Arr) :
    groupTen (fun i => (f i).tgt) e ⊚ univ.ten f =
      univ.ten (fun i => univ.ten (fun j => f (e (i,j)))) ⊚
        groupTen (fun i => (f i).src) e :=
  groupTen_nat_on e fun _ => ⟨rfl, rfl⟩

variable [C.Rectangle] {U : ι → C.Cut}

theorem map_groupTen (h : ∀ i, U i ≤ (X i).full) :
    (groupTen X e).map (univ.ten U) =
      univ.ten (fun i => univ.ten (fun j => U (e (i,j)))) := by
  simpa [groupTen] using map_weave (perm_groupTen e) (nodup_toList _) (fun i _ => h i)

theorem comap_groupTen (h : ∀ i, U i ≤ (X i).full) :
    (groupTen X e).comap
      (univ.ten (fun i => univ.ten (fun j => U (e (i,j))))) = univ.ten U := by
  simpa [groupTen] using comap_weave (perm_groupTen e) (nodup_toList _) (fun i _ => h i)

end

section

variable (X : ι → C.Ob) (e : (Σ i : κ, τ i) ≃ ι)

theorem route_groupTen' :
    Route X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e ⟨i,j⟩)
      (groupTen' X e) :=
  route_weave X (perm_groupTen' e) (nodup_toList _)

@[simp, wt] theorem iso_groupTen' : (groupTen' X e).Iso :=
  (route_groupTen' X e).iso

variable {X}

theorem groupTen'_nat_on {Y : ι → C.Ob} {f : ι → C.Arr}
    (h : ∀ i, f i :ₒ X i ⟶ Y i) :
    groupTen' Y e ⊚ univ.ten f =
      univ.ten (fun i => univ.ten (fun j => f (e ⟨i,j⟩))) ⊚ groupTen' X e := by
  simpa [groupTen'] using weave_nat_on (perm_groupTen' e) (nodup_toList _) (fun i _ => h i)

theorem groupTen'_nat (f : ι → C.Arr) :
    groupTen' (fun i => (f i).tgt) e ⊚ univ.ten f =
      univ.ten (fun i => univ.ten (fun j => f (e ⟨i,j⟩))) ⊚
        groupTen' (fun i => (f i).src) e :=
  groupTen'_nat_on e fun _ => ⟨rfl, rfl⟩

variable [C.Rectangle] {U : ι → C.Cut}

theorem map_groupTen' (h : ∀ i, U i ≤ (X i).full) :
    (groupTen' X e).map (univ.ten U) =
      univ.ten (fun i => univ.ten (fun j => U (e ⟨i,j⟩))) := by
  simpa [groupTen'] using map_weave (perm_groupTen' e) (nodup_toList _) (fun i _ => h i)

theorem comap_groupTen' (h : ∀ i, U i ≤ (X i).full) :
    (groupTen' X e).comap
      (univ.ten (fun i => univ.ten (fun j => U (e ⟨i,j⟩)))) = univ.ten U := by
  simpa [groupTen'] using comap_weave (perm_groupTen' e) (nodup_toList _) (fun i _ => h i)

end

variable (X Y : ι → C.Ob)

theorem unzipTen_reTen (e : κ ≃ ι) :
    unzipTen univ (fun i => X (e i)) (fun i => Y (e i)) ⊚
        reTen (fun i => X i * Y i) e =
      reTen X e * reTen Y e ⊚ unzipTen univ X Y := by
  simpa [reTen] using unzipWord_weave X Y (perm_reTen e) (nodup_toList _)

theorem unzipTen_splitTen (e : κ ⊕ ν ≃ ι) :
    interchange
          (univ.ten fun i => X (e (.inl i))) (univ.ten fun i => Y (e (.inl i)))
          (univ.ten fun j => X (e (.inr j))) (univ.ten fun j => Y (e (.inr j))) ⊚
        unzipTen univ (fun i => X (e (.inl i))) (fun i => Y (e (.inl i))) *
          unzipTen univ (fun j => X (e (.inr j))) (fun j => Y (e (.inr j))) ⊚
        splitTen (fun i => X i * Y i) e =
      splitTen X e * splitTen Y e ⊚ unzipTen univ X Y := by
  simpa [splitTen, unzipWord_append, comp_assoc] using
    unzipWord_weave X Y (perm_splitTen e) (nodup_toList _)

theorem unzipTen_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    unzipTen univ (fun i => univ.ten fun j => X (e ⟨i,j⟩))
        (fun i => univ.ten fun j => Y (e ⟨i,j⟩)) ⊚
      univ.ten (fun i => unzipTen univ (fun j => X (e ⟨i,j⟩)) (fun j => Y (e ⟨i,j⟩))) ⊚
      groupTen' (fun i => X i * Y i) e =
    groupTen' X e * groupTen' Y e ⊚ unzipTen univ X Y := by
  simpa [groupTen', unzipWord_flatMap, comp_assoc] using
    unzipWord_weave X Y (perm_groupTen' e) (nodup_toList _)

theorem unzipTen_groupTen (e : κ × ν ≃ ι) :
    unzipTen univ (fun i => univ.ten fun j => X (e (i,j)))
        (fun i => univ.ten fun j => Y (e (i,j))) ⊚
      univ.ten (fun i => unzipTen univ (fun j => X (e (i,j))) (fun j => Y (e (i,j)))) ⊚
      groupTen (fun i => X i * Y i) e =
    groupTen X e * groupTen Y e ⊚ unzipTen univ X Y := by
  simpa [groupTen, unzipWord_flatMap, comp_assoc] using
    unzipWord_weave X Y (perm_groupTen e) (nodup_toList _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
