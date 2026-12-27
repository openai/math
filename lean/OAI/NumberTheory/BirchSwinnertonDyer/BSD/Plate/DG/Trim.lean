module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom

/-!
# Trim

Degree-finitary subcomplex in absence of the sum axiom.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

/-- Like a DG but with possibly infinite supports. -/
structure Weak (M : Type) [AddCommGroup M] where
  d : M →+ M
  part : ℤ → M →+ M
  d_d (x) : d (d x) = 0
  part_d (i x) : part i (d x) = d (part (i-1) x)
  part_part (i j x) : part i (part j x) = if i = j then part i x else 0
  part_ext {x y} : (∀ i, part i x = part i y) → x = y

namespace Weak

attribute [simp] d_d part_d part_part

variable {M : Type} [AddCommGroup M] (W : Weak M)
variable {x y : M}

/-- Degree-finite. -/
def Small (x : M) : Prop := ∃ s : Finset ℤ, ∀ i ∉ s, W.part i x = 0

theorem sum_part_iff (s : Finset ℤ) :
    ∑ i ∈ s, W.part i x = x ↔ ∀ i ∉ s, W.part i x = 0 := by
  constructor
  · intro h i hi
    rw [← h]
    simp [map_sum, hi]
  · intro h
    apply W.part_ext
    intro i
    by_cases hi : i ∈ s
    · simp [map_sum, hi]
    · simp [map_sum, h i hi]

theorem small_iff : W.Small x ↔ ∃ s : Finset ℤ, ∑ i ∈ s, W.part i x = x := by
  simp [Small, sum_part_iff]

theorem small_zero : W.Small 0 := ⟨∅,by simp⟩
theorem small_part (i) (x) : W.Small (W.part i x) := ⟨{i},by simp +contextual⟩

theorem small_of_deg (i) (h : W.part i x = x) : W.Small x := by
  rw [← h]; exact W.small_part ..

variable {W}

theorem Small.add (hx : W.Small x) (hy : W.Small y) : W.Small (x+y) := by
  obtain ⟨s,hx⟩ := hx
  obtain ⟨t,hy⟩ := hy
  refine ⟨s ∪ t, fun i hi => ?_⟩
  rw [Finset.mem_union, not_or] at hi
  rw [map_add, hx i hi.1, hy i hi.2, add_zero]

theorem Small.neg (hx : W.Small x) : W.Small (-x) := by
  obtain ⟨s,hx⟩ := hx
  exact ⟨s,fun i hi => by simp [hx i hi]⟩

theorem Small.sub (hx : W.Small x) (hy : W.Small y) : W.Small (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Small.d (hx : W.Small x) : W.Small (W.d x) := by
  obtain ⟨s,hx⟩ := hx
  refine ⟨s.image (·+1), fun i hi => ?_⟩
  rw [part_d, hx (i-1) (fun hm => hi (Finset.mem_image.mpr ⟨_,hm,sub_add_cancel ..⟩)), map_zero]

variable (W)

@[instance_reducible]
def subgroup : AddSubgroup M where
  carrier := { x | W.Small x }
  zero_mem' := W.small_zero
  add_mem' := Small.add
  neg_mem' := Small.neg

/-- Finite-degree-support subgroup. -/
@[instance_reducible]
def trim : DG where
  carrier := W.subgroup
  d := (W.d.comp W.subgroup.subtype).codRestrict _ fun x => Small.d x.property
  part i := ((W.part i).comp W.subgroup.subtype).codRestrict _ fun _ => W.small_part ..
  d_d x := Subtype.ext (W.d_d x)
  part_d i x := Subtype.ext (W.part_d i x)
  part_part i j x := by
    apply Subtype.ext
    rw [apply_ite Subtype.val]
    exact W.part_part i j x
  sum_part x := by
    obtain ⟨s,h⟩ := W.small_iff.mp x.property
    refine ⟨s,Subtype.ext ?_⟩
    change W.subgroup.subtype (∑ i ∈ s, _) = _
    rw [map_sum]
    exact h

def incl : W.trim →+ M := W.subgroup.subtype

theorem incl_injective : Function.Injective W.incl := Subtype.val_injective

theorem small_incl (x) : W.Small (W.incl x) := x.property

@[simp] theorem incl_part (i) (x) : W.incl (W.trim.part i x) = W.part i (W.incl x) := rfl
@[simp] theorem incl_d (x) : W.incl (W.trim.d x) = W.d (W.incl x) := rfl

theorem deg_iff (x) (i) : W.trim.Deg i x ↔ W.part i (W.incl x) = W.incl x :=
  W.incl_injective.eq_iff.symm

theorem cycle_iff (x) : W.trim.Cycle x ↔ W.d (W.incl x) = 0 :=
  W.incl_injective.eq_iff.symm

/-- Use when smallness automatic. -/
@[instance_reducible]
def dg (h : ∀ x, W.Small x) : DG where
  carrier := M
  d := W.d
  part := W.part
  d_d := W.d_d
  part_d := W.part_d
  part_part := W.part_part
  sum_part x := W.small_iff.mp (h x)

section Lift

variable {A : DG} (k : ℤ) (f : A →+ M)

theorem small_image
    (g : ∀ i x, A.Deg i x → W.part (i+k) (f x) = f x)
    (x) : W.Small (f x) := by
  induction x using DG.induction with
  | deg i x hx => exact W.small_of_deg _ (g i x hx)
  | add x y hx hy => rw [map_add]; exact hx.add hy

/-- Build map to trimmed complex. -/
def lift
    (g : ∀ i x, A.Deg i x → W.part (i+k) (f x) = f x)
    (d : ∀ x, W.d (f x) = tw k (f (A.d x))) :
    A.Hom W.trim k where
  toAddMonoidHom := f.codRestrict _ (W.small_image k f g)
  map_deg i x hx := Subtype.ext (g i x hx)
  d_map x := by apply W.incl_injective; rw [map_tw]; exact d x

@[simp] theorem incl_lift (g d) (x) : W.incl (W.lift k f g d x) = f x := rfl

end Lift

section Scalar

class Linear (R : Type) [CommRing R] [Module R M] : Prop where
  d_smul (r : R) (x) : W.d (r • x) = r • W.d x
  part_smul (i) (r : R) (x) : W.part i (r • x) = r • W.part i x

instance : W.Linear ℤ := ⟨fun _ _ => map_zsmul ..,fun _ _ _ => map_zsmul ..⟩

variable {R : Type} [CommRing R] [Module R M] [W.Linear R]

theorem Small.smul {W : Weak M} [W.Linear R] (hx : W.Small x) (r : R) : W.Small (r • x) := by
  obtain ⟨s,hx⟩ := hx
  exact ⟨s,fun i hi => by rw [Linear.part_smul, hx i hi, smul_zero]⟩

@[instance_reducible]
def submodule (R : Type) [CommRing R] [Module R M] [W.Linear R] :
    Submodule R M :=
  { W.subgroup with smul_mem' := fun r _ hx => Small.smul hx r }

instance : Module R W.trim := (inferInstance : Module R (W.submodule R))

instance : W.trim.Linear R where
  d_smul r x := Subtype.ext (Linear.d_smul (W:=W) r x.val)
  part_smul i r x := Subtype.ext (Linear.part_smul (W:=W) i r x.val)

@[simp] theorem incl_smul (r : R) (x) : W.incl (r • x) = r • W.incl x := rfl

instance (h) : Module R (W.dg h) := (inferInstance : Module R M)

instance (h) : (W.dg h).Linear R := ⟨Linear.d_smul (W:=W),Linear.part_smul (W:=W)⟩

end Scalar

end Weak
end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
