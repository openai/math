module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixDefs

/-!
# Flattening tables

For each sequence component choose a badge (retract presentation).
Use this to encode a depth matrix as a single matrix on flattened
coordinates. Do this after base change by a coefficient ring hom.

Here no estimates are involved. Composition works when for every
row and column, the intersection of supports over the middle
sequence is finite. This applies in the literal category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.Log
namespace BSD.P6.Cable

variable {R S : Type*} [Ring R] [Ring S]

/-- Coordinates labelled by an arbitrary type, element-wise a badge
and one coordinate within its target. Using a label type instead of
just working on sigma types is useful for alignment with prefixes. -/
structure Label (X : DSeq (Raw R)) (α : Type) where
  badge (i : X.ι) : Badge (X.obj i)
  whereIs : α ≃ Σ i, (badge i).target.shape

namespace Label
variable {α β γ : Type} {X Y Z : DSeq (Raw R)}
variable (x : Label X α) (y : Label Y β) (z : Label Z γ)

abbrev index (r : α) : X.ι := (x.whereIs r).1

abbrev slot (r : α) : (x.badge (x.index r)).target.shape := (x.whereIs r).2

section Constructions

@[instance_reducible]
def full (b : ∀ i, Badge (X.obj i)) : Label X (Σ i, (b i).target.shape) :=
  ⟨b, .refl _⟩

@[instance_reducible]
def single (A : Raw R) : Label (.single 0 A) A.shape where
  badge _ := .refl A
  whereIs := { toFun := fun r => ⟨(),r⟩, invFun := fun p => p.2,
               left_inv := fun _ => rfl, right_inv := fun _ => rfl }

@[instance_reducible]
def restr (p : X.ι → Prop) (q : α → Prop) (h : ∀ r, q r ↔ p (x.index r)) :
    Label (X.restr p) (Subtype q) where
  badge i := x.badge i.1
  whereIs := (x.whereIs.subtypeEquiv (q := fun i => p i.1) h).trans {
    toFun := fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun := fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

end Constructions

end Label

namespace Badge

variable (ρ : R →+* S) {X Y Z : Raw R} (x : Badge X) (y : Badge Y) (z : Badge Z)

/-- Flatten one block. -/
def block : (X ⟶ Y) →+ Matrix y.target.shape x.target.shape S where
  toFun f := (x.decode ≫ f ≫ y.encode).matrix.map ρ
  map_zero' := by simp
  map_add' _ _ := by ext; simp [-Proj.Hom.matrix_comp]

lemma block_apply (f : X ⟶ Y) (r c) :
    block ρ x y f r c = ρ ((x.decode ≫ f ≫ y.encode).matrix r c) := rfl

lemma block_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    block ρ x z (f ≫ g) = block ρ y z g * block ρ x y f := by
  change Matrix.map (x.decode ≫ _ ≫ _).matrix ρ =
    Matrix.map (y.decode ≫ _ ≫ _).matrix ρ * Matrix.map (x.decode ≫ _ ≫ _).matrix ρ
  rw [← Matrix.map_mul, ← Proj.Hom.matrix_comp]
  simp only [Category.assoc, Badge.roundtrip_assoc]

lemma block_refl (f : X ⟶ Y) : block ρ (.refl X) (.refl Y) f = f.matrix.map ρ := by
  change Matrix.map (𝟙 X ≫ f ≫ 𝟙 Y).matrix ρ = _
  rw [Category.id_comp, Category.comp_id]

end Badge

variable (ρ : R →+* S)
variable {α β γ : Type} {X Y Z : DSeq (Raw R)}
variable (x : Label X α) (y : Label Y β) (z : Label Z γ)

/-- Flatten a depth matrix. -/
def table : Mat X Y →+ Matrix β α S where
  toFun F := Matrix.of fun r c =>
    Badge.block ρ (x.badge (x.index c)) (y.badge (y.index r))
      (F (y.index r) (x.index c)) (y.slot r) (x.slot c)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma table_apply (F : Mat X Y) (r c) :
    table ρ x y F r c = Badge.block ρ (x.badge (x.index c)) (y.badge (y.index r))
      (F (y.index r) (x.index c)) (y.slot r) (x.slot c) := rfl

lemma table_entry_zero {F : Mat X Y} {r c} (h : F (y.index r) (x.index c) = 0) :
    table ρ x y F r c = 0 := by
  rw [table_apply, h, map_zero, Matrix.zero_apply]

lemma table_single {A B : Raw R} (F : Mat (.single 0 A) (.single 0 B)) :
    table ρ (.single A) (.single B) F = (F () ()).matrix.map ρ :=
  Badge.block_refl ρ (F () ())

section Product

variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [TopologicalSpace S]

/-- Intersection-of-supports hypothesis. -/
def Sparse (F : Mat X Y) (G : Mat Y Z) : Prop :=
  ∀ i j, {k | F k j ≠ 0 ∧ G i k ≠ 0}.Finite

lemma table_comp_apply {F : Mat X Y} {G : Mat Y Z} (h : Sparse F G) (r c) :
    table ρ x z (F.comp G) r c =
      ∑' k, table ρ y z G r k * table ρ x y F k c := by
  let f (u : Σ i, (y.badge i).target.shape) :=
    Badge.block ρ (y.badge u.1) (z.badge _)
        (G (z.index r) u.1) (z.slot r) u.2 *
    Badge.block ρ (x.badge _) (y.badge u.1)
        (F u.1 (x.index c)) u.2 (x.slot c)
  change _ = ∑' k, f (y.whereIs k)
  let s := (h (z.index r) (x.index c)).toFinset
  have out i (hi : i ∉ s) : F i (x.index c) = 0 ∨ G (z.index r) i = 0 := by
    simp only [s, Set.Finite.mem_toFinset, _root_.Set.mem_ofPred_eq] at hi
    tauto
  rw [table_apply, Mat.comp_apply, tsum_eq_sum (s := s), map_sum, Matrix.sum_apply,
    Equiv.tsum_eq, tsum_eq_sum (s := s.sigma (fun _ => Finset.univ)), Finset.sum_sigma]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Badge.block_comp ρ _ (y.badge i), Matrix.mul_apply]
  · rintro ⟨i,k⟩ hi
    have : i ∉ s := by simpa using hi
    rcases out i this with h | h <;> simp [f, h]
  · intro i hi
    rcases out i hi with h | h <;> simp [h]

lemma table_comp [Fintype β] {F : Mat X Y} {G : Mat Y Z} (h : Sparse F G) :
    table ρ x z (F.comp G) = table ρ y z G * table ρ x y F := by
  ext r c
  rw [table_comp_apply ρ x y z h, tsum_fintype, Matrix.mul_apply]

end Product
end BSD.P6.Cable

namespace BSD.P6.Cable
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Depth convention on positive and negative ports. -/
def layer (d : ℤ) : ℕ := if 0 < d then d.natAbs + 1 else d.natAbs

@[simp] lemma layer_zero : layer 0 = 0 := rfl

lemma layer_pos {d} (h : 0 < d) : layer d = d.natAbs + 1 := _root_.ite_eq_left h

lemma layer_nonpos {d} (h : d ≤ 0) : layer d = d.natAbs := _root_.ite_eq_right (by omega)

lemma layer_bounds (d) : d.natAbs ≤ layer d ∧ layer d ≤ d.natAbs + 1 := by
  unfold layer; split <;> omega

lemma layer_pos_cut {n : ℕ} (hn : 0 < n) {d : ℤ} (hd : 0 ≤ d) :
    layer d ≤ n ↔ d < n := by
  unfold layer; split <;> omega

lemma layer_neg_cut (n : ℕ) {d : ℤ} (hd : d ≤ 0) :
    layer d ≤ n ↔ -(n:ℤ) ≤ d := by rw [layer_nonpos hd]; omega

variable {R : Type*} [Ring R]

/-- Pointwise thin coordinates, witnessed by finitely many colors. -/
structure Rope (X : DSeq (Raw R)) where
  badge (i : X.ι) : Badge (X.obj i)
  palette : Log.Shape
  color : (Σ i, (badge i).target.shape) → palette
  ext {r t} : layer (X.d r.1) = layer (X.d t.1) → color r = color t → r = t

namespace Rope

variable {X : DSeq (Raw R)} (x : Rope X)

abbrev Coord := Σ i, (x.badge i).target.shape

abbrev d (r : x.Coord) := layer (X.d r.1)

abbrev prefixSet (n : ℕ) : Set x.Coord := {r | x.d r ≤ n}

abbrev width := Nat.card x.palette

def inject (n : ℕ) : x.prefixSet n ↪ (Fin (n+1) × x.palette) where
  toFun r := (⟨x.d r, Nat.lt_succ_of_le r.property⟩, x.color r)
  inj' := fun _ _ h => Subtype.ext (x.ext
    (congrArg (fun p : Fin (n+1) × x.palette => p.1.val) h)
    (congrArg Prod.snd h))

lemma size_le (n : ℕ) : Nat.card (x.prefixSet n) ≤ (n+1) * x.width := by
  simpa [Nat.card_prod, width] using Nat.card_le_card_of_injective _ (x.inject n).injective

@[instance_reducible]
def list : RList where
  ι := x.Coord
  d := x.d
  count := by
    refine ⟨fun n => Set.finite_coe_iff.mp (Finite.of_injective _ (x.inject n).injective),
      (((Poly.refl _).add (.const _ 1)).mul (.const _ x.width)).of_le' ?_⟩
    intro n
    rw [← Nat.card_coe_set_eq, abs_of_nonneg (by positivity)]
    exact_mod_cast x.size_le n

lemma thin : x.list.Thin := by
  refine ⟨x.width, fun n => ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (fun r => x.color r.val)
    fun r t h => Subtype.ext (x.ext (show x.d r = x.d t from
      (show x.d r = n from r.property).trans (Eq.symm t.property)) h)

lemma format {I : Type*} {u : I → ℝ} {X : I → DSeq (Raw R)} {x : ∀ i, Rope (X i)}
    (h : Moderate u (fun i => (x i).width)) :
    PFormat u (fun i => (x i).list) := by
  let v (p : I × ℕ) := |u p.1| + ell p.2
  have h₁ : Moderate v (fun p => p.2) :=
    (Poly.refl v).of_le' (fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _))
  have h₂ : Poly v (fun p => u p.1) :=
    (Poly.refl v).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))
  refine ((h₁.add (.const _ 1)).mul ((h.comp Prod.fst).mono h₂)).of_le' ?_
  intro p
  rw [← Nat.card_eq_fintype_card, abs_of_nonneg (by positivity)]
  exact_mod_cast (x p.1).size_le p.2

@[instance_reducible]
def label : Label X x.list := .full x.badge

@[instance_reducible]
def cutLabel (n : ℕ) (p : X.ι → Prop) (h : ∀ i, layer (X.d i) ≤ n ↔ p i) :
    Label (X.restr p) (x.list.cut n) :=
  x.label.restr p (fun r => x.list.d r ≤ n) (fun _ => h _)

end Rope
end BSD.P6.Cable

end OAI.NumberTheory.BirchSwinnertonDyer
