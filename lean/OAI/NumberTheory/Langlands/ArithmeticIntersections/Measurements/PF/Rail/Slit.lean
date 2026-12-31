module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Pile

/-!
# Split a literal space by a finite partition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open OC _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Clips
open scoped Ac NNReal Classical

variable {s : Scale} {C : Ac.{0}} [Tensor C]
variable {F : Type} [CommRing F] {p : Literal.Budget s F} {I : Incarnation s C F}

def Boolean {X Y : Space s} (M : Mat X Y F) : Prop :=
  ∀ k b a, M k b a = 0 ∨ M k b a = 1

lemma bool_matrix (p : Literal.Budget s F) {X Y : Space s} (he : X.grade = Y.grade)
    {M : Mat X Y F} (h : Boolean M) : p.Matrix M :=
  ⟨he, p.adm_mono p.adm_bool (.of_forall (by rintro k _ ⟨b,a,rfl⟩; exact h k b a))⟩

lemma matrix_add {X Y : Space s} {M N : Mat X Y F} (h : p.Matrix M) (k : p.Matrix N) :
    p.Matrix (M + N) :=
  ⟨h.grade, p.adm_mono (p.adm_add h.adm k.adm) (.of_forall (by
    rintro k _ ⟨b,a,rfl⟩; exact ⟨_,⟨b,a,rfl⟩,_,⟨b,a,rfl⟩,rfl⟩))⟩

lemma matrix_zero (p : Literal.Budget s F) {X Y : Space s} (he : X.grade = Y.grade) :
    p.Matrix (0 : Mat X Y F) :=
  bool_matrix _ he (fun _ _ _ => Or.inl rfl)

abbrev Slit (X : Space s) (J : Type) := ∀ k, X.basis k → J

namespace Slit
variable {X : Space s} {J : Type} (b : Slit X J)

def sub (j : J) : Space s where
  grade := X.grade
  basis k := { a // b k a = j }
  bound := by
    obtain ⟨c,hc⟩ := X.bound
    exact ⟨c, hc.mono (fun _ e => (Fintype.card_subtype_le _).trans e)⟩

def incl (j : J) : Mat (b.sub j) X F :=
  .ofFn fun _ => Subtype.val

def proj (j : J) : Mat X (b.sub j) F :=
  (b.incl j).transpose

def mask (j : J) : Mat X X F :=
  fun k => Matrix.of fun a z => if z = a ∧ b k z = j then 1 else 0

variable (F) in
lemma in_bool (j) : Boolean (b.incl (F := F) j) := by
  intro k a z; erw [incl, Mat.ofFn_apply]; split <;> simp

variable (F) in
lemma out_bool (j) : Boolean (b.proj (F := F) j) :=
  fun k a z => b.in_bool F j k z a

lemma admiss_mask (p : Literal.Budget s F) (j) : p.Matrix (b.mask j) :=
  bool_matrix _ rfl (fun _ _ _ => by rw [mask, Matrix.of_apply]; split <;> simp)

variable (F)

set_option backward.isDefEq.respectTransparency.types false in
lemma diag (j) : (b.incl (F := F) j).seq (b.proj j) = .id _ := by
  apply Mat.ext
  intro k a z
  have e : a.val = z.val ↔ a = z := Subtype.val_injective.eq_iff
  simp [e, Mat.seq_apply, Matrix.mul_apply, Mat.id, proj, incl, Mat.ofFn_apply,
    Mat.transpose, eq_comm]

set_option backward.isDefEq.respectTransparency.types false in
lemma off {i j} (h : i ≠ j) : (b.incl (F := F) i).seq (b.proj j) = 0 := by
  apply Mat.ext
  intro k a z
  have e : a.val ≠ z.val := fun g => h <| by rw [← z.property, ← g, a.property]
  simp [Mat.seq_apply, Matrix.mul_apply, proj, incl, Mat.ofFn_apply, Mat.transpose, e]

set_option backward.isDefEq.respectTransparency.types false in
lemma cut (j) : (b.proj (F := F) j).seq (b.incl j) = b.mask j := by
  apply Mat.ext
  intro k a z
  rw [Mat.seq_apply, Matrix.mul_apply, mask, Matrix.of_apply]
  split
  · next h =>
    rcases h with ⟨rfl, h⟩
    rw [Finset.sum_eq_single_of_mem ⟨_,h⟩ (Finset.mem_univ _)]
    · simp [proj, incl, Mat.ofFn_apply, Mat.transpose]
    · intro x _ hx
      rw [incl, Mat.ofFn_apply, ite_eq_right (fun e => hx (Subtype.ext e)), zero_mul]
  · next h =>
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [proj, incl, Mat.transpose, Matrix.transpose_apply, Mat.ofFn_apply]
    split
    · next e => rw [ite_eq_right (fun g => h (by rw [← e, ← g, x.property]; simp)), mul_zero]
    · exact zero_mul _

variable {F}

set_option backward.isDefEq.respectTransparency.types false in
lemma mask_total [Fintype J] : (∑ j, b.mask (F := F) j) = .id _ := by
  apply Mat.ext
  intro k a z
  simp [Matrix.sum_apply, mask, Mat.id, Mat.ofFn_apply, ite_and]

end Slit

variable (h : I.Law p.Matrix)

include h in
lemma inc_zero {X Y : Wire s} (he : X.space.grade = Y.space.grade) :
    I.map X Y 0 = 0 := by
  simpa using (h.add (A := X) (B := Y) (matrix_zero p he) (matrix_zero p he))

include h in
lemma inc_sum {J : Type} {X Y : Wire s} (he : X.space.grade = Y.space.grade)
    (s : Finset J) {M : J → Mat X.space Y.space F} (hf : ∀ j, p.Matrix (M j)) :
    p.Matrix (∑ j ∈ s, M j) ∧ I.map X Y (∑ j ∈ s, M j) = ∑ j ∈ s, I.map X Y (M j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨matrix_zero _ he, inc_zero h he⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨matrix_add (hf a) ih.1, by rw [h.add (hf a) ih.1, ih.2]⟩

abbrev leafMap {X Y : Space s} (I : Incarnation s C F) :
    Mat X Y F → Mor (I.atom X) (I.atom Y) :=
  I.map (.leaf X) (.leaf Y)

include h in
lemma leaf_seq {X Y Z : Space s} {f : Mat X Y F} {g : Mat Y Z F}
    (hf : Boolean f) (hg : Boolean g) (a : X.grade = Y.grade) (b : Y.grade = Z.grade) :
    leafMap I f ≫ₐ leafMap I g = leafMap I (f.seq g) :=
  (h.seq (A := .leaf X) (B := .leaf Y) (D := .leaf Z)
     (bool_matrix _ a hf) (bool_matrix _ b hg)).symm

namespace Slit
variable {X : Space s} {J : Type} (b : Slit X J)

include h in
lemma select (j) :
    leafMap I (b.proj j) ≫ₐ leafMap I (b.incl j) = leafMap I (b.mask j) := by
  rw [leaf_seq h (b.out_bool F j) (b.in_bool F j) rfl rfl, cut]

def sheet [Finite J] (h : I.Law p.Matrix) : BiproData (fun j => I.atom (b.sub j)) where
  obj := I.atom X
  incl j := leafMap I (b.incl j)
  proj j := leafMap I (b.proj j)
  diag j := by
    rw [leaf_seq h (b.in_bool F j) (b.out_bool F j) rfl rfl, diag]
    exact h.id (.leaf _)
  off {i j} g := by
    rw [leaf_seq h (b.in_bool F i) (b.out_bool F j) rfl rfl, b.off F g]
    exact inc_zero (X := .leaf _) (Y := .leaf _) h rfl
  ext_out {Y f g} e := by
    let := Fintype.ofFinite J
    have sum : (∑ j, leafMap I (b.proj j) ≫ₐ leafMap I (b.incl j)) = aid (I.atom X) := by
      simp_rw [b.select h]
      erw [← (inc_sum (X := .leaf X) (M := b.mask) h rfl Finset.univ (b.admiss_mask p)).2, mask_total, h.id]
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← sum, Mor.sum_seq, Mor.sum_seq]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [Mor.seq_assoc, Mor.seq_assoc, e]

end Slit

omit [Tensor C] in
def recast {J : Type} {X : J → C} (P : BiproData X) (y : C) (e : P.obj = y) : BiproData X where
  obj := y
  incl := e ▸ P.incl
  proj := e ▸ P.proj
  diag := by subst y; exact P.diag
  off := by subst y; exact @P.off
  ext_out := by subst y; exact @P.ext_out


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
