module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Slit

/-!
# Literal slits at a list of slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open OC _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Clips
open scoped Ac NNReal Classical

variable {s : Scale} {C : Ac.{0}} [Tensor C]
variable {F : Type} [CommRing F] {p : Literal.Budget s F} {I : Incarnation s C F}

private theorem induction_wire {P : Wire s → Prop} (one : P .one)
    (leaf : ∀ X, P (.leaf X)) (pair : ∀ A B, P A → P B → P (.pair A B)) (X : Wire s) :
    P X := by
  obtain ⟨t,w⟩ := X
  induction t with
  | one =>
    have : w = Empty.elim := funext fun i => Empty.elim i
    subst w; exact one
  | leaf => exact leaf (w ())
  | pair a b ih jh =>
    let u := fun i => w (.inl i)
    let v := fun i => w (.inr i)
    have : w = Sum.rec u v := funext (by rintro (_|_) <;> rfl)
    rw [this]; exact pair _ _ (ih u) (jh v)

structure Leaves (A : Wire s) where
  tag : A.pos → Type
  [finite : ∀ i, Finite (tag i)]
  slit : ∀ i, Slit (A.lab i) (tag i)

attribute [instance] Leaves.finite

namespace Leaves
variable {A B : Wire s} (x : Leaves A)

abbrev bank : Bank := ⟨A.shape, x.tag, x.finite⟩

def color : Slit A.space x.bank.labels :=
  fun k a i => x.slit i k (A.rowTuple k a i)

abbrev cells (I : Incarnation s C F) : x.bank.Cells C :=
  fun i j => I.atom ((x.slit i).sub j)

def piles (h : I.Law p.Matrix) : Piles x.bank (x.cells I) :=
  fun i => recast ((x.slit i).sheet h) _ (A.objects_apply I.atom i).symm

def left (x : Leaves (.pair A B)) : Leaves A where
  tag i := x.tag (.inl i)
  slit i := x.slit (.inl i)
  finite _ := x.finite _

def right (x : Leaves (.pair A B)) : Leaves B where
  tag i := x.tag (.inr i)
  slit i := x.slit (.inr i)
  finite _ := x.finite _

set_option backward.isDefEq.respectTransparency.types false in
theorem project (h : I.Law p.Matrix) (j : x.bank.labels) :
    (x.piles h).moving (x.piles h) j = I.map A A (x.color.mask j) := by
  induction A using induction_wire with
  | one =>
    have e : x.color.mask (F := F) j = .id _ := by
      apply Mat.ext
      intro k a z
      have : x.color k z = j := funext fun i => Empty.elim i
      simp [Slit.mask, this, Mat.id, Mat.ofFn_apply]
    rw [e,h.id]; rfl
  | leaf X =>
    have e : x.color.mask (F := F) j = (x.slit ()).mask (j ()) := by
      apply Mat.ext
      intro k a z
      have g : x.color k z = j ↔ x.slit () k z = j () :=
        ⟨fun h => congrFun h (), fun h => funext (fun _ => h)⟩
      simp only [Slit.mask, Matrix.of_apply, g]
    rw [e]
    exact (x.slit ()).select h (j ())
  | pair A B ih jh =>
    let u (i) := j (.inl i)
    let v (i) := j (.inr i)
    have e : x.color.mask (F := F) j =
        (x.left.color.mask u).tensor (x.right.color.mask v) := by
      apply Mat.ext
      rintro k ⟨a,b⟩ ⟨r,t⟩
      have e : x.color k (r,t) = j ↔ x.left.color k r = u ∧ x.right.color k t = v :=
        ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
         fun h => funext (by rintro (i|i); exact congrFun h.1 i; exact congrFun h.2 i)⟩
      rw [Mat.tensor_apply]
      simp only [Slit.mask, Matrix.of_apply, Prod.mk.injEq, e, ite_mul, one_mul, zero_mul]
      simp [← ite_and, and_assoc, and_left_comm]
    rw [e, h.tensor (x.left.color.admiss_mask p u) (x.right.color.admiss_mask p v),
      ← ih x.left, ← jh x.right]
    rfl

variable (y : Leaves B)

def layer (j : x.bank.labels) (i : y.bank.labels) (M : Mat A.space B.space F) :
    Mat A.space B.space F :=
  fun k => Matrix.of fun b a => if x.color k a = j ∧ y.color k b = i then M k b a else 0

set_option backward.isDefEq.respectTransparency.types false in
theorem layer_project (h : I.Law p.Matrix) (j : x.bank.labels) (i : y.bank.labels)
    {M} (hf : p.Matrix (X := A.space) (Y := B.space) M) :
    I.map A B (x.layer y j i M)
      = (x.piles h).moving (x.piles h) j ≫ₐ I.map A B M ≫ₐ (y.piles h).moving (y.piles h) i := by
  let H := M.seq (y.color.mask i)
  have a (k b r) : H k b r = if y.color k b = i then M k b r else 0 := by
    simp [H, Mat.seq_apply, Matrix.mul_apply, Slit.mask, ite_and]
  have g : p.Matrix H := ⟨hf.grade, p.adm_mono (p.adm_union hf.adm p.adm_bool) (.of_forall (by
    rintro k _ ⟨b,r,rfl⟩
    rw [a]; split
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr (Or.inl rfl)))⟩
  have e : x.layer y j i M = (x.color.mask j).seq H := by
    apply Mat.ext
    intro k b r
    simp [layer, Mat.seq_apply, Matrix.mul_apply, Slit.mask, ite_and, a]
  rw [project, project, e]
  erw [← h.seq (B := B) hf (y.color.admiss_mask p i)]
  exact h.seq (x.color.admiss_mask p j) g

end Leaves
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
