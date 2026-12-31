module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Label
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Arrows of labels

Structural arrows preserve admissible inputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

set_option autoImplicit false
open scoped Ac

namespace Fabric
variable {R : Ac.{0}} [Tensor R] [Rows R] (F : Fabric R)

variable {F}
namespace Label

open CategoryTheory.Langlands

def Allows (X Y : F.Label) (f : Mor X.obj Y.obj) : Prop :=
  ∀ ⦃A⦄ ⦃x : F.State A⦄ ⦃i⦄, X.input x i → Y.input x (i ≫ₐ f)

theorem allows_iff {X Y : F.Label} (hx : X.valid) (hy : Y.valid) (f) :
    X.Allows Y f ↔ F.permit (X.state hx) f (Y.state hy) := by
  constructor
  · intro h
    exact (Y.pure hy ..).mp (by simpa only [Mor.aid_seq] using h (X.input_id hx))
  · intro hf A x i hi
    exact (Y.pure hy ..).mpr (F.seq ((X.pure hx ..).mp hi) hf)

variable (X Y Z : F.Label)

theorem allows_id : X.Allows X (aid _) := fun _ _ _ h => by rwa [Mor.seq_aid]

theorem allows_zero : X.Allows Y 0 := fun _ x _ _ => by rw [Mor.seq_zero]; exact Y.zero x

variable {X Y Z} in
theorem Allows.seq {f g} (hf : X.Allows Y f) (hg : Y.Allows Z g) : X.Allows Z (f ≫ₐ g) :=
  fun _ _ _ h => by rw [← Mor.seq_assoc]; exact hg (hf h)

variable {X Y} in
theorem Allows.add {f g} (hf : X.Allows Y f) (hg : X.Allows Y g) : X.Allows Y (f + g) :=
  fun _ _ _ h => by rw [Mor.seq_add]; exact Y.add (hf h) (hg h)

variable {X Y} in
theorem Allows.neg {f} (hf : X.Allows Y f) : X.Allows Y (-f) :=
  fun _ _ _ h => by rw [Mor.seq_neg]; exact Y.neg (hf h)

theorem allows_fst : (X.plus Y).Allows X bip.fst := fun _ _ _ h => h.1
theorem allows_snd : (X.plus Y).Allows Y bip.snd := fun _ _ _ h => h.2

theorem allows_inl : X.Allows (X.plus Y) bip.inl := by
  intro A x i h
  change X.input x ((i ≫ₐ bip.inl) ≫ₐ bip.fst) ∧ Y.input x ((i ≫ₐ bip.inl) ≫ₐ bip.snd)
  simpa using And.intro h (Y.zero x)

theorem allows_inr : Y.Allows (X.plus Y) bip.inr := by
  intro A x i h
  change X.input x ((i ≫ₐ bip.inr) ≫ₐ bip.fst) ∧ Y.input x ((i ≫ₐ bip.inr) ≫ₐ bip.snd)
  simpa using And.intro (X.zero x) h

variable {X Y Z} in
theorem allows_product {f : Mor (X.obj ⊗ₒ Y.obj) Z.obj}
    (h : ∀ {A B} {x : F.State A} {y : F.State B} {i j}, X.input x i → Y.input y j →
      Z.input (F.mul x y) (i ⊗ₐ j ≫ₐ f)) : (X.product Y).Allows Z f := by
  intro A x i hi
  change X.Convo Y x i at hi
  induction hi with
  | zero _ => rw [Mor.zero_seq]; exact Z.zero _
  | add _ _ p q => rw [Mor.add_seq]; exact Z.add p q
  | pre k _ p => rw [Mor.seq_assoc]; exact Z.pre k p
  | tensor m n => exact h m n

variable {X Y Z} in
theorem Allows.tensor {W : F.Label} {f g} (hf : X.Allows Y f) (hg : Z.Allows W g) :
    (X.product Z).Allows (Y.product W) (f ⊗ₐ g) := by
  apply allows_product
  intro _ _ _ _ _ _ p q
  rw [tMap_seq_tMap]
  exact Convo.tensor (hf p) (hg q)

theorem allows_braid : (X.product Y).Allows (Y.product X) (tBraid ..).hom := by
  apply allows_product
  intro _ _ x y _ _ p q
  rw [tBraid_nat]
  exact Convo.pre (F.braid x y) (Convo.tensor q p)

theorem allows_braid_inv : (Y.product X).Allows (X.product Y) (tBraid ..).inv := by
  rw [tBraid_inv]
  exact allows_braid Y X

theorem allows_assoc : ((X.product Y).product Z).Allows (X.product (Y.product Z))
    (tAssoc X.obj Y.obj Z.obj).hom := by
  apply allows_product
  intro A D u z i k h r
  change X.Convo Y u i at h
  induction h with
  | zero _ => rw [zero_tMap, Mor.zero_seq]; exact Convo.zero _
  | add _ _ p q => rw [add_tMap, Mor.add_seq]; exact Convo.add p q
  | pre h _ p =>
    have ht := F.tensor h (F.id z)
    have hh := Convo.pre ht p
    rw [← Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq] at hh
    exact hh
  | @tensor _ _ x y _ _ p q =>
    rw [tAssoc_nat]
    exact Convo.pre (F.assoc x y z).1 (Convo.tensor p (Convo.tensor q r))

theorem allows_assoc_inv : (X.product (Y.product Z)).Allows ((X.product Y).product Z)
    (tAssoc X.obj Y.obj Z.obj).inv := by
  apply allows_product
  intro A D x u i k p h
  change Y.Convo Z u k at h
  induction h with
  | zero _ => rw [tMap_zero, Mor.zero_seq]; exact Convo.zero _
  | add _ _ q r => rw [tMap_add, Mor.add_seq]; exact Convo.add q r
  | pre h _ q =>
    have hh := Convo.pre (F.tensor (F.id x) h) q
    rw [← Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq] at hh
    exact hh
  | @tensor _ _ y z _ _ q r =>
    rw [tAssoc_inv_nat]
    exact Convo.pre (F.assoc x y z).2 (Convo.tensor (Convo.tensor p q) r)

theorem allows_lUnit : ((F.leaf F.unit).product X).Allows X (tLUnit X.obj).hom := by
  apply allows_product
  intro A B x y i j p q
  erw [← wr_seq_wl, Mor.seq_assoc, tLUnit_nat]
  exact X.pre (F.tensor (show F.permit x i F.unit from p) (F.id y))
    (X.pre (F.lUnit y).1 q)

theorem allows_lUnit_inv : X.Allows ((F.leaf F.unit).product X) (tLUnit X.obj).inv := by
  intro A x i p
  rw [tLUnit_inv_nat]
  exact Convo.pre (F.lUnit x).2 (Convo.tensor ((F.leaf F.unit).input_id trivial) p)

theorem allows_rUnit : (X.product (F.leaf F.unit)).Allows X (tRUnit X.obj).hom := by
  apply allows_product
  intro A B x y i j p q
  erw [← wl_seq_wr, Mor.seq_assoc, tRUnit_nat]
  exact X.pre (F.tensor (F.id x) (show F.permit y j F.unit from q))
    (X.pre (F.rUnit x).1 p)

theorem allows_rUnit_inv : X.Allows (X.product (F.leaf F.unit)) (tRUnit X.obj).inv := by
  intro A x i p
  rw [tRUnit_inv_nat]
  exact Convo.pre (F.rUnit x).2 (Convo.tensor p ((F.leaf F.unit).input_id trivial))

end Label
end Fabric
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
