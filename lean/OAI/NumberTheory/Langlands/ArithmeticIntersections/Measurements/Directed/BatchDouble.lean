module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchStructural
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchPerm
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Doubling

A batch of pairs as a batch on twice the positions.
Used in the binary sum bound for prices.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA

variable {C : Ac.{0}} [Tensor C]

namespace Ports

abbrev two : Shape := .pair .leaf .leaf

abbrev double (A : Ports C) := A.pow two

variable (A B : Ports C) (s : Shape)

def zipTwo : IsoA (A.obj ⊗ₒ A.obj) A.double.obj :=
  (A.batch two).symm

private theorem mul_two (X Y : C) :
    two.mul (fun _ => X) (fun _ => Y) = tInterchange X X Y Y := by
  change tInterchange .. ≫ᵢₐ (IsoA.refl _) ⊗ᵢₐ (IsoA.refl _) = _
  simp

theorem zipTwo_pair :
    (A ⊗ₚ B).zipTwo =
      (tInterchange ..).symm ≫ᵢₐ A.zipTwo ⊗ᵢₐ B.zipTwo := by
  rw [zipTwo, batch_pair, mul_two]
  rfl

theorem zipTwo_one : (one : Ports C).zipTwo = tLUnit _ := by
  change ((tLUnit _).symm ≫ᵢₐ (IsoA.refl _) ⊗ᵢₐ (IsoA.refl _)).symm = _
  simp

theorem fuses_zipTwo : Fuses (A ⊗ₚ A) A.double A.zipTwo := by
  induction A using induction with
  | one =>
    rw [zipTwo_one]
    exact .instant (t := 0) (c := 0) (.pair .one .one) .one (.lunit _)
  | leaf => exact .instant (.pair .leaf .leaf) .leaf (.refl _)
  | pair A B ih jh =>
    rw [zipTwo_pair]
    exact (ih.tensor jh).pre (Rewire.inter A A B B).symm

def flatten : IsoA (A.double.pow s).obj (A.pow (s.pair s)).obj :=
  batchIso A.double (A ⊗ₚ A) s (fun _ => A.zipTwo.symm) ≫ᵢₐ A.zip s s

theorem flatten_one : (one : Ports C).flatten s = .refl _ := by
  rw [flatten, zipTwo_one, batchIso_symm, zip_one,
    batchIso_lunit (.one : Ports C), IsoA.symm_trans_self]

private theorem zipTwo_pair_symm :
    (A ⊗ₚ B).zipTwo.symm =
      A.zipTwo.symm ⊗ᵢₐ B.zipTwo.symm ≫ᵢₐ tInterchange .. := by
  rw [zipTwo_pair]
  rfl

theorem flatten_pair :
    (A ⊗ₚ B).flatten s = A.flatten s ⊗ᵢₐ B.flatten s := by
  rw [flatten, zipTwo_pair_symm,
    batchIso_trans _ ((A ⊗ₚ A) ⊗ₚ B ⊗ₚ B),
    batchIso_tensor A.double _ B.double, batchIso_inter, zip_pair, IsoA.trans_assoc,
    ← IsoA.trans_assoc (tInterchange ..), IsoA.self_trans_symm, IsoA.refl_trans,
    ← IsoA.tensor_trans]
  rfl

theorem flatten_structural : StructuralIso (A.flatten s) :=
  (StructuralIso.batch _ _ (fun _ => A.fuses_zipTwo.structural.symm)).trans
    (A.fuses_zip s s).structural

variable {s}

def doublePermutation (e : Equiv.Perm (s.pair s).pos) :
    IsoA (A.double.pow s).obj (A.double.pow s).obj :=
  A.flatten s ≫ᵢₐ A.permute e ≫ᵢₐ (A.flatten s).symm

theorem doublePermutation_one (e : Equiv.Perm (s.pair s).pos) :
    (one : Ports C).doublePermutation e = .refl _ := by
  rw [doublePermutation, permute_one, IsoA.refl_trans, IsoA.self_trans_symm]

theorem doublePermutation_pair (e : Equiv.Perm (s.pair s).pos) :
    (A ⊗ₚ B).doublePermutation e = A.doublePermutation e ⊗ᵢₐ B.doublePermutation e := by
  rw [doublePermutation, doublePermutation, doublePermutation,
    flatten_pair, permute_pair, IsoA.tensor_trans, IsoA.tensor_trans]
  rfl

theorem doublePermutation_structural (e : Equiv.Perm (s.pair s).pos) :
    StructuralIso (A.doublePermutation e) :=
  (A.flatten_structural s).trans ((A.permute_structural e).trans (A.flatten_structural s).symm)

/-- Endomorphism via independent structural isomorphisms on each wire. -/
def Wired (f : Mor A.obj A.obj) : Prop :=
  ∃ u : ∀ i, IsoA (A.wire i) (A.wire i), (∀ i, StructuralIso (u i)) ∧
    A.shape.map (fun i => (u i).hom) = f

lemma Wired.tensor {f g} (hf : A.Wired f) (hg : B.Wired g) :
    (A ⊗ₚ B).Wired (f ⊗ₐ g) := by
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨v, hv, rfl⟩ := hg
  refine ⟨Sum.rec u v, ?_, rfl⟩
  rintro (i|i)
  · exact hu i
  · exact hv i

theorem doublePermutation_wired (e : Equiv.Perm (s.pair s).pos) :
    (A.double.pow s).Wired (A.doublePermutation e).hom ∧
    (A.double.pow s).Wired (A.doublePermutation e).inv := by
  induction A using induction with
  | one =>
    rw [doublePermutation_one]
    constructor <;> exact ⟨fun i => i.elim, fun i => i.elim, rfl⟩
  | leaf X r c =>
    let A := leaf X r c
    exact ⟨⟨fun _ => A.doublePermutation e, fun _ => A.doublePermutation_structural e, rfl⟩,
      ⟨fun _ => (A.doublePermutation e).symm,
        fun _ => (A.doublePermutation_structural e).symm, rfl⟩⟩
  | pair _ _ ih jh =>
    rw [doublePermutation_pair]
    exact ⟨Wired.tensor _ _ ih.1 jh.1, Wired.tensor _ _ ih.2 jh.2⟩

end Ports

variable (A B : Ports C)

/-- Combine two morphisms on doubled ports. -/
def duo (f g : Mor A.obj B.obj) : Mor A.double.obj B.double.obj :=
  A.zipTwo.inv ≫ₐ f ⊗ₐ g ≫ₐ B.zipTwo.hom

theorem batch_duo (s : Shape) (f : (s.pair s).pos → Mor A.obj B.obj) :
    batch A.double B.double s (fun i => duo A B (f (.inl i)) (f (.inr i))) =
      (A.flatten s).hom ≫ₐ batch A B (s.pair s) f ≫ₐ (B.flatten s).inv := by
  unfold duo
  rw [batch_pair, Ports.flatten, Ports.flatten, batch_seq _ (A ⊗ₚ A), batch_seq _ (B ⊗ₚ B),
    batch_tensor]
  simp only [IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc, IsoA.hom_inv_seq]
  rfl

theorem batch_duo_permute (s : Shape) (e : Equiv.Perm (s.pair s).pos)
    (f : (s.pair s).pos → Mor A.obj B.obj) :
    batch A.double B.double s (fun i => duo A B (f (e (.inl i))) (f (e (.inr i)))) =
      (A.doublePermutation e).hom ≫ₐ
      batch A.double B.double s (fun i => duo A B (f (.inl i)) (f (.inr i))) ≫ₐ
      (B.doublePermutation e).inv := by
  rw [batch_duo A B s (fun i => f (e i)), batch_duo]
  simp only [Ports.doublePermutation, IsoA.trans_hom, IsoA.trans_inv,
    IsoA.symm_hom, IsoA.symm_inv, Mor.seq_assoc, IsoA.inv_hom_seq]
  rw [← raₐ% batch_permute, IsoA.hom_inv_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
