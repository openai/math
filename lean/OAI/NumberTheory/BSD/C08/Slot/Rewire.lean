module

public import OAI.NumberTheory.BSD.C08.Slot.Nary
public import OAI.NumberTheory.BSD.Cat.Nary

/-!
# Slot calculus and rewiring

A structural isomorphism of tensor expressions (change of bracketing,
permutation, unitors, etc.) carries slots to slots with the same tags.
This covers the canonical rewiring isos in `OAI.NumberTheory.BSD.Cat.Nary`, built from
paths between terms (`Form.Path`).

To state this smoothly, we test any condition on slots with each tag.
This gives a predicate on slots of an expression, saying that each leaf
satisfies the condition. A path respects this predicate: `holds_path`.
This needs no nodup hypothesis.

In particular, to determine that the slot of a given isomorphism carries
each leaf to a prescribed slot, apply `holds_path` with the condition
being equality with that slot (for the given tag). See examples of usage
in `OAI.NumberTheory.BSD.C08.Slot.Canonical`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open BSD.Cat

variable {C : Stage} [C.Tensor]
variable {α : Type*} {t u : Form α} {A : C.Obj}
variable {n : ℕ} {ι : Type*} [Finite ι]

section Pack
variable [Core C]

set_option backward.isDefEq.respectTransparency false in
theorem iso_packSucc_comp_single_zero (X : Fin (n+1) → C.Obj) :
    (iso (Obj.packSucc X)).comp (singlePack X 0) = left _ _ := by
  rw [Obj.packSucc, iso_trans, singlePack, comp_assoc, iso_symm_comp_assoc, singleFold_zero]
  change (iso ((Obj.Iso.refl (X 0)).tens (Obj.packFoldIso fun i => X i.succ))).comp
    (left _ _) = _
  simp

set_option backward.isDefEq.respectTransparency false in
theorem iso_packSucc_comp_single_succ (X : Fin (n+1) → C.Obj) (i : Fin n) :
    (iso (Obj.packSucc X)).comp (singlePack X i.succ) =
      (right _ _).comp (singlePack (fun j => X j.succ) i) := by
  rw [Obj.packSucc, iso_trans, singlePack, comp_assoc, iso_symm_comp_assoc, singleFold_succ]
  change (iso ((Obj.Iso.refl (X 0)).tens (Obj.packFoldIso fun i => X i.succ))).comp
    ((right _ _).comp (singleFold (fun i => X i.succ) i)) = _
  simp [singlePack]

end Pack

variable (X : α → C.Obj) (P : ∀ i, Slot (X i) A → Prop)

/-- All leaves satisfy the predicate according to their tags. -/
def Holds : (t : Form α) → Slot (Obj.realize X t) A → Prop :=
  Form.rec P (fun _ => True)
    (fun _ _ l r p => l (p.comp (left _ _)) ∧ r (p.comp (right _ _)))
    (fun t h p => ∀ i, h i (p.comp (singlePack (fun j => Obj.realize X (t j)) i)))

theorem holds_var (a : α) (p : Slot (X a) A) :
    Holds X P (.var a) p ↔ P a p := Iff.rfl

theorem holds_unit (p : Slot C.unit A) : Holds X P .unit p := trivial

theorem holds_tens (p : Slot (Obj.realize X t ⊗ₒ Obj.realize X u) A) :
    Holds X P (t.tens u) p ↔
      Holds X P t (p.comp (left _ _)) ∧ Holds X P u (p.comp (right _ _)) := Iff.rfl

theorem holds_pack (t : Fin n → Form α)
    (p : Slot (Obj.pack fun i => Obj.realize X (t i)) A) :
    Holds X P (.pack t) p ↔
      ∀ i, Holds X P (t i) (p.comp (singlePack (fun j => Obj.realize X (t j)) i)) := Iff.rfl

theorem holds_tensor (t : ι → Form α)
    (p : Slot (Obj.tensor fun i => Obj.realize X (t i)) A) :
    Holds X P (.tensor t) p ↔
      ∀ i, Holds X P (t i) (p.comp (single (fun j => Obj.realize X (t j)) i)) := by
  refine (holds_pack X P _ p).trans ?_
  rw [← (enumFin ι).forall_congr_right]
  simp only [single_enum]

theorem realize_var (a : α) : Obj.realize X (.var a) = X a := rfl

theorem realize_unit : Obj.realize X .unit = C.unit := rfl

theorem realize_tens (t u : Form α) :
    Obj.realize X (t.tens u) = Obj.realize X t ⊗ₒ Obj.realize X u := rfl

theorem realize_pack (t : Fin n → Form α) :
    Obj.realize X (.pack t) = Obj.pack (fun i => Obj.realize X (t i)) := rfl

theorem realize_tensor (t : ι → Form α) :
    Obj.realize X (.tensor t) = Obj.tensor (fun i => Obj.realize X (t i)) := rfl

theorem realizePath_refl : Obj.realizePath X (.refl t) = .refl _ := rfl

theorem realizePath_symm (r : Form.Path t u) :
    Obj.realizePath X r.symm = (Obj.realizePath X r).symm := by
  let e := r.eval (fun i => (X i).sObj)
  have h := congrArg SMC.Obj.Iso.inv (Obj.Iso.toSMC_ofSMC e)
  have hh : (Obj.realizePath X r.symm).hom = (Obj.realizePath X r).symm.hom := h.symm
  have hf := DFunLike.congr_fun hh
  exact Obj.Iso.ext hf

theorem realizePath_trans {v : Form α} (r : Form.Path t u) (s : Form.Path u v) :
    Obj.realizePath X (r.trans s) = (Obj.realizePath X r).trans (Obj.realizePath X s) := rfl

theorem realizePath_tens {v w : Form α} (r : Form.Path t u) (s : Form.Path v w) :
    Obj.realizePath X (r.tens s) = (Obj.realizePath X r).tens (Obj.realizePath X s) := rfl

theorem realizePath_assoc (t u v : Form α) :
    Obj.realizePath X (.assoc t u v) =
      (Obj.realize X t).assoc (Obj.realize X u) (Obj.realize X v) := rfl

theorem realizePath_braid (t u : Form α) :
    Obj.realizePath X (.braid t u) = (Obj.realize X t).braid (Obj.realize X u) := rfl

theorem realizePath_unitLeft (t : Form α) :
    Obj.realizePath X (.unitLeft t) = (Obj.realize X t).unitLeft := rfl

theorem realizePath_unitRight (t : Form α) :
    Obj.realizePath X (.unitRight t) = (Obj.realize X t).unitRight := rfl

theorem realizePath_packZero (t : Fin 0 → Form α) :
    Obj.realizePath X (.packZero t) = Obj.packZero (fun i => Obj.realize X (t i)) := rfl

theorem realizePath_packSucc (t : Fin (n+1) → Form α) :
    Obj.realizePath X (.packSucc t) = Obj.packSucc (fun i => Obj.realize X (t i)) := rfl

variable [Core C]

/-- A path respects any predicate on slots of the variables. -/
theorem holds_path_comp (r : Form.Path t u) (p : Slot (Obj.realize X u) A) :
    Holds X P t (p.comp (iso (Obj.realizePath X r))) ↔ Holds X P u p := by
  induction r with
  | refl =>
    simp [realizePath_refl]
  | symm r ih =>
    rw [realizePath_symm]
    exact (ih _).symm.trans (by simp)
  | trans r s ir is =>
    rw [realizePath_trans, iso_trans, ← comp_assoc, ir, is]
  | tens r s ir is =>
    rw [realizePath_tens]
    simp only [holds_tens]
    dsimp only [realize_tens]
    simp only [iso_tens, comp_assoc, tens_comp_left, tens_comp_right]
    rw [← comp_assoc, ir, ← comp_assoc, is]
  | assoc =>
    rw [realizePath_assoc]
    simp only [holds_tens]
    dsimp only [realize_tens]
    simp [and_assoc]
  | braid =>
    rw [realizePath_braid]
    simp only [holds_tens]
    dsimp only [realize_tens]
    simp [and_comm]
  | unitLeft =>
    rw [realizePath_unitLeft]
    simp only [holds_tens, holds_unit, true_and]
    dsimp only [realize_tens, realize_unit]
    simp
  | unitRight =>
    rw [realizePath_unitRight]
    simp only [holds_tens, holds_unit, and_true]
    dsimp only [realize_tens, realize_unit]
    simp
  | packZero =>
    simp [holds_pack, holds_unit]
  | packSucc =>
    rw [realizePath_packSucc]
    simp only [holds_pack, holds_tens]
    rw [Fin.forall_fin_succ]
    dsimp only [realize_tens, realize_pack]
    simp [iso_packSucc_comp_single_zero, iso_packSucc_comp_single_succ]

theorem holds_path (r : Form.Path t u)
    (P : ∀ i, Slot (X i) (Obj.realize X u) → Prop) :
    Holds X P t (iso (Obj.realizePath X r)) ↔ Holds X P u (id _) := by
  simpa only [id_comp] using holds_path_comp X P r (id _)

theorem wires_path (r : Form.Path t u) (s : ∀ i, Slot (X i) (Obj.realize X u)) :
    Holds X (fun i p => p = s i) t (iso (Obj.realizePath X r)) ↔
      Holds X (fun i p => p = s i) u (id _) :=
  holds_path X r _

set_option backward.isDefEq.respectTransparency false in
/-- A path from a tensor of variables: the inverse slot sends each leaf
to the corresponding variable-slot. -/
theorem holds_single_symm {u : Form ι} (X : ι → C.Obj)
    (r : Form.Path (.tensor .var) u) :
    Holds X (fun i p => p = single X i) u (iso (Obj.realizePath X r).symm) := by
  apply (holds_path_comp (A := Obj.realize X (.tensor .var)) X _ r
    (iso (Obj.realizePath X r).symm)).mp
  rw [iso_symm_comp]
  simp only [holds_tensor, holds_var]
  dsimp only [realize_tensor, realize_var]
  exact fun i => id_comp _

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
