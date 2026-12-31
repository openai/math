module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.CohNat
import OAI.NumberTheory.Langlands.Ctx.ShapeSplit
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Permuting batches

`A.permute` is the wire-by-wire structural isomorphism transporting
batches along any bijection on positions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA

variable {C : Ac.{0}} [Tensor C]

section

open Ctx.Iso
variable {s t : Ctx Unit}

private abbrev m (s : Ctx Unit) (X Y : C) :=
  s.shape.mul (fun _ => X) (fun _ => Y)

private theorem m_pair (s t : Ctx Unit) (X Y : C) :
    m (s.pair t) X Y = tInterchange .. ≫ᵢₐ m s X Y ⊗ᵢₐ m t X Y :=
  rfl

private theorem m_one (X Y : C) : m .one X Y = tLUnit _ := rfl

private theorem interNat {W X Y Z W' X' Y' Z' : C}
    (a : IsoA W W') (b : IsoA X X') (c : IsoA Y Y') (d : IsoA Z Z') :
    tInterchange .. ≫ᵢₐ (a ⊗ᵢₐ b) ⊗ᵢₐ c ⊗ᵢₐ d =
      (a ⊗ᵢₐ c) ⊗ᵢₐ b ⊗ᵢₐ d ≫ᵢₐ tInterchange .. := by
  unfold tInterchange
  strings

omit [Tensor C] in
private theorem invNat {W X Y Z : C}
    {a : IsoA W X} {b : IsoA X Z} {c : IsoA W Y} {d : IsoA Y Z}
    (h : a ≫ᵢₐ b = c ≫ᵢₐ d) : d ≫ᵢₐ b.symm = c.symm ≫ᵢₐ a := by
  exact IsoA.ext (IsoA.inv_natural (congrArg IsoA.hom h))

private theorem m_coh (e : s.Iso t) (X Y : C) :
    m s X Y ≫ᵢₐ e.coh (fun _ => X ⊗ₒ Y) =
      e.coh (fun _ => X) ⊗ᵢₐ e.coh (fun _ => Y) ≫ᵢₐ m t X Y := by
  induction e using Ctx.Iso.induction with
  | refl => simp [coh_refl]
  | trans _ _ p q =>
    rw [coh_trans, coh_trans, coh_trans, ← IsoA.trans_assoc, p, IsoA.tensor_trans,
      IsoA.trans_assoc, q, IsoA.trans_assoc]
  | symm _ p =>
    rw [coh_symm, coh_symm, coh_symm]
    exact invNat p
  | pair _ _ p q =>
    rw [coh_pair, coh_pair, coh_pair, m_pair, m_pair, IsoA.trans_assoc, ← IsoA.tensor_trans,
      p, q, IsoA.tensor_trans, ← IsoA.trans_assoc, interNat, IsoA.trans_assoc]
  | assoc =>
    simp only [coh_assoc, m_pair]
    unfold tInterchange
    strings
  | braid =>
    simp only [coh_braid, m_pair]
    unfold tInterchange
    strings
  | lunit =>
    simp only [coh_lunit, m_pair, m_one]
    unfold tInterchange
    strings
  | runit =>
    simp only [coh_runit, m_pair, m_one]
    unfold tInterchange
    strings

private abbrev u (s : Ctx Unit) (C : Ac.{0}) [Tensor C] := s.shape.unit C

private theorem u_pair (s t : Ctx Unit) :
    u (s.pair t) C = (tLUnit _).symm ≫ᵢₐ u s C ⊗ᵢₐ u t C := rfl

private theorem u_one : u .one C = .refl _ := rfl

private theorem u_coh (e : s.Iso t) :
    u s C ≫ᵢₐ e.coh (fun _ => tUnit C) = u t C := by
  induction e using Ctx.Iso.induction with
  | refl => rw [coh_refl, IsoA.trans_refl]
  | trans _ _ p q => rw [coh_trans, ← IsoA.trans_assoc, p, q]
  | symm _ p =>
    rw [coh_symm, ← p, IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.trans_refl]
  | pair _ _ p q =>
    rw [coh_pair, u_pair, u_pair, IsoA.trans_assoc, ← IsoA.tensor_trans, p, q]
  | assoc =>
    simp only [coh_assoc, u_pair]
    strings
  | braid =>
    simp only [coh_braid, u_pair]
    strings
  | lunit =>
    simp only [coh_lunit, u_pair, u_one]
    strings
  | runit =>
    simp only [coh_runit, u_pair, u_one]
    strings

theorem StructuralIso.coh {α : Type*} {v w : Ctx α}
    (e : v.Iso w) (L : α → C) : StructuralIso (e.coh L) := by
  induction e using Ctx.Iso.induction with
  | refl => rw [coh_refl]; exact .refl _
  | trans _ _ p q => rw [coh_trans]; exact p.trans q
  | symm _ p => rw [coh_symm]; exact p.symm
  | pair _ _ p q => rw [coh_pair]; exact p.tensor q
  | assoc => rw [coh_assoc]; exact .assoc ..
  | braid => rw [coh_braid]; exact .braid ..
  | lunit => rw [coh_lunit]; exact .lunit ..
  | runit => rw [coh_runit]; exact .runit ..

end

variable {s t : Shape}

namespace Ports

/-- Regard a permutation as a context isomorphism with constant labels. -/
abbrev contextPermutation (e : s.pos ≃ t.pos) :
    Ctx.Iso ⟨s, fun _ => ()⟩ ⟨t, fun _ => ()⟩ := ⟨e, fun _ => rfl⟩

/-- Permute a batch, on each wire. -/
def permute (A : Ports C) (e : s.pos ≃ t.pos) :
    IsoA (A.pow s).obj (A.pow t).obj :=
  A.batch s ≫ᵢₐ (contextPermutation e).coh (fun _ => A.obj) ≫ᵢₐ (A.batch t).symm

theorem permute_one (e : s.pos ≃ t.pos) :
    permute (one : Ports C) e = .refl _ := by
  rw [permute, ← IsoA.trans_assoc,
    show batch (one : Ports C) s ≫ᵢₐ _ = one.batch t from u_coh (contextPermutation e),
    IsoA.self_trans_symm]

theorem permute_pair (A B : Ports C) (e : s.pos ≃ t.pos) :
    (A ⊗ₚ B).permute e = A.permute e ⊗ᵢₐ B.permute e := by
  have h := m_coh (contextPermutation e) A.obj B.obj
  rw [permute, batch_pair, batch_pair, IsoA.trans_assoc]
  apply IsoA.ext
  rw [permute, permute, IsoA.tensor_trans, IsoA.tensor_trans]
  simp only [IsoA.trans_hom, IsoA.symm_hom, IsoA.trans_inv]
  rw [raₐ% (show _ ≫ₐ _ = _ ≫ₐ _ from congrArg IsoA.hom h), IsoA.hom_inv_seq]
  rfl

theorem permute_structural (A : Ports C) (e : s.pos ≃ t.pos) :
    StructuralIso (A.permute e) :=
  (A.structuralIso_batch s).trans
    ((StructuralIso.coh ..).trans (A.structuralIso_batch t).symm)

theorem fuses_permute (A : Ports C) (e : s.pos ≃ t.pos) :
    Fuses (A.pow s) (A.pow t) (A.permute e) := by
  induction A using induction with
  | one => exact .instant (t := 0) (c := 0) .one .one (permute_structural .one e)
  | leaf X r c => exact .instant .leaf .leaf (permute_structural (.leaf X r c) e)
  | pair _ _ p q =>
    rw [permute_pair]
    exact p.tensor q

end Ports

theorem batch_permute (A B : Ports C) (e : s.pos ≃ t.pos)
    (f : t.pos → Mor A.obj B.obj) :
    batch A B s (fun i => f (e i)) ≫ₐ (B.permute e).hom =
      (A.permute e).hom ≫ₐ batch A B t f := by
  simp only [batch, Ports.permute, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc,
    IsoA.inv_hom_seq]
  rw [raₐ% (Ports.contextPermutation e).coh_nat_pos (L := fun _ => A.obj)
    (M := fun _ => B.obj) (fun i => f (e i)) f (fun _ => HEq.rfl)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
