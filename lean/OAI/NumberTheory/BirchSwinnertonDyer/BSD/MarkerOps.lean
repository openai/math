module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cov
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-! # Marker bit gates

`D.mark Z α` is the marker (extra neutral factor Z, and marker bits α).
Spectator `D.obj β`. Often β is y-data times a digit.
`op` runs a joint recoding as a gate.
`attachScore` and `attachSimple` extend a score
on the joint bits to the marker + spectator; they transport
readings by the pair/equivariance axioms. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.P2.H

variable {A : Arith.{u}}

open scoped Score SimpleScore

open BSD.Obs

variable (D : BitDeck A) (Z : A.C)
variable {α β : Type} [BitSpace α] [BitSpace β]

namespace BitDeck

abbrev mark (α : Type) [BitSpace α] : A.C := Z ⊗ D.obj α

@[simp] theorem mass_mark (α : Type) [BitSpace α] :
    mass (D.mark Z α) = mass Z := by rw [mark, mass_tensor]; simp

def attach (α β : Type) [BitSpace α] [BitSpace β] :
    D.mark Z (α × β) ≅ D.mark Z α ⊗ D.obj β :=
  (Z ◁ᵢ (D.pair α β).symm) ≪≫ (α_ Z (D.obj α) (D.obj β)).symm

def op (e : Equiv.Perm (α × β)) : Gate (D.mark Z α) (D.obj β) :=
  (D.attach Z α β).symm ≪≫ (Z ◁ᵢ D.move e) ≪≫ D.attach Z α β

def attachScore (f : Score (Cut (D.obj (α × β)))) :
    Score (Cut (D.mark Z α ⊗ D.obj β)) :=
  D.attach Z α β ▶ₛ f.rightCy Z

def attachSimple (f : SimpleScore (Cut (D.obj (α × β)))) :
    SimpleScore (Cut (D.mark Z α ⊗ D.obj β)) :=
  D.attach Z α β ▶ₐ f.cylR Z

@[simp] theorem op_refl (α β : Type) [BitSpace α] [BitSpace β] :
    D.op Z (Equiv.refl (α × β)) = Iso.refl _ := by
  ext; simp [op]

theorem op_trans (e d : Equiv.Perm (α × β)) :
    D.op Z (e.trans d) = D.op Z e ≪≫ D.op Z d := by
  ext; simp [op, D.move_trans]

@[simp] theorem op_symm (e : Equiv.Perm (α × β)) :
    D.op Z e.symm = (D.op Z e).symm := by
  ext; simp [op]

theorem op_prod (e : Equiv.Perm α) (d : Equiv.Perm β) :
    D.op Z (e.prodCongr d) = (Z ◁ᵢ D.move e) ⊗ᵢ D.move d := by
  have h : D.move (e.prodCongr d) =
      (D.pair α β).symm ≪≫ (D.move e ⊗ᵢ D.move d) ≪≫ D.pair α β := by
    rw [← D.pair_nat]; simp
  rw [op, h]
  ext
  simp [attach, mark]
  monoidal

theorem op_spectator (α : Type) [BitSpace α] (e : Equiv.Perm β) :
    D.op Z ((Equiv.refl α).prodCongr e) =
      Gate.spectator (D.mark Z α) (D.move e) := by
  rw [op_prod]; ext; simp [mark, Gate.spectator]

section
open Score
variable (f g : Score (Cut (D.obj (α × β))))

@[simp] theorem attachScore_add :
    D.attachScore Z (f + g) = D.attachScore Z f + D.attachScore Z g := by
  simp [attachScore]

@[simp] theorem attachScore_scale (a : ℝ) :
    D.attachScore Z (f.scale a) = (D.attachScore Z f).scale a := by
  simp [attachScore]

@[simp] theorem attachScore_shift (a : ℝ) :
    D.attachScore Z (f.shift a) = (D.attachScore Z f).shift a := rfl

@[simp] theorem attachScore_const (a : ℝ) :
    D.attachScore Z (const a : Score (Cut (D.obj (α × β)))) = const a := by
  simp [attachScore]

@[simp] theorem attachScore_inf :
    D.attachScore Z (f ⊓ g) = D.attachScore Z f ⊓ D.attachScore Z g := by
  simp [attachScore]

@[simp] theorem attachScore_sup :
    D.attachScore Z (f ⊔ g) = D.attachScore Z f ⊔ D.attachScore Z g := by
  simp [attachScore]

theorem d₁_attachScore :
    (D.attachScore Z f).d₁ (D.attachScore Z g) = mass Z * f.d₁ g := by
  simp [attachScore, d₁_rightCy]

theorem trace_attachScore :
    (D.attachScore Z f).trace = mass Z * f.trace := by
  simp [attachScore, trace_rightCy]
end

section
open SimpleScore
variable (f g : SimpleScore (Cut (D.obj (α × β))))

@[simp] theorem attachSimple_add :
    D.attachSimple Z (f + g) = D.attachSimple Z f + D.attachSimple Z g := by
  simp [attachSimple]

@[simp] theorem attachSimple_scale (a : ℝ) :
    D.attachSimple Z (f.scale a) = (D.attachSimple Z f).scale a := by
  simp [attachSimple]

@[simp] theorem attachSimple_shift (a : ℝ) :
    D.attachSimple Z (f.shift a) = (D.attachSimple Z f).shift a := rfl

@[simp] theorem attachSimple_const (a : ℝ) :
    D.attachSimple Z (const a : SimpleScore (Cut (D.obj (α × β)))) = const a := by
  simp [attachSimple]

@[simp] theorem attachSimple_inf :
    D.attachSimple Z (f ⊓ g) = D.attachSimple Z f ⊓ D.attachSimple Z g := by
  simp [attachSimple]

@[simp] theorem attachSimple_sup :
    D.attachSimple Z (f ⊔ g) = D.attachSimple Z f ⊔ D.attachSimple Z g := by
  simp [attachSimple]

theorem d₁_attachSimple :
    (D.attachSimple Z f).d₁ (D.attachSimple Z g) = mass Z * f.d₁ g := by
  simp [attachSimple, d₁_cylR]

theorem trace_attachSimple :
    (D.attachSimple Z f).trace = mass Z * f.trace := by
  simp [attachSimple, trace_cylR]
end

@[simp] theorem toScore_attachSimple (f : SimpleScore (Cut (D.obj (α × β)))) :
    (D.attachSimple Z f).toScore = D.attachScore Z f.toScore := rfl

section
open Score
variable (f g : Score (Cut (D.obj (α × β))))

theorem d₂_attachScore :
    (D.attachScore Z f).d₂ (D.attachScore Z g) = √(mass Z) * f.d₂ g := by
  simp [attachScore, d₂_rightCy]

@[simp] theorem round_attachScore (a b ε : ℝ) :
    (D.attachScore Z f).round a b ε = D.attachSimple Z (f.round a b ε) := by
  simp [attachScore, attachSimple]

theorem op_attachScore (e : Equiv.Perm (α × β)) :
    D.op Z e ▶ₛ D.attachScore Z f = D.attachScore Z (D.move e ▶ₛ f) := by
  rw [op, attachScore, slideIso_trans, slideIso_symm_slideIso, slideIso_trans,
    ← zero_boxtimes, slideIso_whiskerLeft, zero_boxtimes]
  rfl

theorem attachScore_pair (x : Score (Cut (D.obj α))) (y : Score (Cut (D.obj β))) :
    D.attachScore Z (D.pair α β ▶ₛ (x ⊠ₛ y)) = x.rightCy Z ⊠ₛ y := by
  rw [attachScore, attach, slideIso_trans, ← zero_boxtimes, slideIso_whiskerLeft,
    slideIso_symm_slideIso, slideIso_associator_symm, zero_boxtimes]

theorem attachScore_left (x : Score (Cut (D.obj α))) (β : Type) [BitSpace β] :
    D.attachScore Z (D.pair α β ▶ₛ x.leftCy (D.obj β)) =
      (x.rightCy Z).leftCy (D.obj β) := by
  rw [← boxtimes_zero, attachScore_pair, boxtimes_zero]

theorem attachScore_right (α : Type) [BitSpace α] (y : Score (Cut (D.obj β))) :
    D.attachScore Z (D.pair α β ▶ₛ y.rightCy (D.obj α)) =
      y.rightCy (D.mark Z α) := by
  rw [← zero_boxtimes, attachScore_pair, rightCy_zero, zero_boxtimes]
end

theorem op_attachSimple (e : Equiv.Perm (α × β))
    (f : SimpleScore (Cut (D.obj (α × β)))) :
    D.op Z e ▶ₐ D.attachSimple Z f = D.attachSimple Z (D.move e ▶ₐ f) :=
  SimpleScore.toScore_injective (D.op_attachScore Z f.toScore e)

theorem attachSimple_pair (x : SimpleScore (Cut (D.obj α)))
    (y : SimpleScore (Cut (D.obj β))) :
    D.attachSimple Z (D.pair α β ▶ₐ (x ⊠ₐ y)) = x.cylR Z ⊠ₐ y := by
  apply SimpleScore.toScore_injective
  simp [attachScore_pair]

theorem attachSimple_left (x : SimpleScore (Cut (D.obj α))) (β : Type) [BitSpace β] :
    D.attachSimple Z (D.pair α β ▶ₐ x.cylL (D.obj β)) =
      (x.cylR Z).cylL (D.obj β) :=
  SimpleScore.toScore_injective (D.attachScore_left Z x.toScore β)

theorem attachSimple_right (α : Type) [BitSpace α] (y : SimpleScore (Cut (D.obj β))) :
    D.attachSimple Z (D.pair α β ▶ₐ y.cylR (D.obj α)) =
      y.cylR (D.mark Z α) :=
  SimpleScore.toScore_injective (D.attachScore_right Z α y.toScore)

theorem op_attach_read (e : Equiv.Perm (α × β)) (o : Obs (α × β)) :
    D.op Z e ▶ₛ D.attachScore Z (D.read o) =
      D.attachScore Z (D.read (o.comap e.symm)) := by
  rw [op_attachScore, D.move_read]

variable {γ : Type}

theorem op_attach_peek (e : Equiv.Perm (α × β)) (f : α × β → γ) :
    D.op Z e ▶ₛ D.attachScore Z (D.peek f) =
      D.attachScore Z (D.peek (fun x => f (e.symm x))) := by
  rw [op_attachScore, D.peek_equiv e.symm]
  rfl

theorem attach_peek_fst (β : Type) [BitSpace β] {f : α → γ} (hf : Slice f) :
    D.attachScore Z (D.peek (fun x : α × β => f x.1)) =
      ((D.peek f).rightCy Z).leftCy (D.obj β) := by
  rw [D.peek_fst _ hf, attachScore_left]

theorem attach_peek_snd (α : Type) [BitSpace α] {f : β → γ} (hf : Slice f) :
    D.attachScore Z (D.peek (fun x : α × β => f x.2)) =
      (D.peek f).rightCy (D.mark Z α) := by
  rw [D.peek_snd _ hf, attachScore_right]

theorem op_peek_left (e : Equiv.Perm (α × β)) {f : α → γ} (hf : Slice f) :
    D.op Z e ▶ₛ ((D.peek f).rightCy Z).leftCy (D.obj β) =
      D.attachScore Z (D.peek (fun x => f (e.symm x).1)) := by
  rw [← D.attach_peek_fst Z β hf, op_attach_peek]

theorem op_peek_right (e : Equiv.Perm (α × β)) {f : β → γ} (hf : Slice f) :
    D.op Z e ▶ₛ (D.peek f).rightCy (D.mark Z α) =
      D.attachScore Z (D.peek (fun x => f (e.symm x).2)) := by
  rw [← D.attach_peek_snd Z α hf, op_attach_peek]

end BitDeck
end BSD.P2.H

namespace BSD.FullSha

section

variable {α Y : Type} [AddCommGroup Y] (δ : Type)

def shiftPerm (f : α → Y) : (α × Y × δ) ≃ (α × Y × δ) where
  toFun x := (x.1, x.2.1 + f x.1, x.2.2)
  invFun x := (x.1, x.2.1 - f x.1, x.2.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem shiftPerm_apply (f : α → Y) (x : α × Y × δ) :
    shiftPerm δ f x = (x.1, x.2.1 + f x.1, x.2.2) := rfl

@[simp] theorem shiftPerm_symm_apply (f : α → Y) (x : α × Y × δ) :
    (shiftPerm δ f).symm x = (x.1, x.2.1 - f x.1, x.2.2) := rfl

@[simp] theorem shiftPerm_zero : shiftPerm δ (0 : α → Y) = Equiv.refl _ := by
  ext <;> simp

theorem shiftPerm_add (f g : α → Y) :
    shiftPerm δ (f + g) = (shiftPerm δ f).trans (shiftPerm δ g) := by
  ext <;> simp [add_assoc]

@[simp] theorem shiftPerm_neg (f : α → Y) :
    shiftPerm δ (-f) = (shiftPerm δ f).symm := by
  ext <;> simp [sub_eq_add_neg]

end

end BSD.FullSha

namespace BSD.P2.H.BitDeck

open BSD.Obs
open scoped Score

variable {A : Arith.{u}} (D : BitDeck A) (Z : A.C)
variable {α Y γ : Type} [BitSpace α] [AddCommGroup Y] [BitSpace Y]
variable (δ : Type) [BitSpace δ]

def shift (f : α → Y) : Gate (D.mark Z α) (D.obj (Y × δ)) :=
  D.op Z (shiftPerm δ f)

@[simp] theorem shift_zero :
    D.shift Z δ (0 : α → Y) = Iso.refl _ := by rw [shift, shiftPerm_zero, op_refl]

theorem shift_add (f g : α → Y) :
    D.shift Z δ (f + g) = D.shift Z δ f ≪≫ D.shift Z δ g := by
  rw [shift, shiftPerm_add, op_trans]; rfl

@[simp] theorem shift_neg (f : α → Y) :
    D.shift Z δ (-f) = (D.shift Z δ f).symm := by
  rw [shift, shiftPerm_neg, op_symm]; rfl

theorem shift_peek_left (f : α → Y) {g : α → γ} (hg : Slice g) :
    D.shift Z δ f ▶ₛ ((D.peek g).rightCy Z).leftCy (D.obj (Y × δ)) =
      ((D.peek g).rightCy Z).leftCy (D.obj (Y × δ)) := by
  rw [shift, D.op_peek_left Z _ hg]
  exact D.attach_peek_fst Z _ hg

theorem shift_peek_right (f : α → Y) {g : Y × δ → γ} (hg : Slice g) :
    D.shift Z δ f ▶ₛ (D.peek g).rightCy (D.mark Z α) =
      D.attachScore Z (D.peek (fun x => g (x.2.1 - f x.1, x.2.2))) :=
  D.op_peek_right Z _ hg

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
