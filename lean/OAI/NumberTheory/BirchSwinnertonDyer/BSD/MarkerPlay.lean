module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cassette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Palette

/-! # Play the marker label

`label` is dab applied to a cassette tag reading.
`bump` adjusts b by minus an independent digit; preserves `label` for seed 0.
`spin` shifts auxiliary spectator y by ticks of that independent digit.
`bump_shift` is the basic commutator identity. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Cassette

variable {A : Arith.{u}}

open scoped Score SimpleScore

open Obs
variable {k : Knob} {s : Stage k} {Γ : Type}
variable [AddCommGroup Γ]
variable (q : (Fin s.m → ℤ) →+ Γ) (e : Fin s.m → ℤ)

theorem slice_rootTag : Slice (rootTag q) := by
  refine ⟨Fin s.m → ZMod s.W, inferInstance, {
    toFun := fun a => (rootTag q a, a.1)
    invFun := fun w => (w.2, -q (address w.2) + w.1)
    left_inv := by intro; simp [rootTag]
    right_inv := by intro; simp [rootTag]
  }, fun _ => rfl⟩

theorem slice_tagPair : Slice fun a => (tag q e a, a.2) := by
  refine ⟨Fin s.m → ZMod s.W, inferInstance, {
    toFun := fun a => ((tag q e a, a.2), a.1.1)
    invFun := fun w => ((w.2, -q (address w.2) + (w.1.1 - w.1.2.val • q e)), w.1.2)
    left_inv := by intro; simp [tag_expand]
    right_inv := by intro; simp [tag_expand]
  }, fun _ => rfl⟩

theorem slice_tag : Slice (tag q e) := (Slice.fst ..).comp (slice_tagPair q e)

end BSD.FullSha.Cassette

namespace BSD.P2.H.BitDeck

open Obs Cassette
open scoped SimpleScore

variable {A : Arith.{u}} (D : BitDeck A) (Z : A.C)
variable {k : Knob} {s : Stage k} {Γ Y : Type} [BitSpace Γ] [BitSpace Y]

def bump (s : Stage k) (Γ Y : Type) [BitSpace Γ] [BitSpace Y] :
    Gate (D.mark Z (Cassette s Γ)) (D.obj (Y × ZMod s.r)) :=
  D.op Z (bumpPerm s Γ Y)

def spin (s : Stage k) [AddCommGroup Y] (tick : ZMod s.r →+ Y) :
    D.obj (Y × ZMod s.r) ≅ D.obj (Y × ZMod s.r) :=
  D.move (spinPerm s tick)

section
variable [AddCommGroup Γ]
variable (q : (Fin s.m → ℤ) →+ Γ) (e : Fin s.m → ℤ)

def label : SimpleScore (Cut (D.mark Z (Cassette s Γ))) :=
  D.dab Z s (tag q e)

theorem label_eq : D.label Z q e = D.dab Z s (tag q e) := rfl

theorem trace_label (hm : mass Z = 1) : (D.label Z q e).trace = -3*s.tint :=
  D.trace_dab Z s hm _

theorem clear_label [Neutral Z] : (D.label Z q e).Clear :=
  D.clear_dab Z s (tag q e)

theorem label_lower : SimpleScore.const (-s.qWidth) ≤ D.label Z q e :=
  D.dab_lower Z s _

theorem label_upper : D.label Z q e ≤ SimpleScore.const (-s.tint) :=
  D.dab_upper Z s _

theorem shift_fixes_label [AddCommGroup Y] (δ : Type) [BitSpace δ]
    (g : Cassette s Γ → Y) :
    (D.shift Z δ g).Fixes (D.label Z q e) :=
  D.shift_fixes_dab Z s δ g (slice_tag q e)

theorem bump_fixes_label (Y : Type) [BitSpace Y] :
    (D.bump Z s Γ Y).Fixes (D.label Z q 0) :=
  D.op_fixes_dab Z s (bumpPerm s Γ Y) (slice_tag q 0) (by intro; simp)

end

variable [AddCommGroup Y] (tick : ZMod s.r →+ Y)
variable (side : Bool) (f : Cassette s Γ → Y)
variable (hf : ∀ a b c, f (a, b+c) = f (a,b) + if side then tick c else 0)
include hf

omit [BitSpace Γ] [BitSpace Y] in
private theorem bump_shift_perm :
    (shiftPerm (ZMod s.r) f).trans (bumpPerm s Γ Y) =
      (bumpPerm s Γ Y).trans
        (((Equiv.refl _).prodCongr (if side then spinPerm s tick else .refl _)).trans
          (shiftPerm (ZMod s.r) f)) := by
  apply Equiv.ext
  rintro ⟨⟨a, b⟩, y, c⟩
  have h := hf a (b-c) c
  rw [sub_add_cancel] at h
  cases side <;> simp [h, show y + (f (a,b-c) + tick c) =
    y + tick c + f (a,b-c) by abel]

theorem bump_shift :
    D.shift Z (ZMod s.r) f ≪≫ D.bump Z s Γ Y =
      D.bump Z s Γ Y ≪≫ Gate.spectator _
        (if side then D.spin s tick else .refl _) ≪≫ D.shift Z (ZMod s.r) f := by
  rw [shift, bump, ← op_trans, bump_shift_perm tick side f hf, op_trans, op_trans, op_spectator]
  split
  · rfl
  · rw [D.move_refl]

/-- Commutator applied to an independent trial W on the spectator.
The input stability condition is that its cylinder is invariant
under the bump. -/
theorem bump_shift_score (W : SimpleScore (Cut (D.obj (Y × ZMod s.r))))
    (hW : D.bump Z s Γ Y ▶ₐ W.cylR (D.mark Z (Cassette s Γ)) =
      W.cylR (D.mark Z (Cassette s Γ))) :
    D.bump Z s Γ Y ▶ₐ D.shift Z (ZMod s.r) f ▶ₐ
        W.cylR (D.mark Z (Cassette s Γ)) =
      D.shift Z (ZMod s.r) f ▶ₐ
        ((if side then D.spin s tick else .refl _) ▶ₐ W).cylR
          (D.mark Z (Cassette s Γ)) := by
  rw [← SimpleScore.slideIso_trans, D.bump_shift Z tick side f hf,
    SimpleScore.slideIso_trans, hW, SimpleScore.slideIso_trans,
    ← SimpleScore.zero_tensor, Gate.slide_spectator, SimpleScore.zero_tensor]

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
