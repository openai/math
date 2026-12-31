module

public import OAI.NumberTheory.Langlands.TailTensorBasic
public import OAI.NumberTheory.Langlands.FB.FBIso
import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.FB.Prefix

/-!
# Tensor product of formal bundles

Defined window by window, including the constraints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

namespace FB

@[instance_reducible] def tensor (A B : FB C) : FB C :=
  Tower.toFB {
    obj d := win d A ⊗ₒ win d B
    down h := down A h ⊗ₐ down B h
    trans h k := by rw [← tMap_seq, down_trans, down_trans]
    epic h := ((tailProj_down A h).tensor (tailProj_down B h)).epic
    exact h := ((tailProj_down A h).tensor (tailProj_down B h)).exact
    prefix_exists := by
      exact prefix_exists_linear _ _
        (fun h => ((tailProj_down A h).tensor (tailProj_down B h)).epic)
        (fun h => ((tailProj_down A h).tensor (tailProj_down B h)).exact)
        _ (len_win_tensor_win A B)
  }

variable {A A' B B' : FB C}

@[instance_reducible] def tensorMap (f : Mor A A') (g : Mor B B') :
    Mor (tensor A B) (tensor A' B') :=
  mkMor (fun d => (win d).map f ⊗ₐ (win d).map g) (by
    intro d e h
    change (_ ⊗ₐ _) ≫ₐ _ = _ ≫ₐ (_ ⊗ₐ _)
    rw [← tMap_seq, down_nat, down_nat, tMap_seq])

instance : SemTensor (FB C) where
  tObj := tensor
  tMap := tensorMap
  tMap_aid X Y := ext fun d => tMap_aid (win d X) (win d Y)
  tMap_seq f f' g g' := ext fun d =>
    tMap_seq ((win d).map f) ((win d).map f') ((win d).map g) ((win d).map g')
  add_tMap f f' g := ext fun d =>
    add_tMap ((win d).map f) ((win d).map f') ((win d).map g)
  tMap_add f g g' := ext fun d =>
    tMap_add ((win d).map f) ((win d).map g) ((win d).map g')
  tAssoc X Y Z := mkIso (fun d => tAssoc (win d X) (win d Y) (win d Z))
    (fun h => tAssoc_nat (down X h) (down Y h) (down Z h))
  tBraid X Y := mkIso (fun d => tBraid (win d X) (win d Y))
    (fun h => tBraid_nat (down X h) (down Y h))
  tAssoc_nat f g h := ext fun d =>
    tAssoc_nat ((win d).map f) ((win d).map g) ((win d).map h)
  tBraid_nat f g := ext fun d => tBraid_nat ((win d).map f) ((win d).map g)
  tPentagon W X Y Z := ext fun d => tPentagon (win d W) (win d X) (win d Y) (win d Z)
  tSymmetry X Y := ext fun d => tSymmetry (win d X) (win d Y)
  tHexagon X Y Z := ext fun d => tHexagon (win d X) (win d Y) (win d Z)

/-- Inverse right unit constraint. -/
def rUnit (A : FB C) : IsoA A (A ⊗ₒ winUnit C) :=
  mkIso (fun d => ((tailProj_winTail d _).isIso (killed_win d A)).iso) (by
    intro d e h
    change _ ≫ₐ winTail d (win d A) =
      winTail e (win e A) ≫ₐ (down A h ⊗ₐ down (winUnit C) h)
    rw [← wl_seq_wr, ← Mor.seq_assoc, winTail_down, winTail_nat])

def lUnit (A : FB C) : IsoA A (winUnit C ⊗ₒ A) :=
  (rUnit A).trans (tBraid A _)

theorem rUnit_nat (f : Mor A A') :
    f ≫ₐ (rUnit A').hom = (rUnit A).hom ≫ₐ f ▷ₐ winUnit C :=
  ext fun d => winTail_nat d ((win d).map f)

theorem lUnit_nat (f : Mor A A') :
    f ≫ₐ (lUnit A').hom = (lUnit A).hom ≫ₐ winUnit C ◁ₐ f := by
  rw [lUnit, lUnit, IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, rUnit_nat,
    Mor.seq_assoc, tBraid_nat, Mor.seq_assoc]

theorem triangle (A B : FB C) :
    (tAssoc A (winUnit C) B).hom ≫ₐ A ◁ₐ (lUnit B).inv =
      (rUnit A).inv ▷ₐ B := by
  have h : (rUnit A).hom ▷ₐ B ≫ₐ (tAssoc A (winUnit C) B).hom =
      A ◁ₐ (lUnit B).hom :=
    ext fun d => winTail_triangle d (win d A) (win d B)
  have hi : ((rUnit A).hom ▷ₐ B).IsIso := (tRight B).map_isIso (rUnit A).hom_isIso
  apply hi.cancel_left.mp
  rw [← Mor.seq_assoc, h, ← wl_seq, ← wr_seq]
  simp

instance : Tensor (FB C) where
  tUnit := winUnit C
  tLUnit A := (lUnit A).symm
  tRUnit A := (rUnit A).symm
  tLUnit_nat {A B} f := by
    apply (lUnit A).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← lUnit_nat]
    simp
  tRUnit_nat {A B} f := by
    apply (rUnit A).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← rUnit_nat]
    simp
  tTriangle := triangle

theorem win_tensor (d : ℝ) (A B : FB C) :
    win d (A ⊗ₒ B) = win d A ⊗ₒ win d B := rfl

theorem win_tensor_map (d : ℝ) (f : Mor A A') (g : Mor B B') :
    (win d).map (f ⊗ₐ g) = (win d).map f ⊗ₐ (win d).map g := rfl

theorem win_tRUnit_inv (d : ℝ) (A : FB C) :
    (win d).map (tRUnit A).inv = winTail d (win d A) := rfl

theorem win_tLUnit_inv (d : ℝ) (A : FB C) :
    (win d).map (tLUnit A).inv =
      winTail d (win d A) ≫ₐ (tBraid (win d A) _).hom := rfl

theorem tau_tensor (d : ℝ) (A B : FB C) :
    tau d (A ⊗ₒ B) = A ◁ₐ tau d B :=
  ext fun t => TailTensor.tau_tensor d (win t A) (win t B)

theorem tau_tensor_right (d : ℝ) (A B : FB C) :
    tau d (A ⊗ₒ B) = tau d A ▷ₐ B :=
  ext fun t => Langlands.tau_tensor_right d (win t A) (win t B)

end FB
end OAI.NumberTheory.Langlands
