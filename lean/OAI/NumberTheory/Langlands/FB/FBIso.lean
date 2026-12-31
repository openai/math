module

public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Construct formal isomorphisms windowwise
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FB

open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {A B : FB C}

def mkIso (i : ∀ d, IsoA (win d A) (win d B))
    (nat : ∀ {d e} (h : d ≤ e), down A h ≫ₐ (i d).hom = (i e).hom ≫ₐ down B h) :
    IsoA A B where
  hom := mkMor (fun d => (i d).hom) nat
  inv := mkMor (fun d => (i d).inv) (by
    intro d e h
    apply (i e).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← Mor.seq_assoc, ← nat]
    simp)
  hom_inv := ext fun d => (i d).hom_inv
  inv_hom := ext fun d => (i d).inv_hom

@[simp] theorem win_mkIso_hom (i : ∀ d, IsoA (win d A) (win d B)) (nat) (d : ℝ) :
    (win d).map (mkIso i nat).hom = (i d).hom := rfl

@[simp] theorem win_mkIso_inv (i : ∀ d, IsoA (win d A) (win d B)) (nat) (d : ℝ) :
    (win d).map (mkIso i nat).inv = (i d).inv := rfl

end OAI.NumberTheory.Langlands.FB
