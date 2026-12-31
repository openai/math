module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots
public import OAI.NumberTheory.Langlands.Recording.Record
public import OAI.NumberTheory.Langlands.TensorFold

/-!
For the B calibration pass: the B grading
uses passive slots; hence A sector presentation after each grade is
by the original A matching, changing only the passive tail.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section
open scoped Ac


open Var Recording

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {w : Ctx Noise}
variable {σ σ' : Type} {X : σ → C}

/-- Associating a passive amplifier. -/
def ampRoom (S : Stage M N C) (w : Ctx Noise) (E F : N) :
    IsoA (S.room w E ⊗ₒ S.amp F) (S.room w (E ⊗ₒ F)) :=
  (tAssoc ..).trans <| (IsoA.refl _).tensor (S.amp.mul E F)

namespace Roots

open CategoryTheory.Langlands

/-- Amplify each sector by its own passive factor, expressed up to iso. -/
def boost (r : Roots S w X) (i : σ' → σ) (B : σ' → N) {Y : σ' → C}
    (e : ∀ j, IsoA (Y j) (S.amp (B j))) :
    Roots S w (fun j => X (i j) ⊗ₒ Y j) where
  tail j := r.tail (i j) ⊗ₒ B j
  mat j := r.mat (i j)
  enter j := r.enter (i j) ⊗ₐ (e j).hom ≫ₐ (ampRoom ..).hom

/-- Lens folding all slots in the amplifier. -/
def foldAll {I : Type} [Finite I] (S : Stage M N C) (B : I → N) :
    IsoA (tAll fun j => S.amp (B j)) (S.amp (tAll B)) :=
  S.amp.fold _ (B ∘ tAll.index I)

variable {I L R : Type} [Finite I] {A : Room I N}

/-- New roster after grading on passive factors. -/
def after (r : Roots S w X) (p : σ → Equiv.Perm I) (P : A.PairLayers L)
    (l : Record.Label σ I L R) (z : R) :
    Roots S w (Record.out X p (A.viaPairs P S.amp) l z) :=
  r.boost (fun a : Record.Fiber l z => a.1.1)
    (fun a => tAll fun i => (P i (p a.1.1 i)).obj (a.1.2 i))
    (fun _ => foldAll S _)

end Roots

end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
