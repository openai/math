module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Cert.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Window

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Rectangular window law for box presentations
-/

namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {G : Layout I P S r}

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep.Cert

variable (c : ρ.Cert L M)

variable (S) [Controls S] [Controls P] [ControlsMass P]
variable [IsOrderedAddMonoid S] [Nulls S] [ControlsFlip S]
variable {J : Type} [Finite J]

lemma rawRect (k : J ↪ I) :
    Rect.rawRect (c.rectangular S).toScalarCore k = net ρ.rect k := rfl

lemma vpRect (b : Budget ι) (k : ι → J ↪ I) :
    Rect.vpRect (c.rectangular S).toScalarCore b k =
      c.win b (fun _ => Set.Subset.rfl) := rfl

lemma law [ControlsLattice P] :
    Rect.RectLaw (c.rectangular S).toScalarCore :=
  fun b k => c.win_law b (k := k) (fun _ => Set.Subset.rfl)

end Rep.Cert
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
