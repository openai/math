module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Reversal

/-! Reversal on points is a tune. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)


open Sites Retune

abbrev SameTune (neg : Bool) :=
  @Tune k k _ _ P Q (Retag.refl k) neg

def reverseTune : SameTune P P.reverse true :=
  @Tune.mk k k _ _ P P.reverse _ _
    (fun _ => .refl _ _) (fun _ => (neg_neg _).symm) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a => ⟨a,fun _ => .rfl⟩) (fun a => ⟨a,fun _ => .rfl⟩) (fun _ => .rfl)

def reverseTune' : SameTune P.reverse P true :=
  @Tune.mk k k _ _ P.reverse P _ _
    (fun _ => .refl _ _) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a => ⟨a,fun _ => .rfl⟩) (fun a => ⟨a,fun _ => .rfl⟩) (fun _ => .rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
