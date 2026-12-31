module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recore

/-!
# Recore annual forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open Place

namespace Rise

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type}
variable {m : Actual B p} {t : Timbral m}

variable (x : Rise l y I) (v : t.Valid) {k : Cabin} (ρ : k.Reindex x.cabin)
variable (r : x.Forms t)

abbrev paint : (x.recore k).Forms t := fun i => t.recore v (x.host i) ρ (r i)

lemma paint_id : x.paint v (.id _) r = r :=
  funext fun _ => t.recore_id ..

lemma paint_comp {k' : Cabin} (σ : k'.Reindex k) :
    x.paint v (ρ.comp σ) r = (x.recore k).paint v σ (x.paint v ρ r) :=
  funext fun _ => t.recore_comp ..

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
