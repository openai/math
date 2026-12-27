module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Free
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic

/-!
# Graph spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open Sing Function Module
open Common TruncPath

variable {K : Type} [Field K]

/-- The graph-space assumptions we use. -/
structure Rose (X : Type) [TopologicalSpace X] : Prop where
  metrizable : TopologicalSpace.MetrizableSpace X
  bouquet : IsBouquet X
  connected : PathConnectedSpace X

variable {X : Type} [TopologicalSpace X] {x : X}
variable {M : Type} [AddCommGroup M]

/-- Loop evaluation in travel order. -/
def loopChar (x : X) (a : Betti X M) : Loop x →* Multiplicative M where
  toFun g := .ofAdd (evalLoop g.arc a)
  map_one' := congrArg Multiplicative.ofAdd (evalLoop_refl ..)
  map_mul' _ _ := congrArg Multiplicative.ofAdd (evalLoop_trans ..)

lemma exists_loopChar [PathConnectedSpace X] (u : Loop x →* Multiplicative M) :
    ∃ a, (Betti X M).Deg 1 a ∧ loopChar x a = u := by
  let v : FundamentalGroup X x →* Multiplicative M :=
    ⟨⟨fun g => u (Loop.arc.symm g), map_one u⟩, fun g h =>
      (map_mul u (Loop.arc.symm h) (Loop.arc.symm g)).trans (mul_comm ..)⟩
  obtain ⟨a,d,e⟩ := (existsUnique_loopHom v).exists
  exact ⟨a,d,MonoidHom.ext fun g => DFunLike.congr_fun e g.arc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
