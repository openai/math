module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Setup
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameOps
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSAGp

/-!
# Weil comparison, compact supports
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

namespace OAI.NumberTheory.Transcendence.AGp

variable {p : ℕ} [Fact p.Prime] (A : AGp (Sp (G p)))

attribute [local irreducible] Frame.Good Cx.fiber.map Cx.Hom.comp CxSh.sectionCx CxSh.Arrow.rg

theorem compact_good [HS.{0}] : A.compactFrame.Good :=
  let HU := A.hsEt (setupG p) (Category.comp_id _)
  let HL v := A.hsEt (setupL p) (congrArg Scheme.pt.hom (tip_map_cL p v))
  let f : HU.frame.Hom (Frame.both (fun v => (HL v).frame)) :=
    ⟨A.pocket.bank.diff, A.pocketG.bank.diff,
      A.pocketBase.bank.square.symm, A.pocketFrob.bank.square.symm⟩
  Frame.good_fib f
    (HS.good (A.hsEt_valid ..))
    (Frame.good_both _ fun _ => HS.good (A.hsEt_valid ..))

end OAI.NumberTheory.Transcendence.AGp
