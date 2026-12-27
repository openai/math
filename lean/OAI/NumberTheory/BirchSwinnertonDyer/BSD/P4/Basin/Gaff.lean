module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ensign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalJ

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Swatch.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Gatehouse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Layout.Projection

/-!
# Path and setup for crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Basin

open Category P3.Vol Shore SharedCat Canvas Rect
attribute [local instance] Abelian.hasFiniteBiproducts

variable (B : Basin)
variable {p : Site} {M : Type} (W : Swatch p M)

abbrev seabed := QForm B.R.sat

abbrev swept := Ind B.seabed

abbrev thermal := B.R.W.evalJΛ .G

abbrev warm := B.seaPaint B.thermal W

abbrev heatCone := (B.bundle B.thermal W.main).cone
abbrev heatMark := Pro.const.obj (B.wickLamp B.thermal)
abbrev flue : B.seabed ⥤ PIP B.swept := Ind.yoneda ⋙ PIP.const

variable [Finite M]

open Slope P3.Global in
theorem path_bound {m : ℤ} (hm : 0 ≤ m) {n : ℕ} (hn : 5 ≤ n)
    (z : PathShape B.toContext.Supply n) : (W.system B).Vanishes m z := by
  refine System.all_longer (fun σ => ?_) hn z
  obtain ⟨D, rfl, k⟩ := Layout.create p.cfg σ m
  exact road (W.palette B) hm k D.on_district
    (fun U P L => Layout.path_bound (D := D) (W := U) (P := P) (y := W.main) L k)

theorem path : (W.system B).PathCondition :=
  ⟨fun _ => 5, fun _ hm => ⟨Nat.zero_lt_succ _, fun _ => B.path_bound W hm⟩⟩

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
