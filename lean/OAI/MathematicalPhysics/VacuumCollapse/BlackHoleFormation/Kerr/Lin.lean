module

public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrCartanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan

/-!
# Linearity rules

We assemble linearity lemmas on Cartan operations.
Use e.g. `simp only [cartan_lin]` for distributing multilinear
operations, or individual lemmas like `Lin.mdot₁_add`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lin

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section

open SmoothBranching.CEFE

public section
open SmoothBranching
open scoped Cartan

cartan_linear mdot₁ (v : V 4) : fun u : V 4 => mdot u v
cartan_linear mdot₂ (u : V 4) : fun v : V 4 => mdot u v

cartan_linear lAct₁ (u : V 4) : fun M : LorAlg => LorAlg.act M u
cartan_linear lAct₂ (M : LorAlg) : fun u : V 4 => LorAlg.act M u
cartan_linear lBr₁ (N : LorAlg) : fun M : LorAlg => LorAlg.br M N
cartan_linear lBr₂ (M : LorAlg) : fun N : LorAlg => LorAlg.br M N
cartan_linear dual₁ : fun M : LorAlg => LorAlg.dual M
cartan_linear skew₁ (v : V 4) : fun u : V 4 => skew u v
cartan_linear skew₂ (u : V 4) : fun v : V 4 => skew u v

cartan_linear tAct₁ (I : Tcr) : fun a : TAlg => TAlg.act a I
cartan_linear tAct₂ (a : TAlg) : fun I : Tcr => TAlg.act a I
cartan_linear tBr₁ (b : TAlg) : fun a : TAlg => TAlg.br a b
cartan_linear tBr₂ (a : TAlg) : fun b : TAlg => TAlg.br a b
cartan_linear insJ₁ (M : LorAlg) : fun I : Tcr => insertJ I M
cartan_linear insJ₂ (I : Tcr) : fun M : LorAlg => insertJ I M
cartan_linear Ω₁ : fun I : Tcr => Tcr.Ω I
cartan_linear n₁ : fun I : Tcr => Tcr.n I
cartan_linear s₁ : fun I : Tcr => Tcr.s I
cartan_linear lam₁ : fun a : TAlg => TAlg.lam a
cartan_linear e₁ : fun a : TAlg => TAlg.e a
cartan_linear p₁ : fun a : TAlg => TAlg.p a
cartan_linear γ₁ : fun a : TAlg => TAlg.γ a

cartan_linear plift₂ (I : Tcr) : fun p : PA => plift I p
cartan_linear pproj₂ (I : Tcr) : fun a : TAlg => pproj I a

cartan_linear infrot₁ (w : Two LorAlg) : fun M : LorAlg => infrot M w
cartan_linear infrot₂ (M : LorAlg) : fun w : Two LorAlg => infrot M w
cartan_linear twist₁ (w : Two LorAlg) : fun a : TAlg => twist a w
cartan_linear twist₂ (a : TAlg) : fun w : Two LorAlg => twist a w
cartan_linear kw₃ (I : Tcr) (w : Two LorAlg) (b : TAlg) : fun a : TAlg => kw I w a b
cartan_linear kw₄ (I : Tcr) (w : Two LorAlg) (a : TAlg) : fun b : TAlg => kw I w a b

variable {E : Type} [AddCommGroup E] [Module ℝ E]

cartan_linear get₁ (i : Fin 4) (j : Fin 4) : fun r : Two E => Two.get r i j
cartan_linear on₂₁ (u : V 4) (v : V 4) : fun r : Two E => on₂ r u v
cartan_linear on₂₂ (r : Two E) (v : V 4) : fun u : V 4 => on₂ r u v
cartan_linear on₂₃ (r : Two E) (u : V 4) : fun v : V 4 => on₂ r u v

end -- public

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lin
