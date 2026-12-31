module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# From compact to cylinder symbols

Uniform scaled-jet criterion and the empty/split lifts. For the two
smooth completions, also tracks the small difference from the empty
symbol and factors the wall jump for quantization. Cf. ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ultra

theorem CompactSym.emptyHomog {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) :
    FrameHomog m (emptySym a) :=
  fun q ζ hz => (Filter.Eventually.self_of_nhds ha q.2 ζ hz).2

class CompactSymAPI : Prop where
  emptySymbol [HPeriod]
    {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) :
    Symbol .base 1 m (emptySym a)
  jet {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Prop} {b : Budget} {k : Hy ℝ} {x : Hy E}
    {q : Hy (E → S3)} {e : Hy (E → Mat 4 4)} {ζ : Hy (E → V 4)}
    (hq : JAt s b 1 (fun y => (q y).1) x)
    (he : JAt s b 1 e x) (hz : JAt s b k ζ x)
    (he' : ‖e x - 1‖ ≺ 1) (hz' : ‖ζ x‖ ≐[b] k) (hk : Ev (0 < k)) :
    JAt s b (k ^ m) (fun y => a (q y) (e y) (ζ y)) x
  jetSub {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Prop} {b : Budget} {k : Hy ℝ} {x : Hy E}
    {q : Hy (E → S3)} {e : Hy (E → Mat 4 4)} {ζ : Hy (E → V 4)}
    {C : Hy ℝ} (hq : JAt s b 1 (fun y => (q y).1) x)
    (he : JAt s b C (fun y => e y - 1) x) (hz : JAt s b k ζ x)
    (he' : ‖e x - 1‖ ≺ 1) (hz' : ‖ζ x‖ ≐[b] k) (hk : Ev (0 < k)) (hC : C ≲[b] 1) :
    JAt s b (C * k ^ m) (fun y => a (q y) (e y) (ζ y) - a (q y) 1 (ζ y)) x

variable [Request] [Design] [Scene] [Stage]

class LiftAPI : Prop where
  lift_ev {P : Mat 4 4 → Prop} (h : ∀ᶠ e in 𝓝 (1 : Mat 4 4), P e) :
    Ev (∀ b p, P (splitSolder b p))
  splitSymbol {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) (b : Bool) :
    Symbol .base 1 m (splitSym a b)
  splitHomog {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) (b : Bool) :
    Ev (FrameHomog m (splitSym a b))
  subSymbol {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) (b : Bool) :
    Symbol .base kitSize m (subSym a b)
  subHomog {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) (b : Bool) :
    Ev (FrameHomog m (subSym a b))
  splitMatch {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) :
    Ev (∀ w : List (Fin 4), w.length ≤ 2 → ∀ p : ESU, ESU.z p = 0 → ∀ ζ : V 4, ζ ≠ 0 →
      Ederivs w (fun p => splitSym a true p ζ) p =
        Ederivs w (fun p => splitSym a false p ζ) p)
  wallFactor {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J}
    (ha : CompactSym m a) :
    ∃ c : Hy (FSym I J), Symbol .base kitSize m c ∧
      Ev (∀ p ζ, 1 < ‖ζ‖ → splitSym a true p ζ - splitSym a false p ζ = (ESU.z p)^2 • c p ζ)
  splitEquiv {I J : Type} [Fintype I] [Fintype J] [Swap I] [Swap J]
    {i : Reflection → S3 → Matrix I I ℂ} {j : Reflection → S3 → Matrix J J ℂ}
    {a : ASym I J} (ha : EquivariantSym i j a) :
    Ev (∀ b p ζ, ζ ≠ 0 →
      splitSym a b p (-ζ) = barFiber (splitSym a b p ζ) ∧
        ∀ r, splitSym a b p ζ * i r p.2 =
          j r p.2 * splitSym a (viaSide r b) (r.map p) (Reflection.rot4 p.2 *ᵥ ζ))

export LiftAPI (lift_ev)
namespace CompactSym
export CompactSymAPI (emptySymbol jet jetSub)
export LiftAPI (splitSymbol splitHomog subSymbol subHomog splitMatch wallFactor)
end CompactSym
namespace EquivariantSym
export LiftAPI (splitEquiv)
end EquivariantSym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
