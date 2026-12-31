module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge

/-!
# Symbolic calculus on the cylinder

Contract `SymbolAPI`, primarily algebra of principal symbols (for ADS XLocal
and YSetup). Covers symmetry transformations, principal commutators,
and localization. For example:

* `Symbol.principal_leftOp`: quantization;
* `Principal.add`, `.dag`, `.mul` (also via `charge`);
* `Principal.smooth_sub_leftOp`: remainder has order one lower;
* `Principal.scalar_comm`: if the two principal symbols are scalar,
  the Poisson bracket gives the principal symbol of the commutator
  (times `i`) at order one lower;
* `Smooth.principal_extract`: there is a fixed principal symbol extraction,
  thus also for simultaneous families of estimates, and it commutes
  with multiplication on the left by smooth coefficients;
* `Principal.pull`: comparison with the symbol in a chart;
* `Principal.homog_unique`: exact uniqueness with homogeneity.

Conventions: frame covectors (first coordinate = `-τ`), symbols
only at norm `> 1`; see `Symbol.Defs`. `GlobalSymbol` gives all frequencies.
For costs signed, order is still actual order, cost is a prefactor in
absolute value (see `Ultra.Budget`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Charge

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class SymbolAPI : Prop where
  -- constructors / algebra
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T U : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a) (he : Ev (T = U))
    (hs : Ev (∀ q p, 1 < ‖p‖ → a q p = g q p)) :
    Principal b A m U g

  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A B : Hy ℝ} {m n : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (hA : A ≲[b] B) (hm : m ≤ n) :
    Principal b B n T a
  mono_budget [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b c : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (hb : b ≤ c) :
    Principal c A m T a

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} :
    Principal b A m (fun [UIdx] => (0 : COp I J)) 0

  add [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T U : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a) (k : Principal b A m U g) :
    Principal b A m (T + U) (a + g)
  neg [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Principal b A m (-T) (-a)
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T U : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a) (k : Principal b A m U g) :
    Principal b A m (T - U) (a - g)
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (z : Hy ℂ) :
    Principal b (‖z‖ * A) m (z • T) (z • a)
  rsmul [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (z : Hy ℝ) :
    Principal b (z * A) m (z • T) (z • a)
  sum [HPeriod] {I J : Type} [Fintype I] [Fintype J] {α : Type} {b : Budget} {A : Hy ℝ} {m : ℝ}
    {T : Hy (α → COp I J)} {a : Hy (α → FSym I J)} {s : Finset α}
    (h : ∀ i ∈ s, Principal b A m (T i) (a i)) :
    Principal b A m (∑ i ∈ s, T i) (∑ i ∈ s, a i)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Principal b A m T† (fun q p => (a q p)ᴴ)
  one [HPeriod] {I : Type} [Fintype I] [DecidableEq I] {b : Budget} :
    Principal b 1 0 (fun [UIdx] => (1 : COp I I)) (fun _ _ => 1)

  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {b : Budget} {A B : Hy ℝ} {m n : ℝ} {T : Hy (COp J K)} {U : Hy (COp I J)}
    {a : Hy (FSym J K)} {g : Hy (FSym I J)}
    (h : Principal b A m T a) (k : Principal b B n U g) :
    Principal b (A * B) (m + n) (T ⊚ U) (fun q p => a q p * g q p)

  -- Elementary examples
  principal_matrixOp [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A f) :
    Principal b A 0 (matrixOp f) (fun q _ => f q)

  principal_scalarOp [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → ℂ)} (h : Coeff b A f) :
    Principal b A 0 (scalarOp (I := I) f) (fun q _ => f q • 1)

  principal_frameOp [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    (b : Budget) (i : Fin 4) :
    Principal b 1 1 (frameOp (I := I) i) (fun _ p => (Complex.I * p i) • 1)

  principal_momOp [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)} (h : Coeff b A v) :
    Principal b A 1 (momOp (I := I) v) (fun q p => (v q ⬝ᵥ p) • 1)

  principal_diffOp [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    {b : Budget} {A : Hy ℝ} {v : Hy (ESU → V 4)} (h : Coeff b A v) :
    Principal b A 1 (diffOp (I := I) v)
      (fun q p => (Complex.I * ((v q ⬝ᵥ p : ℝ) : ℂ)) • 1)

  -- Remainder and uniqueness
  replace [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a)
    (hs : Symbol b A (m - 1) (a - g)) :
    Principal b A m T g

  congr_high [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a)
    (hs : Symbol b A m g) (R : ℝ)
    (he : Ev (∀ q p, R < ‖p‖ → a q p = g q p)) :
    Principal b A m T g

  unique [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a) (k : Principal b A m T g) :
    Symbol b A (m - 1) (a - g)

  principal_zero [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A (m - 1) T) :
    Principal b A m T 0
  lower [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (hs : Symbol b A (m - 1) a) :
    Smooth b A (m - 1) T

  homog_unique [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a g : Hy (FSym I J)}
    (h : Principal b A m T a) (k : Principal b A m T g)
    (ha : Ev (FrameHomog m a)) (hg : Ev (FrameHomog m g)) :
    Ev (∀ q p, p ≠ 0 → a q p = g q p)

  -- Quantization and extraction
  principal_leftOp [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (FSym I J)}
    (ha : Symbol b A m a) :
    Principal b A m (leftOp a) a

  principal_leftRaw [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (FSym I J)}
    (ha : GlobalSymbol b A m a) :
    Principal b A m (leftRaw a) a

  smooth_sub_leftOp [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Smooth b A (m - 1) (T - leftOp a)

  principal_extract [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T) :
    Principal b A m T (extractSym T)

  globalSymbol_extract [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    (h : Smooth b A m T) :
    GlobalSymbol b A m (extractSym T)

  -- Exact left coefficient multiplication
  leftOp_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {b : Budget} {A B : Hy ℝ} {m : ℝ} {a : Hy (FSym I J)}
    {f : Hy (ESU → Matrix K J ℂ)}
    (ha : Symbol b A m a) (hf : Coeff b B f) :
    Ev (leftOp (fun q p => f q * a q p) = matrixOp f ⊚ leftOp a)

  extract_mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {b : Budget} {A B : Hy ℝ} {m : ℝ} {T : Hy (COp I J)}
    {f : Hy (ESU → Matrix K J ℂ)}
    (h : Smooth b A m T) (hf : Coeff b B f) :
    Ev (extractSym (matrixOp f ⊚ T) = fun q p => f q * extractSym T q p)

  /-- Quantization couples only nearby tiles. -/
  leftOp_range [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (FSym I J)}
    (ha : Symbol b A m a) :
    Ev (∀ i j : Pane, 8 ≤ arc (mark i) (mark j) →
      scalarOp (fun q => (tileFn i q.1 : ℂ)) ⊚ leftOp a ⊚
      scalarOp (fun q => (tileFn j q.1 : ℂ)) = 0)

  -- Symmetry
  /-- Reflection. Using `cutLow` on the symbol since max-norm is not
  reflection invariant. -/
  mirror [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Principal b A m (mirrorOp ⊚ T ⊚ mirrorOp)
      (fun q p => cutLow a (ESU.mirror q) (Reflection.rot4 q.2 *ᵥ p))

  mirror_homog [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (ha : Ev (FrameHomog m a)) :
    Principal b A m (mirrorOp ⊚ T ⊚ mirrorOp)
      (fun q p => a (ESU.mirror q) (Reflection.rot4 q.2 *ᵥ p))

  mirror_global [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) (ha : GlobalSymbol b A m a) :
    Principal b A m (mirrorOp ⊚ T ⊚ mirrorOp)
      (fun q p => a (ESU.mirror q) (Reflection.rot4 q.2 *ᵥ p))

  opposite [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Principal b A m (oppositeOp ⊚ T ⊚ oppositeOp)
      (fun q p => a (q.1, -q.2) p)

  bar [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Principal b A m (barMat T)
      (fun q p => Matrix.of fun j i => conj (a q (-p) j i))

  cbar [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    [Swap I] [Swap J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a) :
    Principal b A m (cbarMat T)
      (fun q p => Matrix.of fun j i => conj (a q (-p) (Swap.rev j) (Swap.rev i)))

  -- Commutators
  /-- Poisson bracket formula, both principal symbols scalar. -/
  scalar_comm [HPeriod] {I : Type} [Fintype I]
    {b : Budget} {A B : Hy ℝ} {m n : ℝ} {T U : Hy (COp I I)} {a g : Hy (FSym I I)}
    (h : Principal b A m T a) (k : Principal b B n U g)
    (ha : Ev (∀ q p, 1 < ‖p‖ → ∀ M : Matrix I I ℂ, a q p * M = M * a q p))
    (hg : Ev (∀ q p, 1 < ‖p‖ → ∀ M : Matrix I I ℂ, g q p * M = M * g q p)) :
    Principal b (A * B) (m + n - 1) (Complex.I • (T ⊚ U - U ⊚ T)) (poisson a g)

  /-- Also for mutually commuting fiber actions. Each principal symbol
  value has to commute with all of the other symbol's values, and to
  commute as a constant multiplier with the other operator. -/
  comm [HPeriod] {I : Type} [Fintype I]
    {b : Budget} {A B : Hy ℝ} {m n : ℝ} {T U : Hy (COp I I)} {a g : Hy (FSym I I)}
    (h : Principal b A m T a) (k : Principal b B n U g)
    (hag : Ev (∀ q p, 1 < ‖p‖ → ∀ q' p', 1 < ‖p'‖ →
      a q p * g q' p' = g q' p' * a q p))
    (ha : Ev (∀ q p, 1 < ‖p‖ →
      matrixOp (fun _ => a q p) ⊚ U = U ⊚ matrixOp (fun _ => a q p)))
    (hg : Ev (∀ q p, 1 < ‖p‖ →
      matrixOp (fun _ => g q p) ⊚ T = T ⊚ matrixOp (fun _ => g q p))) :
    Principal b (A * B) (m + n - 1) (Complex.I • (T ⊚ U - U ⊚ T)) (poisson a g)

  /-- Just lower order; one scalar principal symbol suffices. -/
  scalar_comm_smooth [HPeriod] {I : Type} [Fintype I]
    {b : Budget} {A B : Hy ℝ} {m n : ℝ} {T U : Hy (COp I I)} {a : Hy (FSym I I)}
    (h : Principal b A m T a) (k : Smooth b B n U)
    (ha : Ev (∀ q p, 1 < ‖p‖ → ∀ M : Matrix I I ℂ, a q p * M = M * a q p)) :
    Smooth b (A * B) (m + n - 1) (T ⊚ U - U ⊚ T)

  -- More local constructions
  /-- Pullback to a torus with multipliers. The left symbol agrees
  modulo lower order with the transformed symbol (with the multipliers).
  Pair with `Smooth.pull_eq` for the exact formula for the operator itself. -/
  pull [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Principal b A m T a)
    {d e : Hy (V 4 → ℝ)} (hd : Bump b 1 d) (he : Bump b 1 e)
    (s : Hy Patch) :
    TorSymbol b A (m - 1)
      (s.pullSym d e T - s.toTor (d * e) (cutLow a))

  principal_leftAsym [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (FSym I J)}
    (ha : GlobalSymbol b A m a)
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (e i))
    (hs : Ev (∀ q, ∑ i, (meshChart i).weight (d i * e i * meshCap) q = 1)) :
    Principal b A m (leftAsym d e a) a

namespace Principal
export SymbolAPI
  (congr adjust mono_budget zero add neg sub smul rsmul sum dag one mul
   replace congr_high unique lower homog_unique smooth_sub_leftOp
   mirror mirror_homog mirror_global opposite bar cbar scalar_comm comm scalar_comm_smooth pull)
end Principal

namespace Coeff
export SymbolAPI (principal_matrixOp principal_scalarOp principal_momOp principal_diffOp)
end Coeff

namespace Smooth
export SymbolAPI (principal_zero principal_extract globalSymbol_extract extract_mul)
end Smooth

namespace Symbol
export SymbolAPI (principal_leftOp leftOp_mul leftOp_range)
end Symbol

namespace GlobalSymbol
export SymbolAPI (principal_leftRaw principal_leftAsym)
end GlobalSymbol

export SymbolAPI (principal_frameOp)

-- Charge estimates by matching the operator

attribute [charge_key 1] Principal

namespace SymbolAPI

attribute [charge_adjust] adjust

attribute [charge_rule]
  zero add neg sub smul rsmul sum dag one
  principal_matrixOp principal_scalarOp principal_momOp principal_diffOp principal_frameOp
  principal_leftOp principal_leftRaw
  mirror opposite bar cbar

attribute [charge_rule low] mul

end SymbolAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
