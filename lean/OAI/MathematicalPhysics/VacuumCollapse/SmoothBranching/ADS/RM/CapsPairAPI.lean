module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Lowering and matching

Interface (`PairAPI`). See Pair.Algebra.

* Lowering: a paired operator with both principal symbols vanishing on
  their sides can be lowered one order (see the lane and order conditions).
  When the cancellations are global one can reuse the completions.
* Wall matching: for a sewn operator (thus also controlling the difference
  of completions by the smooth seam ideal), principal symbols can be chosen
  matching on the wall.
* Quantization for a pair of symbols whose difference lives in a temporal
  cone and vanishes at the wall.

These are tools for ADS. The
opposite-side error formulation makes some checks algebraic. For instance
one can left/right multiply the triple (operator and two completions)
by smooth spectral weights, and also apply commutators to the triple,
to reduce lowering to a single estimate on L². There, on a given
output side, one handles the smooth part with principal vanishing
by using exact left quantization/support, and the leakage by sharp
wall crossing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped Matrix Matrix.Norms.Elementwise

sb_fix_matrix

class PairCore.Lowering : Prop where
  lower_tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (hk : 1 ≤ k) (hm : m ≤ 1) {a : Hy (Bool → FSym I J)} (ha : ∀ s, Principal b A m (V s) (a s))
    (hz : Ev (∀ s q, onSide s q → ∀ p, 1 < ‖p‖ → a s q p = 0)) :
      Rough b A (m - 1) .T .T X
  lower_ff [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m .F .F k X V) (hk : 1 ≤ k)
    {a : Hy (Bool → FSym I J)} (ha : ∀ s, Principal b A m (V s) (a s))
    (hz : Ev (∀ s q, onSide s q → ∀ p, 1 < ‖p‖ → a s q p = 0)) :
      Rough b A (m - 1) .F .F X

  drop_tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m i j k X V)
    (hk : 1 ≤ k) (hm : m ≤ 1) (hV : ∀ s, Smooth b A (m - 1) (V s)) :
      Paired b A (m - 1) .T .T (k - 1) X V
  drop_ff [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Paired b A m .F .F k X V) (hk : 1 ≤ k)
    (hV : ∀ s, Smooth b A (m - 1) (V s)) :
      Paired b A (m - 1) .F .F (k - 1) X V

namespace Paired
export PairCore.Lowering (lower_tt lower_ff drop_tt drop_ff)
end Paired

class PairCore.Matching : Prop where
  drop_tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (hk : 1 ≤ k) (hm : m ≤ 1) (hV : ∀ s, Smooth b A (m - 1) (V s)) :
      Sewn b A (m - 1) .T .T (k - 1) X V
  drop_ff [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
    {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m .F .F k X V) (hk : 1 ≤ k)
    (hV : ∀ s, Smooth b A (m - 1) (V s)) :
      Sewn b A (m - 1) .F .F (k - 1) X V

  wall_match [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} {s : Bool}
    (h : Sewn b A m i j k X V) (hk : 1 ≤ k) {a : Hy (FSym I J)} (ha : Principal b A m (V s) a) :
      ∃ d : Hy (FSym I J), Principal b A m (V (!s)) d ∧
        Ev (∀ q, ESU.z q = 0 → ∀ p, a q p = d q p)
  exists_match [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {i j : Lane} {k : ℕ} {X : Hy (COp I J)} {V : Hy (Bool → COp I J)} (h : Sewn b A m i j k X V)
    (hk : 1 ≤ k) :
      ∃ a : Hy (Bool → FSym I J), (∀ s, Principal b A m (V s) (a s)) ∧
        Ev (∀ q, ESU.z q = 0 → ∀ p, a true q p = a false q p)

namespace Sewn
export PairCore.Matching (drop_tt drop_ff wall_match exists_match)
end Sewn

class PairCore.Quant : Prop where
  quant_tt [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    (hm : m ≤ 0) {a : Hy (Bool → FSym I J)} (ha : ∀ s, Symbol b A m (a s))
    (hz : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 → a true q p = a false q p)) :
      ∃ (X : Hy (COp I J)) (V : Hy (Bool → COp I J)),
        Sewn b A m .T .T 1 X V ∧ ∀ s, Principal b A m (V s) (a s)
  quant_ff [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {a : Hy (Bool → FSym I J)} (ha : ∀ s, Symbol b A m (a s)) {R : ℝ} (hR : 0 < R)
    (hz : Ev (∀ q p, 1 < ‖p‖ → (ESU.z q = 0 ∨ |p 0| ≤ ‖p‖ / R) →
        a true q p = a false q p)) :
      ∃ (X : Hy (COp I J)) (V : Hy (Bool → COp I J)),
        Sewn b A m .F .F 1 X V ∧ ∀ s, Principal b A m (V s) (a s)

namespace Sewn
export PairCore.Quant (quant_tt quant_ff)
end Sewn

/-! ## Contract -/

class PairAPI : Prop where
  lowering : PairCore.Lowering
  matching : PairCore.Matching
  quant : PairCore.Quant

attribute [instance] PairAPI.lowering PairAPI.matching PairAPI.quant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
