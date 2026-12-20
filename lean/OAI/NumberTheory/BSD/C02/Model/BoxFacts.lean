module
public import OAI.NumberTheory.BSD.C02.Model.Lift
public import OAI.NumberTheory.BSD.C02.Charge.Rows

/-!
# Interface for discrete rectangle calculations

The residues along a regular pair give exact lengths for the ordinary
and branch rectangles. Empty rectangles are allowed. A branch rectangle
can also be tested in an ordinary rectangle via the complementary factor.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open NumberField RankCircuits

-- The class is not parameterized. Each field binds the variables needed.
class BoxFacts : Prop where
  gridBox_eq {p} (P : RingPrism p) (k n) :
    P.gridBox k n = P.liftSub k n ⊤
  mem_liftSub_top {p} (P : RingPrism p) {X : Type} {x : X → P.R} {k n} :
    x ∈ P.liftSub k n ⊤ ↔ ∀ i, x i ∈ P.gridBox k n
  dLen_gridBox {p} (P : RingPrism p) (k n) :
    P.DLen ⊤ (P.gridBox k n) ((k : ℝ) * n * P.μ)
  dLen_liftSub_top {p} (P : RingPrism p) (X : Type) [Finite X] (k n) :
    P.DLen (M := X → P.R) ⊤ (P.liftSub k n ⊤)
      (Nat.card X * ((k : ℝ) * n * P.μ))

  comap_liftSub {p} (P : RingPrism p) {X : Type}
      {U : Submodule P.R (X → P.R)} {k} (h : P.pSub k ≤ U) (d : ℕ) :
    (P.liftSub k d U).comap (DistribSMul.toLinearMap P.R (X → P.R) (P.u ^ d)) = U
  dlen_liftSub {p} (P : RingPrism p) {X : Type}
      {U V : Submodule P.R (X → P.R)} {k} (h : P.pSub k ≤ V) (d : ℕ) :
    P.dlen (P.liftSub k d U) (P.liftSub k d V) = P.dlen U V
  dLen_kernelB {p} {P : RingPrism p} {F : Type} [Field F] [NumberField F]
      {v : FinEmb F p} (B : BranchPacket P v) (i m n) :
    P.DLen ⊤ (B.kernelB i m n) ((m : ℝ) * n * P.μ)
  mem_kernelB {p} {P : RingPrism p} {F : Type} [Field F] [NumberField F]
      {v : FinEmb F p} (B : BranchPacket P v)
      {ι : Type} [Finite ι] (b : Module.Basis ι ℤ (𝓞 F)) {i m k c N n x}
      (hc : B.RectComp i m k c N) (hn : n ≤ N) :
    x ∈ B.kernelB i m n ↔ ∀ a, Over.coord b a (c * x) ∈ P.gridBox k n
  exists_rectComp {p} {P : RingPrism p} {F : Type} [Field F] [NumberField F]
      {v : FinEmb F p} (B : BranchPacket P v)
      {i : WPrism.Node F P.J} {m k N : ℕ}
      (hm : m ≤ k) (hN : N ≤ (k - m + 1) * P.e i.1) :
    ∃ c, B.RectComp i m k c N

namespace RingPrism

export BoxFacts (gridBox_eq mem_liftSub_top dLen_gridBox dLen_liftSub_top
  comap_liftSub dlen_liftSub)

end RingPrism

namespace BranchPacket

export BoxFacts (dLen_kernelB mem_kernelB exists_rectComp)

lemma exists_rectComp_any [BoxFacts] {p} {P : RingPrism p}
    {F : Type} [Field F] [NumberField F] {v : FinEmb F p} (B : BranchPacket P v) (i m N) :
    ∃ k c, B.RectComp i m k c N := by
  refine ⟨m + N, B.exists_rectComp (by omega) ?_⟩
  exact (show N ≤ _ by omega).trans (Nat.le_mul_of_pos_right _ (P.e_pos _))

end BranchPacket

end OAI.NumberTheory.BSD.C02
