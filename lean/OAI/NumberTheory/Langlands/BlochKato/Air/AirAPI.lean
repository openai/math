module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.CrossSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Base.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TupleLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.IndepPair.Wound
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.Analysis.Langlands.AgeBasic
public import OAI.NumberTheory.Langlands.ImagSplit

/-!
# Compensation on short monochromatic pitch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Air

open Analysis.Langlands

open _root_.MeasureTheory ArithmeticIntersections Price

variable {F : GField} (B : Base)

/-- Scalar loss factor, in aggregate-place normalization. -/
def cost (p : Nat.Primes) (f : F.G → Profile F.G) : ℝ :=
  ∫ e, crossSum (B.sector p e F) f ∂(B.prime p).law

/-- Each label has its own profile; on common short pitch, hue. -/
structure Mono (f : F.G → Profile F.G) : Prop where
  age g : ∃ a : Age F.G, ∀ z, f g z = a z
  label {g z} : f g z ≠ 0 → z.2 = g
  short {g g' z z'} : f g z ≠ 0 → f g' z' ≠ 0 → z.1.toAdd - z'.1.toAdd < Real.log 2
  hue : ∃ K : GField, ImagQuad K ∧ ∃ h : K ≤ F,
    ∀ g g' z z', f g z ≠ 0 → f g' z' ≠ 0 → GField.res h g = GField.res h g'

section
variable {R : Arith} [R.Coherent] (X Y : R.Bundle)

/-- Slot tuple. -/
def rows (S : Profile F.G → X.Cut)
    (f : F.G → Profile F.G) (b : ℝ → ℝ) (m : F.G → Score Y.Cut) : F.G → (X.tensor Y).Cut :=
  fun g => (Sb.pair X.gen Y.gen).wound
    (fun t => S ((b t).toNNReal • f g)) (m g)

end

/-- Compensation estimate. -/
class API : Prop where
  cost_nonneg (B : Base) {F : GField} (p : Nat.Primes)
    (f : F.G → Profile F.G) : 0 ≤ cost B p f
  air {B : Base} [B.Regular] [B.R.Full] [B.R.Ambient]
    {F : GField} {X Y : B.R.Bundle}
    {w : ℝ} {S : Profile F.G → X.Cut} (hs : IsActive (B.pal F) X 1 w S)
    (hy : Y.Neutral) (hr : Y.rank = 1)
    {m : F.G → Score Y.Cut} {M : Score Y.Cut}
    (hm : ∀ g t, Y.Clear ((m g).ge t)) (hM : ∀ t, Y.Clear (M.ge t))
    (law : ∀ g, (m g).law = M.law)
    {b : ℝ → ℝ} {C : ℝ} (mono : Monotone b) (fin : (Set.range b).Finite)
    (bounds : ∀ t, b t ∈ Set.Icc 0 C)
    {f : F.G → Profile F.G} (hf : Mono f)
    (fit : C * ∑ g, (f g).mass < w)
    (bad : Finset Nat.Primes) (ram : ramPrimes F ⊆ bad) :
    let Z := X.tensor Y
    let x := rows X Y S f b m
    let y := rows X Y S f b (fun _ => M)
    Z.height (⨆ g, x g) < ⊤ ∧ Z.height (⨆ g, y g) < ⊤ ∧
      (Z.height (⨆ g, x g)).toReal + ∑ p ∈ bad, (B.prime p).canSpec.loss Z x ≤
        (Z.height (⨆ g, y g)).toReal + ∑ p ∈ bad, cost B p f * ∫ t, b t ^ 2 ∂M.law

end OAI.NumberTheory.Langlands.BlochKato.Air
