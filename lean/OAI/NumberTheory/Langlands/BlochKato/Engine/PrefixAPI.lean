module

public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.ShellCaps
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.Reel.Hidden
public import OAI.NumberTheory.Langlands.BlochKato.BlowUp

/-!
# Prefix coercivity on a hidden register

API for the Paper 9 endgames, via the simplified approach to SW R3.
Nonnegative references masked with auxiliary marker coordinates;
hidden coordinates adequately detected on each digit via relative
or axis visibility at a rate paying the price of longitude.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open ArithmeticGeometry.Langlands MeasureTheory.Langlands

open Lab EN Reel TimeGroup _root_.MeasureTheory
open scoped Matrix

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B)
  (A M : ALab finiteKit) (P : Plan E.remote (A.lab.prod M.lab)) (a b c : ℝ)

/-- Catalyst budget at digit level; mask conditions for ordinary sites. -/
structure Veiled (ℓ : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  valid : P.Valid
  rig : ∃ L : ℝ, 0 ≤ L ∧ (a + b) * (∑ᶠ p : B.Bad, logPrime p.val) * L ≤ c ∧
    ∃ q : E.remote.Refs A.lab,
      P.rig = E.remote.tens q 0 ∧
      (∀ i p, EmitsPos A (q i p)) ∧ (∀ i p, ShellCaps ℓ L A (q i p))
  rel : ∀ᵐ z ∂kappa G, Tone.Veil A M (P.rel.rel z)
  axis (i j p) : ∀ᵐ z ∂phaseMeasure G p, Tone.Veil A M ((P.axis i j).axis i p z)

/-- The desired prefix bound. -/
def PrefixBound : Prop :=
  ∀ x : State E.X A.lab, (x ⊗ₑ 0) ∈ (E.obj P).dom →
    (E.obj P).mix a b (x ⊗ₑ 0) ≤ c * lon x

end

/-- Hidden coordinates in the word. -/
abbrev hiddenLab (D : Hub) (n m k : ℕ) :=
  ALab.ofFinite (HidIx n m × Fin n → D.W k)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} (D : Hub) (n m : ℕ) {k : ℕ}
  {B : Surface (C.G k)} (E : Engine B)
  (M : ALab finiteKit) (P : Plan E.remote ((hiddenLab D n m k).lab.prod M.lab)) (a b c : ℝ)

/-- Digit recovery via relative site. The span condition is taken directly
from `Hidden.Recovers` (specialize at the word precision). -/
def PrefixRel (hk : 1 ≤ k) : Prop :=
  ∃ (Y : C.Hidden D n m) (δ : ℝ) (g : ℝ → ℝ),
    0 ≤ δ ∧
    (Hidden.Span fun R : Read D n m 1 => δ ≤ (haarProb (C.G k)).real
      {l | C.paint (C.tr k l) = 1 ∧ (Y.O k (C.label k l)⁻¹).map (Word.reduce hk) = R}) ∧
    Integrable g ∧ (∀ x, 0 ≤ g x) ∧
    c ≤ a * (∫ x, g x) * δ ∧
    ∀ᵐ z ∂kappa (C.G k), C.paint (C.tr k z.2) = 1 →
      ∀ y, blowUp n (Y.O k (C.label k z.2)⁻¹) *ᵥ y ≠ 0 →
        g z.1.toAdd ≤ P.rel.rel z (y,0) (0,0)

/-- Recovery via both axes at a prime. -/
def PrefixAxis : Prop :=
  ∃ (p : Nat.Primes) (R : C.Pair D n m k) (δ : ℝ) (d : ∀ i, P.L i → ℝ),
    0 ≤ δ ∧ R.Recovers δ p ∧
    (∀ i j, 0 ≤ d i j) ∧
    (∀ i : Bool, c ≤ (if i then b else a) * ((P.L i).avg (d i) * δ * logPrime p)) ∧
    ∀ i j, ∀ᵐ z ∂phaseMeasure (C.G k) p, ∀ y,
      blowUp n ((if i then R.ver else R.hor) (C.geom k p z.val.2)) *ᵥ y ≠ 0 →
        d i j ≤ (P.axis i j).axis i p z (y,0) (0,0)

class PrefixAPI : Prop where
  prefix_bound {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {D : Hub} {n m k : ℕ}
    {B : Surface (C.G k)} {E : Engine B}
    {M : ALab finiteKit} {P : Plan E.remote ((hiddenLab D n m k).lab.prod M.lab)}
    {a b c : ℝ} (hk : 1 ≤ k)
    (hw : E.Works) (hs : E.SplitOK)
    (hv : E.Veiled (hiddenLab D n m k) M P a b c D.ℓ.val)
    (hr : E.PrefixRel D n m M P a c hk ∨ E.PrefixAxis D n m M P a b c) :
    E.PrefixBound (hiddenLab D n m k) M P a b c

export PrefixAPI (prefix_bound)

end OAI.NumberTheory.Langlands.BlochKato.Engine
