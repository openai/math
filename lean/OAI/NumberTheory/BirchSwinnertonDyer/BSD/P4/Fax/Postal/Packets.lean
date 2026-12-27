module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Basin

/-!
# API for crossing packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal
open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat TopologicalSpace Real
abbrev K (F : Level) (p : Nat.Primes) := (locals F p).ker

structure Pilot (F : Level) (p : Nat.Primes) where
  h : PhasePlace p → GQ
  continuous : Continuous h
  origin v : h v • PlaceOver.origin (.finite p) = v
  rel (v u) (r : GQ) : r • u = v → F.res r = 1 →
    ∃ k : K F p, (ratPlace p).loc k.val = (h v)⁻¹ * r * h u

structure Ink (F : Level) (p : Nat.Primes) where
  T : Type
  [group : Group T]
  act : K F p →* T
  lcd : IsLocallyConstant act
  inertia k : k.val ∈ localInertia ℚ_[p] → act k = 1

attribute [instance] Ink.group

structure Stamp (p : Nat.Primes) where
  E : Cut Seam
  V : Clopens (PhasePlace p)

variable {F : Level} {p : Nat.Primes}

abbrev full (p : Nat.Primes) (E : Cut Seam) : Stamp p := ⟨E,⊤⟩

def Ink.Letters (I : Ink F p) (P : Pilot F p) (s : Stamp p) (t : I.T) : Prop :=
  ∀ z : TimeAxis, 0 < s.E.val z → ∀ v ∈ s.V, ∀ u, z.g • u = v →
    ∃ k, I.act k = t ∧ (ratPlace p).loc k.val = (P.h v)⁻¹ * z.g * P.h u


structure Narrow (F : Level) (E : Cut Seam) : Prop where
  compact : E.val.Compact
  hue : Hue F 1 E.val
  span : HasSpan E.val (log 2)

section

variable {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]

abbrev Stamp.page (s : Stamp p) (S : Sense R ℓ I) (i j : I) (a : Cut ℝ) : Page S :=
  Page.head ⟨[LegTwist.edgeCut i j s.E]⟩ i (mask a s.V)

/-- Vanishing detection by reading each sub-stamp with a given predicate. -/
def Detect (S : Sense R ℓ I) (i j : I) (E : Cut Seam) (a : Cut ℝ)
    (test : Stamp p → Prop) : Prop :=
  ∀ {u : Page S} {X : Obj S.P} {t x} (f : X ⟶ u.sec t x),
    (∀ s, s.E ≤ E → test s → Page.Fades f (s.page S i j a)) →
    Page.Fades f ((full p E).page S i j a)

end


def Cross (k : K F p) (E B : Cut Seam) (a b : Cut ℝ) : Prop :=
  ∀ (P : Pilot F p) (ink : Ink F p)
    {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
    (S : Sense R ℓ I) {i j : I}, i ≠ j →
    Detect S i j E a fun s =>
      ∃ t, ink.Letters P s t ∧ ∃ u : Stamp p,
        u.E ≤ B ∧ ink.Letters P u (ink.act k * t)⁻¹ ∧
        (u.page S j i b).Edge (s.page S i j a)

structure Results : Prop where
  pilot (F : Level) (p : Nat.Primes) : Nonempty (Pilot F p)
  hop {F : Level} {p : Nat.Primes} (P : Pilot F p) (ink : Ink F p) {E : Cut Seam} (hE : Narrow F E)
      (a : Cut ℝ)
      {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
      (S : Sense R ℓ I) {i j : I} (ne : i ≠ j) :
    Detect S i j E a fun s => ∃ t, ink.Letters P s t
  cross {F : Level} {p : Nat.Primes} {E} (hE : Narrow F E)
      (rose : ∀ z, 0 < E.val z → z.t ∈ Set.Icc 0 (log 2 / 2))
      (w : WeilGroup p) (hw : WeilGroup.gal w ∈ K F p)
      (a b : Cut ℝ) (bridge : Bridges p E a b) :
    ∃ B, Narrow F B ∧
      Beam B.val (- (w.deg * Phase.period p) - 3 * log 2 / 4) ∧
      Cross ⟨_,hw⟩ E B a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal
