module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price

/-!
# Interface between entropy and abstract first systems

The part supplied directly on tapes, before maximal rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Filter Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable (T : First)

/-- Height bound with loss charge. -/
def Charged (C : ℝ) : Prop :=
  ∀ (d : Dim T.M) {w} (_ : 0 ≤ w) (B g),
    len (T.slot d w B g) = d.ratio * B.mass →
    ∀ (V : Finset T.Place) (t : T.Place → ℝ), (∀ v ∈ V, 0 ≤ t v) →
      (T.arith d w).ht (T.slot d w B g) +
        (↑(∑ v ∈ V, tapeWeight T.big v *
          (t v * (d.ratio * B.mass) - len (T.beta d w B g v (t v)))) : WithTop ℝ)
      ≤ ↑(d.ratio * B.vol * (w + C * B.h * (rdLog T.K + Real.log (2 / B.ell))))

class Seed : Prop extends Act T, BetaData T where
  charged : ∃ C : ℝ, 0 < C ∧ T.Charged C

  ht_slot_ne_top (d : Dim T.M) {w} (hw : 0 ≤ w) (B g) :
    (T.arith d w).ht (T.slot d w B g) ≠ ⊤

  len_slot_le (d : Dim T.M) {w} (hw : 0 ≤ w) (B g) :
    len (T.slot d w B g) ≤ d.ratio * B.mass

  len_beta (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {w} {B : Box} (hw : B.h * lg v.1 ≤ w) (g) {t} (ht : 0 ≤ t) :
    len (T.beta d w B g v t) = t * (d.ratio * B.mass)

  beta_mono (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {w} (hw : 0 ≤ w) {A B : Box} (h : A ≤ B) (g t) :
    T.beta d w A g v t ≤ T.beta d w B g v t

  drop_slot (d : Dim T.M) {w u} (hu : 0 ≤ u) (hw : u ≤ w) (B g) :
    (T.drop d w u).map (T.slot d w B g) = T.slot d u B g

  rad_slot (d : Dim T.M) (p : Nat.Primes) {w u s}
      (hu : 0 ≤ u) (hs : 0 ≤ s) (hw : u+s ≤ w) (B g) :
    (T.rad d p s w u).map (T.slot d w B g) = T.slot d u B g

  /-- Localized digit rank loss is small for most primes. -/
  radial_loss {d : Dim T.M} {A : IMat d d} {s}
      (hA : A.Small T.K s) (hf : A.Full) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : Nat.Primes in cofinite, Unram T.K p →
      ∀ (v : T.Place), v.1 = p →
      ∀ (w : ℝ), 0 ≤ w → len (T.radial A w v 1).ker ≤ ε

  /-- Chinese remainder. -/
  pcut_fill (d : Dim T.M) {p q : Nat.Primes} (hpq : p ≠ q)
      {w s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : s+t = w) :
    T.pcut d p s w ⊔ T.pcut d q t w = ⊤

/-- Field-sensitive price for the packet (no painting). -/
def FiberPrice (C : ℝ) : Prop :=
  ∀ {F : NF} [IsGalois ℚ F] (_ : NF.imag ≤ F) (hK : F ≤ T.K)
    (g : Gal(F/ℚ)) (d : Dim T.M) {B : Box} {w}, B.mass ≤ w →
    let x := ⨆ σ, ⨆ (_ : NF.restrictGal hK σ = g), T.slot d w B σ
    (T.arith d w).eht x ≤ ENNReal.ofReal
      (len x * B.avgNu * (w + C * B.h * (fieldLog F + Real.log (2/B.ell))))

/-- Maximal rank and other component laws. -/
class SeedThm : Prop where
  valid (T : First) [T.Seed] : T.Valid
  price (T : First) [T.Seed] {C : ℝ} (hc : 0 < C) (hf : T.FiberPrice C) : T.Price C

end OAI.NumberTheory.BSD.RADCOM.First
