module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Linked
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Brooch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Deliver
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.ManifestAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.LibraryAPI

/-!
# Jubilee

Native adiabatic reconstruction & projection covenant.
This is an enhancement to the conclusions of `Regalia`.
It can be used **at the same choices**: given that the `Triumph`
goal is achieved for all axes, then so is `Jubilee`.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP FIN _root_.Filter REC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

abbrev Dress.display (A : Aura K) {e : Court A.S} {tr : Routes c S}
    (d₀ : Dress e tr) (a : Axes A.b) := d₀.main.gallery A.T a

/-- Projection comparison at one axis experiment. -/
structure Picnic (r : ℕ) (m : I → Mode c J) (z : Zenith R c.χ A e)
    (tr : Routes c S) (a : Axes A.b) (f : Orb z.sound c.q S) (d₀ : Dress e tr) : Prop where
  compare :
    let G := d₀.display A a
    let g := f.gaze a c.R
    ∀ᶠ b in boards, Presents z tr a f d₀ b ∧
      ∀ α, Gift a f d₀ b α → ∀ w, ∀ᶠ i in depths,
        Accord g Δ (G.display b w i) G.exam (total m) r ∧
        LinkAt g (α.output i.1) (G.test b w i)
  manifest : Criteria.Manifest A.S p d₀.main.tier S a.J

/-- Full adiabatic width reconstruction for rotor v. -/
abbrev Orb.Lore {h : A.Sound R} {l : LieQuotient K} (f : Orb h l S)
    (v : Rotor K p J) (w : ℕ) :=
  Library A.Z A.b S (f.fleet.roll v) f.spin w

/-- At a matched experiment setting. We can do all this — **and**
we can do the comparison for actual projections at sufficiently
deep choices. -/
structure Jubilee (r : ℕ) (m : I → Mode c J) (z : Zenith R c.χ A e)
    (tr : Routes c S) (f : Orb z.sound c.q S) (d₀ : Dress e tr) : Prop where
  triumph (a) : Triumph True r m z tr a f d₀
  packet : f.Lore c.R (total m)
  mode (i) : f.Lore (m i).R (4 * (m i).order)
  weaves : f.Weaves m
  picnic (a) : Picnic r m z tr a f d₀

/-- Enhance the matched trials. Apply for instance in tandem
with the Ceremony guaranteed by `Regalia`. -/
def JubileeAPI (R : Rates K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I]
    {A : Aura K} {e : Court A.S} {S : Finset VPlace}
    {r : ℕ} {m : I → Mode c J} {z : Zenith R c.χ A e}
    {tr : Routes c S} {f : Orb z.sound c.q S} {d₀ : Dress e tr},
    Solos m → Header R c → (∀ a, Triumph True r m z tr a f d₀) →
      Jubilee r m z tr f d₀

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
