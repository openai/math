module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Tag
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Base
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum
open OAI.NumberTheory.RankCircuits Dusk Fan Real NumberField Filter Topology
open scoped RealInnerProductSpace

variable {D : Deck}
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {μ : Means D.S K}

/-- A usable packet with tuple lanes `I`. -/
structure Tray (P : Prizes D K μ)
    (σ : F →+* K) (m : ℕ) (cone band : Set Base) (N : ℕ)
    (I : Type) where
  α : Type
  [finite : Finite α]
  [inh : Nonempty α]
  pkg : Package D K α
  ok : P.ok pkg
  y : I → α → 𝓞 F
  fits (i) : Fits N (y i)
  inj : Function.Injective (fun a i => y i a)
  paid (v : FinPlace K) (i) :
    Paid D (v.2.comp σ) m cone band (pkg.state v) (y i ∘ pkg.read)

attribute [instance] Tray.finite Tray.inh

/-- Per-lane offer. -/
structure Offer where
  e : ℝ
  h : ℝ
  len : ℕ
  pos : 0 < len

def Available (P : Prizes D K μ)
    (σ : F →+* K) (m : ℕ) (cone band : Set Base) (N : ℕ) (o : Offer) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I],
    o.len ∣ Fintype.card I →
    ∃ t : Tray P σ m cone band N I,
      t.pkg.e = Fintype.card I * o.e ∧ t.pkg.h = Fintype.card I * o.h

/-- Box side for packet on given grid. Thus twice that side fits
even after adding a letter from the original box. -/
def pad (g : Grid) (M : ℕ) : ℕ := (4*g.n)^4 * M

lemma pad_dvd (g : Grid) (M : ℕ) : M ∣ pad g M := dvd_mul_left _ _

lemma pad_pos (g : Grid) {M : ℕ} (hM : 0 < M) : 0 < pad g M := by
  unfold pad
  have := g.pos
  positivity

lemma pad_ge (g : Grid) (M : ℕ) : M ≤ pad g M :=
  Nat.le_mul_of_pos_left M (by have := g.pos; positivity)

def slab (B : Band) (ι : Tilt) : Set Base :=
  {q | ⟪r ι, q⟫ ∈ Set.Ioo B.nuHi⁻¹ B.nuLo⁻¹}

def quota (F : Type) [Field F] [NumberField F] (m : ℕ) (B : Band)
    (A : Ap) (ι : Tilt) (N : ℕ) : ℝ :=
  A.mass ι * (OAI.NumberTheory.HeckeWeil.absDeg F * log N - m * B.ell)

/-- Upper-bound rate in units n² v `/2`. -/
def ceiling (F : Type) [Field F] [NumberField F] (C : ℝ) (B : Box)
    (ε w : ℝ) : ℝ :=
  B.vol * ((1 + 3*ε)*w + C*B.h*(rdLog F + log (2/B.ell)))

/-- Offer terms for one request on a grid. -/
structure Terms (P : Prizes D K μ) (C δ : ℝ)
    (σ : F →+* K) (B : Box)
    (w : ℝ) (n m M : ℕ)
    (A : Ap) (g : Grid) (o : Fin g.n → Offer) : Prop where
  available (i : Fin g.n) :
    Available P σ m (A.wedge (g.tilt i)) (slab B.band (g.tilt i)) (pad g M) (o i)
  deficit (i : Fin g.n) :
    (o i).e ≤ quota F m B.band A (g.tilt i) (2 * pad g M)
  entropy :
    (∑ i, (quota F m B.band A (g.tilt i) (2 * pad g M) - (o i).e)) / g.n ≤
      n * A.v * δ
  height :
    (∑ i, (o i).h) / g.n ≤
      (n : ℝ)^2 * A.v / 2 * (ceiling F C B A.eps w + δ)

open Tape (Modulus limFilter)

/-- Angular estimate for each fixed sequence, with absolute constant C
(multiplied in conclusion by geometric fit constant G). -/
def Pan (P : Prizes D K μ) (C : ℝ) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F]
    (σ : F →+* K) (B : Box) (M : Modulus)
    (A : ℕ → Ap) (g : ℕ → Grid) (G : ℝ), 1 ≤ G →
    (∀ᶠ i in limFilter, (g i).Fits G (A i)) →
    Tendsto (fun i => log (g i).n / Tape.n i) limFilter (𝓝 0) →
    Tendsto (fun i => (A i).v) limFilter (𝓝 0) →
    (∀ᶠ i in limFilter,
      ∃ p : Nat.Primes, p.val ^ (⌈(Tape.n i : ℝ) * B.h⌉₊) ∣ M.val i) →
    ∃ δ : ℕ → ℝ,
      (∀ i, 0 ≤ δ i) ∧ Tendsto δ limFilter (𝓝 0) ∧
      ∀ᶠ i in limFilter, ∃ o,
        Terms P (C*G) (δ i) σ B M.width (Tape.n i)
          ⌈(Tape.n i : ℝ) * B.h⌉₊ (M.val i) (A i) (g i) o

variable {B : TPM.Board D K} {u : Ultrafilter ℕ+}

/-- lift sample to Dusk day -/
abbrev Lift (B : TPM.Board D K) (u : Ultrafilter ℕ+) :=
  ∀ v : FinPlace K, TPM.Sample B u (.fin v) → Dusk.Day D.S v.1

def Lift.Good (l : Lift B u) : Prop :=
  ∀ v s, (l v s).f.map Dusk.State.pf = s.rep.u.toFilter

def means (T : TPM.Table B u) (l : Lift B u) : Means D.S K :=
  fun v => (T.mean (.fin v)).map (l v)

/-- Matrix budget and angular packets for any table. -/
def MarketTheorem : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
    (T : TPM.Table B u) (l : Lift B u), l.Good →
    ∃ P : Prizes D K (means T l), Pan P C

end OAI.NumberTheory.BSD.RADCOM.Rostrum
