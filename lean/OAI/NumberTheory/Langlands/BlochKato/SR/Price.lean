module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky

/-!
# Price menu at venues

A fixed set of relative reading patterns for the assays. Relative
temperatures in this interface are 1 (absorb any magnitude into age).

* Pure cooling along a column of markers (also axis).
* Bare pulse for transferring the main degree bound. Price can lose a
  uniformly controlled amount.
* Pulses with marker masks. These avoid the loss.
* Tightness: private-meter versions with masks.
* Endpoints: a family of bare pulses with private meters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

namespace Screen

variable (T : Screen B S) (i : T.I)

abbrev Letter := B.D.W (T.k i)
abbrev Block := Entries n → T.Letter i

/-- Oriented reading family. -/
def hidden (B : Movie K n m) (o : Bool) :=
  if o then B.Y.opposite B.τ else B.Y

/-- Block reading in vertical frame. -/
def O (o : Bool) (g : T.Label i) (y : T.Y i) : T.Block i :=
  blockRead (B := B) ((hidden B o).O _ g) y

/-- Block reading in horizontal frame. -/
def tilde (o : Bool) (g : T.Label i) (y : T.Y i) : T.Block i :=
  blockRead (B := B) ((hidden B o).tilde B.τ _ g) y

/-- Relative transport matrix. -/
def V (g : T.Label i) : Matrix (Entries n) (Entries n) (T.Letter i) :=
  blowUp n (B.τ.V _ g)

/-- One twist term. Sign by side: vertical (true) uses positive powers. -/
def twist (v : Bool) (e : ℕ) (g : T.Label i) : T.Letter i :=
  ((B.F.omega _ (if v then g else g⁻¹)).val)^e

/-- Total heat rate of a register. -/
def size (a : T.R) := mass n m + speed n * Fintype.card a.ι

end Screen


/-- Masked term: coefficient, twist, then either frame of reading. -/
def MaskedTerm (T : Screen B S) (o v : Bool) (i : T.I)
    (φ : T.Label i → T.Y i → T.Block i) : Prop :=
  ∃ e ∈ Set.Icc B.d T.top, ∃ (c : T.Letter i) (h : Bool), ∀ g y, φ g y =
    (c * T.twist i v e g) • (if h then T.tilde i o g y else T.O i o g y)


namespace Brush

variable (t : Brush T (T.reg · a))

/-- Axis heat. Charge M = squared speed. -/
def Warm (M : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ℝ),
    0 ≤ s ∧ M = s^2 * (speed n * Fintype.card ι) ∧
    ∀ i g, ∃ φ : T.reg i a → ι → T.Letter i,
      Function.Surjective φ ∧ (∀ x y, φ (x+y) = φ x + φ y) ∧
      t i g = Tone.single φ s

/-- Cooling along a column in the markers. Charge M = squared speed. -/
def Cool (M : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ℝ),
    0 ≤ s ∧ M = s^2 * (speed n * Fintype.card ι) ∧
    ∀ i, ∃ φ : (ι → T.Letter i) → a.ι → T.Letter i,
      Function.Injective φ ∧ (∀ x y, φ (x+y) = φ x + φ y) ∧
      ∀ g (x y : T.reg i a), t i g x y = by
        classical
        exact if x ≠ y ∧ ∃ v, y = x + (0, φ v) then -s else 0

/-- Bare relative reading, at block rate 1. -/
def Bare (o : Bool) : Prop :=
  ∀ i, ∃ c d : (a.ι → T.Letter i) → T.Block i,
    (∀ x y, c (x+y) = c x + c y) ∧ (∀ x y, d (x+y) = d x + d y) ∧
    ∀ g, t i g = Tone.single (A := (T.reg i a).lab)
      (fun x => T.O i o g x.1 + c x.2 + (T.V i g).mulVec (d x.2)) 1

/-- Stack of relative readings using the markers as independent masks. -/
def Masked (o v : Bool) (M : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), M = Fintype.card ι ∧
    ∀ i, ∃ (ν : (a.ι → T.Letter i) → ι → T.Block i)
           (φ : ι → T.Label i → T.Y i → T.Block i),
      Function.Surjective ν ∧ (∀ x y, ν (x+y) = ν x + ν y) ∧
      (∀ j, MaskedTerm T o v i (φ j)) ∧
      ∀ g, t i g = Tone.single (A := (T.reg i a).lab) (fun x j => ν x.2 j + φ j g x.1) 1

variable (u : Brush T (T.plus · a))

/-- Tightness probe with one mask on private meter. -/
def Probe (o v : Bool) : Prop :=
  ∀ i, ∃ φ : T.Label i → T.Y i → T.Block i, MaskedTerm T o v i φ ∧
    ∀ g, u i g = Tone.single (A := (T.plus i a).lab) (fun x => x.2 + φ g x.1.1) 1


/-- Endpoint assay reading with private meter (bare). -/
def Launch (o : Bool) : Prop :=
  ∀ i, ∃ d : (a.ι → T.Letter i) → T.Block i, (∀ x y, d (x+y) = d x + d y) ∧
    ∀ g, u i g =
      Tone.single (A := (T.plus i a).lab) (fun x => T.tilde i o g x.1.1 + d x.1.2 + x.2) 1

/-- Strength in squared units. -/
structure Strength {T : Screen B S} {Y} (t : Brush T Y) (M : ℝ) : Prop where
  good i g : (t i g).Good
  nonneg : 0 ≤ M
  norm i g : dist ((t i g).state (T.E i).X) 0 ^ 2 = M

theorem Strength.limited {Y} {t : Brush T Y} {M} (h : t.Strength M) :
    t.Limited (Real.sqrt M) :=
  ⟨h.good, fun i g => by rw [← h.norm i g, Real.sqrt_sq dist_nonneg]⟩

end Brush

/-- Narrow, hue condition, nonnegative; pitch and hue only. -/
structure Patch (T : Screen B S) (f : Age B.C.base.G) : Prop where
  short : Surface.Short f
  hue : T.music.PureColor f
  nonneg : 0 ≤ f

/-- Thickness limitation for mask prices. -/
def Thin (T : Screen B S) (v : Bool) (f : Age B.C.base.G) : Prop :=
  ∀ z, (if v then Age.u z * f z else f z) ≤ 2 * T.d


/-- Input format for private-family experiments. -/
structure Edit.Drill (q : Edit T a) : Prop where
  vacant : q.age = 0
  quiet : q.rel = 0
  speed j : q.speed j = 1
  axis : ∃ M, q.axis.Warm M
  patch j : Patch T (q.ages j)
  apart : Pairwise (fun i j => q.ages i ⊓ q.ages j = 0)

namespace Venue

/-- A price including validity of the edit. -/
structure Buys (A : Venue T) (o : Bool) (q : Edit T a) (χ : ℝ) : Prop where
  valid : q.Valid
  pays : A.Guarantees o q χ

def RelDeal (A : Venue T) (o : Bool) (t : Brush T (T.reg · a)) (M : ℝ)
    (f : Age B.C.base.G) (χ : ℝ) : Prop :=
  t.Strength M ∧ A.Buys o (.single 0 0 f t) χ

/-- Price menu. -/
structure Prices (A : Venue T) : Prop where
  axis {a : T.R} {t : Brush T (T.reg · a)} {M} :
    t.Warm M ∨ t.Cool M → t.Strength M ∧ ∀ o u, A.Buys o (.single u t 0 0) 0
  cool {a : T.R} {t : Brush T (T.reg · a)} {M} (o) {f} :
    t.Cool M → 0 ≤ f → Surface.Short f →
    A.RelDeal o t M f (M * T.music.cost f)
  masked {a : T.R} {t : Brush T (T.reg · a)} {M o v f} :
    t.Masked o v M → Patch T f → Thin T v f →
    A.RelDeal o t M f (M * T.music.cost f)

  bare {a : T.R} {t : Brush T (T.reg · a)} {o f} {L : ℝ} :
    t.Bare o → 0 ≤ f → T.music.Narrow f → (∀ z, f.sig z ≤ L) →
    A.RelDeal o t 1 f (T.music.cost f - T.price * T.size a * L^2)
  probe {a : T.R} {q : Edit T a} {o v} :
    q.Drill → (∀ j, (q.priv j).Probe o v) → (∀ j, Thin T v (q.ages j)) →
    A.Buys o q (∑ j, T.music.cost (q.ages j))
  launch {a : T.R} {q : Edit T a} {o} {L : ℝ} :
    q.Drill → (∀ j, (q.priv j).Launch o) → (∀ j z, (q.ages j).sig z ≤ L) →
    A.Buys o q (∑ j,
      (T.music.cost (q.ages j)
        - T.price * (T.size a + Fintype.card q.Id) * L^2))

end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR
