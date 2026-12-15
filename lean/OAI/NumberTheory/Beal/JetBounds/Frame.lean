module

public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.JetBounds.BoundedProbes
public import OAI.NumberTheory.Beal.Jets.Prism

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Profile Filter NumberField

/-- A budget: how much energy (relative frequency × profile height),
how many shifts by p, and what precision (as a power of p). Divisibility
of this last integer simplifies an exact nilpotence argument. -/
structure Budget (p : Nat.Primes) where
  energy : ℝ
  pos : 0 < energy
  shifts : ℕ
  n : ℕ
  big : 4 ≤ n
  enough : ∃ d ≤ n, (p.val : ℝ) ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ d * d.factorial ∣ n

variable {p : Nat.Primes}

/-- Rectangular fundamental band for log-period log p. -/
def Period (p : Nat.Primes) (D : Band) : Prop := D.hi = p.val * D.lo

/-- Window profile (at floor zero, in relative frequency) respecting
the energy budget. Normalized to zero at nonpositive frequencies. -/
@[ext]
structure Strip (b : Budget p) where
  val : ℝ → ℝ
  win : Window 0 val
  low {r : ℝ} : 0 < r → r * val r ≤ b.energy
  off {r : ℝ} : r ≤ 0 → val r = 0

namespace Strip

variable {b : Budget p}
instance : CoeFun (Strip b) (fun _ => ℝ → ℝ) := ⟨val⟩

/-- Normalized mass. -/
def area (g : Strip b) : ℝ := ∫ r, g r ∂logHaar

/-- Constant height on a band, zero elsewhere. -/
def Flat (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ r, 0 < r → g r = D.up 0 t r

/-- Energy bound. -/
def Low (g : Strip b) (E : ℝ) : Prop := ∀ r, 0 < r → r * g r ≤ E

/-- Energy condition, for all radii in the indicated ratio range. -/
def Gate (a : Angle) (g₁ g₂ g : Strip b) : Prop :=
  ∀ {r₁ r₂ r : ℝ}, 0 < r → r₁+r₂=r →
    r₁ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r₂ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂

def Chord (t : ℝ) (f g h : Strip b) : Prop :=
  t ∈ Set.Icc 0 1 ∧ ∀ r, 0 < r → h r = (1-t)*f r + t*g r

end Strip

variable {ι : Type}

/-- A map inducing a ring hom on germs. -/
structure Coeff (u : Ultrafilter ι) (R : Type) (X : ι → Type)
    [CommRing R] [∀ i, CommRing (X i)] where
  rep : R → ∀ i, X i
  one : ∀ᶠ i in u, rep 1 i = 1
  add (a b) : ∀ᶠ i in u, rep (a+b) i = rep a i + rep b i
  mul (a b) : ∀ᶠ i in u, rep (a*b) i = rep a i * rep b i

variable {u : Ultrafilter ι}

/-- Multiplier action. -/
def Coeff.act {R : Type} {X : ι → Type} [CommRing R] [∀ i, CommRing (X i)]
    (C : Coeff u R X) (a : R) (i) : X i →+ X i :=
  .mulLeft (C.rep a i)

/-- Interpolation property, tested on readings in atomic alphabets. -/
def Curved {b : Budget p} {L : Series u} {I : Sector} {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Strip b → BProbe L I X) : Prop :=
  ∀ {t f g h}, Strip.Chord t f g h →
    ∀ {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
      (x : ∀ i, Y i → X i),
      Read.Interp t ((P f).raw.read x : Read L (fun i => Env.atom I (Y i)))
        ((P g).raw.read x) ((P h).raw.read x)

variable {K : Type} [Field K] [NumberField K]

/-- A frame: finite ring sequence with a literal map (global integers),
coefficient action (prism), main and ghost profile probes. -/
structure Frame (L : Series u) (P : Prism p K) (b : Budget p) where
  X : ι → Type
  [ring : ∀ i, CommRing (X i)]
  [finite : ∀ i, Finite (X i)]
  literal (i) : ModO K (p.val ^ b.n) →+* X i
  C : Coeff u P.R X
  compatible (a : 𝓞 K) : ∀ᶠ i in u, C.rep (P.of a) i = literal i (modO _ a)

  /-- Main profile reading. -/
  F (I : Sector) (g : Strip b) : BProbe L I X
  cap_F I g : (F I g).cap = b.n * (Module.finrank ℚ K * g.area)
  ceil_F I g {t} : (∀ r, 0 < r → g r ≤ t) → (F I g).Ceil t
  sup_F I {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → F I h = F I f ⊔ F I g
  cool_F I {f g} {t} : 0 ≤ t →
    (∀ r, 0 < r → g r = max 0 (f r - t)) → (F I f).cool t = F I g
  interp_F I : Curved (F I)
  /-- Saturation on the literal ring, for a rectangular fundamental period.
  We need only tiny energy. -/
  saturate I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val) →
    (F I g).pull (fun i => (literal i).toAddMonoidHom) = BProbe.tap t
  stable I g (x : ∀ i, X i) :
    (F I g).pull (fun i => .mulLeft (x i)) ≤ F I g
  teich I {c} (s : Slot p K) {f g} : P.isTeich c → c ≠ 0 →
    (∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) →
    (F I f).pull (C.act c) = F I g
  gate (a : Angle) {f g h} {W : World L} {x y : W.Val X} :
    Strip.Gate a f g h →
    W.Has (F a.left f).raw x →
    W.Has (F a.right g).raw y →
    W.Has ((F a.mid h).raw.focus a.all 0) (x * y)

  /-- Ghost, giving the ordinary window on literal arguments
  (identification required separately). Only at shifts ≤ the budget. -/
  ghost (s : Slot p K) (I : Sector) (g : Strip b) : BProbe L I X
  ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ F I g
  ghost_killed {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull (C.act (P.eta s)) = ⊥
  sup_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I {f g h} :
    (∀ r, 0 < r → h r = max (f r) (g r)) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I : Curved (ghost s I)
  cap_ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).cap ≤ g.area
  le_cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val / p.val ^ s.1) →
    g.area ≤ (ghost s I g).cap

attribute [instance] Frame.ring Frame.finite

end OAI.NumberTheory.Beal.Jets
