module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Matrix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine

/-!
# Working laws of the first tapes

Those laws used outside the constructor of the first tapes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open OrdFrame Digit Mixed Filter _root_.MeasureTheory
open scoped _root_.Topology Ac

variable {o : OrdFrame} {T : PlaceTower} {F K : GField}

/-- Extend matrix coefficients. -/
def extend {m l : o.Axes} (h : F ≤ K) (A : Mat F m l) : Mat K m l :=
  fun n => (A n).map (NumberField.RingOfIntegers.mapRingHom (GField.incl h))

namespace Machine

variable (M : Machine o T)

/-- Amplification from a smaller coefficient field. -/
structure Album (h : F ≤ K) where
  I : Type
  [finite : Finite I]
  card : F.d * Nat.card I = K.d
  copy (m : o.Axes) (W : o.Width) : Series I (tape F m W) (tape K m W)
  row {m l : o.Axes} {U V : o.Width} {A : Mat F m l} :
    Bound A (U.w - V.w) →
    (copy m U).Pairs (copy l V) (row U V A) (row U V (extend h A))

  refine_slot {m : o.Axes} {W : o.Width} {f : Profile F.G} : f.Step →
    ((copy m W).map M.gen).up (M.slot F m W f) = M.slot K m W (refineSlot h f)

attribute [instance] Album.finite


/-- Generic slot laws before price sharpening. -/
structure Slots : Prop where
  slot_rank {F : GField} {m : o.Axes} {W : o.Width} {f : Profile F.G} : f.Step →
    rk (M.slot F m W f) = m.r F * min W.w f.mass
  slot_sup {F : GField} {m : o.Axes} {W : o.Width} {f g : Profile F.G} : f.Step → g.Step →
    M.slot F m W (f ⊔ g) = M.slot F m W f ⊔ M.slot F m W g
  slot_fin {F : GField} {m : o.Axes} {W : o.Width} {f : Profile F.G} : f.Step →
    M.h (M.slot F m W f) < ⊤
  slot_cost {F : GField} {m : o.Axes} {W : o.Width} (b : Bin F) : b.profile.mass ≤ W.w →
    M.h (M.slot F m W b.profile) ≤ ↑(m.ρ * b.ω * b.fee (M.C F) W.w)
  rad_slot {F : GField} {m : o.Axes} {U W : o.Width} {i} {f : Profile F.G} :
    Hop U.w W.w i → f.Step →
    (M.gen.map (rad F m U W i)).push (M.slot F m U f) = M.slot F m W f
  row_slot {F : GField} {m l : o.Axes} {U V : o.Width} {A : Mat F m l} {f : Profile F.G} :
    Bound A (U.w - V.w) → f.Step →
    (M.gen.map (row U V A)).push (M.slot F m U f) ≤ M.slot F l V f
  amp {F K : GField} (h : F ≤ K) : Nonempty (M.Album h)

end Machine

section pair

variable {p : Nat.Primes} (ι : F →+* Cp p)

/-- Slit integral of pairwise colength, already normalized by (i!)². -/
def printRun (f g : Profile F.G) (H : ℝ) (i : ℕ) : ℝ :=
  ∫ u in slit p, Real.exp u *
    (boxReal p (AinfOrder p F ⧸ (slotIdeal ι f 0 H i u ⊔ slotIdeal ι g 0 H i u)) /
      (i.factorial : ℝ)^2)

/-- Rank after multiplying by ρ. -/
def printLimit (o : OrdFrame) (f g : Profile F.G) (H : ℝ) : ℝ :=
  limUnder o.U.f (printRun ι f g H)

/-- Convergence input for pair tests. -/
def PrintValid (o : OrdFrame) : Prop :=
  ∀ {f g : Profile F.G}, f.Step → g.Step → ∀ {H}, 0 ≤ H →
    Tendsto (printRun ι f g H) o.U.f (𝓝 (printLimit ι o f g H))

end pair

namespace Machine

variable (M : Machine o T)
variable {p : Nat.Primes} {n : ℕ} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)

/-- Local pair tests for slots whose join still fits. -/
structure Tests (fit : ℝ → Profile F.G → Prop) : Prop where
  printValid : PrintValid (through T h v) o
  cross {m : o.Axes} {W : o.Width} {f g : Profile F.G} {a b} :
    f.Step → g.Step → fit W.w f → fit W.w g → a ≤ b →
    Sees o (through T h v) f g (b-a) →
    M.sp n v.1 (M.slot F m W f) a b ≤ M.sp n v.1 (M.slot F m W g) a b
  meet {m : o.Axes} {W : o.Width} {f g : Profile F.G} {a b} :
    f.Step → g.Step → fit W.w (f ⊔ g) → a ≤ b →
    rk (M.sp n v.1 (M.slot F m W f) a b ⊓ M.sp n v.1 (M.slot F m W g) a b) =
      m.ρ * printLimit (through T h v) o f g (b-a)

/-- Intersection with an index kernel. -/
def loss (m : o.Axes) (W : o.Width) (n) (v : FinPlace (T.K n)) (f : Profile F.G)
    (i : Ix) (H : ℝ) : ℝ :=
  rk (M.sp n v (M.slot F m W f) 0 H ⊓ M.sp n v (M.index F m W i) 0 H)

/-- Pre-price laws. -/
structure Medium : Prop extends M.Slots where
  activated {F : GField} {n : ℕ} {p : Nat.Primes} (h : F ≤ T.K n)
      (v : AbovePrime (T.K n) p) :
    M.Tests h v (fun w f => Active p f w)
  increment {F : GField} {m : o.Axes} {W : o.Width} {n : ℕ}
      {p : Nat.Primes} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
      {f : Profile F.G} (B : Cover p f) {t a b} :
    f.Step → B.charge ≤ t → t ≤ W.w → a ≤ b →
    b - a ≤ (t - B.charge) * Real.exp B.x →
    M.sp n v.1 (M.slot F m W f) a b ≤
      M.sp n v.1 (M.index F m W (Finsupp.single p t)) a b
  loss_ge {F : GField} {m : o.Axes} {W : o.Width} {n : ℕ}
      {p : Nat.Primes} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
      {f : Profile F.G} {i : Ix} :
    f.Step → Active p f W.w → 0 ≤ i → i.degree ≤ W.w →
      ∀ᶠ H in atTop, m.r F * f.moment * i p ≤ M.loss m W n v.1 f i H

/-- Width-affine slope. -/
def Affine (F : GField) : Prop :=
  ∀ (m : o.Axes) (U W : o.Width) (f : Profile F.G), f.Step →
    f.mass < U.w → f.mass < W.w →
    M.h (M.slot F m U f) =
      M.h (M.slot F m W f) + ↑(m.r F * f.moment * (U.w - W.w))

end Machine

section matrix
open _root_.NumberField

variable {p : Nat.Primes} (ι : F →+* Cp p)
variable {m l : o.Axes} (A : Mat F m l)

local notation "S" => AinfOrder p F

/-- Literal coefficient test for a local crossing, in the step-profile slot model. -/
def Steers (f g : Profile F.G) (H : ℝ) : Prop :=
  ∀ᶠ i in o.U.f, ∀ u ∈ slit p, ∀ j k x,
    x ∈ slotIdeal ι g 0 H i u →
      algebraMap (𝓞 F) S (A i j k) * x ∈ slotIdeal ι f 0 H i u

/-- Almost surjective on the model quotient; suffices for a monomorphism
on the local slot. -/
def Plenty (f : Profile F.G) (H : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, o.Trend p (fun i => k i) 0 ∧
    ∀ᶠ i in o.U.f, ∀ u ∈ slit p, ∀ x : m.ι i → S, ∃ y : l.ι i → S,
      ∀ j, ((A i).map (algebraMap (𝓞 F) S)).mulVec y j -
        (p.val : S)^(k i) * x j ∈ slotIdeal ι f 0 H i u

end matrix

namespace Machine

variable (M : Machine o T)
variable {n : ℕ} {p : Nat.Primes} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)

/-- Post-price matrix tests. -/
structure RowTests : Prop where
  sends {m l : o.Axes} {U W : o.Width} {f g : Profile F.G} {a b} {A : Mat F m l} :
    Bound A (U.w - W.w) →
    f.Step → g.Step → f.mass ≤ U.w → g.mass ≤ W.w → a ≤ b →
    Steers (through T h v) A f g (b-a) →
    (((M.win n v.1).map (row U W A)).seg a b).push
        (M.sp n v.1 (M.slot F m U f) a b) ≤
      M.sp n v.1 (M.slot F l W g) a b
  mono {m l : o.Axes} {U W : o.Width} {f : Profile F.G} {a b} {A : Mat F m l} :
    Bound A (U.w - W.w) → f.Step → f.mass ≤ U.w → f.mass ≤ W.w → a ≤ b →
    Plenty (through T h v) A f (b-a) →
    M.sp n v.1 (M.slot F m U f) a b ⊓ (((M.win n v.1).map (row U W A)).seg a b).ker = ⊥

/-- Post-price laws. -/
structure Full : Prop extends M.Medium where
  affine (F : GField) : M.Affine F
  tests {n' p' F'} (h' : F' ≤ T.K n') (v' : AbovePrime (T.K n') p') :
    M.Tests h' v' (fun w f => f.mass ≤ w)
  rowTests {n' p' F'} (h' : F' ≤ T.K n') (v' : AbovePrime (T.K n') p') :
    M.RowTests h' v'
  loss_eq {F' : GField} {n' p'} (h' : F' ≤ T.K n') (v' : AbovePrime (T.K n') p')
      {m : o.Axes} {W : o.Width} {f : Profile F'.G} {i : Ix} :
    f.Step → 0 ≤ i → f.mass + i.degree ≤ W.w →
      ∀ᶠ H in atTop, M.loss m W n' v'.1 f i H = m.r F' * f.moment * i p'

/-- Upgrade precision after pricing. -/
def Primed : Prop :=
  (∀ j, M.Affine (T.K j)) → M.Full

end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
