module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Box
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Maps
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

set_option autoImplicit false
public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open Tape NumberField OAI.NumberTheory.RankCircuits Filter
open Digit.Pos (pull)
open PosLat (Same)

/-- Box laws for all Galois packet fields. -/
class BoxAPI : Prop where
  /-- Actual model lattice. -/
  box_val {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) (w : ℝ) (B : Box) (t : ℝ) :
    (box σ d w B t).val = boxRaw σ d w B t
  /-- Anchor bound. -/
  box_le {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) (w : ℝ) (B : Box)
      {t : ℝ} (ht : 0 ≤ t) :
    box σ d w B t ≤ PosLat.shift ⊥ t
  /-- Zero thickness. -/
  box_thin {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) (w : ℝ) {B : Box} (h : B.h = 0) (t : ℝ) :
    box σ d w B t ≤ ⊥
  /-- Monotonicity in box and duration. -/
  box_mono {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) (w : ℝ)
      {A B : Box} (hAB : A ≤ B) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    box σ d w A s ≤ box σ d w B t
  /-- Crossing to a thicker, translated box. -/
  box_cross {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (hu : Unram F p) (v : FinEmb F p) (g : Gal(F/ℚ))
      (d : Dim M) (w : ℝ) (k : ℤ)
      {A B : Box} (hb : A.band.translate (-(k:ℝ) * lg p) ≤ B.band)
      (hh : A.h < B.h) {t : ℝ} (ht : 0 ≤ t)
      (hlt : t < (B.h - A.h) * lg p * min A.nuLo (A.nuLo / (p.val:ℝ)^k)) :
    box (v.comp g.toAlgHom.toRingHom) d w A t ≤
      box (v.comp (frobeniusAt v ^ k * g).toAlgHom.toRingHom) d w B t
  /-- Suffix cutting. -/
  box_suffix {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) {w : ℝ} {B : Box}
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : Precise p w B (s+t)) :
    Same (box σ d w B (s+t) ⊔ PosLat.shift ⊥ s) (PosLat.shift (box σ d w B t) s)
  /-- Change of precision. -/
  pull_box_change {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) {w w' : ℝ} {B : Box}
      {t : ℝ} (ht : 0 ≤ t) (hw : Precise p w B t) (hw' : w ≤ w') :
    Same (pull (tapeDigit p F d w') ((Op.id F d).reduce (radix p w') (radix p w))
        (box σ d w B t))
      (box σ d w' B t)
  /-- Internal integral matrix pull. -/
  pull_box_matrix {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) {d e : Dim M} (C : Mat F d e) (w : ℝ) (B : Box) (t : ℝ) :
    pull (tapeDigit p F d w) ((Op.ofMatrix C).reduce (radix p w) (radix p w))
        (box σ e w B t) ≤ box σ d w B t
  /-- With coefficients of high valuation one can move into thinner boxes. -/
  pull_box_deep {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) {d e : Dim M} (C : Mat F d e)
      {s : ℝ} (hC : ∀ᶠ i in limFilter, ∀ j k, ‖σ (C i j k)‖ ≤ Real.exp (-s * n i))
      (w : ℝ) {A B : Box} (hb : A.band = B.band) (hh : A.h ≤ B.h)
      {t : ℝ} (ht : 0 ≤ t)
      (hlt : t < B.nuLo * (s - lg p * (B.h - A.h))) :
    pull (tapeDigit p F d w) ((Op.ofMatrix C).reduce (radix p w) (radix p w))
        (box σ e w B t) ≤ box σ d w A t
  /-- Restriction of color. -/
  pull_box_field {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      {G : Type} [Field G] [NumberField G] [IsGalois ℚ G]
      (f : F →+* G) (τ : FinEmb G p)
      {d e : Dim M} (C : Op F d G e)
      (hC : ∀ i (a : 𝓞 F) x, C i (a • x) = RingOfIntegers.mapRingHom f a • C i x)
      (w : ℝ) (B : Box) (t : ℝ) :
    pull (tapeDigit p F d w) (C.reduce (radix p w) (radix p w))
        (box τ e w B t) ≤ box (τ.comp f) d w B t
  /-- Other-prime radix. -/
  pull_box_other {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) (w : ℝ)
      {q : Nat.Primes} (h : p ≠ q) (s : ℝ) (B : Box) (t : ℝ) :
    Same (pull (tapeDigit p F d w)
        ((Op.scalar F d (radix q s).val).reduce (radix p w) (radix p w)) (box σ d w B t))
      (box σ d w B t)
  /-- Early death under the radix. -/
  pull_box_early {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) (w : ℝ) {B : Box}
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
      (hlt : t < (s - B.h * lg p) * B.nuLo) :
    pull (tapeDigit p F d w)
        ((Op.scalar F d (radix p s).val).reduce (radix p w) (radix p w))
        (box σ d w B t) ≤ ⊥
  /-- Box length. -/
  len_box {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) {w : ℝ} {B : Box}
      {t : ℝ} (ht : 0 ≤ t) (hw : Precise p w B t) :
    PosLat.len (box σ d w B t) = t * (d.ratio * B.mass)
  /-- Exact radix loss at sufficiently large durations. -/
  len_pull_box {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : FinEmb F p) (d : Dim M) {w : ℝ} {B : Box}
      {s t : ℝ} (hs : 0 ≤ s) (ht : (s + B.h * lg p) * B.nuHi < t)
      (hw : Precise p w B t) :
    PosLat.len (pull (tapeDigit p F d w)
        ((Op.scalar F d (radix p s).val).reduce (radix p w) (radix p w))
        (box σ d w B t)) = t * (d.ratio * B.mass) - s * (d.ratio * B.vol)
  /-- Period joint length (lower bound formulation). -/
  len_period {p : Nat.Primes} {M : WeightPlan}
      {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (hu : Unram F p) (v : FinEmb F p) {d : Dim M} {w : ℝ}
      {a h : ℝ} (hh : 0 ≤ h) {ι : Type} [Finite ι]
      {f : ι → Band} (hf : Band.Partition a (a + lg p) f)
      {t : ℝ} (ht : 0 ≤ t) (hw : ∀ i, Precise p w ((f i).box h) t)
      {x : (tapeDigit p F d w).Pos}
      (hx : ∀ (g : Gal(F/ℚ)) i,
        box (v.comp g.toAlgHom.toRingHom) d w ((f i).box h) t ≤ x) :
    t * (d.ratio * Module.finrank ℚ F * (h * lg p)) ≤ PosLat.len x

end OAI.NumberTheory.BSD.RADCOM.Witt
