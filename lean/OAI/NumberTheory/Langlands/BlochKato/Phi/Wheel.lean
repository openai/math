module

public import OAI.NumberTheory.Langlands.BlochKato.Air.AirAPI
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArchBasic
import OAI.NumberTheory.Langlands.CorrInput
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Potential for windings

Common setup for Air (P9) and Coupon (P8).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

/-- A ticket commands a finite monotone scalar multiplier depending on a clear score. -/
structure Ticket {R : Arith} [R.Coherent] (Y : R.Bundle) where
  m : Score Y.Cut
  b : ℝ → ℝ

namespace Ticket
variable {R : Arith} [R.Coherent] {Y : R.Bundle} (T : Ticket Y)

structure Good (C : ℝ) : Prop where
  clear (t) : Y.Clear (T.m.ge t)
  mono : Monotone T.b
  fin : (Set.range T.b).Finite
  bounds (t) : T.b t ∈ Set.Icc 0 C

def mean : ℝ := ∫ t, T.b t ∂T.m.law

def m2 : ℝ := ∫ t, (T.b t)^2 ∂T.m.law

def pair (U : Ticket Y) : ℝ :=
  ∫ z, T.b z.1 * U.b z.2 ∂T.m.pairLaw U.m

end Ticket

section predictions
variable (f : F.G → Profile F.G)

def diag (g : F.G) : ℝ :=
  archDiag F (track (f g) g)

def kernel (g h : F.G) : ℝ :=
  archChord (track (f g) g) (track (f h) h)

def nbr (c g σ : F.G) : F.G := g * (σ * c * σ⁻¹)

def predict {R : Arith} [R.Coherent] {Y : R.Bundle} (w : ℝ)
    (c : F.G) (T : F.G → Ticket Y) : ℝ :=
  w * (∑ g, (f g).moment * (T g).mean) +
    (𝔼 g, (diag f g * (T g).m2 -
      𝔼 σ, kernel f g (nbr c g σ) * (T g).pair (T (nbr c g σ)))) / 2

end predictions

/-- A splitting of the profile family into legs, each leg belonging to a single label.
`split` below asks for any scalar weights, to avoid indexing at each label. -/
structure Split (F : GField) where
  I : Type
  [finite : Fintype I]
  r : I → F.G
  a : I → Profile F.G

attribute [instance] Split.finite

def whole (f : F.G → Profile F.G) : Split F :=
  ⟨F.G, id, f⟩

structure Split.Good (L : Split F) (f : F.G → Profile F.G) : Prop where
  split (u : F.G → ℝ≥0) : ∑ i, u (L.r i) • L.a i = ∑ g, u g • f g
  trackGood i : TrackGood (L.a i)
  label {i z} : L.a i z ≠ 0 → z.2 = L.r i
  unique {i j z} : L.a i z ≠ 0 → L.a j z ≠ 0 → i = j

/-- One leg narrower than one pitch. -/
def Split.Narrow (L : Split F) (p : Nat.Primes) : Prop :=
  ∀ i z z', L.a i z ≠ 0 → L.a i z' ≠ 0 → z.1.toAdd - z'.1.toAdd < logPrime p

structure Shape (f : F.G → Profile F.G) (w C : ℝ) : Prop where
  trackGood g : TrackGood (f g)
  label {g z} : f g z ≠ 0 → z.2 = g
  nonneg : 0 ≤ C
  fit : C * ∑ g, (f g).mass < w

/-- Across all bad primes: splittings as needed for all orbit savings. Outside
the bad set: unramified and collective support narrower than one pitch. -/
structure Plan (f : F.G → Profile F.G) (bad : Finset Nat.Primes)
    (L : bad → Split F) : Prop where
  good p : (L p).Good f
  narrow p : (L p).Narrow p
  ram : ramPrimes F ⊆ bad
  width {p} : p ∉ bad → ∀ g h z z', f g z ≠ 0 → f h z' ≠ 0 →
    z.1.toAdd - z'.1.toAdd < logPrime p

lemma Shape.whole_good {f : F.G → Profile F.G} {w C : ℝ}
    (hf : Shape f w C) : (whole f).Good f where
  split _ := rfl
  trackGood := hf.trackGood
  label := hf.label
  unique hx hy := (hf.label hx).symm.trans (hf.label hy)

structure Wheel (B : Base) (F : GField) where
  X : B.R.Bundle
  Y : B.R.Bundle
  S : Profile F.G → X.Cut
  w : ℝ

namespace Wheel
variable {B : Base} [B.R.Full] (W : Wheel B F)

structure Good : Prop where
  hs : IsActive (B.pal F) W.X 1 W.w W.S
  hy : W.Y.Neutral
  hr : W.Y.rank = 1

abbrev Z := W.X.tensor W.Y

def leg (a : Profile F.G) (T : Ticket W.Y) : W.Z.Cut :=
  (Sb.pair W.X.gen W.Y.gen).wound (fun t => W.S ((T.b t).toNNReal • a)) T.m

def legs (L : Split F) (T : F.G → Ticket W.Y) : L.I → W.Z.Cut :=
  fun i => W.leg (L.a i) (T (L.r i))

def total (f : F.G → Profile F.G) (T : F.G → Ticket W.Y) : W.Z.Cut :=
  ⨆ g, W.leg (f g) (T g)

def loss (p : Nat.Primes) (L : Split F) (T : F.G → Ticket W.Y) : ℝ :=
  (B.prime p).canSpec.loss W.Z (W.legs L T)

/-- Height plus slot losses. -/
def phi (f : F.G → Profile F.G) (bad : Finset Nat.Primes)
    (L : bad → Split F) (T : F.G → Ticket W.Y) : ℝ :=
  (W.Z.height (W.total f T)).toReal + ∑ p : bad, W.loss p (L p) T

end Wheel

end OAI.NumberTheory.Langlands.BlochKato.Phi

/-!
# Scalar mixes of profiles
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open Analysis.Langlands

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}


section
variable (a b : ℝ) (g h : ℝ → ℂ)

lemma corr_scale :
    timeCorr (fun x => a * g x) (fun x => b * h x) =
      fun x => (↑a * ↑b) * timeCorr g h x := by
  ext1 x
  rw [timeCorr, timeCorr, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp
  rw [map_mul, Complex.conj_ofReal]
  ring

lemma diag_scale :
    archDiag F (fun x => a * g x) = archDiag F g * a^2 := by
  rw [archDiag, archDiag, corr_scale, archDist_const_mul, archDist_const_mul]
  simp
  ring

lemma chord_scale :
    archChord (fun x => a * g x) (fun x => b * h x) = archChord g h * (a * b) := by
  rw [archChord, archChord, corr_scale, archDist_const_mul, archDist_const_mul]
  simp
  ring

lemma good_scale (hg : IsCorrInput g) : IsCorrInput (fun x => a * g x) :=
  hg.lipschitz_comp (lipschitzWith_smul (a : ℂ)) (mul_zero _)

end

lemma trackGood_smul (a : ℝ≥0) {g : Profile F.G} (hg : TrackGood g) :
    TrackGood (a • g) := by
  intro l
  convert good_scale a _ (hg l) using 1
  ext1 x
  rw [track, track, Profile.signal_smul, Profile.smul_apply, Complex.ofReal_mul]

variable (f : F.G → Profile F.G) {w C : ℝ}

/-- Mixture by nonnegative scalar coefficients. -/
def paint (u : F.G → ℝ) : Profile F.G :=
  ∑ g, (u g).toNNReal • f g

def Split.parts (L : Split F) (u : F.G → ℝ) : L.I → Profile F.G :=
  fun i => (u (L.r i)).toNNReal • L.a i

lemma moment_sum {ι : Type*} (s : Finset ι) (g : ι → Profile F.G) :
    (∑ i ∈ s, g i).moment = ∑ i ∈ s, (g i).moment :=
  map_sum (⟨⟨Profile.moment, Profile.moment_zero⟩, Profile.moment_add⟩ :
    Profile F.G →+ ℝ) g s

def paletteValue (w : ℝ) (c : F.G) (u : F.G → ℝ) : ℝ :=
  w * (∑ g, (f g).moment * u g) +
    (𝔼 g, (diag f g * (u g)^2 -
      𝔼 σ, kernel f g (nbr c g σ) * (u g * u (nbr c g σ)))) / 2

def Bounds (C : ℝ) (u : F.G → ℝ) : Prop := ∀ g, u g ∈ Set.Icc 0 C

variable {f} {u : F.G → ℝ}

namespace Shape
variable (hf : Shape f w C) (hu : Bounds C u)

include hf

lemma pos : 0 < w :=
  lt_of_le_of_lt (mul_nonneg hf.nonneg
    (Finset.sum_nonneg fun _ _ => Profile.mass_nonneg _)) hf.fit

include hu

lemma paint_fit : (paint f u).mass < w := by
  rw [paint, Profile.mass_sum]
  refine lt_of_le_of_lt ?_ hf.fit
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Profile.mass_smul, Real.coe_toNNReal _ (hu g).1]
  exact mul_le_mul_of_nonneg_right (hu g).2 (Profile.mass_nonneg _)

lemma paint_eval (z) : paint f u z = u z.2 * f z.2 z := by
  rw [paint, Profile.sum_apply, Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
  · rw [Profile.smul_apply, Real.coe_toNNReal _ (hu _).1]
  intro g _ hg
  rw [Profile.smul_apply, show f g z = 0 from not_ne_iff.mp fun h =>
    hg (hf.label h).symm, mul_zero]

lemma paint_track (g : F.G) :
    track (paint f u) g = fun x => u g * track (f g) g x := by
  ext1 x
  rw [track, track, Profile.signal_apply, Profile.signal_apply, hf.paint_eval hu]
  push_cast
  ring

lemma paint_good : TrackGood (paint f u) := by
  intro g
  rw [hf.paint_track hu]
  exact good_scale _ _ (hf.trackGood g g)

lemma value_eq (c : F.G) :
    paletteValue f w c u = w * (paint f u).moment + archCost F c (paint f u) := by
  rw [paletteValue, archCost]
  simp_rw [hf.paint_track hu, diag_scale, chord_scale]
  rw [paint, moment_sum]
  refine congrArg (fun x => w * x + _) ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Profile.moment_smul, Real.coe_toNNReal _ (hu g).1, mul_comm]

lemma paint_outside {bad : Finset Nat.Primes} {L : bad → Split F}
    (hp : Plan f bad L) {v : FinPlace F} (hv : v.p ∉ bad) :
    overlap v (paint f u) (paint f u) = 0 := by
  refine ThinOrbits.overlap_self (fun x y ho hx hy => orbit_close_unram
    ((notMem_ramPrimes F _).mp (fun h => hv (hp.ram h)) _ rfl) ho ?_)
  rw [hf.paint_eval hu] at hx hy
  have hx' := right_ne_zero_of_mul hx
  have hy' := right_ne_zero_of_mul hy
  exact abs_lt.mpr ⟨by rw [neg_lt, neg_sub]; exact hp.width hv _ _ _ _ hx' hy',
    hp.width hv _ _ _ _ hy' hx'⟩

end Shape

namespace Split

lemma of_part_ne {L : Split F} {i z} (h : L.parts u i z ≠ 0) : L.a i z ≠ 0 :=
  right_ne_zero_of_mul h

namespace Good

variable {L : Split F} (hl : L.Good f) (u : F.G → ℝ)

include hl

lemma sum_parts : ∑ i, L.parts u i = paint f u :=
  hl.split (fun g => (u g).toNNReal)

lemma cross {v : FinPlace F} (hn : L.Narrow v.p) :
    crossSum v (L.parts u) = overlap v (paint f u) (paint f u) / 2 := by
  rw [crossSum, hl.sum_parts, Finset.sum_eq_zero, sub_zero]
  intro i _
  refine ThinOrbits.overlap_self fun x y ho hx hy => ?_
  have h := of_part_ne hx
  have h' := of_part_ne hy
  refine Prod.ext (ho.close (abs_lt.mpr ⟨?_, hn i _ _ h' h⟩)).1
    ((hl.label h).trans (hl.label h').symm)
  rw [neg_lt, neg_sub]
  exact hn i _ _ h h'

end Good
end Split
end OAI.NumberTheory.Langlands.BlochKato.Phi

/-!
# Scalar price identity with leg charges
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}


section
variable {ι : Type*} [Fintype ι] (p : Nat.Primes) (a : ι → Profile F.G)

/-- The scalar tuple charge at p. -/
def ink : ℝ :=
  ∑ v : AbovePrime F p, (Place.finite v.val).weight * crossSum v.val a

lemma integral_crossSum [Arith.HaveGroupingKit] (B : Base) [B.Regular] :
    (∫ e, crossSum (B.sector p e F) a ∂(B.prime p).law) = ink p a := by
  let s (v : AbovePrime F p) := {e | B.sector p e F = v.val}
  have hs v : MeasurableSet (s v) :=
    ((B.isLocallyConstant_sector p F).isClopen_fiber _).isOpen.measurableSet
  let d (v : AbovePrime F p) := (s v).indicator (fun _ => crossSum v.val a)
  have eq : (fun e => crossSum (B.sector p e F) a) = fun e => ∑ v, d v e := by
    funext e
    rw [Finset.sum_eq_single_of_mem ⟨_, B.p_sector p e F⟩ (Finset.mem_univ _)]
    · simp [d, s]
    · exact fun v _ ne => Set.indicator_of_notMem
        (show e ∉ s v from fun h => ne (Subtype.ext h.symm)) _
  rw [eq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator_const _ (hs v), smul_eq_mul, B.prob_sector p _ v.property]
  · exact fun v _ => (integrable_const _).indicator (hs v)

lemma crossSum_nonneg (v : FinPlace F) : 0 ≤ crossSum v a := by
  rw [crossSum, overlap_sum_left]
  refine div_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun i hi => ?_)) (by norm_num)
  rw [overlap_sum_right]
  exact Finset.single_le_sum (f := fun j => overlap v (a i) (a j))
    (fun j _ => overlap_nonneg ..) hi

lemma ink_smul (b : ℝ≥0) : ink p (fun i => b • a i) = ink p a * (b : ℝ)^2 := by
  rw [ink, ink, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [crossSum, crossSum, ← Finset.smul_sum]
  simp_rw [overlap_smul_left, overlap_smul_right, ← Finset.mul_sum]
  ring

end

lemma Split.ink_const (L : Split F) (p : Nat.Primes) {b : ℝ} (hb : 0 ≤ b) :
    ink p (L.parts fun _ => b) = ink p L.a * b^2 := by
  simpa [Real.coe_toNNReal _ hb] using! ink_smul p L.a b.toNNReal

variable {bad : Finset Nat.Primes} {L : bad → Split F}

lemma tsum_places {q : FinPlace F → ℝ} (hq : ∀ v, v.p ∉ bad → q v = 0) :
    (∑' v, q v) = ∑ p : bad, ∑ v : AbovePrime F p, q v := by
  classical
  let k (i : Σ p : bad, AbovePrime F p) := i.2.val
  have hk : Function.Injective k := by
    rintro ⟨p, v⟩ ⟨r, w⟩ h
    have e : p = r := Subtype.ext (v.property.symm.trans
      ((congrArg _ h).trans w.property))
    subst r
    rw [show v = w from Subtype.ext h]
  rw [tsum_eq_sum (s := Finset.univ.image k), Finset.sum_image hk.injOn,
    Fintype.sum_sigma]
  exact fun v hv => hq _ (fun h => hv (Finset.mem_image.mpr
    ⟨⟨⟨_, h⟩, v, rfl⟩, Finset.mem_univ _, rfl⟩))

variable {f : F.G → Profile F.G} {w C : ℝ} {u : F.G → ℝ}

lemma Shape.ink_total (hf : Shape f w C) (hu : Bounds C u) (hp : Plan f bad L) :
    (∑ p : bad, ink p ((L p).parts u)) =
      (∑' v : FinPlace F, (Place.finite v).weight *
        overlap v (paint f u) (paint f u)) / 2 := by
  rw [tsum_places (bad := bad)]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [(hp.good p).cross, mul_div_assoc]
    rw [v.property]
    exact hp.narrow _
  · intro v hv
    rw [hf.paint_outside hu hp hv, mul_zero]

class PriceKit : Prop extends Arith.HaveCanSpec, Arith.HaveGroupingKit,
  PricingTheory, ArchPriceTheory

def Mirror (c : F.G) : Prop :=
  ∃ φ : F →+* ℂ, NumberField.ComplexEmbedding.IsConj φ c

namespace Wheel.Good

variable [PriceKit] {B : Base} [B.Regular] [B.R.Full] [B.R.Ambient]
  {W : Wheel B F} (hw : W.Good)

include hw

lemma arch (pos : 0 < W.w) : ArchPrice F :=
  ArchPriceTheory.formula F (hw.hs.spectrum
    (Base.Regular.pal_good B F (fun _ => inferInstance)) one_pos pos)


lemma paid {a : Profile F.G} (ha : TrackGood a) (hm : a.mass < W.w) :
    -W.X.d (W.S a) = ((W.w * a.moment + intercept F a : ℝ) : EReal) := by
  have ap := hw.arch ((Profile.mass_nonneg _).trans_lt hm)
  rw [(hw.hs.priced (Base.Regular.pal_good B F (fun _ => inferInstance))).exact_price _ hm,
    EReal.coe_one, one_mul, price, ← EReal.coe_ennreal_toReal (ap.finite ha),
    ← EReal.coe_add]
  congr 1
  rw [intercept]
  ring

lemma cash {a : Profile F.G} (ha : TrackGood a) (hm : a.mass < W.w) :
    W.X.Rational (W.S a) := by
  rw [← Arith.Bundle.d_ne_bot, ← neg_neg (W.X.d _), hw.paid ha hm]
  rw [← EReal.coe_neg]
  exact EReal.coe_ne_bot _

lemma scalar (hf : Shape f W.w C) (hp : Plan f bad L)
    (hu : Bounds C u) {c : F.G} (hc : Mirror c) :
    (W.X.height (W.S (paint f u))).toReal + ∑ p : bad, ink p ((L p).parts u) =
      paletteValue f W.w c u := by
  obtain ⟨φ, hc⟩ := hc
  rw [hf.value_eq hu, ← (hw.arch hf.pos).arch hc (hf.paint_good hu), ← hf.ink_total hu hp,
    ← EReal.toReal_coe_ennreal, hw.hs.neutral.coe_height,
    hw.paid (hf.paint_good hu) (hf.paint_fit hu), EReal.toReal_coe, add_assoc]

end Wheel.Good
end OAI.NumberTheory.Langlands.BlochKato.Phi
