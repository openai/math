module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Zoom field calculus on the cylinder: definitions

* `KModel`: a compatibility criterion giving smooth composition, with
  no quantitative loss parameter to track over compact sets.
* `kEderiv`, `kQderiv`, `kRderiv` in the same frame conventions as
  `Ederiv` (etc.), defined via ambient derivatives.
* `kDderiv`, `kPeel` on the tube.
* Round measures `kArea2`, etc., `kHalf3` on the closed hemisphere.
* `seeZ`, `kExtend`: extension from the closed half by extrapolation.

For the reflecting argument. These abstractions are also useful outside
the principal cylinder (e.g., exterior calculations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc

variable [Zoom] {n : ℕ}

instance : KClose (KSph n) := KClose.subtype _

lemma KSph.kClose_iff {p : ℝ} {x y : KSph n} :
    kClose p x y ↔ Price p (x.1 - y.1) := Iff.rfl

lemma KSph.mem_kBall_iff {p : ℝ} {x y : KSph n} :
    x ∈ kBall p y ↔ x.1 ∈ disc p y.1 := Iff.rfl

/-- Closed physical hemisphere. -/
@[expose] def KS3.half : Set KS3 := {q | 0 ≤ KS3.z q}

/-- Compatibility of the width structure with raw representatives.
We ask for a separating, liftable distance realizing our scales;
also, thickenings of compact sets must fit in compact sets. -/
class KModel (A : Type) {R : Type} [Reps A R] [KClose A] : Prop where
  dist : ∃ d : A × A → K, Lifts d ∧ (∀ x y, d (x, y) = 0 ↔ x = y) ∧
           ∀ p x y, Price p (d (x, y)) ↔ kClose p x y
  crop : ∀ p (s : Set A), CompactZ s → ∃ t, CompactZ t ∧ kThick p s ⊆ t

/-! ## Differentiation -/

@[expose] def kQframe (i : Fin 3) (q : KS3) : Fin 4 → K :=
  KS3.basisAt q (Pi.single i 1)

@[expose] def kEframe (i : Fin 4) (x : KESU) : K × (Fin 4 → K) :=
  Fin.cases (1, 0) (fun j => (0, kQframe j x.2)) i

@[expose] def kRframe (i : Fin 3) (x : KS2) : Fin 3 → K :=
  cross3 (Pi.single i 1) x.1

section

variable {B : Type} [Sub B] [SMul K B] [Prices B]

@[expose] def kQderiv (i : Fin 3) (f : KS3 → B) (x : KS3) : B :=
  difZ (fun a => f (KSph.toSph a)) x.1 (kQframe i x)

@[expose] def kQderivs (is : List (Fin 3)) (f : KS3 → B) : KS3 → B :=
  is.foldr kQderiv f

@[simp] lemma kQderivs_nil (f : KS3 → B) : kQderivs [] f = f := rfl

lemma kQderivs_cons (i : Fin 3) (is : List (Fin 3)) (f : KS3 → B) :
    kQderivs (i :: is) f = kQderiv i (kQderivs is f) := rfl

@[expose] def kEderiv (i : Fin 4) (f : KESU → B) (x : KESU) : B :=
  difZ (fun a : K × (Fin 4 → K) => f (a.1, KSph.toSph a.2)) (x.1, x.2.1) (kEframe i x)

@[expose] def kEderivs (is : List (Fin 4)) (f : KESU → B) : KESU → B :=
  is.foldr kEderiv f

@[simp] lemma kEderivs_nil (f : KESU → B) : kEderivs [] f = f := rfl

lemma kEderivs_cons (i : Fin 4) (is : List (Fin 4)) (f : KESU → B) :
    kEderivs (i :: is) f = kEderiv i (kEderivs is f) := rfl

@[expose] def kRderiv (i : Fin 3) (f : KS2 → B) (x : KS2) : B :=
  difZ (fun a => f (KSph.toSph a)) x.1 (kRframe i x)

@[expose] def kRderivs (is : List (Fin 3)) (f : KS2 → B) : KS2 → B :=
  is.foldr kRderiv f

@[simp] lemma kRderivs_nil (f : KS2 → B) : kRderivs [] f = f := rfl

lemma kRderivs_cons (i : Fin 3) (is : List (Fin 3)) (f : KS2 → B) :
    kRderivs (i :: is) f = kRderiv i (kRderivs is f) := rfl

@[expose] def kDderiv (i : Fin 4) (f : (Fin 4 → K) → B) (x : Fin 4 → K) : B :=
  difZ f x (Pi.single i 1)

@[expose] def kDderivs (is : List (Fin 4)) (f : (Fin 4 → K) → B) : (Fin 4 → K) → B :=
  is.foldr kDderiv f

@[simp] lemma kDderivs_nil (f : (Fin 4 → K) → B) : kDderivs [] f = f := rfl

lemma kDderivs_cons (i : Fin 4) (is : List (Fin 4)) (f : (Fin 4 → K) → B) :
    kDderivs (i :: is) f = kDderiv i (kDderivs is f) := rfl

open Classical in
/-- Divide by `kZ` across the wall, assigning the inward derivative there.
Used on functions vanishing on the wall. -/
@[expose] def kPeel (f : (Fin 4 → K) → B) (x : Fin 4 → K) : B :=
  if kZ x = 0 then difZ f x (vecT 0 (-space x)) else (kZ x)⁻¹ • f x

end

@[expose] def KS2.grad (f : KS2 → K) (x : KS2) : Fin 3 → K :=
  cross3 (fun i => kRderiv i f x) x.1

lemma smul_kPeel {B : Type} [AddCommGroup B] [Module K B] [Prices B]
    {f : (Fin 4 → K) → B} {x : Fin 4 → K} (h : kZ x = 0 → f x = 0) :
    kZ x • kPeel f x = f x := by
  by_cases hz : kZ x = 0
  · rw [hz, zero_smul, h hz]
  · rw [kPeel, ite_eq_right hz, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-! ## Sphere measures -/

open MeasureTheory

/-- Finite with the desired real integral correspondence. -/
@[expose] def KSph.MeasureSpec (m : Measure (sph n)) (μ : MeasureZ (KSph n)) : Prop :=
  μ.Finite ∧
    ∀ (f : KSph n → K) (g : Hy (sph n → ℝ)), ModelsOn f g μ.set → Ev (Integrable g m) →
      Reads (integralZ μ f) (∫ x, g x ∂m)

@[expose] def KSph.measure (s : Set (KSph n)) (m : Measure (sph n)) : MeasureZ (KSph n) :=
  MeasureZ.choose s (KSph.MeasureSpec m)

@[expose] def kArea (n : ℕ) : MeasureZ (KSph n) :=
  KSph.measure Set.univ (sph.area n)

@[expose] def kProb (n : ℕ) : MeasureZ (KSph n) :=
  KSph.measure Set.univ (sph.prob n)

abbrev kArea2 : MeasureZ KS2 := kArea 2
abbrev kArea3 : MeasureZ KS3 := kArea 3
abbrev kProb2 : MeasureZ KS2 := kProb 2
abbrev kProb3 : MeasureZ KS3 := kProb 3

@[expose] def kHalf3 : MeasureZ KS3 :=
  KSph.measure KS3.half (area3.restrict {x | 0 ≤ S3.z x})

lemma kArea_set (n : ℕ) : (kArea n).set = Set.univ := rfl
lemma kProb_set (n : ℕ) : (kProb n).set = Set.univ := rfl
lemma kHalf3_set : kHalf3.set = KS3.half := rfl

/-! ## Seeley extension -/

namespace Seeley

/-- Quadrature on [0,1] extrapolating polynomials to -1. -/
structure Spec (μ ν : MeasureZ K) : Prop where
  finite_pos : μ.Finite
  finite_neg : ν.Finite
  price_pos : Price 0 μ.mass
  price_neg : Price 0 ν.mass
  moment (n : ℕ) : (∫ᶻ t, t ^ n ∂μ) - (∫ᶻ t, t ^ n ∂ν) = (-1 : K) ^ n

structure Pair where
  pos : MeasureZ K
  neg : MeasureZ K
  pos_set : pos.set = Set.Icc 0 1
  neg_set : neg.set = Set.Icc 0 1

instance : Nonempty Pair := ⟨⟨.zero _, .zero _, rfl, rfl⟩⟩

def chosen : Pair := Classical.epsilon fun p => Spec p.pos p.neg

@[expose] def pos : MeasureZ K := chosen.pos.copy _ chosen.pos_set
@[expose] def neg : MeasureZ K := chosen.neg.copy _ chosen.neg_set

lemma spec_of_exists (h : ∃ p : Pair, Spec p.pos p.neg) : Spec pos neg := by
  rw [pos, neg, MeasureZ.copy_eq, MeasureZ.copy_eq]
  exact Classical.epsilon_spec h

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

@[expose] def eval (g : K → B) : B :=
  g 0 + ((∫ᶻ t, g t - g 0 ∂pos) - (∫ᶻ t, g t - g 0 ∂neg))

lemma eval_const (b : B) : eval (fun _ => b) = b := by simp [eval]

@[expose] def inward (x : Fin 4 → K) (t : K) : Fin 4 → K :=
  let r := krad (space x)
  let s := (1 - t * min 1 (max 0 (r - 1))) / max 1 r
  vecT (x 0) (s • space x)

end Seeley

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Extrapolate from the positive half. -/
@[expose] def seeZ (f : K → B) (x : K) : B :=
  Seeley.eval fun t => f (max 0 x + t * max 0 (-x))

/-- Canonical extrapolation from the closed tube along the inward radius. -/
@[expose] def kExtend (f : (Fin 4 → K) → B) (x : Fin 4 → K) : B :=
  Seeley.eval fun t => f (Seeley.inward x t)

lemma seeZ_of_nonneg (f : K → B) {x : K} (hx : 0 ≤ x) : seeZ f x = f x := by
  simp only [seeZ, max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), mul_zero, add_zero,
    Seeley.eval_const]

lemma kExtend_of_mem (f : (Fin 4 → K) → B) {x : Fin 4 → K}
    (hx : x ∈ kTube) : kExtend f x = f x := by
  have hs : krad (space x) ^ 2 ≤ 1 := by rw [krad_sq]; exact hx
  have hr : krad (space x) ≤ 1 := by
    rw [← sq_le_sq₀ (krad_nonneg _) zero_le_one, one_pow]; exact hs
  simp only [kExtend, Seeley.inward, max_eq_left hr, max_eq_left (sub_nonpos.mpr hr),
    min_eq_right zero_le_one, mul_zero, sub_zero, div_one, one_smul, vecT_space,
    Seeley.eval_const]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
