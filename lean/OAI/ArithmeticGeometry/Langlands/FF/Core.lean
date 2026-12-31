module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import OAI.NumberTheory.Langlands.UnitBall
public import OAI.ArithmeticGeometry.Langlands.FF.Region

/-!
# Annulus rings: Core API

An abstract `Theory` parameter for the system of annulus rings. In this file:
* `B p R I`, topological algebra over ℚ_[p] (normed if `I` bounded);
* `B.gauss s x`, norm for the circle with radius parameter `s ∈ I`;
* `B.teich p I x`, Teichmüller representative (in plus regions require `‖x‖ ≤ 1`);
* `B.transport`, used to define restrictions, Frobenius, and coefficient maps.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

/-- Core data for a single ring `B` over a region. -/
structure Annulus (p : ℕ) [Fact p.Prime] (R : Type) [NormedCommRing R] (I : Region) where
  Carrier : Type
  [ring : CommRing Carrier]
  [alg : Algebra ℚ_[p] Carrier]
  [metric : MetricSpace Carrier]
  [topological : IsTopologicalRing Carrier]
  [complete : CompleteSpace Carrier]
  [uniform : IsUniformAddGroup Carrier]
  [ultra : IsUltrametricDist Carrier]
  [cts : ContinuousSMul ℚ_[p] Carrier]
  [nontrivial : Nontrivial Carrier]
  gauss : ℝ → Carrier → ℝ
  gauss_nonneg (s : ℝ) (x) : 0 ≤ gauss s x
  gauss_zero (s) : gauss s 0 = 0
  gauss_neg (s x) : gauss s (-x) = gauss s x
  gauss_one (s) : gauss s 1 = 1
  gauss_add (s x y) : gauss s (x + y) ≤ max (gauss s x) (gauss s y)
  gauss_mul_le (s x y) : gauss s (x * y) ≤ gauss s x * gauss s y
  gauss_smul (s) (x : ℚ_[p]) (y) : gauss s (x • y) = ‖x‖ * gauss s y
  gauss_pow (s x) (n : ℕ) : gauss s (x ^ n) = gauss s x ^ n
  gauss_mul [NormMulClass R] (s x y) : gauss s (x * y) = gauss s x * gauss s y
  gauss_pos (s x) (hx : x ≠ 0) : 0 < gauss s x
  continuous_gauss (s) : Continuous (gauss s)
  continuousOn_gauss (x) : ContinuousOn (fun s => gauss s x) I.carrier
  gauss_logConvex (x) {s t a b : ℝ} (hs : s ∈ I) (ht : t ∈ I)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gauss (a * s + b * t) x ≤ (gauss s x) ^ a * (gauss t x) ^ b
  gauss_antitone (h : I.plus) (x) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    gauss t x ≤ gauss s x
  tends_zero {l : Filter Carrier}
      (h : ∀ s ∈ I, Tendsto (gauss s) l (𝓝 0)) : l ≤ 𝓝 0
  dist_le_iff [I.IsBounded] (x y : Carrier) (r : ℝ) :
    dist x y ≤ r ↔ ∀ s ∈ I, gauss s (x - y) ≤ r
  teich : R → Carrier
  teich_zero : teich 0 = 0
  teich_one : teich 1 = 1
  teich_mul (x y) (hx : I.plus → ‖x‖ ≤ 1) (hy : I.plus → ‖y‖ ≤ 1) :
    teich (x * y) = teich x * teich y
  gauss_teich {s : ℝ} (hs : s ∈ I) (x) (hx : I.plus → ‖x‖ ≤ 1) :
    gauss s (teich x) = ‖x‖ ^ s
  continuous_teich : Continuous teich
  dense_teich : Dense (Submodule.span ℚ_[p]
    (teich '' {x | I.plus → ‖x‖ ≤ 1}) : Set Carrier)

attribute [instance] Annulus.ring Annulus.alg Annulus.metric Annulus.topological Annulus.complete
  Annulus.uniform Annulus.ultra Annulus.cts Annulus.nontrivial

/-- Data expressing functoriality of one annulus ring to another. -/
structure Functorial {p : ℕ} [Fact p.Prime] {R S : Type} [NormedCommRing R] [NormedCommRing S]
    {I J : Region} (A : Annulus p R I) (B : Annulus p S J)
    (c : ℝ) (f : R →+* S) where
  map : A.Carrier →ₐ[ℚ_[p]] B.Carrier
  continuous_map : Continuous map
  map_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    map (A.teich x) = B.teich (f x)
  gauss_map_le {s : ℝ} (hs : s ∈ J) (x) :
    B.gauss s (map x) ≤ A.gauss (s * c) x
  gauss_map_eq (h : ∀ x, ‖f x‖ = ‖x‖ ^ c) {s : ℝ} (hs : s ∈ J) (x) :
    B.gauss s (map x) = A.gauss (s * c) x

/-- The core system of rings, with transition maps.
No completeness required of the perfect base ring. -/
class Theory where
  obj (p : ℕ) [Fact p.Prime]
    (R : Type) [NormedCommRing R] [NormOneClass R] [NormPowClass R]
    [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
    (I : Region) : Annulus p R I
  functorial (p : ℕ) [Fact p.Prime]
    {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
    [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
    {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
    [IsUltrametricDist S] [CharP S p] [PerfectRing S p]
    {I J : Region} (c : ℝ) (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c)
    (h : Region.Fits c I J) : Functorial (obj p R I) (obj p S J) c f

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I J : Region}

variable (p R I) in
/-- Annulus ring over `I`. -/
abbrev B := (Theory.obj p R I).Carrier

namespace B

/-- Norm on the circle with parameter `s ∈ I`. -/
def gauss (s : ℝ) (x : B p R I) := (Theory.obj p R I).gauss s x

variable (p I) in
/-- Teichmüller lift. In plus regions use only for integral `x`. -/
def teich (x : R) : B p R I := (Theory.obj p R I).teich x

variable (p) in
/--
The map on annulus rings induced by `f` and scaling by `c` (necessarily positive
since `J` nonempty) taking `J` into `I`.
-/
def transport
    {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
    [IsUltrametricDist S] [CharP S p] [PerfectRing S p]
    (c : ℝ) (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c)
    (h : Region.Fits c I J) : B p R I →ₐ[ℚ_[p]] B p S J :=
  (Theory.functorial p c f hf h).map

variable (p R) in
/-- Restrict to a smaller region. -/
def res (h : J ≤ I) : B p R I →ₐ[ℚ_[p]] B p R J :=
  transport p 1 (RingHom.id R) (by simp) (Region.fits_one.mpr h)

variable (p I) in
/-- Change coefficients via a norm nonincreasing ring morphism. -/
def map
    {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
    [IsUltrametricDist S] [CharP S p] [PerfectRing S p]
    (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : B p R I →ₐ[ℚ_[p]] B p S I :=
  transport p 1 f (by simpa using hf) (Region.fits_one.mpr le_rfl)

variable (p) in
omit [Theory] [IsUltrametricDist R] [NormOneClass R] in
lemma norm_frobenius (n : ℤ) (x : R) :
    ‖(frobeniusEquiv R p ^ n) x‖ = ‖x‖ ^ ((p : ℝ) ^ n) := by
  have step (m : ℤ) :
      ‖(frobeniusEquiv R p ^ (m + 1)) x‖ =
      ‖(frobeniusEquiv R p ^ m) x‖ ^ p := by
    rw [add_comm, zpow_add, zpow_one, RingAut.mul_apply, frobeniusEquiv_apply, frobenius_def,
      norm_pow_eq]
  have hp := (Fact.out (p := p.Prime)).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
      rw [step, ih, zpow_add₀ hp', zpow_one, Real.rpow_mul (norm_nonneg _),
        Real.rpow_natCast]
  | pred m ih =>
      have h := step (-(m : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      rw [zpow_sub_one₀ hp', Real.rpow_mul (norm_nonneg _), h,
        Real.pow_rpow_inv_natCast (norm_nonneg _) hp]

variable (p R) in
/-- `n`th power of Witt Frobenius. -/
def phi (n : ℤ) (h : Region.Fits ((p : ℝ) ^ n) I J) :
    B p R I →ₐ[ℚ_[p]] B p R J :=
  transport p _ (frobeniusEquiv R p ^ n).toRingHom (fun x => (norm_frobenius p n x).le) h

end B
namespace Annulus

omit [Theory]
variable {r : Type} [NormedCommRing r] (A : Annulus p r I)

instance [NormMulClass r] : IsDomain A.Carrier := by
  have : NoZeroDivisors A.Carrier := by
    refine ⟨fun {x y} h => ?_⟩
    by_contra! he
    have := A.gauss_mul 1 x y
    rw [h, A.gauss_zero] at this
    exact (mul_pos (A.gauss_pos _ _ he.1) (A.gauss_pos _ _ he.2)).ne' this.symm
  exact NoZeroDivisors.to_isDomain _

section Bounded

instance [I.IsBounded] : Norm A.Carrier := ⟨fun x => dist x 0⟩

variable [I.IsBounded]
lemma norm_le_iff (x : A.Carrier) (r : ℝ) :
    ‖x‖ ≤ r ↔ ∀ s ∈ I, A.gauss s x ≤ r := by
  change dist x 0 ≤ r ↔ _
  simpa using A.dist_le_iff x 0 r

lemma gauss_le_norm (x : A.Carrier) {s : ℝ} (hs : s ∈ I) :
    A.gauss s x ≤ ‖x‖ := (A.norm_le_iff ..).mp le_rfl s hs

instance : NormedCommRing A.Carrier where
  dist_eq x y := eq_of_forall_ge_iff fun _ => by
    rw [A.dist_le_iff, A.norm_le_iff,
      show -x + y = -(x - y) by rw [neg_sub, sub_eq_add_neg, add_comm]]
    simp only [A.gauss_neg]
  norm_mul_le x y := by
    refine (A.norm_le_iff ..).mpr (fun s hs => ?_)
    exact (A.gauss_mul_le s x y).trans (mul_le_mul (A.gauss_le_norm _ hs) (A.gauss_le_norm _ hs)
      (A.gauss_nonneg ..) (dist_nonneg))

instance : NormOneClass A.Carrier where
  norm_one := eq_of_forall_ge_iff fun _ => by
    simp only [A.norm_le_iff, A.gauss_one]
    obtain ⟨s, hs⟩ := I.nonempty
    exact ⟨fun h => h s hs, fun h _ _ => h⟩

instance : NormedAlgebra ℚ_[p] A.Carrier where
  norm_smul_le c x := by
    refine (A.norm_le_iff ..).mpr (fun s hs => ?_)
    rw [A.gauss_smul]
    exact mul_le_mul_of_nonneg_left (A.gauss_le_norm _ hs) (norm_nonneg _)

end Bounded
end Annulus
end OAI.ArithmeticGeometry.Langlands.FF
