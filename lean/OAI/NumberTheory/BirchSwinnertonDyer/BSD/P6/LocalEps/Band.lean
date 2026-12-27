module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Frequency

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


abbrev Rad := {x : ℝ // 0 < x}

def Rad.times (p : Nat.Primes) (s : Rad) : Rad :=
  ⟨p.val * s.val, mul_pos (by exact_mod_cast p.2.pos) s.property⟩

@[simp]
lemma Rad.coe_times (p : Nat.Primes) (s : Rad) :
    (Rad.times p s : ℝ) = p.val * s.val := rfl

lemma Rad.monotone_times (p : Nat.Primes) : Monotone (Rad.times p) :=
  fun a b h => show p.val * a.val ≤ _ from mul_le_mul_of_nonneg_left h (by positivity)

lemma Rad.le_times (p : Nat.Primes) (s : Rad) : s ≤ Rad.times p s :=
  show s.val ≤ _ from le_mul_of_one_le_left s.property.le (by exact_mod_cast p.2.one_lt.le)

@[ext]
structure Band where
  lo : Rad
  hi : Rad
  le : lo ≤ hi

namespace Band

instance : PartialOrder Band where
  le J K := K.lo ≤ J.lo ∧ J.hi ≤ K.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Band.ext (k.1.antisymm h.1) (h.2.antisymm k.2)

def pt (s : Rad) : Band := ⟨s, s, le_rfl⟩

def shift (J : Band) (p : Nat.Primes) : Band :=
  ⟨Rad.times p J.lo, Rad.times p J.hi, Rad.monotone_times p J.le⟩

lemma pt_lo (J : Band) : pt J.lo ≤ J := ⟨le_rfl, J.le⟩

lemma pt_hi (J : Band) : pt J.hi ≤ J := ⟨J.le, le_rfl⟩

lemma shift_mono {J K : Band} (p : Nat.Primes) (h : J ≤ K) : J.shift p ≤ K.shift p :=
  ⟨Rad.monotone_times p h.1, Rad.monotone_times p h.2⟩

def c : Rad := ⟨3/4, by norm_num⟩
def d : Rad := ⟨7/8, by norm_num⟩

def core (p : Nat.Primes) : Band := ⟨c, Rad.times p c, Rad.le_times p c⟩

lemma core_d (p : Nat.Primes) : pt d ≤ core p := by
  have : (2:ℝ) ≤ p.val := by exact_mod_cast p.2.two_le
  constructor
  · change (3/4:ℝ) ≤ 7/8
    norm_num
  · change (7/8:ℝ) ≤ p.val * (3/4)
    linarith

end Band

open scoped NNReal

/-- Abstract model of perfect annuli. Norms are exact on finite sums
of Teichmüller terms of distinct p-degrees. -/
structure BModel (p : Nat.Primes) where
  B : Band → Type
  [ring : ∀ J, NormedCommRing (B J)]
  [alg : ∀ J, NormedAlgebra ℚ_[p] (B J)]
  [action : ∀ J, MulSemiringAction (Gp p) (B J)]
  [one : ∀ J, NormOneClass (B J)]
  [ultra : ∀ J, IsUltrametricDist (B J)]
  [complete : ∀ J, CompleteSpace (B J)]
  [gal_iso : ∀ J, IsIsometricSMul (Gp p) (B J)]
  [comm : ∀ J, SMulCommClass (Gp p) ℚ_[p] (B J)]
  [pt_mul : ∀ s, NormMulClass (B (Band.pt s))]
  T (J : Band) : Tilt p →*₀ B J
  W (J : Band) : AInf p →+* B J
  W_bound (J : Band) (x) : ‖W J x‖ ≤ 1
  W_teich (J : Band) (x : TiltInt p) : W J (AInf.teich x) = T J x.val
  dense (J : Band) : Dense (Submodule.span ℚ_[p] (Set.range (T J)) : Set (B J))
  gal_T (J : Band) (g : Gp p) (x) : g • T J x = T J (g • x)
  res {I J : Band} (h : J ≤ I) : B I →ₐ[ℚ_[p]] B J
  phi {I J : Band} (h : J.shift p ≤ I) : B I →ₐ[ℚ_[p]] B J
  res_T {I J} (h : J ≤ I) (x) : res h (T I x) = T J x
  phi_T {I J : Band} (h : J.shift p ≤ I) (x) : phi h (T I x) = T J (x ^ p.val)
  norm_res {I J} (h : J ≤ I) (x) : ‖res h x‖ ≤ ‖x‖
  norm_phi {I J : Band} (h : J.shift p ≤ I) (x) : ‖phi h x‖ = ‖res h x‖
  norm_boundary {J} (x : B J) : ‖x‖ = max ‖res J.pt_lo x‖ ‖res J.pt_hi x‖
  norm_point (s : Rad) (S : Finset ℤ) (x : ℤ → Tilt p) :
    ‖∑ n ∈ S, ((p.val:ℚ_[p]) ^ n) • T (Band.pt s) (x n)‖₊ =
      S.sup fun n => ‖(p.val:ℚ_[p]) ^ n‖₊ * ‖x n‖₊ ^ s.val

attribute [instance] BModel.ring BModel.alg BModel.action BModel.one BModel.ultra
  BModel.complete BModel.gal_iso BModel.comm BModel.pt_mul

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
