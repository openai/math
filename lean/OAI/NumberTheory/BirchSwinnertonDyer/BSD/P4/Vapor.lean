module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
import Mathlib.RingTheory.TensorProduct.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open Common.Hodge P3

def Brume.xi (p : Nat.Primes) (a b : ℝ) : Brume p :=
  ofMist p ((Leg.band a b).xi p)

lemma Brume.eval_xi {p : Nat.Primes} (a b) (q : Phase p) :
    eval q (xi p a b) = AInf.xiProd p (freq p a q) (freq p b q) := by
  rw [Brume.xi, eval_ofMist]
  rcases le_total a b with h | h
  · exact Leg.xi_band q h
  · have hnm : Leg.band a b ≤ 0 := by rw [← Leg.neg_band, neg_nonpos, Leg.band_nonneg]; exact h
    simp [Leg.xi_of_nonpos hnm, AInf.xiProd,
      Finset.Ico_eq_empty_of_le (freq_mono q h)]

open scoped TensorProduct

variable (p : Nat.Primes) (a b : ℝ) (τ : ℕ)

private abbrev VIdeal : Ideal (Brume p) := Ideal.span {Brume.xi p a b ^ τ}
private abbrev VQuot := Brume p ⧸ VIdeal p a b τ
private abbrev VBase := ℚ_[p] ⊗[ℤ_[p]] VQuot p a b τ

private structure VaporModel where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra ℚ_[p] carrier]
  iso : VBase p a b τ ≃ₐ[ℚ_[p]] carrier

private opaque vmodel : VaporModel p a b τ := {
  carrier := VBase p a b τ
  iso := .refl
}

/-- Rational leg coefficient algebra. -/
@[no_expose] def Vapor : Type := (vmodel p a b τ).carrier

namespace Vapor

@[no_expose] instance : CommRing (Vapor p a b τ) := (vmodel p a b τ).ring
@[no_expose] instance : Algebra ℚ_[p] (Vapor p a b τ) := (vmodel p a b τ).algebra

instance : Algebra ℤ_[p] (Vapor p a b τ) := Algebra.compHom _ (algebraMap _ ℚ_[p])

instance : IsScalarTower ℤ_[p] ℚ_[p] (Vapor p a b τ) :=
  .of_algebraMap_eq fun _ => rfl

private def iso : VBase p a b τ ≃ₐ[ℚ_[p]] Vapor p a b τ := (vmodel p a b τ).iso

@[no_expose] def of : Brume p →ₐ[ℤ_[p]] Vapor p a b τ :=
  (((iso p a b τ).toAlgHom.restrictScalars _).comp Algebra.TensorProduct.includeRight).comp
    (Ideal.Quotient.mkₐ _ _)

def ofMist : Mist p →ₐ[ℤ_[p]] Vapor p a b τ :=
  (of p a b τ).comp (Brume.ofMist p)

lemma of_xi_pow : of p a b τ (Brume.xi p a b ^ τ) = 0 := by
  unfold of
  rw [AlgHom.comp_apply]
  have h : Ideal.Quotient.mkₐ ℤ_[p] (VIdeal p a b τ) (Brume.xi p a b ^ τ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [h, map_zero]

lemma p_unit : IsUnit (p : Vapor p a b τ) := by
  rw [← map_natCast (algebraMap ℚ_[p] _)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)).map _

variable {p a b τ}

section

variable {R : Type*} [Ring R] [Algebra ℤ_[p] R] [Algebra ℚ_[p] R]
    [IsScalarTower ℤ_[p] ℚ_[p] R]
    (f : Brume p →ₐ[ℤ_[p]] R) (h : f (Brume.xi p a b ^ τ) = 0)

@[no_expose] def lift (h : f (Brume.xi p a b ^ τ) = 0) :
    Vapor p a b τ →ₐ[ℚ_[p]] R :=
  (AlgHom.liftEquiv ℤ_[p] ℚ_[p] (VQuot p a b τ) R
    (Ideal.Quotient.liftₐ _ f (fun x hx => by
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, h, zero_mul]))).comp
    (iso p a b τ).symm.toAlgHom

@[simp] lemma lift_of (x : Brume p) :
    lift f h (of p a b τ x) = f x := by
  simp [lift, of]

@[simp] lemma lift_ofMist (x : Mist p) :
    lift f h (ofMist p a b τ x) = f (Brume.ofMist p x) :=
  lift_of _ _ _

end

open Filter

lemma eventually_clear (x : Vapor p a b τ) :
    ∀ᶠ n : ℕ in atTop, ∃ y, (p : Vapor p a b τ)^n * x = of p a b τ y := by
  obtain ⟨x,rfl⟩ := (iso p a b τ).surjective x
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    filter_upwards [hx, hy] with n ⟨x',hx⟩ ⟨y',hy⟩
    exact ⟨x' + y', by rw [map_add, mul_add, hx, hy, map_add]⟩
  | tmul c y =>
    have hc : ∀ᶠ n : ℕ in atTop, ‖(p : ℚ_[p])^n * c‖ < 1 :=
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const c).norm.eventually
        (gt_mem_nhds (by simp))
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℤ_[p] _ y
    have eq : iso p a b τ (c ⊗ₜ[ℤ_[p]] Ideal.Quotient.mkₐ ℤ_[p] _ y) =
        c • of p a b τ y := by
      simp [of, ← map_smul, TensorProduct.smul_tmul']
    filter_upwards [hc] with n hn
    let z : ℤ_[p] := ⟨_,hn.le⟩
    refine ⟨z • y, ?_⟩
    rw [eq, map_smul, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply _ ℚ_[p] _ z,
      PadicInt.algebraMap_apply]
    simp [z, mul_assoc]

lemma clear (x : Vapor p a b τ) :
    ∃ (n : ℕ) (y : Brume p), (p : Vapor p a b τ)^n * x = of p a b τ y :=
  (eventually_clear x).exists

lemma induction_on {motive : Vapor p a b τ → Prop} (x : Vapor p a b τ)
    (brume : ∀ y, motive (of p a b τ y)) (div : ∀ x, motive (p * x) → motive x) :
    motive x := by
  obtain ⟨n,y,h⟩ := clear x
  induction n generalizing x with
  | zero => rw [pow_zero, one_mul] at h; rw [h]; exact brume _
  | succ n ih =>
    rw [pow_succ, mul_assoc] at h
    exact div x (ih _ h)

lemma hom_ext {R : Type*} [Ring R] [Algebra ℚ_[p] R]
    {f g : Vapor p a b τ →ₐ[ℚ_[p]] R}
    (h : ∀ y, f (of p a b τ y) = g (of p a b τ y)) : f = g := by
  ext x
  induction x using induction_on with
  | brume y => exact h y
  | div x hx =>
    apply ((p_unit p a b τ).map f).mul_left_cancel
    simpa using hx

end Vapor
end BSD.P4
/-! # Evaluation on leg coefficients -/


namespace BSD.P4

open Common.Hodge P3 _root_.MeasureTheory MeasureTheory Disk Filter

variable {p : Nat.Primes} {a b : ℝ} {τ : ℕ}

/-- The leg homomorphism at frequency i followed by jet projection. -/
def legJ (p : Nat.Primes) (τ : ℕ) (i : ℤ) : AInf p →ₐ[ℤ_[p]] Jet p τ where
  __ := (algebraMap _ _).comp (legPlus p i)
  commutes' c := by
    change algebraMap (BDRPlus p) (Jet p τ) (legPlus p i (algebraMap _ _ c)) = _
    rw [legPlus_algebraMap, ← IsScalarTower.algebraMap_apply]

lemma legJ_apply (τ : ℕ) (i : ℤ) (x : AInf p) :
    legJ p τ i x = algebraMap _ _ (legPlus p i x) := rfl

lemma legJ_xiProd_pow (p : Nat.Primes) (τ : ℕ)
    {j k i} (hi : i ∈ Finset.Ico j k) :
    legJ p τ i (AInf.xiProd p j k ^ τ) = 0 := by
  obtain ⟨ji,ik⟩ := Finset.mem_Ico.mp hi
  rw [legJ_apply, map_pow, Jet.eq_zero]
  exact pow_dvd_pow_of_dvd (legPlus_xiProd_assoc p ji ik).symm.dvd _

namespace Vapor

/-- Phasewise frequencywise evaluation. -/
def eval (q : Phase p) (i : ℤ) (hi : i ∈ freqs p a b q) :
    Vapor p a b τ →ₐ[ℚ_[p]] Jet p τ :=
  lift ((legJ p τ i).comp (Brume.eval q)) (by
    rw [AlgHom.comp_apply, map_pow (Brume.eval q), Brume.eval_xi]
    exact legJ_xiProd_pow p τ hi)

variable (q : Phase p) (i : ℤ) (hi : i ∈ freqs p a b q)

@[simp] lemma eval_of (τ : ℕ) (x : Brume p) :
    eval q i hi (of p a b τ x) = legJ p τ i (Brume.eval q x) :=
  lift_of _ _ _

@[simp] lemma eval_ofMist (τ : ℕ) (x : Mist p) :
    eval q i hi (ofMist p a b τ x) = legJ p τ i (x q) := by
  simp [ofMist]

/-- A rational coefficient is represented by a simple function after a p-denominator. -/
def HasMist (x : Vapor p a b τ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ y, p ^ n * x = ofMist p a b τ y

lemma HasMist.clear {x : Vapor p a b τ} (h : HasMist x) :
    ∃ (n : ℕ) (y : Mist p), p ^ n * x = ofMist p a b τ y :=
  h.exists

end Vapor
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
