module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# Potential good reduction from integral j

Standard elementary argument: solve a monic equation for the parameter of
a suitable family (here 3-torsion or 2-torsion).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic

open CategoryTheory Hodge WeierstrassCurve

set_option autoImplicit false

variable (p : Nat.Primes)
local notation "Ω" => PadicAlgCl p

/-- Equation y²+txy+y=x³ at 2; y²+txy=x³+x otherwise. -/
private def curve (b : Bool) {R : Type} [CommRing R] (t : R) : WeierstrassCurve R :=
  if b then ⟨t,0,1,0,0⟩ else ⟨t,0,0,1,0⟩

variable (b : Bool)

private lemma map_curve {R S : Type} [CommRing R] [CommRing S] (t : R) (i : R →+* S) :
    (curve b t).map i = curve b (i t) := by
  unfold curve; split <;> ext <;> simp

private lemma vals {R : Type} [CommRing R] (t : R) :
    (curve b t).c₄ = (if b then t^4 - 24*t else t^4 - 48) ∧
    (curve b t).Δ = if b then t^3-27 else t^4 - 64 := by
  unfold curve; split <;> simp [c₄, Δ, b₂, b₄, b₆, b₈] <;> constructor <;> ring

open Polynomial

local notation "O" => LocalInt Ω
private lemma root (j : O) :
    ∃ t : O, (curve b t).c₄ ^ 3 = j * (curve b t).Δ := by
  let x := (X : O[X])
  obtain ⟨hc,hd⟩ := vals b x
  have h0 : (if b then 24*x else (48 : O[X])).natDegree < (x^4).natDegree := by
    simp only [x,natDegree_X_pow]; split <;> compute_degree!
  have hm : (curve b x).c₄.Monic := by
    rw [hc, ← apply_ite (x^4 - ·)]
    exact (monic_X_pow 4).sub_of_left (degree_lt_degree h0)
  have hn : ((curve b x).c₄^3).natDegree = 12 := by
    rw [natDegree_pow, hc, ← apply_ite (x^4 - ·),
      natDegree_sub_eq_left_of_natDegree_lt h0, natDegree_X_pow]
  have hlt : (C j * (curve b x).Δ).natDegree < ((curve b x).c₄^3).natDegree := by
    rw [hn, hd]; dsimp [x]; split <;> compute_degree!
  let f := (curve b x).c₄^3 - C j * (curve b x).Δ
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f
    (natDegree_pos_iff_degree_pos.mp (by
      unfold f; rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hn]; decide)).ne'
  have : IsIntegral O t := ⟨f, (hm.pow 3).sub_of_left (degree_lt_degree hlt), ht⟩
  obtain ⟨t,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at ht
  refine ⟨t, ?_⟩
  simpa [f,x,vals, apply_ite (aeval t), sub_eq_zero] using ht

private lemma nodouble {k : Type} [Field k] (hb : b = true ↔ (2 : k) = 0)
    (t : k) (hc : (curve b t).c₄ = 0) (hd : (curve b t).Δ = 0) : False := by
  rw [(vals b t).1] at hc
  rw [(vals b t).2] at hd
  by_cases h : b = true
  · rw [_root_.ite_eq_left h] at hc hd
    have h2 := hb.mp h
    have ht : t ^ 4 = 0 := by linear_combination hc + 12*t*h2
    rw [pow_eq_zero_iff (by decide)] at ht
    apply one_ne_zero (α := k)
    linear_combination -hd + t^2 * ht - 13*h2
  · rw [_root_.ite_eq_right h] at hc hd
    apply pow_ne_zero 4 (mt hb.mpr h)
    linear_combination hc - hd

open IsLocalRing

private lemma solve (j : O) :
    ∃ b : Bool, ∃ t : O, ∃ _ : (curve b t).IsElliptic, (curve b t).j = j := by
  classical
  let b := decide ((2 : LocalRes Ω) = 0)
  obtain ⟨t,ht⟩ := root p b j
  have : (curve b t).IsElliptic := by
    refine ⟨(residue_ne_zero_iff_isUnit _).mp fun h => ?_⟩
    apply nodouble b (by simp [b]) (residue _ t)
    · rw [←map_curve, map_c₄, ←pow_eq_zero_iff (show 3 ≠ 0 by decide),
        ← map_pow, ht, map_mul,h,mul_zero]
    · rwa [←map_curve, map_Δ]
  refine ⟨b,t,this, ?_⟩
  unfold WeierstrassCurve.j; rw [ht]
  rw [mul_comm, Units.mul_inv_eq_iff_eq_mul]; rfl

open scoped LocalIntAlgebra

private lemma extract (x : O) (c : VariableChange Ω) :
    ∃ (K : Base p) (y : LocalInt K) (d : VariableChange K),
      algebraMap _ _ y = x ∧ d.map (algebraMap _ _) = c := by
  let S : Set Ω := {(x : Ω),(c.u : Ω),c.r,c.s,c.t}
  obtain ⟨K,hK⟩ : ∃ K : Base p, S ⊆ (K.range : Set Ω) := by
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
      IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
    refine ⟨Base.ofField (IntermediateField.adjoin ℚ_[p] S), ?_⟩
    rw [Base.range_ofField]
    exact IntermediateField.subset_adjoin _ _
  obtain ⟨y,hy⟩ := hK (show (x : Ω) ∈ S by simp [S])
  change algebraMap _ Ω y = _ at hy
  have h : ‖y‖ ≤ 1 := by
    rw [← norm_algebraMap' Ω, hy]; exact x.property
  obtain ⟨u,hu⟩ := hK (show (c.u : Ω) ∈ S by simp [S])
  obtain ⟨r,hr⟩ := hK (show c.r ∈ S by simp [S])
  obtain ⟨s,hs⟩ := hK (show c.s ∈ S by simp [S])
  obtain ⟨t,ht⟩ := hK (show c.t ∈ S by simp [S])
  have hn : u ≠ 0 := by
    rintro rfl
    exact c.u.ne_zero (by rw [←hu]; exact map_zero _)
  refine ⟨K, ⟨y,h⟩, ⟨Units.mk0 u hn, r,s,t⟩, Subtype.ext hy, ?_⟩
  ext <;> assumption

/-- Potential good reduction from integral j. -/
public theorem potential (A : AV ℚ_[p]) (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic]
    (i : A.toGS ≅ grp W) (h : ‖W.j‖ ≤ 1) :
    ∃ K : Base p, (A.bc (algebraMap _ K)).Good := by
  obtain ⟨b,t,hc,hj⟩ := solve p ⟨algebraMap _ Ω W.j, by
    change ‖_‖ ≤ 1
    rwa [norm_algebraMap']⟩
  obtain ⟨c,hc⟩ := exists_variableChange_of_j_eq (W.map (algebraMap _ Ω))
    ((curve b t).map (algebraMap _ Ω)) (by rw [map_j,map_j,hj]; rfl)
  obtain ⟨K,y,d,hy,hd⟩ := extract p t c
  have : (curve b y).IsElliptic := by
    refine ⟨(isUnit_map_iff (algebraMap _ O) _).mp ?_⟩
    rw [←map_Δ, map_curve, hy]
    exact isUnit_Δ _
  have he : d • W.map (algebraMap _ K) = (curve b y).map (algebraMap _ K) := by
    apply map_injective (algebraMap K Ω).injective
    beta_reduce
    rw [← map_variableChange, hd, WeierstrassCurve.map_map,
      ← IsScalarTower.algebraMap_eq, hc, map_curve, ←hy, map_curve, map_curve]
    rfl
  exact ⟨K, good_of_cubic (curve b y) _ (Change.iso d he ≪≫
    (GS.baseChange (algebraMap _ K)).mapIso i.symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
