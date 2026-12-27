module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Euler factors on coefficient shifts

At places away from the coefficient prime.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common P4

-- The proof of [reverse_det](P1/P1Main.lean) treats the case over ℂ.
theorem eval_charpoly_reverse {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (f : Module.End K V) {x : K} (hx : x ≠ 0) :
    f.charpoly.reverse.eval x = LinearMap.det (1 - x • f) := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) x⁻¹ f.charpoly
  rw [invOf_eq_inv, inv_inv, LinearMap.charpoly_natDegree] at h
  change f.charpoly.reverse.eval x * _ = f.charpoly.eval x⁻¹ at h
  apply mul_right_cancel₀ (pow_ne_zero (Module.finrank K V) (inv_ne_zero hx))
  rw [h, mul_comm, ← LinearMap.det_smul, smul_sub, inv_smul_smul₀ hx, LinearMap.eval_charpoly,
    Algebra.algebraMap_eq_smul_one]

namespace P4.MatRep

variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]

lemma ker_toCRep {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (X : MatRep R G ι) : X.toCRep.ρ.ker = X.act.ker := by
  ext g
  change Matrix.toLin' (X.act g) = LinearMap.id ↔ X.act g = 1
  rw [← Matrix.toLin'_one, Matrix.toLin'.injective.eq_iff]

lemma ker_V {ℓ : Nat.Primes} (X : MatRep ℤ_[ℓ] G ι) : X.V.ρ.ker = X.act.ker := by
  rw [V, ker_toCRep]
  ext g
  change X.rational.act g = 1 ↔ X.act g = 1
  rw [rational_act, ← Matrix.map_one (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (map_zero _) (map_one _)]
  exact (Matrix.map_injective (FaithfulSMul.algebraMap_injective _ _)).eq_iff

end P4.MatRep

namespace P4.Coeff

variable (V : Coeff) (n : ℕ) (p ℓ : Nat.Primes)

lemma shift_V (g : GalAbs ℚ) :
    ((V.shift n).matRep ℓ).V.ρ g =
    (algebraMap ℤ_[ℓ] ℚ_[ℓ] (cyc ℚ ℓ g).val) ^ n • (V.matRep ℓ).V.ρ g := by
  change Matrix.toLin' (((V.shift n).act ℓ g).map _) =
    _ • Matrix.toLin' ((V.act ℓ g).map _)
  rw [← map_smul, shift_act]
  rfl

lemma shift_geoFrob (hℓ : ℓ ≠ p) :
    ((V.shift n).atPrime p ℓ).V.ρ (localFrob ℚ_[p])⁻¹ =
    (p : ℚ_[ℓ])^(-(n : ℤ)) • (V.atPrime p ℓ).V.ρ (localFrob ℚ_[p])⁻¹ := by
  let g := (ratPlace p).loc (localFrob ℚ_[p])⁻¹
  change ((V.shift n).matRep ℓ).V.ρ g = _ • (V.matRep ℓ).V.ρ g
  rw [shift_V, zpow_neg, zpow_natCast, ← inv_pow]
  have hz : algebraMap ℤ_[ℓ] ℚ_[ℓ] (cyc ℚ ℓ g).val = (p : ℚ_[ℓ])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_natCast (algebraMap ℤ_[ℓ] ℚ_[ℓ]), ← map_mul,
      ← show _ = (p : ℤ_[ℓ]) from cyc_arithFrob (ratPlace p) hℓ.symm]
    have he : g = (ratPlace p).arithFrob⁻¹ := map_inv _ _
    rw [he, map_inv, Units.inv_mul, map_one]
  rw [hz]

lemma inertia_shift (hℓ : ℓ ≠ p)
    (h : (ratPlace p).inertia ≤ (V.matRep ℓ).toCRep.ρ.ker) :
    (ratPlace p).inertia ≤ ((V.shift n).matRep ℓ).toCRep.ρ.ker := by
  rw [MatRep.ker_toCRep] at *
  intro g hg
  change (V.shift n).act ℓ g = 1
  rw [shift_act, cyc_inertia (ratPlace p) hℓ.symm hg, Units.val_one, one_pow, one_smul]
  exact h hg

end P4.Coeff

namespace Common

lemma frobPoly_local {K : Type} [Field K] [NumberField K] [Places K]
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (GalAbs K) V) (v : FPlace K) :
    frobPoly true ρ v =
    (Representation.toInvariants (ρ.comp v.loc.toMonoidHom) (localInertia v.Completion)
      (localFrob v.Completion)⁻¹).charpoly := by
  let τ : Representation k (GalAbs v.Completion) V := ρ.comp v.loc.toMonoidHom
  have e : inertiaSpace ρ v.inertia = inertiaSpace τ (localInertia v.Completion) := by
    ext x
    rw [mem_inertiaSpace, mem_inertiaSpace]
    refine ⟨fun h g hg => h _ ⟨g,hg,rfl⟩, fun h => ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact h g hg
  rw [frobPoly_eq, ← LinearEquiv.charpoly_conj (LinearEquiv.ofEq _ _ e)]
  congr 1
  ext x : 1
  apply Subtype.ext
  change ρ (v.loc (localFrob v.Completion))⁻¹ _ = ρ (v.loc (localFrob v.Completion)⁻¹) _
  rw [map_inv v.loc]
  rfl


lemma unram_iff_degree {K : Type} [Field K] [NumberField K] [Places K]
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (GalAbs K) V) (v : FPlace K) :
    v.inertia ≤ ρ.ker ↔ (frobPoly true ρ v).natDegree = Module.finrank k V := by
  constructor
  · intro h
    rw [frobPoly_unramified _ _ _ h, LinearMap.charpoly_natDegree]
  · rw [frobPoly_eq, LinearMap.charpoly_natDegree]
    intro h g hg
    have e : inertiaSpace ρ v.inertia = ⊤ := Submodule.eq_top_of_finrank_eq h
    rw [MonoidHom.mem_ker]
    ext x
    have hx : x ∈ inertiaSpace ρ v.inertia := e ▸ Submodule.mem_top
    exact hx ⟨g,hg⟩

/-- Pass from topological to abstract representation isomorphism. -/
def CRep.repEquivOfIso {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {X Y : CRep R G} (e : X ≅ Y) : X.ρ.Equiv Y.ρ :=
  .ofLinearEquiv (.ofLinearMap e.hom.hom e.inv.hom
    (congrArg CRep.Hom.hom e.inv_hom_id)
    (congrArg CRep.Hom.hom e.hom_inv_id)) e.hom.comm

namespace GS.EulerCompatible

variable {Y : GS ℚ} [Y.IsSemiAV] {b : ℝ} (h : Y.EulerCompatible b)
  {A : Coeff} {p ℓ : Nat.Primes} (hℓ : ℓ ≠ p)
  (e : (A.matRep ℓ).V ≅ Y.VpRep ℓ)
include h hℓ e

lemma map_eulerQ_of_iso :
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[ℓ]) =
      frobPoly true (A.matRep ℓ).V.ρ (ratPlace p) := by
  rw [h.map_eulerQ_padic _ _ hℓ, frobPoly_equiv true (CRep.repEquivOfIso e)]

lemma map_eulerQ_atPrime :
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[ℓ]) =
      ((A.atPrime p ℓ).V.ρ.toInvariants (localInertia ℚ_[p])
        (localFrob ℚ_[p])⁻¹).charpoly := by
  rw [h.map_eulerQ_of_iso hℓ e, frobPoly_local]
  rfl

lemma inertia_iff :
    (ratPlace p).inertia ≤ (A.matRep ℓ).toCRep.ρ.ker ↔
      (Y.euler (ratPlace p)).natDegree = Fintype.card A.ι := by
  rw [MatRep.ker_toCRep, ← MatRep.ker_V, unram_iff_degree, ← h.map_eulerQ_of_iso hℓ e,
    ← h.map_eulerQ]
  rw [Polynomial.natDegree_map, Polynomial.natDegree_map]
  change _ = Module.finrank ℚ_[ℓ] (A.ι → ℚ_[ℓ]) ↔ _
  rw [Module.finrank_fintype_fun_eq_card]

lemma det_shift (hu : (ratPlace p).inertia ≤ (A.matRep ℓ).toCRep.ρ.ker) (n : ℕ) :
    LinearMap.det (1 - ((A.shift n).atPrime p ℓ).V.ρ (localFrob ℚ_[p])⁻¹) =
    (Y.pFactor p n : ℚ_[ℓ]) := by
  have hp : (p : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [MatRep.ker_toCRep, ← MatRep.ker_V] at hu
  rw [Y.map_pFactor, h.map_eulerQ_of_iso hℓ e, frobPoly_unramified _ _ _ hu,
    eval_charpoly_reverse _ (zpow_ne_zero _ hp), FPlace.frob_true, FPlace.arithFrob,
    ← map_inv, A.shift_geoFrob _ _ _ hℓ]
  rfl

omit e in
lemma det_cof (hu : (ratPlace p).inertia ≤ (Y.cof.matRep ℓ).toCRep.ρ.ker) :
    LinearMap.det (1 - (Y.cof.atPrime p ℓ).V.ρ (localFrob ℚ_[p])⁻¹) =
    (Y.pFactor p 0 : ℚ_[ℓ]) :=
  h.det_shift hℓ (Y.vpCofIso ℓ) hu 0

end GS.EulerCompatible
end Common
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
