module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Transfer

/-!
# Horizontal calculation of the local index

Compute the length of local H² after identifying coefficients with
a twist of a constant rational model after localization.
The input intertwiner is on modules extended by tensor product;
we induce it on inertia coinvariants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common CRep Function TensorProduct IsDiscreteValuationRing
open scoped Polynomial

section
variable {R F : Type} [CommRing R] [NontriviallyNormedField F] [LocalFld F]
    {M : CRep R (GalAbs F)}

abbrev sootQ (M : CRep R (GalAbs F)) := M ⧸ M.soot

variable {K : Type} [Field K] {V : CRep K (GalAbs F)}

section
variable (O : Type) [CommRing O] [Algebra R O]

abbrev project (M : CRep R (GalAbs F)) : O ⊗[R] M →ₗ[O] O ⊗[R] sootQ M :=
  M.soot.mkQ.baseChange O


theorem project_onto : Surjective (project O M) :=
  LinearMap.baseChange_surjective O M.soot.mkQ_surjective

theorem project_ash (g : GalAbs F) (x) :
    (M.ash g).baseChange O (project O M x) =
    project O M ((M.ρ g).baseChange O x) := by
  induction x with
  | tmul a x => simp only [project, LinearMap.baseChange_tmul,ash_mkQ]
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]

theorem project_inertia {g} (hg : g ∈ localInertia F) (x) :
    project O M ((M.ρ g).baseChange O x) = project O M x := by
  induction x with
  | tmul a x =>
    simp only [project,LinearMap.baseChange_tmul]
    rw [show M.soot.mkQ (M.ρ g x) = M.soot.mkQ x from
      (Submodule.Quotient.eq _).mpr (M.mem_soot hg x)]
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]

theorem project_desc {X : Type} [AddCommGroup X] [Module O X]
    (f : O ⊗[R] M →ₗ[O] X)
    (h : ∀ g ∈ localInertia F, ∀ x, f ((M.ρ g).baseChange O x) = f x) :
    ∃ l : O ⊗[R] sootQ M →ₗ[O] X, ∀ x, l (project O M x) = f x := by
  let := Module.compHom X (algebraMap R O)
  have : IsScalarTower R O X := ⟨fun _ _ _ =>
    by rw [Algebra.smul_def]; exact mul_smul ..⟩
  let t := (f.restrictScalars R).comp (TensorProduct.mk R O _ 1)
  have ht : M.soot ≤ LinearMap.ker t :=
    M.soot_le (fun g hg x => by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      change f (1 ⊗ₜ[R] M.ρ g x) = _
      rw [← LinearMap.baseChange_tmul, h g hg]
      rfl)
  let l := M.soot.liftQ t ht
  refine ⟨l.liftBaseChange O,fun x => ?_⟩
  induction x with
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | tmul a x =>
    rw [project, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul]
    change a • f (1 ⊗ₜ[R] x) = _
    rw [← map_smul, smul_tmul',smul_eq_mul,mul_one]

variable {O} [Algebra K O]

theorem project_equiv (e : O ⊗[R] M ≃ₗ[O] O ⊗[K] V)
    (h : ∀ g ∈ localInertia F, ∀ x,
      e ((M.ρ g).baseChange O x) = (V.ρ g).baseChange O (e x)) :
    ∃ d : O ⊗[R] sootQ M ≃ₗ[O] O ⊗[K] sootQ V,
      ∀ x, d (project O M x) = project O V (e x) := by
  obtain ⟨l,hl⟩ := project_desc O ((project O V).comp e.toLinearMap) (fun g hg x => by
    change project O V (e _) = _
    rw [h g hg,project_inertia O hg]; rfl)
  obtain ⟨r,hr⟩ := project_desc O ((project O M).comp e.symm.toLinearMap) (fun g hg x => by
    obtain ⟨x,rfl⟩ := e.surjective x
    change project O M (e.symm _) = project O M (e.symm _)
    rw [← h g hg,e.symm_apply_apply,e.symm_apply_apply,project_inertia O hg])
  change ∀ x, l (project O M x) = project O V (e x) at hl
  change ∀ x, r (project O V x) = project O M (e.symm x) at hr
  refine ⟨_root_.LinearEquiv.ofLinearMap l r (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_), hl⟩
  · obtain ⟨x,rfl⟩ := project_onto O x
    rw [LinearMap.comp_apply, hr,hl,e.apply_symm_apply]; rfl
  · obtain ⟨x,rfl⟩ := project_onto O x
    rw [LinearMap.comp_apply, hl,hr,e.symm_apply_apply]; rfl

end

section
variable {X : Type} [AddCommGroup X] [Module R X]
    (T : Submonoid R)

variable (X) in
def Port.tensor : Port T X (Localization T ⊗[R] X) where
  inb := TensorProduct.mk R _ _ 1

theorem gauge_tensor (f : X →ₗ[R] X) :
    gauge T (Cok f) = idx (f.baseChange (Localization T)) := by
  rw [(Port.tensor X T).cok (Port.tensor X T)]
  congr 1
  exact Port.map_eq _ _ fun _ => (LinearMap.baseChange_tmul ..).symm

open Polynomial

/-- Also in [Euler](../LocalEps/Euler.lean).
The proof is adapted here to avoid import dependencies. -/
private theorem reverse_base [Module.Free R X] [Module.Finite R X]
    (f : X →ₗ[R] X) {O : Type} [CommRing O] [Algebra R O] (a : O) :
    (aeval a) f.charpoly.reverse = LinearMap.det (1 - a • f.baseChange O) := by
  classical
  let b := Module.Free.chooseBasis R X
  rw [← f.charpoly_toMatrix b, Matrix.reverse_charpoly, Matrix.charpolyRev, AlgHom.map_det,
    map_sub, map_one, ← LinearMap.det_toMatrix (b.baseChange O),
    map_sub (LinearMap.toMatrix (b.baseChange O) (b.baseChange O)),
    LinearMap.toMatrix_one, map_smul _ a]
  congr 2
  ext
  simp [LinearMap.toMatrix_apply, ← Algebra.algebraMap_eq_smul_one]
  exact mul_comm ..

end

section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra R O] [Algebra K O] [Module.Finite K V]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem cross {X : Type} [AddCommGroup X] [Module O X]
    [Module K X] [IsScalarTower K O X]
    (a : O) (q : ℕ) (hq : (q:K) ≠ 0) (x y : X) :
    a • x - (q:O) • y = (-(q:O)) • (y - a • (q:K)⁻¹ • x) := by
  rw [neg_smul,smul_sub,neg_sub,smul_comm (q:O) a, ← map_natCast (algebraMap K O)]
  simp only [algebraMap_smul]
  rw [smul_smul (q:K), mul_inv_cancel₀ hq,one_smul]

/-- Horizontal determinant calculation on coinvariants. -/
theorem horizon (q : ℕ) (hq : (q:K) ≠ 0) (g : GalAbs F)
    (e : O ⊗[R] M ≃ₗ[O] O ⊗[K] V)
    (h : ∀ j ∈ localInertia F, ∀ x,
      e ((M.ρ j).baseChange O x) = (V.ρ j).baseChange O (e x))
    (a : O)
    (he : ∀ x, e ((M.ρ g).baseChange O x) = a • (V.ρ g).baseChange O (e x)) :
    idx ((M.ash g - (q:R) • LinearMap.id).baseChange O) =
      addVal O (Polynomial.aeval a
        ((q:K)⁻¹ • V.ash g).charpoly.reverse) := by
  obtain ⟨d,hd⟩ := project_equiv e h
  have eq (x) :
      d ((M.ash g).baseChange O x) = a • (V.ash g).baseChange O (d x) := by
    obtain ⟨y,rfl⟩ := project_onto O x
    rw [project_ash,hd,hd,he,map_smul,project_ash]
  let f : Module.End O (O ⊗[K] sootQ V) :=
    1 - a • ((q:K)⁻¹ • V.ash g).baseChange O
  rw [reverse_base, ← idx_det]
  have uq : IsUnit (-(q:O)) := by
    rw [← map_natCast (algebraMap K O)]
    exact (hq.isUnit.map _).neg
  let i := d.trans (LinearEquiv.smulOfUnit uq.unit)
  apply idx_square _ f i.toLinearMap d i.surjective
  intro x
  change _ = f ((-(q:O)) • d x)
  rw [map_smul]
  unfold f
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id,
    LinearMap.baseChange_smul, LinearMap.sub_apply, LinearMap.sub_apply]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Module.End.one_apply]
  rw [map_sub,eq, ← algebraMap_smul O (q:R), map_natCast,map_smul]
  exact cross a q hq ..

end

end

open Patch
open Nat (Primes)

variable {q : Primes} {R K : Type} [CommRing R] [Field K]
local notation "F" => ℚ_[q]
variable {M : CRep R (GalAbs ℚ_[q])} {V : CRep K (GalAbs ℚ_[q])}
    (uq : IsUnit (q.val:R)) (T : Submonoid R)
local notation "O" => Localization T
open Inertia (weir)

section
variable [TopologicalSpace R] [Tight R] [Module.Finite R M] [IsModuleTopology R M]
include uq

theorem horizontal_cost [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra K O] [Module.Finite K V] (hq : (q:K) ≠ 0)
    (e : O ⊗[R] M ≃ₗ[O] O ⊗[K] V)
    (h : ∀ j ∈ localInertia F, ∀ x,
      e ((M.ρ j).baseChange O x) = (V.ρ j).baseChange O (e x))
    (a : O)
    (he : ∀ x, e ((M.ρ (localFrob F)).baseChange O x) =
               a • (V.ρ (localFrob F)).baseChange O (e x))
    {b : R} (hb : algebraMap R O b =
      Polynomial.aeval a (((q:K)⁻¹ • V.ash (localFrob F)).charpoly.reverse)) :
    gauge T (M.H 2) = toll T b := by
  obtain ⟨d⟩ := Inertia.top_iso M uq
  rw [toll_eq,hb,gauge_equiv _ d]
  exact (gauge_tensor T _).trans (horizon _ hq _ e h a he)

theorem vertical_cost
    (h : Surjective (localized T (weir M)))
    {b : R} (hb : b ∈ T) :
    gauge T (M.H 2) = toll T b := by
  obtain ⟨d⟩ := Inertia.top_iso M uq
  have ht : toll T b = 0 := gauge_zero (fun x => by
    obtain ⟨y,rfl⟩ := (Ideal.span {b}).mkQ_surjective x
    refine ⟨b,hb,?_⟩
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨y,rfl⟩))
  rw [ht,gauge_equiv _ d]
  exact ((Port.std T _).cok (Port.std T _) _).trans ((idx_zero_iff _).mpr h)

end

lemma weir_surjective
    (h : Surjective (localized T (M.ρ (localFrob F) - (q.val:R) • LinearMap.id))) :
    Surjective (localized T (weir M)) := by
  unfold weir
  have s : Surjective (localized T M.soot.mkQ) := Port.onto _ _ M.soot.mkQ_surjective
  intro x
  obtain ⟨y,rfl⟩ := (s.comp h) x
  refine ⟨localized T M.soot.mkQ y, localized_square T (fun z => ?_) y⟩
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,ash_mkQ]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
