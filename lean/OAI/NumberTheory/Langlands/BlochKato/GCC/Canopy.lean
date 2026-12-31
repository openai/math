module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirror.Silver
public import OAI.NumberTheory.Langlands.FRep.Schur
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding

/-!
Global tensor root criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open ArithmeticGeometry.Langlands

open Mirror FRep

section

variable {k : Type} [Field k] {G : Type} [Group G]
variable {X : FRep k G} {I : Type} (b : Module.Basis I k X)

def wreath (d : ℕ) : Module.Basis (Fin d → I) k (X.tensorPower d) :=
  Basis.piTensorProduct (fun _ => b)

lemma wreath_matrix [Fintype I] [DecidableEq I] (d : ℕ) (g : G) :
    (X.tensorPower d).toMatrix (wreath b d) g = fan d (X.toMatrix b g) := by
  ext i j
  rw [toMatrix_apply, LinearMap.toMatrix_apply, ρ_tensorPower, wreath,
    Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  rw [fan_apply, toMatrix_apply]
  simp_rw [LinearMap.toMatrix_apply]

lemma end_comp_rep {H : Type} [Group H] {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (f : H →* G) :
    (ρ.linHom ρ).comp f = Representation.linHom (ρ.comp f) (ρ.comp f) := by
  refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
  change ρ (f g) ∘ₗ x ∘ₗ ρ (f g)⁻¹ = ρ (f g) ∘ₗ x ∘ₗ ρ (f g⁻¹)
  rw [map_inv f]

lemma end_comp {H : Type} [Group H] (X : FRep k G) (f : H →* G) :
    (X.linHom X).comp f = (X.comp f).linHom (X.comp f) :=
  congrArg FRep.of (end_comp_rep _ _)

lemma line_power (χ : G →* k) (d : ℕ) : (line (χ ^ d)).cl = (line χ).cl ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, line_one, cl_one]
  | succ _ ih => rw [pow_succ, pow_succ, cl_line_mul, ih]

lemma power_twist (X : FRep k G) (χ : G →* k) (d : ℕ) :
    ((X.twist χ).tensorPower d).Iso ((X.tensorPower d).tensor (line (χ ^ d))) := by
  rw [← cl_eq_iff, cl_tensor, cl_tensorPower, cl_twist, mul_pow, cl_tensorPower, line_power]

lemma end_twist_rep (X : FRep k G) (χ : G →* k) :
    (X.twist χ).ρ.linHom (X.twist χ).ρ = X.ρ.linHom X.ρ := by
  refine MonoidHom.ext fun g => LinearMap.ext fun y => LinearMap.ext fun x => ?_
  change χ g • X.ρ g (y (χ g⁻¹ • X.ρ g⁻¹ x)) = X.ρ g (y (X.ρ g⁻¹ x))
  rw [map_smul, map_smul, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

lemma end_twist (X : FRep k G) (χ : G →* k) :
    (X.twist χ).linHom (X.twist χ) = X.linHom X :=
  congrArg FRep.of (end_twist_rep _ _)

end

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime] {d : ℕ}

lemma local_root {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hd : 0 < d) (hp : 0 < X.dim) (hc : X.IsContinuous)
    (he : (X.linHom X).LocalGeometric) (hy : (X.tensorPower d).LocalGeometric)
    (ht : ∀ τ, Top ((X.tensorPower d).localHT τ) ∨ Top ((X.tensorPower d).dual.localHT τ)) :
    X.LocalGeometric := by
  refine ⟨hc, fun e => ?_⟩
  let r : Mirror p (AbsGal K) := {
    i := pGal K p e
    continuous := (pClosure K p e).galMap.continuous
    isOpen := ((pClosure K p e).isOpenEmbedding_galMap (finite_pClosure K p e)).isOpenMap }
  let b : Module.Basis (Fin X.dim) (QpBar p) X := Module.finBasis _ _
  have : NeZero X.dim := ⟨hp.ne'⟩
  refine r.root b (wreath b d)
    ((pClosure K p e).injective_galMap (finite_pClosure K p e)) hd (wreath_matrix b d)
    hc (he.dRAdmissible e) (hy.dRAdmissible e) (fun τ => ?_)
  obtain ⟨s, rfl⟩ := ((pClosure K p e).labelEquiv (isometry_pClosure K p e)).surjective τ
  exact ht s

variable {F : Type} [Field F] [NumberField F]

def Canopy (X : FRep (QpBar p) (AbsGal F)) : Prop :=
  X.Geometric ∧ ∀ τ, Top (X.ht τ) ∨ Top (X.dual.ht τ)

/-- Global tensor root criterion. -/
lemma root {X : FRep (QpBar p) (AbsGal F)} (hd : 0 < d) (hp : 0 < X.dim)
    (hc : X.IsContinuous) (hf : X.FinitelyRamified)
    (he : (X.linHom X).Geometric) (hy : Canopy (X.tensorPower d)) :
    X.Geometric := by
  refine ⟨hc, hf, fun v => ?_⟩
  have eel := he.loc v
  unfold FRep.loc FRep.galRes at eel
  rw [end_comp] at eel
  refine local_root hd hp (hc.comp _ v.loc.galMap.continuous) eel (hy.1.loc v)
    (fun τ => ?_)
  have := hy.2 (τ.1.comp (algebraMap F v.Comp))
  rw [ht_local, ht_local] at this
  unfold FRep.loc FRep.galRes at this
  rw [comp_dual] at this
  exact this

end OAI.NumberTheory.Langlands.BlochKato.GCC
