module

public import OAI.NumberTheory.Langlands.RamificationIndices
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.GaloisMap

import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.FiniteFrob

/-!
# Degree under local extensions
-/

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

open Filter Topology Multiplicative

section Frob

variable (k l : Type) [Field k] [Finite k] [Field l] [Finite l]
    {A B : Type} [Field A] [Field B]
    [Algebra k A] [Algebra l B] [Algebra.IsAlgebraic k A] [Algebra.IsAlgebraic l B]

private theorem frob_naturality (r : ℕ) (h : Nat.card l = Nat.card k ^ r)
    (f : A →+* B) (x : A) (z : Multiplicative ZHat) :
    f (ZHat.frob k A (z ^ r) x) = ZHat.frob l B z (f x) := by
  have hd : DenseRange (fun n : ℕ => ofAdd (n : ZHat)) :=
    ZHat.denseRange_natCast
  have hc : Continuous (fun z => ZHat.frob k A (z ^ r)) :=
    (ZHat.frob k A).continuous.comp (continuous_id.pow r)
  have hc' : Continuous (ZHat.frob l B) := (ZHat.frob l B).continuous
  refine hd.induction_on z (p := fun z => f (ZHat.frob k A (z ^ r) x) =
    ZHat.frob l B z (f x)) ?_ ?_
  · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun z hz => ?_))
    filter_upwards [hc.continuousAt.eventually (eventually_gal_apply_eq _ x),
      hc'.continuousAt.eventually (eventually_gal_apply_eq _ (f x))]
      with y ha hb
    change f (ZHat.frob k A (y ^ r) x) ≠ ZHat.frob l B y (f x)
    rw [ha, hb]
    exact hz
  · intro n
    rw [map_pow, ZHat.frob_natCast, ZHat.frob_natCast,
      ← pow_mul, mul_comm n r, finiteFrob_pow_apply, finiteFrob_pow_apply, h, pow_mul, map_pow]

end Frob

open IsLocalRing

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

public theorem _root_.OAI.NumberTheory.Langlands.RingHom.local_resDegree_pos (f : K →+* L) (hf : Continuous f) :
    0 < resDegree K L :=
  letI := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  resDegree_pos K L

public theorem _root_.OAI.NumberTheory.Langlands.RingHom.local_resCard_eq (f : K →+* L) (hf : Continuous f) :
    resCard L = resCard K ^ resDegree K L :=
  letI := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  resCard_eq_pow K L

/-- Restriction of Galois elements multiplies degree by the residue degree. -/
public theorem AbsGal.degree_galMap (f : ClosureHom K L) (hf : Continuous f.base)
    (σ : AbsGal L) :
    degree K (f.galMap σ) = degree L σ ^ resDegree K L := by
  have h := f.base.local_resCard_eq hf
  let := normedAlgebraOfIsometry f.bar (f.isometry_bar hf)
  apply ZHat.frob_injective (resField K) (resField (AlgClosure K))
  rw [← residueGal_eq_frob]
  refine AlgEquiv.ext fun x => ?_
  apply (algebraMap (resField (AlgClosure K)) (resField (AlgClosure L))).injective
  rw [frob_naturality (resField K) (resField L) (resDegree K L) h,
    ← residueGal_eq_frob]
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [residueGal_residue, ResidueField.algebraMap_residue, ResidueField.algebraMap_residue,
    residueGal_residue]
  refine congrArg _ (Subtype.ext ?_)
  rw [integers.coe_algebraMap, integers.coe_gal, integers.coe_gal, integers.coe_algebraMap]
  exact f.bar_galMap σ _

public theorem ClosureHom.galMap_mem_inertia (f : ClosureHom K L) (hf : Continuous f.base)
    (σ : AbsGal L) :
    f.galMap σ ∈ AbsGal.inertia K ↔ σ ∈ AbsGal.inertia L := by
  rw [AbsGal.mem_inertia, AbsGal.degree_galMap f hf, AbsGal.mem_inertia]
  nth_rw 1 [← one_pow (resDegree K L) (M := Multiplicative ZHat)]
  exact (pow_left_injective (f.base.local_resDegree_pos hf).ne').eq_iff

end OAI.NumberTheory.Langlands
