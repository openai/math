module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag.Scalar
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
import Mathlib.RingTheory.Etale.Field

/-!
# Constructing the comparison
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

open NumberTheory.Langlands

open _root_.CategoryTheory AG

variable (p : ℕ) [Fact p.Prime]


private lemma ét :
    (base p).FormallySmooth ∧ (base p).FormallyUnramified := by
  have e : base p = (algebraMap ℚ_[p] (QpBar p)).comp (algebraMap ℤ_[p] ℚ_[p]) :=
    RingHom.ext Period.coe_coeff
  have h : (base p).FormallyEtale := by
    rw [e]
    exact .comp (RingHom.formallyEtale_algebraMap.mpr
      (.of_isLocalization (nonZeroDivisors _)))
      (RingHom.formallyEtale_algebraMap.mpr (.of_isSeparable ..))
  let := (base p).toAlgebra
  have : Algebra.FormallyEtale ℤ_[p] (QpBar p) := h
  exact ⟨(inferInstance : Algebra.FormallySmooth ..),
    (inferInstance : Algebra.FormallyUnramified ..)⟩

variable [Concrete]

private lemma bijective (d) (X : Over (spec (QpBar p))) (i) (hx : Smooth X.hom) :
    Function.Bijective (cmp (base p) d X i) := by
  have := hx.representable.scheme
  apply cmp_bijective _ _ _ (ét p).2
  have := sch (base p) X
  apply aff_qi
  intro A _ u hu x ex
  obtain ⟨y,ey⟩ := spec.sp_surjective (u ≫ X.hom)
  have hy : Smooth (sp y) := ey.symm ▸ hu.etale.smooth.comp hx
  have hy : y.Smooth := hy.spec
  have : x = y.comp (base p) := spec.sp_injective
    (ex.symm.trans (congrArg (· ≫ sp (base p)) ey.symm))
  subst x
  apply qi_left _ _ ((ét p).1.comp hy.formallySmooth)
  intro n hn
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')).map y

def comparison : Comparison p where
  cmp d X := cmp (base p) d X
  bijective := bijective p
  map {X Y} d := cmp_map (base p) d X Y
  lower h X := cmp_drop (base p) X h
  cup d X := cmp_cup (base p) d X
  constant d k :=
    cmp_scalar (base p) d (base p k) (ét p).2 _ _ (ground_left d (base p) k)
  one c hc x hx :=
    cmp_scalar (base p) 1 x (ét p).2 c hc (fun w hw ↦ one_left (base p) c w x hx (hw Nat.zero_lt_one))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

