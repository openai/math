module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.FunctionField
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Chart
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Vojta.KrullDimension

/-!
# Rational functions and logarithmic charts at the generic point

In positive dimension some rational function takes a transcendental
value. Each function is the ratio of sections of a power of a big
line bundle. A resolution provides an atlas of logarithmic charts
and a discrepancy section comparing the two log canonical bundles.
These existence results are used to prove termination.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

namespace OAI.NumberTheory.EffectiveVojta.Geometry

variable {k F : Type} [Field k] [Field F]
  {X : Scheme.{0}} [IsIntegral X] {x : X.pt F}

public lemma exists_transcendental_value (π : X ⟶ Sp k) [IsProper π] [CharZero F]
    (hdim : 0 < topologicalKrullDim X) (hx : x.support = genericPoint X) :
    ∃ a : X.Fn, ¬ IsAlgebraic ℚ (x.evalFn hx a) := by
  by_contra! h
  have : CharZero X.Fn := (x.evalFn hx).charZero
  have : Algebra.IsAlgebraic ℚ X.Fn := by
    let ev := (x.evalFn hx).toRatAlgHom
    exact ⟨fun a => (isAlgebraic_algHom_iff ev ev.injective).mp (h a)⟩
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := (Vojta.nontrivial_iff_topologicalKrullDim_pos X).mpr hdim
  -- Algebraicity would make even the trivial line big.
  exact not_big_one π (big_of_isAlgebraic qEff_one (Algebra.IsAlgebraic.tower_top (K := ℚ) _))

public lemma eval_atGen (hx : x.support = genericPoint X) (s : X.Raw) :
    x.evalFn hx (X.atGen s) = x.eval s :=
  (x.eval_def' _ hx s).symm

open Filter in
public lemma big_eval_ratio (π : X ⟶ Sp k) [IsProper π]
    (hx : x.support = genericPoint X) {A : X.Line} (hA : Big A) (a : X.Fn) :
    ∃ n : ℕ, 0 < n ∧ ∃ s t : X.Raw, (A ^ n).Reg s ∧ (A ^ n).Reg t ∧
      x.eval s ≠ 0 ∧ x.eval t = x.evalFn hx a * x.eval s := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, s, hs, hs', h⟩ := ((eventually_gt_atTop 0).and
    (hA.eventually_ratios 1 (Set.finite_singleton a))).exists
  obtain ⟨t, ht, ht'⟩ := h a rfl
  rw [mul_one] at hs ht
  refine ⟨n, hn, s, t, hs, ht, ?_⟩
  rw [← eval_atGen hx s, ← eval_atGen hx t, ht', map_mul]
  exact ⟨(map_ne_zero _).mpr hs', rfl⟩

private lemma lift_birat (hx : x.support = genericPoint X)
    {Y : Scheme.{0}} [IsIntegral Y] {f : Y ⟶ X} (hf : Birat f) :
    ∃ (y : Y.pt F) (hy : y.support = genericPoint Y),
      f.pt y = x ∧ Set.range (y.evalFn hy) ⊆ Set.range (x.evalFn hx) := by
  have := hf.isDominant
  let e := RingEquiv.ofBijective f.mapFn hf.bijective_mapFn
  let i := (x.evalFn hx).comp e.symm.toRingHom
  let y := Y.ptFn.map i
  have hy : y.support = genericPoint Y :=
    (Y.ptFn.support_map i).trans Y.support_ptFn
  refine ⟨y, hy, ?_, ?_⟩
  · have : i.comp f.mapFn = x.evalFn hx :=
      RingHom.ext fun a => congrArg _ (e.symm_apply_apply a)
    unfold y
    rw [Scheme.pt.pt_map, f.pt_ptFn, Scheme.pt.map_map, this, x.map_evalFn]
  · have hi : y.evalFn hy = i := Y.ptFn_map_injective (y.map_evalFn hy)
    rw [hi]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩

variable [NumberField k] {π : X ⟶ Sp k} [IsProper π] {D : Set X}

-- Adapted from OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.bound_snc.
private lemma atlas [CharZero X.Fn] (snc : SNC π D) :
    Nonempty (Atlas (logCanonical π D) D) := by
  have := snc.smooth
  have := Vojta.isNoetherian_of_finiteType π
  let := π.spFn.toAlgebra
  obtain ⟨n, d, s, hn, hs, det⟩ := chartGeneratorThm snc
  apply atlas_of_relative n d s hs
  intro c
  obtain ⟨z, hz⟩ := snc.exists_logChart c (hn c)
  obtain ⟨u, hu, he⟩ := det c z hz
  exact ⟨X.toFn c ∘ z, u, hz.toFn_ne_zero, hu, he,
    fun hc i => exists_raw_unit (hz.isUnit_off snc.isClosed hc i)⟩

-- Adapted from OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.bound_nc.
/-- Lift the generic point to a proper scheme with a logarithmic atlas.
The lift introduces no new rational function values and lies outside the
zero locus of the discrepancy section. -/
public lemma resolve [Smooth π] (nc : NC π D) (hx : x.support = genericPoint X) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (f : Y ⟶ X) (_ : IsProper (f ≫ π))
      (y : Y.pt F) (hy : y.support = genericPoint Y),
      f.pt y = x ∧ Set.range (y.evalFn hy) ⊆ Set.range (x.evalFn hx) ∧
      ∃ (_ : CharZero Y.Fn) (_ : Algebra.EssFiniteType ℚ Y.Fn)
        (L : Y.Line) (_ : Atlas L (f ⁻¹' D)) (s : Y.Raw),
        (L / f.lineMap (logCanonical π D)).Reg s ∧ y.eval s ≠ 0 := by
  obtain ⟨Y, f, _, _, hf, snc⟩ := exists_resolves π nc.isClosed
    (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have := snc.smooth
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  obtain ⟨y, hy, he, hr⟩ := lift_birat hx hf
  refine ⟨Y, inferInstance, f, inferInstance, y, hy, he, hr, ?_⟩
  let := (f ≫ π).spFn.toAlgebra
  have h0 : CharZero Y.Fn := charZero_of_injective_ringHom (f ≫ π).spFn.injective
  have := (f ≫ π).essFiniteType_spFn
  obtain ⟨s, hs, hs'⟩ := eff_iff_atGen.mp
    ((canonicalSpec.discrepancy_effExceptional f nc snc).eff hf)
  obtain ⟨T⟩ := atlas snc
  refine ⟨h0, Algebra.EssFiniteType.comp ℚ k Y.Fn, _, T, s, hs, ?_⟩
  rw [← eval_atGen hy s]
  exact (map_ne_zero _).mpr hs'

end OAI.NumberTheory.EffectiveVojta.Geometry
