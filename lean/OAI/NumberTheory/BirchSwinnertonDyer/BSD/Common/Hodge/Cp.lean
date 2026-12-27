module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.FieldTheory.KrullTopology

/-!
# The completed algebraic closure

A wrapper to keep typeclass inference cheap in period rings.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

abbrev Gp (p : Nat.Primes) := Gal(PadicAlgCl p/ℚ_[p])

variable (p : Nat.Primes)

private local instance : IsIsometricSMul (Gp p) (PadicAlgCl p) :=
  ⟨fun g => Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    exact (spectralNorm_eq_of_equiv g (x - y)).symm⟩

private local instance : UniformContinuousConstSMul (Gp p) (PadicAlgCl p) :=
  ⟨fun g => (isometry_smul (PadicAlgCl p) g).uniformContinuous⟩

private abbrev completionAction (M R : Type*) [Monoid M] [NormedRing R]
    [MulSemiringAction M R] [UniformContinuousConstSMul M R] :
    MulSemiringAction M (UniformSpace.Completion R) where
  smul_one g := by
    rw [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_smul, smul_one]
  smul_mul g x y := by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq
        ((continuous_fst.mul continuous_snd).const_smul g)
        ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
    | ih =>
      rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_smul, smul_mul',
        UniformSpace.Completion.coe_mul]
      simp only [UniformSpace.Completion.coe_smul]

private structure CompletionPackage (p : Nat.Primes) where
  C : Type
  [fld : NontriviallyNormedField C]
  [ultra : IsUltrametricDist C]
  [alg₁ : NormedAlgebra ℚ_[p] C]
  [alg₂ : NormedAlgebra (PadicAlgCl p) C]
  [tower : IsScalarTower ℚ_[p] (PadicAlgCl p) C]
  [complete : CompleteSpace C]
  [closed : IsAlgClosed C]
  [char : CharZero C]
  dense : DenseRange (algebraMap (PadicAlgCl p) C)
  [act : MulSemiringAction (Gp p) C]
  action_map (g : Gp p) (x : PadicAlgCl p) :
    g • algebraMap _ C x = algebraMap _ _ (g x)
  continuous (g : Gp p) : Continuous ((g • ·) : C → C)

private opaque cp : CompletionPackage p := {
  C := ℂ_[p]
  dense := UniformSpace.Completion.denseRange_coe
  act := completionAction _ (PadicAlgCl p)
  action_map g x := (UniformSpace.Completion.coe_smul g x).symm
  continuous g := show Continuous ((g • ·) : ℂ_[p] → ℂ_[p]) from continuous_const_smul g
}

/-- The completion of the fixed algebraic closure of ℚ_p. -/
def Cp (p : Nat.Primes) : Type := (cp p).C

@[no_expose] instance : NontriviallyNormedField (Cp p) :=
  (cp p).fld

instance : IsUltrametricDist (Cp p) :=
  (cp p).ultra

@[no_expose] instance : NormedAlgebra ℚ_[p] (Cp p) :=
  (cp p).alg₁

@[no_expose] instance : NormedAlgebra (PadicAlgCl p) (Cp p) :=
  (cp p).alg₂

instance : IsScalarTower ℚ_[p] (PadicAlgCl p) (Cp p) :=
  (cp p).tower

instance : CompleteSpace (Cp p) := (cp p).complete
instance : IsAlgClosed (Cp p) := (cp p).closed
instance : CharZero (Cp p) := (cp p).char

lemma Cp.denseRange : DenseRange (algebraMap (PadicAlgCl p) (Cp p)) :=
  (cp p).dense

@[no_expose] instance : MulSemiringAction (Gp p) (Cp p) :=
  (cp p).act

variable {p}

lemma Cp.smul_algebraMap (g : Gp p) (x : PadicAlgCl p) :
    g • algebraMap _ (Cp p) x = algebraMap _ (Cp p) (g x) :=
  (cp p).action_map g x

instance : IsIsometricSMul (Gp p) (Cp p) := by
  constructor
  intro g
  have h : Continuous ((g • ·) : Cp p → Cp p) :=
    (cp p).continuous g
  suffices hn : ∀ x : Cp p, ‖g • x‖ = ‖x‖ by
    exact Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← smul_sub, hn, dist_eq_norm]
  intro x
  refine (Cp.denseRange p).induction_on x (isClosed_eq h.norm continuous_id.norm) ?_
  intro x
  rw [Cp.smul_algebraMap, norm_algebraMap', norm_algebraMap']
  exact (spectralNorm_eq_of_equiv g x).symm

instance : SMulCommClass (Gp p) ℚ_[p] (Cp p) :=
  ⟨fun g a x => by
    rw [Algebra.smul_def, smul_mul', Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) (Cp p), Cp.smul_algebraMap, g.commutes]⟩

open Filter Topology

instance : ContinuousSMul (Gp p) (Cp p) where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨g, x⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨a, ha⟩ := (Cp.denseRange p).exists_dist_lt x (half_pos hε)
    have hs : ∀ᶠ y : Gp p × Cp p in 𝓝 (g, x), (g⁻¹ * y.1) • a = a := by
      have hc : Continuous (fun y : Gp p × Cp p => g⁻¹ * y.1) := continuous_const.mul continuous_fst
      exact hc.continuousAt ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) a).mem_nhds (by simp))
    have hx : ∀ᶠ y : Gp p × Cp p in 𝓝 (g, x),
        dist y.2 (algebraMap _ (Cp p) a) < ε / 2 :=
      (continuous_snd.dist continuous_const).continuousAt.eventually (gt_mem_nhds ha)
    filter_upwards [hs, hx] with y hy hy'
    have hg : y.1 a = g a := by
      change g.symm (y.1 a) = _ at hy
      exact g.symm.injective (hy.trans (g.symm_apply_apply a).symm)
    have h1 := dist_triangle (y.1 • y.2) (y.1 • algebraMap _ (Cp p) a) (g • x)
    rw [dist_smul, Cp.smul_algebraMap, hg, ← Cp.smul_algebraMap, dist_smul, dist_comm _ x] at h1
    exact h1.trans_lt (add_halves ε ▸ add_lt_add hy' ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
