module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Read
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Sky

/-!
# Reading a finite segment

See `Port.Read` for the full reading. We apply the finite segment also with
a locally integrable singularity at an endpoint, for the short polar reading
in the macro-controller (Hi, K5 laser through focus). Here `h` is the actual
metric variation in chamber normalization.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Sky

open Filter Set MeasureTheory Branching.EAlg SmoothBranching.EAlg SmoothBranching.Bichar
open scoped Interval SmoothBranching.FastInstances

variable (g : Met)

def Edible (h : V 4 → Ten ℝ) (z : Sky) (u : ℝ) : Prop :=
  IntervalIntegrable (fun s => rhs g h (atTime g z s)) volume u z.t

def increment (h : V 4 → Ten ℝ) (z : Sky) (u : ℝ) : ℝ :=
  ∫ s in u..z.t, rhs g h (atTime g z s)

variable {g} {z : Sky} {u : ℝ} {h k : V 4 → Ten ℝ}

private lemma plus_rhs (g : Met) (h k : V 4 → Ten ℝ) (z : Sky) :
    rhs g (h + k) z = rhs g h z + rhs g k z := by
  simp only [rhs, Pi.add_apply, dotProduct_add, neg_add]

private lemma scale_rhs (g : Met) (c : ℝ) (h : V 4 → Ten ℝ) (z : Sky) :
    rhs g (c • h) z = c * rhs g h z := by
  simp only [rhs, Pi.smul_apply, dotProduct_smul, smul_eq_mul, mul_neg]

lemma Edible.add (hh : Edible g h z u) (hk : Edible g k z u) : Edible g (h + k) z u := by
  simp_rw [Edible, plus_rhs]
  exact IntervalIntegrable.add hh hk

lemma Edible.smul (hh : Edible g h z u) (c : ℝ) : Edible g (c • h) z u := by
  simp_rw [Edible, scale_rhs]
  exact IntervalIntegrable.const_mul hh c

lemma increment_add (hh : Edible g h z u) (hk : Edible g k z u) :
    increment g (h + k) z u = increment g h z u + increment g k z u := by
  simp_rw [increment, plus_rhs]
  exact intervalIntegral.integral_add hh hk

lemma increment_smul (g : Met) (c : ℝ) (h : V 4 → Ten ℝ) (z : Sky) (u : ℝ) :
    increment g (c • h) z u = c * increment g h z u := by
  simp_rw [increment, scale_rhs, intervalIntegral.integral_const_mul]

private lemma ae_rhs (he : ∀ s ∈ uIoo u z.t, h (atTime g z s).1 = k (atTime g z s).1) :
    ∀ᵐ s ∂volume, s ∈ Ι u z.t → rhs g h (atTime g z s) = rhs g k (atTime g z s) := by
  filter_upwards [Measure.ae_ne volume (max u z.t)] with s hne hs
  rw [rhs, rhs, he s ⟨hs.1, hs.2.lt_of_ne hne⟩]

lemma Edible.congr (hh : Edible g h z u)
    (he : ∀ s ∈ uIoo u z.t, h (atTime g z s).1 = k (atTime g z s).1) :
    Edible g k z u :=
  IntervalIntegrable.congr_ae hh ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_rhs he))

lemma increment_congr (he : ∀ s ∈ uIoo u z.t, h (atTime g z s).1 = k (atTime g z s).1) :
    increment g h z u = increment g k z u :=
  intervalIntegral.integral_congr_ae (ae_rhs he)

open EAlg.Reduced
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Variation of chamber metric when varying the metric-chart field. -/
def variation (base : V 4 → Ten ℝ) : (V 4 → Ten ℝ) →ₗ[ℝ] (V 4 → Ten ℝ) where
  toFun w x := ten (fderiv ℝ decode (base x) (w x))
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, map_add]
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

lemma variation_apply (base w : V 4 → Ten ℝ) (x : V 4) :
    variation base w x = Real.exp (2 * size (base x)) • ((lift (base x)) *ᵥ w x) := by
  change ten (fderiv ℝ decode (base x) (w x)) = _
  rw [fderiv_decode, map_smul, ten_mat]

lemma mat_variation (base w : V 4 → Ten ℝ) (x : V 4) :
    mat (variation base w x) = fderiv ℝ decode (base x) (w x) := by
  rw [variation_apply, map_smul, fderiv_decode]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Sky
