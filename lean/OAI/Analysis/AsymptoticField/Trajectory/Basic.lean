module

public import OAI.Analysis.AsymptoticField.Trajectory.Definition
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Flow.RoomAPI

/-!
# Basic motion estimates and velocity gaps

Relaxation, restriction and concatenation API for `CCurve` (path or
variation, with error) and `CTrail` (path and gauged variation).
Also comparison of velocities to first order (`VGap`), with the
pointwise estimate viewed either in terms of arbitrary directions
or Jacobian matrices.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Trajectory

open Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise
variable [Scale]
section

variable {I J : Set 𝓡} {ε δ M M' : ℝ} {a b c : 𝓡}

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section Curve

variable {x y : CCurve E} {v : 𝓡 → E → E}

namespace CCurve

theorem Reg.mono (h : x.Reg I) (s : J ⊆ I) : x.Reg J where
  ni := h.ni.mono s
  ni_d := h.ni_d.mono s
  deriv _ ht := (h.deriv _ (s ht)).mono s

theorem Tracks.mono (h : x.Tracks I ε v) (s : J ⊆ I) : x.Tracks J ε v :=
  ⟨h.toReg.mono s, fun _ ht => h.err _ (s ht)⟩

theorem Tracks.weaken (h : x.Tracks I ε v) (le : ε ≤ δ) : x.Tracks I δ v :=
  ⟨h.toReg, fun _ ht => (h.err _ ht).trans le⟩

theorem Linearizes.mono (h : x.Linearizes I ε v) (s : J ⊆ I) : x.Linearizes J ε v :=
  ⟨h.toReg.mono s, fun _ ht => h.err _ (s ht)⟩

theorem Linearizes.weaken (h : x.Linearizes I ε v) (le : ε ≤ δ) : x.Linearizes I δ v :=
  ⟨h.toReg, fun _ ht => (h.err _ ht).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem Calm.mono (h : x.Calm I ε v M) (s : J ⊆ I) : x.Calm J ε v M :=
  fun _ ha _ hb => h _ (s ha) _ (s hb)

/-- Endpoint growth factor, like `Calm` but potentially sharper. -/
def Factor (x : CCurve E) (s t : 𝓡) (ε : ℝ) (v : 𝓡 → E → E) (g : ℝ) : Prop :=
  ∀ ⦃y : CCurve E⦄, y.Linearizes (uIcc s t) ε (clin v x) → ‖y t‖ ≤ g * ‖y s‖

theorem Factor.trans (h : x.Factor a b ε v M) (k : x.Factor b c ε v M')
    (mid : b ∈ uIcc a c) (nonneg : 0 ≤ M') :
    x.Factor a c ε v (M * M') := by
  intro _ hy
  rw [mul_comm M, mul_assoc]
  exact (k (hy.mono (uIcc_subset_uIcc_right mid))).trans
    (mul_le_mul_of_nonneg_left (h (hy.mono (uIcc_subset_uIcc_left mid))) nonneg)

theorem Factor.weaken (h : x.Factor a b ε v M) (le : δ ≤ ε) (le' : M ≤ M') :
    x.Factor a b δ v M' :=
  fun _ hy => (h (hy.weaken le)).trans (mul_le_mul_of_nonneg_right le' (norm_nonneg _))

theorem Calm.weaken (h : x.Calm I ε v M) (le : δ ≤ ε) (le' : M ≤ M') :
    x.Calm I δ v M' :=
  fun _ ha _ hb => Factor.weaken (h _ ha _ hb) le le'

theorem Tracks.zero (h : x.Tracks I 0 v) {t} (ht : t ∈ I) : x.d t = v t (x t) :=
  sub_eq_zero.mp <| norm_le_zero_iff.mp (h.err _ ht)

theorem Tracks.traj (h : x.Tracks I 0 v) : CTraj v x I :=
  ⟨h.ni, fun _ ht => h.zero ht ▸ h.deriv _ ht⟩

/-- Attach the expected derivative. -/
def driven (v : 𝓡 → E → E) (z : 𝓡 → E) : CCurve E :=
  ⟨z, fun t => v t (z t)⟩

end CCurve

variable {z : 𝓡 → E}

theorem CTraj.driven (h : CTraj v z I)
    (hv : NearlyInternalOn (Function.uncurry v) (I ×ˢ univ)) :
    (CCurve.driven v z).Tracks I 0 v where
  ni := h.ni
  ni_d := hv.comp (NearlyInternalOn.id.prod h.ni) fun _ ht => ⟨ht, trivial⟩
  deriv := h.deriv
  err _ _ := by simp [CCurve.driven]

theorem CCurve.Tracks.linearizes (h : x.Tracks I 0 v) :
    x.Linearizes I 0 v :=
  ⟨h.toReg, fun _ ht => by rw [zero_mul]; exact h.err _ ht⟩

theorem CCurve.Linearizes.tracks (h : x.Linearizes I 0 v) :
    x.Tracks I 0 v :=
  ⟨h.toReg, fun _ ht => by simpa using h.err _ ht⟩

end Curve

section Gap

variable {u v w : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {t : 𝓡} {z : AsymptoticVector3}

theorem VGap.weaken (h : VGap u v ε t z) (le : ε ≤ δ) :
    VGap u v δ t z :=
  ⟨h.1.trans le, fun a => (h.2 a).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem VGap.refl (he : 0 ≤ ε) : VGap u u ε t z := by
  simp [VGap, he, mul_nonneg he (norm_nonneg _)]

theorem VGap.symm (h : VGap u v ε t z) : VGap v u ε t z :=
  ⟨um_symm h.1, fun a => um_symm (h.2 a)⟩

theorem VGap.trans (h : VGap u v ε t z) (g : VGap v w ε t z) : VGap u w ε t z :=
  ⟨um_trans h.1 g.1, fun a => um_trans (h.2 a) (g.2 a)⟩

theorem VGap.lin {x : 𝓡 → AsymptoticVector3} (h : VGap u v ε t (x t)) (k : AsymptoticVector3) :
    ‖clin u x t k - clin v x t k‖ ≤ ε * ‖k‖ := by
  rw [clin_eq_dirDerivWithin, clin_eq_dirDerivWithin]
  exact h.2 _

variable {x y : CCurve AsymptoticVector3}

theorem CCurve.Tracks.vgap (h : x.Tracks I ε u)
    (g : ∀ t ∈ I, VGap u v ε t (x t)) :
    x.Tracks I ε v :=
  ⟨h.toReg, fun _ ht => um_trans (h.err _ ht) (g _ ht).1⟩

theorem CCurve.Linearizes.vgap (h : y.Linearizes I ε (clin u x))
    (g : ∀ t ∈ I, VGap u v ε t (x t)) :
    y.Linearizes I ε (clin v x) :=
  ⟨h.toReg, fun _ ht => um_trans (h.err _ ht) ((g _ ht).lin _)⟩

theorem CCurve.Calm.vgap [OrdConnected I] (h : x.Calm I ε u M)
    (g : ∀ t ∈ I, VGap u v ε t (x t)) :
    x.Calm I ε v M :=
  fun _ ha _ hb _ hy => h _ ha _ hb _ <|
    hy.vgap fun _ ht => (g _ ((show OrdConnected I from inferInstance).uIcc_subset ha hb ht)).symm

namespace CTrail

variable {p : CTrail}

theorem Along.vgap (h : p.Along I ε u)
    (g : ∀ t ∈ I, VGap u v ε t (p.x t)) :
    p.Along I ε v :=
  ⟨h.track.vgap g, h.y_reg, h.h_reg, h.ne,
    fun _ ht => um_trans (h.err _ ht) ((g _ ht).lin _)⟩

theorem Along.weaken (h : p.Along I ε v) (le : ε ≤ δ) :
    p.Along I δ v :=
  ⟨h.track.weaken le, h.y_reg, h.h_reg, h.ne,
    fun _ ht => (h.err _ ht).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem Along.mono (h : p.Along I ε v) (s : J ⊆ I) : p.Along J ε v :=
  ⟨h.track.mono s, h.y_reg.mono s, h.h_reg.mono s,
    fun _ ht => h.ne _ (s ht), fun _ ht => h.err _ (s ht)⟩

end CTrail
end Gap

/-! ## Concatenation -/

namespace CCurve

variable {x : CCurve E} {v : 𝓡 → E → E}

/-- Piecewise stability, cutting at any time, even outside the
life of the given trajectory. -/
theorem Calm.split [i : OrdConnected I]
    (h : x.Calm (I ∩ Iic b) ε v M) (h' : x.Calm (I ∩ Ici b) ε v M')
    (hM : 1 ≤ M) (hM' : 1 ≤ M') :
    x.Calm I ε v (M * M') := by
  intro s hs t ht
  have sub := i.uIcc_subset hs ht
  refine price_split (P := fun g s t => x.Factor s t ε v g)
    b hM hM' (fun f => f.weaken le_rfl) Factor.trans ?_ ?_
  · intro _ _ j l
    exact h _ ⟨sub (j left_mem_uIcc), l left_mem_uIcc⟩
      _ ⟨sub (j right_mem_uIcc), l right_mem_uIcc⟩
  · intro _ _ j l
    exact h' _ ⟨sub (j left_mem_uIcc), l left_mem_uIcc⟩
      _ ⟨sub (j right_mem_uIcc), l right_mem_uIcc⟩

theorem Calm.append (h : x.Calm (uIcc a b) ε v M) (h' : x.Calm (uIcc b c) ε v M')
    (hM : 1 ≤ M) (hM' : 1 ≤ M') :
    x.Calm (uIcc a c) ε v (M * M') := by
  rcases le_total a c with l | l
  · rw [uIcc_of_le l]
    exact Calm.split (b := b)
      (h.mono fun _ hz => mem_uIcc_of_le hz.1.1 hz.2)
      (h'.mono fun _ hz => mem_uIcc_of_le hz.2 hz.1.2)
      hM hM'
  · rw [uIcc_comm, uIcc_of_le l, mul_comm]
    exact Calm.split (b := b)
      (h'.mono fun _ hz => mem_uIcc_of_ge hz.1.1 hz.2)
      (h.mono fun _ hz => mem_uIcc_of_ge hz.2 hz.1.2)
      hM' hM

end CCurve

end

/-! ## Velocity gaps via Jacobians and jets -/

namespace VGap

variable {u v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {ε : ℝ} {t : 𝓡} {x : AsymptoticVector3}

lemma jacobian (h : VGap u v ε t x) :
    ‖jacobianWithin univ (u t) x - jacobianWithin univ (v t) x‖ ≤ ε := by
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  rw [Matrix.sub_mulVec, jacobianWithin_mulVec, jacobianWithin_mulVec]
  simpa only [norm_asymptoticUnitVec, mul_one] using h.2 (asymptoticUnitVec j)

lemma iff_val_jacobian : VGap u v ε t x ↔ ‖u t x - v t x‖ ≤ ε ∧
    ‖jacobianWithin univ (u t) x - jacobianWithin univ (v t) x‖ ≤ ε := by
  refine ⟨fun h => ⟨h.1, h.jacobian⟩, fun h => ⟨h.1, fun a => ?_⟩⟩
  rw [← jacobianWithin_mulVec, ← jacobianWithin_mulVec, ← Matrix.sub_mulVec]
  exact (norm_mulVec_le ..).trans (by gcongr; exact h.2)

lemma iff_zero : VGap u 0 ε t x ↔
    ‖u t x‖ ≤ ε ∧ ‖jacobianWithin univ (u t) x‖ ≤ ε := by
  rw [iff_val_jacobian, show jacobianWithin univ
    ((0 : 𝓡 → AsymptoticVector3 → AsymptoticVector3) t) x = 0 from jacobianWithin_const_univ _]
  simp

lemma add {u' v' : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : VGap u v ε t x) (h' : VGap u' v' ε t x)
    (ru : RegularAt (u t) x) (rv : RegularAt (v t) x)
    (ru' : RegularAt (u' t) x) (rv' : RegularAt (v' t) x) :
    VGap (u + u') (v + v') ε t x := by
  rw [iff_val_jacobian, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    jacobianWithin_add ru.diff ru'.diff, jacobianWithin_add rv.diff rv'.diff,
    add_sub_add_comm, add_sub_add_comm (jacobianWithin univ (u t) x)]
  exact ⟨um_add h.1 h'.1, um_add h.jacobian h'.jacobian⟩

lemma of_smul_zero {c : 𝓡} (h : VGap v 0 ε t x) (k : ‖c‖ ≤ 1)
    (e : u t = c • v t) : VGap u 0 ε t x := by
  rw [iff_zero] at h ⊢
  rw [e, Pi.smul_apply, show jacobianWithin univ
    (c • v t) x = _ from jacobianWithin_smul_left (v t) c]
  exact ⟨um_smul_left k h.1, um_smul_left k h.2⟩

theorem of_split {w : AsymptoticVector3 → AsymptoticVector3} (e : u t = w + v t)
    (dw : DifferentiableAt 𝓡 w x) (dv : DifferentiableAt 𝓡 (v t) x)
    (val : ‖w x‖ ≤ ε) (der : ∀ h, ‖dirDerivWithin univ h w x‖ ≤ ε * ‖h‖) :
    VGap u v ε t x := by
  rw [VGap, e, Pi.add_apply, add_sub_cancel_right]
  refine ⟨val, fun h => ?_⟩
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_add dw dv,
    add_apply, add_sub_cancel_right, ← dirDerivWithin_univ]
  exact der h

theorem of_jetNorm_sub {r A} (h : JetBound (closedBall 0 r) (u t - v t) x A)
    (dv : DifferentiableAt 𝓡 (v t) x) (pos : 0 < r) (val : A ≤ ε) (der : A / r ≤ ε) :
    VGap u v ε t x := by
  refine of_split (sub_add_cancel (u t) (v t)).symm h.reg.diff dv (h.norm.trans val)
    (fun k => ?_)
  rw [mul_comm]
  exact (h.dirDerivWithin_ball pos k).norm.trans (mul_le_mul_of_nonneg_left der (norm_nonneg _))

lemma jetNorm_zero {r A} (h : JetBound (closedBall 0 r) (u t) x A)
    (pos : 0 < r) (low : A ≤ ε) (high : A / r ≤ ε) : VGap u 0 ε t x :=
  of_jetNorm_sub (by rwa [Pi.zero_apply, sub_zero]) (differentiableAt_const _) pos low high

theorem of_jetNorm_unit_zero {A} (h : JetBound (closedBall 0 1) (u t) x A) (le : A ≤ ε) :
    VGap u 0 ε t x :=
  jetNorm_zero h zero_lt_one le (by rwa [div_one])

end VGap
end Trajectory

end

end OAI.Analysis.AsymptoticField
