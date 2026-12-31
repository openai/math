module
public import OAI.MathematicalPhysics.NewtonianGravity.Y.Split
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow

/-!
# Flow of interacting sites

Group flow of `Y.vf m ε` in ordinary time on its natural collision-free intervals.
Parameter regularity, symplecticity, conservation and covariance; relation to
`Y.free` at ε = 0.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Y
open Set Filter
open scoped Topology FastNormed

variable {κ : Type} [Fintype κ] {d : ℕ}

section
variable {m : Mass (Option κ)} {ε t : ℝ} {y : Y κ d}

lemma flow_param (hm : m.Pos) (ht : t ∈ (vf m ε).times y) :
    (∀ᶠ z in 𝓝 ((m,ε),t,y), z.2.1 ∈ (vf z.1.1 z.1.2).times z.2.2) ∧
    ContDiffAt ℝ ⊤ (fun z => (vf z.1.1 z.1.2).flow z.2.1 z.2.2) ((m,ε),t,y) := by
  have hd : ∀ s ∈ uIcc 0 t, (vf m ε).flow s y ∈ dom κ d :=
    fun _ hs => (vf m ε).flow_mem ((vf m ε).uIcc_subset_times ht hs)
  exact VF.contDiffAt_flow_param (fun p : Mass (Option κ) × ℝ => vf p.1 p.2)
    (p := (m,ε)) (by decide) ht
    (fun s hs => continuousAt_snd.eventually (isOpen_dom.eventually_mem (hd s hs)))
    (fun s hs => cd_vec contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd hm (hd s hs))

end

section

variable (m : Mass (Option κ)) (ε : ℝ)

lemma H_flow (t : ℝ) (y : Y κ d) :
    H m ε ((vf m ε).flow t y) = H m ε y :=
  (vf m ε).eq_of_first_integral
    (fun _ hy => (contDiffAt_H m ε hy).differentiableAt one_ne_zero)
    (fun y _ => fderiv_H_vec m ε y) t y

lemma hasFDerivAt_H {y : Y κ d} (hy : y ∈ dom κ d) :
    HasFDerivAt (H m ε) (omega κ d ((vf m ε).vec y)) y :=
  Symp.hasFDerivAt_ham (Ω := fun _ => omega κ d) isSymp_omega
    ((contDiffAt_H m ε hy).differentiableAt one_ne_zero)

variable {m ε}

lemma preserves_flow {y : Y κ d} {t : ℝ} (ht : t ∈ (vf m ε).times y) :
    Symp.Preserves (omega κ d) (omega κ d) (fderiv ℝ ((vf m ε).flow t) y) :=
  Symp.preserves_flow_const _ isSymp_omega.skew (fun _ hy => hasFDerivAt_H m ε hy) ht

variable (hm : m.Pos)
include hm

lemma angular_flow (ε t : ℝ) (y : Y κ d) :
    angular ((vf m ε).flow t y) = angular y :=
  (vf m ε).eq_of_first_integral
    (fun _ _ => contDiff_angular.differentiable one_ne_zero _)
    (fun _ hy => fderiv_angular_vec hm ε hy) t y

variable {t : ℝ} {y : Y κ d}

lemma flow_act {R : V d →L[ℝ] V d} (hR : ∀ x, ‖R x‖ = ‖x‖) (ht : t ∈ (vf m ε).times y) :
    t ∈ (vf m ε).times (act R y) ∧
    (vf m ε).flow t (act R y) = act R ((vf m ε).flow t y) := by
  have hi : Function.Injective R :=
    LinearIsometry.injective ⟨R.toLinearMap, hR⟩
  have h := (vf m ε).flow_map (vf m ε) 1 (act R)
    (fun _ hz => (act_mem_dom hi).mpr hz)
    (fun _ hz => by rw [one_smul, vec_act hm ε hR hz]) ht
  rwa [one_mul] at h

lemma flow_scale {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (ht : t ∈ (vf m ε).times y) :
    a/b*t ∈ (vf m (a*b^2*ε)).times (scale a b y) ∧
    (vf m (a*b^2*ε)).flow (a/b*t) (scale a b y) = scale a b ((vf m ε).flow t y) :=
  (vf m ε).flow_map _ _ _
    (fun _ hz => (scale_mem_dom ha.ne').mpr hz)
    (fun _ hz => by rw [div_eq_inv_mul, mul_smul, vec_scale hm ε ha b hz, inv_smul_smul₀ hb]) ht

lemma flow_rev (ht : t ∈ (vf m ε).times y) :
    -t ∈ (vf m ε).times (rev y) ∧
    (vf m ε).flow (-t) (rev y) = rev ((vf m ε).flow t y) := by
  have h := flow_scale hm zero_lt_one (neg_ne_zero.mpr one_ne_zero) ht
  rw [neg_one_sq, one_mul, one_mul, div_neg, div_one, neg_one_mul] at h
  exact h

end

/-! ### Zero interaction -/

section

variable (m : Mass (Option κ))

lemma hasDerivAt_free (y : Y κ d) (t : ℝ) :
    HasDerivAt (fun s => free m s y) (drift m (free m t y)) t := by
  have h := ((hasDerivAt_id' t).smul_const (drift m y)).const_add y
  rw [one_smul] at h
  rw [drift_free]
  exact h

variable {m} (hm : m.Pos) {y : Y κ d} {t : ℝ}
include hm

lemma flow_zero_strength (ht : t ∈ (vf m 0).times y) :
    (vf m 0).flow t y = free m t y := by
  let X : VF (Y κ d) := ⟨univ, drift m, isOpen_univ, (drift m).contDiff.contDiffOn⟩
  have h := (vf m 0).flow_congr_arc X ht (fun _ _ => ⟨trivial, vec_eq_zero_strength hm _⟩)
  have hs : X.SolvesOn (fun s => free m s y) (uIcc 0 t) :=
    ⟨fun _ _ => trivial, fun s _ => (hasDerivAt_free m y s).hasDerivWithinAt⟩
  exact h.2.symm.trans (hs.flow_end (free_zero ..)).2

lemma times_zero_strength :
    t ∈ (vf m 0).times y ↔ ∀ s ∈ uIcc 0 t, free m s y ∈ dom κ d := by
  constructor
  · intro ht s hs
    have h := (vf m 0).uIcc_subset_times ht hs
    rw [← flow_zero_strength hm h]
    exact (vf m 0).flow_mem h
  · intro hd
    refine (vf m 0).mem_times.mpr ⟨_, ⟨hd, ?_⟩, free_zero m y⟩
    intro s _
    rw [vec_eq_zero_strength hm]
    exact (hasDerivAt_free m y s).hasDerivWithinAt

end

end OAI.MathematicalPhysics.NewtonianGravity.Y
