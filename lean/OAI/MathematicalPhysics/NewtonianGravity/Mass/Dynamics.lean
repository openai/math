module

public import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Ordinary N-body dynamics

Specializes the ODE API to the N-body vector field; proves the integrals of motion
and the virial (Lagrange-Jacobi) identity, including the formula for radial acceleration.
Center-of-mass motion is inertial. In particular the centered system (`m.com z = 0`)
is invariant. Flow statements use actual Newtonian time.
Also how trajectories transform under the symmetries in Geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set
open scoped RealInnerProductSpace

namespace Mass

variable {ι κ : Type} [Fintype ι] [Fintype κ] (m : Mass ι)
variable {d : ℕ} {z : Phase ι d} {t : ℝ} {n : WithTop ℕ∞}

lemma solvesOn_iff {f : ℝ → Phase ι d} {s : Set ℝ} :
    (m.vf d).SolvesOn f s ↔ ∀ t ∈ s, f t ∈ ordinary ∧
      HasDerivWithinAt (fun t => (f t).1) (f t).2 s t ∧
      HasDerivWithinAt (fun t => (f t).2) (m.accel (f t).1) s t := by
  constructor
  · intro h t ht
    exact ⟨h.mem ht,
      (ContinuousLinearMap.fst ℝ (Config ι d) (Config ι d)).hasFDerivAt.comp_hasDerivWithinAt
        t (h.deriv ht),
      (ContinuousLinearMap.snd ℝ (Config ι d) (Config ι d)).hasFDerivAt.comp_hasDerivWithinAt
        t (h.deriv ht)⟩
  exact fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2.1.prodMk (h t ht).2.2⟩

/-! ## Regularity, including in the masses -/

lemma contDiffAt_flow (ht : t ∈ (m.vf d).times z) :
    ContDiffAt ℝ n (Function.uncurry (m.vf d).flow) (t, z) :=
  (m.vf d).contDiffAt_flow m.contDiffOn_vec ht

private lemma joint (ht : t ∈ (m.vf d).times z) :
    (∀ᶠ p : Mass ι × ℝ × Phase ι d in nhds (m, t, z), p.2.1 ∈ (p.1.vf d).times p.2.2) ∧
    ContDiffAt ℝ ⊤
      (fun p : Mass ι × ℝ × Phase ι d => (p.1.vf d).flow p.2.1 p.2.2) (m, t, z) :=
  have ho : IsOpen {p : Mass ι × Phase ι d | p.2 ∈ ordinary} :=
    isOpen_ordinary.preimage continuous_snd
  have hd := fun r (hr : r ∈ uIcc 0 t) => (m.vf d).flow_mem ((m.vf d).uIcc_subset_times ht hr)
  VF.contDiffAt_flow_param (fun m : Mass ι => m.vf d) (n := ⊤) (by decide) ht
    (fun r hr => ho.mem_nhds (hd r hr)) (fun r hr => m.contDiffAt_vec_joint (hd r hr))

lemma isOpen_flow_domain :
    IsOpen {p : Mass ι × ℝ × Phase ι d | p.2.1 ∈ (p.1.vf d).times p.2.2} :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (joint _ hp).1

lemma contDiffAt_flow_joint (ht : t ∈ (m.vf d).times z) :
    ContDiffAt ℝ n
      (fun p : Mass ι × ℝ × Phase ι d => (p.1.vf d).flow p.2.1 p.2.2) (m, t, z) :=
  (m.joint ht).2.of_le le_top

lemma contDiffAt_flow_time (ht : t ∈ (m.vf d).times z) :
    ContDiffAt ℝ n (fun t => (m.vf d).flow t z) t :=
  (m.contDiffAt_flow ht).comp t (contDiffAt_id.prodMk contDiffAt_const)

lemma flow_ordinary (ht : t ∈ (m.vf d).times z) : (m.vf d).flow t z ∈ ordinary :=
  (m.vf d).flow_mem ht

lemma hasDerivAt_flow_fst (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => ((m.vf d).flow t z).1) ((m.vf d).flow t z).2 t :=
  (ContinuousLinearMap.fst ℝ (Config ι d) (Config ι d)).hasFDerivAt.comp_hasDerivAt _
    ((m.vf d).hasDerivAt_flow ht)

lemma hasDerivAt_flow_snd (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => ((m.vf d).flow t z).2) (m.accel ((m.vf d).flow t z).1) t :=
  (ContinuousLinearMap.snd ℝ (Config ι d) (Config ι d)).hasFDerivAt.comp_hasDerivAt _
    ((m.vf d).hasDerivAt_flow ht)

lemma hasDerivAt_flow_pos (ht : t ∈ (m.vf d).times z) (i : ι) :
    HasDerivAt (fun t => ((m.vf d).flow t z).1 i) (((m.vf d).flow t z).2 i) t :=
  hasDerivAt_pi.mp (m.hasDerivAt_flow_fst ht) i

lemma hasDerivAt_flow_vel (ht : t ∈ (m.vf d).times z) (i : ι) :
    HasDerivAt (fun t => ((m.vf d).flow t z).2 i) (m.accel ((m.vf d).flow t z).1 i) t :=
  hasDerivAt_pi.mp (m.hasDerivAt_flow_snd ht) i

/-! ## Integrals of motion -/

private lemma along {f g : ℝ → V d} {v : V d} (ht : t ∈ (m.vf d).times z)
    (df : ∀ s ∈ (m.vf d).times z, HasDerivAt f v s)
    (dg : ∀ s, HasDerivAt g v s) (h : f 0 = g 0) :
    f t = g t :=
  ((m.vf d).isOpen_times z).eqOn_of_deriv_eq
    ((m.vf d).ordConnected_times z).convex.isPreconnected
    (fun s hs => (df s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (dg s).differentiableAt.differentiableWithinAt)
    (fun s hs => (df s hs).deriv.trans (dg s).deriv.symm)
    ((m.vf d).zero_mem_times.mpr ((m.vf d).mem_dom ht)) h ht

lemma cm_flow_snd (t : ℝ) (z : Phase ι d) :
    m.cm ((m.vf d).flow t z).2 = m.cm z.2 := by
  by_cases ht : t ∈ (m.vf d).times z
  · refine m.along (f := fun s => m.cm ((m.vf d).flow s z).2) ht
      (fun s hs => (m.cm.hasFDerivAt.comp_hasDerivAt s (m.hasDerivAt_flow_snd hs)).congr_deriv
        (m.cm_accel _))
      (fun s => hasDerivAt_const s (m.cm z.2)) ?_
    rw [VF.flow_zero]
  rw [VF.flow_of_notMem _ ht]

lemma cm_flow_fst (ht : t ∈ (m.vf d).times z) :
    m.cm ((m.vf d).flow t z).1 = m.cm z.1 + t • m.cm z.2 := by
  refine m.along (f := fun s => m.cm ((m.vf d).flow s z).1) ht
    (fun s hs => (m.cm.hasFDerivAt.comp_hasDerivAt s (m.hasDerivAt_flow_fst hs)).congr_deriv
      (m.cm_flow_snd _ _))
    (fun s => (((hasDerivAt_id' s).smul_const _).const_add _).congr_deriv (one_smul ℝ _)) ?_
  simp

lemma com_flow (ht : t ∈ (m.vf d).times z) :
    m.com ((m.vf d).flow t z) = ((m.com z).1 + t • (m.com z).2, (m.com z).2) := by
  simp only [com_apply, m.cm_flow_fst ht, cm_flow_snd, smul_add, smul_comm t (Real.sqrt _)]

lemma com_flow_zero (hz : m.com z = 0) (t : ℝ) : m.com ((m.vf d).flow t z) = 0 := by
  by_cases ht : t ∈ (m.vf d).times z
  · rw [m.com_flow ht, hz, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]
    rfl
  rw [VF.flow_of_notMem _ ht, hz]

lemma H_flow (t : ℝ) (z : Phase ι d) : m.H ((m.vf d).flow t z) = m.H z :=
  (m.vf d).eq_of_first_integral (fun _ => m.differentiableAt_H)
    (fun _ => m.fderiv_H_vec) t z

lemma J_flow (t : ℝ) (z : Phase ι d) : m.J ((m.vf d).flow t z) = m.J z :=
  (m.vf d).eq_of_first_integral (fun w _ => m.differentiable_J w)
    (fun w _ => m.fderiv_J_vec w) t z

/-! ## Virial identity -/

lemma hasDerivAt_inertia (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => m.inertia ((m.vf d).flow t z).1)
      (2 * m.pairing ((m.vf d).flow t z).1 ((m.vf d).flow t z).2) t :=
  m.hasDerivAt_inertia_path (m.hasDerivAt_flow_fst ht)

lemma hasDerivAt_pairing (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => m.pairing ((m.vf d).flow t z).1 ((m.vf d).flow t z).2)
      (m.K ((m.vf d).flow t z).2 + m.H z) t := by
  refine (ContinuousLinearMap.hasDerivAt_of_bilinear (B := m.pairing)
    (fun _ => m.hasDerivAt_flow_fst ht)
    (fun _ => m.hasDerivAt_flow_snd ht)).congr_deriv ?_
  rw [← m.H_flow t z, pairing_accel, add_comm, ← inertia, H, ← two_mul_K, two_mul,
    sub_eq_add_neg, add_assoc]

lemma hasDerivAt_deriv_inertia (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (deriv (fun t => m.inertia ((m.vf d).flow t z).1))
      (2 * m.K ((m.vf d).flow t z).2 + 2 * m.H z) t := by
  rw [← mul_add]
  refine ((m.hasDerivAt_pairing ht).const_mul 2).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (((m.vf d).isOpen_times z).mem_nhds ht)
    (fun s hs => (m.hasDerivAt_inertia hs).deriv)

section
variable [Nontrivial ι] {m}

lemma Pos.hasDerivAt_radius (hm : m.Pos) (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => m.radius ((m.vf d).flow t z).1) (m.radSpeed ((m.vf d).flow t z)) t :=
  ((m.hasDerivAt_inertia ht).sqrt
    (hm.inertia_pos (regularConfig_ne_zero (m.flow_ordinary ht))).ne').congr_deriv
      (mul_div_mul_left _ _ two_ne_zero)

lemma Pos.hasDerivAt_radSpeed (hm : m.Pos) (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => m.radSpeed ((m.vf d).flow t z))
      ((m.K ((m.vf d).flow t z).2 + m.H z - (m.radSpeed ((m.vf d).flow t z)) ^ 2) /
        m.radius ((m.vf d).flow t z).1) t := by
  have hr := (hm.radius_pos_of_mem (m.flow_ordinary ht)).ne'
  refine ((m.hasDerivAt_pairing ht).div (hm.hasDerivAt_radius ht) hr).congr_deriv ?_
  rw [sq, ← div_div, sub_div, mul_div_cancel_right₀ _ hr, mul_div_right_comm, sq]
  rfl

end

open scoped ENNReal

/-! ## Time reversal -/

private lemma reverse (t : ℝ) (z : Phase ι d) :
    (t ∈ (m.vf d).times (reversePhase z) ↔ -t ∈ (m.vf d).times z) ∧
      (m.vf d).flow t (reversePhase z) = reversePhase ((m.vf d).flow (-t) z) := by
  have h : (m.vf d).Scale (m.vf d) (-1) reversePhase :=
    ⟨fun _ hw => hw, fun w _ => by rw [vec_reversePhase, neg_one_smul]⟩
  rw [← neg_one_mul t]
  exact h.conjugate h (neg_mul_neg .. |>.trans (one_mul _)) (reversePhase_reversePhase z) t

lemma times_reversePhase :
    t ∈ (m.vf d).times (reversePhase z) ↔ -t ∈ (m.vf d).times z :=
  (m.reverse t z).1

lemma flow_reversePhase (t : ℝ) (z : Phase ι d) :
    (m.vf d).flow t (reversePhase z) = reversePhase ((m.vf d).flow (-t) z) :=
  (m.reverse t z).2

lemma life_reversePhase (s : Side) (z : Phase ι d) :
    (m.vf d).life s (reversePhase z) = (m.vf d).life s.flip z := by
  simp only [VF.life_eq, times_reversePhase, Side.time_flip]

/-! ## Galilean translations -/

private lemma translate (w : V d × V d) (ht : t ∈ (m.vf d).times z) :
    t ∈ (m.vf d).times (galilean w z) ∧
      (m.vf d).flow t (galilean w z) =
        galilean (w.1 + t • w.2, w.2) ((m.vf d).flow t z) := by
  refine VF.SolvesOn.flow
    (f := fun s => galilean (w.1 + s • w.2, w.2) ((m.vf d).flow s z)) ?_
    ((m.vf d).ordConnected_times z) ((m.vf d).zero_mem_times.mpr ((m.vf d).mem_dom ht))
    (by simp) ht
  refine ⟨fun s hs => (galilean_mem _).mpr (m.flow_ordinary hs), fun s hs => ?_⟩
  rw [vec_galilean]
  simp only [galilean_apply]
  have hw : HasDerivAt (fun r => (w.1 + r • w.2, w.2)) (w.2, 0) s :=
    ((((hasDerivAt_id' s).smul_const w.2).const_add w.1).congr_deriv
      (one_smul ℝ _)).prodMk (hasDerivAt_const s w.2)
  exact (((m.vf d).hasDerivAt_flow hs).fun_add
    (constPhase.hasFDerivAt.comp_hasDerivAt _ hw)).hasDerivWithinAt

lemma times_galilean (w : V d × V d) (z : Phase ι d) :
    (m.vf d).times (galilean w z) = (m.vf d).times z := by
  refine Set.ext fun t => ⟨fun ht => ?_, fun ht => (m.translate w ht).1⟩
  simpa only [galilean_galilean, neg_add_cancel, galilean_zero] using (m.translate (-w) ht).1

lemma flow_galilean (w : V d × V d) (ht : t ∈ (m.vf d).times z) :
    (m.vf d).flow t (galilean w z) =
      galilean (w.1 + t • w.2, w.2) ((m.vf d).flow t z) :=
  (m.translate w ht).2

lemma life_galilean (s : Side) (w : V d × V d) (z : Phase ι d) :
    (m.vf d).life s (galilean w z) = (m.vf d).life s z := by
  simp only [VF.life_eq, times_galilean]

lemma times_centralPhase (z : Phase ι d) :
    (m.vf d).times (m.centralPhase z) = (m.vf d).times z := by
  rw [centralPhase_eq, times_galilean]

lemma flow_centralPhase (t : ℝ) (z : Phase ι d) :
    (m.vf d).flow t (m.centralPhase z) = m.centralPhase ((m.vf d).flow t z) := by
  by_cases ht : t ∈ (m.vf d).times z
  · rw [centralPhase_eq, m.flow_galilean _ ht, centralPhase_eq,
      m.cm_flow_fst ht, cm_flow_snd]
    simp only [smul_neg, neg_add]
  rw [VF.flow_of_notMem _ ht, VF.flow_of_notMem _ (by rwa [times_centralPhase])]

lemma life_centralPhase (s : Side) (z : Phase ι d) :
    (m.vf d).life s (m.centralPhase z) = (m.vf d).life s z := by
  simp only [VF.life_eq, times_centralPhase]

/-! ## Similarity -/

private lemma rescale {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Phase ι d) :
    (t ∈ (m.vf d).times (similarity a z) ↔ t / a ^ 3 ∈ (m.vf d).times z) ∧
      (m.vf d).flow t (similarity a z) = similarity a ((m.vf d).flow (t / a ^ 3) z) := by
  have h {b : ℝ} (hb : 0 < b) : (m.vf d).Scale (m.vf d) (b ^ 3)⁻¹ (similarity b) :=
    ⟨fun _ => (similarity_mem hb).mpr, fun w _ => m.vec_similarity b w⟩
  rw [div_eq_inv_mul]
  refine (h ha).conjugate (h (inv_pos.mpr ha)) ?_ ?_ t
  · rw [inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]
  rw [similarity_similarity, inv_mul_cancel₀ ha.ne', similarity_one]

lemma times_similarity {a : ℝ} (ha : 0 < a) :
    t ∈ (m.vf d).times (similarity a z) ↔ t / a ^ 3 ∈ (m.vf d).times z :=
  (m.rescale ha t z).1

lemma flow_similarity {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Phase ι d) :
    (m.vf d).flow t (similarity a z) = similarity a ((m.vf d).flow (t / a ^ 3) z) :=
  (m.rescale ha t z).2

lemma life_similarity {a : ℝ} (ha : 0 < a) (s : Side) (z : Phase ι d) :
    (m.vf d).life s (similarity a z) = ENNReal.ofReal (a ^ 3) * (m.vf d).life s z := by
  refine (m.vf d).life_scale _ s (pow_pos ha _) fun t => ?_
  rw [m.times_similarity ha, mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]

/-! ## Orthogonal transformations -/

section
variable {R : V d →L[ℝ] V d} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

private lemma rotate (z : Phase ι d) :
    (m.vf d).times (rotatePhase R z) = (m.vf d).times z ∧
      ∀ t, (m.vf d).flow t (rotatePhase R z) = rotatePhase R ((m.vf d).flow t z) := by
  have h {L : V d →L[ℝ] V d} (hL : ∀ x, ‖L x‖ = ‖x‖) :
      (m.vf d).Scale (m.vf d) 1 (rotatePhase L) :=
    ⟨fun _ => (rotatePhase_mem hL).mpr, fun w _ => by rw [one_smul, m.vec_rotatePhase hL]⟩
  let i : V d →ₗᵢ[ℝ] V d := ⟨R.toLinearMap, hR⟩
  let e := LinearIsometryEquiv.ofSurjective i (R.toLinearMap.surjective_of_injective i.injective)
  let S : V d →L[ℝ] V d := e.symm
  have hS : ∀ x, ‖S x‖ = ‖x‖ := e.symm.norm_map
  have hSR : S * R = 1 := ContinuousLinearMap.ext e.symm_apply_apply
  exact (h hR).conjugate_one (h hS) (by rw [rotatePhase_rotatePhase, hSR, rotatePhase_one])

lemma times_rotatePhase (z : Phase ι d) :
    (m.vf d).times (rotatePhase R z) = (m.vf d).times z :=
  (m.rotate hR z).1

lemma flow_rotatePhase (t : ℝ) (z : Phase ι d) :
    (m.vf d).flow t (rotatePhase R z) = rotatePhase R ((m.vf d).flow t z) :=
  (m.rotate hR z).2 t

lemma life_rotatePhase (s : Side) (z : Phase ι d) :
    (m.vf d).life s (rotatePhase R z) = (m.vf d).life s z := by
  simp only [VF.life_eq, m.times_rotatePhase hR]

end

/-! ## Relabeling -/

variable (e : ι ≃ κ)

private lemma relabelScale :
    (m.vf d).Scale ((m.relabel e).vf d) 1 (relabelPhase e) :=
  ⟨fun _ => (relabelPhase_mem e).mpr, fun w _ => by rw [one_smul, vec_relabelPhase]⟩

private lemma relabelConj (z : Phase ι d) :
    ((m.relabel e).vf d).times (relabelPhase e z) = (m.vf d).times z ∧
      ∀ t, ((m.relabel e).vf d).flow t (relabelPhase e z) =
        relabelPhase e ((m.vf d).flow t z) := by
  have h := (m.relabel e).relabelScale (d := d) e.symm
  rw [relabel_relabel_symm] at h
  exact (m.relabelScale e).conjugate_one h (relabelPhase_symm_apply_apply e z)

lemma times_relabelPhase (z : Phase ι d) :
    ((m.relabel e).vf d).times (relabelPhase e z) = (m.vf d).times z :=
  (m.relabelConj e z).1

lemma flow_relabelPhase (t : ℝ) (z : Phase ι d) :
    ((m.relabel e).vf d).flow t (relabelPhase e z) =
      relabelPhase e ((m.vf d).flow t z) :=
  (m.relabelConj e z).2 t

lemma life_relabelPhase (s : Side) (z : Phase ι d) :
    ((m.relabel e).vf d).life s (relabelPhase e z) = (m.vf d).life s z := by
  simp only [VF.life_eq, times_relabelPhase]

end Mass
end OAI.MathematicalPhysics.NewtonianGravity
