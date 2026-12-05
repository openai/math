module

public import OAI.DifferentialTopology.Stabilization

namespace OAI

@[expose] public section

/-! Rotations represent oriented loops of plane frames. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

@[fun_prop] lemma continuous_circleParam : Continuous circleParam := continuous_iff_continuousAt.mpr fun t => (smoothAt_circleParam t).continuousAt
instance : PathConnectedSpace unitCircle where
 joined x y := by
    obtain ⟨u, rfl⟩ := circleParam_surj x; obtain ⟨v, rfl⟩ := circleParam_surj y
    exact (PathConnectedSpace.joined u v).map continuous_circleParam
 nonempty := by infer_instance

variable {X : Type}
 [TopologicalSpace X]

lemma homotopicOn_constant_circle {K : Set X} (x y : unitCircle) :
    HomotopicOn (fun _ => x) (fun _ => y) K univ := by
 obtain ⟨p⟩ := PathConnectedSpace.joined x y
 exact HomotopicOn.intro (fun z => p.extend z.1) (by fun_prop) (fun _ _ => trivial)
    (fun _ _ => p.extend_zero) (fun _ _ => p.extend_one)

lemma NullhomotopicIn.by_argumentLift {K : Set unitCircle} {t : ℝ} (w : circleParam t ∉ K) :
    NullhomotopicIn univ id K := by
 have h : ContinuousOn (argumentLift t) K := fun _ i => (smoothAt_argumentLift (ne_of_mem_of_not_mem i w)).continuousAt.continuousWithinAt
 exact ⟨1, trivial, ((HomotopicOn.linspace (g := fun _ : unitCircle => (0 : ℝ)) (A := univ) h
   continuousOn_const (fun _ _ _ _ => trivial)).join continuous_circleParam.continuousOn
      (fun _ _ => mem_univ _)).congrNear (fun x _ => (circleParam_argumentLift ..).symm) (fun _ _ => circleParam_zero.symm)⟩

/-- Suppress all motion near the complement. -/
lemma localize_circleMap {p : unitCircle → unitCircle} (c : Continuous p) {U : Set unitCircle}
   (o : IsOpen U) (w : U.Nonempty) :
   ∃f:unitCircle→unitCircle,(∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧ HomotopicOn p f univ univ:=by
 obtain ⟨x, v⟩ := w; obtain ⟨t, rfl⟩ := circleParam_surj x
 have h := NullhomotopicIn.by_argumentLift (t := t) (K := Uᶜ) (not_not.mpr v)
 obtain ⟨z, _, d⟩ := h.join c.continuousOn (fun _ _ => mem_univ _)
 obtain ⟨g, q, j⟩ := HomotopicOn.extend isCompact_univ o.isClosed_compl.isCompact c.continuousOn
   isOpen_univ (fun _ _ => trivial) (fun _ _ => rfl) (d.trans (homotopicOn_constant_circle z 1))
 obtain ⟨f, ⟨a, b⟩, h⟩ := (frequently_smooth_with_prescribed_germ isCompact_univ o.isClosed_compl.isCompact q.swap.cont
   (h := fun _ => 1) (by intro _ _; fun_prop) (j.symm.mono inter_subset_left)).and_eventually
    (compactOpenNhds_rel isCompact_univ q.swap.cont isOpen_univ q.swap.maps) |>.exists
 exact ⟨f, fun x => a x trivial, b, q.trans (h (fun _ w => (a _ w).continuousAt.continuousWithinAt) _
   (fun _ w => w.2.elim))⟩

/-- The determinant in one dimension is the image of the unit vector. -/
lemma det_line {A:ℝ→L[ℝ] ℝ}:A.det=A 1:=by
 have h:A.toLinearMap=A 1 • LinearMap.id:=LinearMap.ext fun v=>by
   nth_rw 1 [show v = v • (1 : ℝ) by simp]
   rw[map_smul]
   simp [mul_comm]
 change LinearMap.det _ = _
 rw[h, LinearMap.det_smul]; simp

lemma homotopic_identity_of_pos {B:X→(ℝ→L[ℝ] ℝ)}
   (c : Continuous B) (i :∀ x, 0<B x 1) : HomotopicOn B (fun _ => 1) univ (isomorphismLocus _ _) := by
 apply HomotopicOn.linspace c.continuousOn continuousOn_const; intro x _ t u
 apply iso_det.mpr
 rw[det_line, add_apply, smul_apply, sub_apply, smul_eq_mul]
 change B x 1 + t * (1-_ ) ≠ 0
 exact ne_of_gt (by by_cases z : t = 1
                    · subst t; ring_nf; norm_num
                    nlinarith [i x, u.1, u.2.lt_of_ne z, mul_pos (sub_pos.mpr (u.2.lt_of_ne z)) (i x)])

def planeRotation : unitCircle → ℂ→L[ℝ] ℂ:=fun x=>(ContinuousLinearMap.mul ℝ ℂ) x.1
lemma planeRotation_apply (x : unitCircle) (v : ℂ) : planeRotation x v = x.val * v := rfl
@[simp] lemma planeRotation_one : planeRotation 1 = 1 := ContinuousLinearMap.ext fun _ => one_mul _
@[fun_prop] lemma planeRotation_smoothAt (x : unitCircle) : SmoothAt planeRotation x := by unfold planeRotation; fun_prop
@[fun_prop] lemma planeRotation_cont : Continuous planeRotation := by unfold planeRotation; fun_prop
lemma planeRotation_invertible (x : unitCircle) : (planeRotation x).IsInvertible :=
    iso_inj fun _ _ e => mul_left_cancel₀ (unitSphere.ne _) e
lemma planeRotation_detSign (x : unitCircle) : detSign (planeRotation x) = 1 :=
 Eq.trans (detSign_along isPreconnected_univ planeRotation_cont.continuousOn (fun _ _ => planeRotation_invertible _)
      (mem_univ x) (mem_univ 1)) (planeRotation_one ▸ detSign_one _)

section
variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def conjugateOperator (M:E≃L[ℝ] F)(A:E→L[ℝ] E) : F→L[ℝ] F:=
 M.toContinuousLinearMap ∘L (A ∘L M.symm.toContinuousLinearMap)
variable {M:E≃L[ℝ] F}{A:E→L[ℝ] E}
omit [FiniteDimensional ℝ E][FiniteDimensional ℝ F]

lemma conjugateOperator_apply (u : F) : conjugateOperator M A u = M (A (M.symm u)) := rfl
@[fun_prop] lemma cont_conjugateOperator : Continuous (conjugateOperator M) := by unfold conjugateOperator; fun_prop
@[simp] lemma conjugateOperator_one : conjugateOperator M 1 = 1 := ContinuousLinearMap.ext fun _ => ContinuousLinearEquiv.apply_symm_apply ..
@[simp] lemma conjugateOperator_symm : conjugateOperator M.symm (conjugateOperator M A) = A := ContinuousLinearMap.ext fun u => by simp [conjugateOperator_apply]
lemma conjugateOperator_invertible (a : A.IsInvertible) : (conjugateOperator M A).IsInvertible :=
 ContinuousLinearMap.isInvertible_equiv.comp (a.comp ContinuousLinearMap.isInvertible_equiv)
lemma detSign_conjugateOperator : detSign (conjugateOperator M A) = detSign A := by
 rw[conjugateOperator, detSign_comm ContinuousLinearMap.isInvertible_equiv]
 congr 1; exact ContinuousLinearMap.ext fun _ => by simp

lemma HomotopicOn.mirror {p q:X→E→L[ℝ] E}{K:Set X}
    (h:HomotopicOn p q K (isomorphismLocus E E))(m:E≃L[ℝ] F):
   HomotopicOn (DifferentialTopology.conjugateOperator m ∘ p) (DifferentialTopology.conjugateOperator m ∘ q) K (isomorphismLocus F F) :=
 h.join cont_conjugateOperator.continuousOn fun _ w => conjugateOperator_invertible w
end

lemma primary_planeRotation {A:X→ℂ→L[ℝ] ℂ} {r:X→ℝ}
   (c : Continuous A) (a :∀ x, (A x).IsInvertible) (u :∀ x, detSign (A x) = 1)
   (d : Continuous r) (w :∀ x, 0<r x) (j :∀ x, A x 1 = r x • 1) :
   HomotopicOn A (fun _ => 1) univ (isomorphismLocus ℂ ℂ) := by
 let M := Complex.equivRealProdCLM
 let G := fun x => conjugateOperator M (A x)
 let B:=fun x=>r x • (1:ℝ→L[ℝ] ℝ)
 have b x : 0<B x 1 := by simp [B, w]
 have bi x : (B x).IsInvertible := iso_det.mpr (det_line.trans rfl ▸ ne_of_gt (b x))
 have h (x : X) (s : ℝ) : G x (s, 0) = (B x s, 0) := by
   have v : M 1 = (1, 0) := rfl
   have h : M.symm (s, 0) = s • 1 := M.injective (by rw[M.apply_symm_apply, map_smul, v]; ext <;>simp)
   unfold G
   rw[conjugateOperator_apply, h, map_smul, j, map_smul, map_smul, v]
   ext <;>simp[B, mul_comm]
 have g : Continuous G := by unfold G; fun_prop
 have e := homotopicOn_blockDiagonal g (B := B) (by unfold B; fun_prop) (fun x => conjugateOperator_invertible (a x)) bi h

 have pos (x : X) : 0<secondBlock (G x) 1 := by
   have l := secondBlock_invertible (conjugateOperator_invertible (M := M) (a x)) (h x)
   have m := e.detSign_eq (mem_univ x)
   specialize u x
   simp only [G, detSign_conjugateOperator, u, detSign_prod (bi x) l] at m
   rw [←det_line,←detSign_one_iff_det_pos l]
   simpa [(detSign_one_iff_det_pos (bi x)).mpr (det_line ▸ b x)] using m.symm
 have f := e.trans ((homotopic_identity_of_pos (by unfold B; fun_prop) b).prodMapLinearMap
    (homotopic_identity_of_pos (by fun_prop) pos))
 change HomotopicOn G (fun _ => 1) _ _ at f
 exact (f.mirror M.symm).congrNear
    (fun _ _ => conjugateOperator_symm.symm) (fun _ _ => conjugateOperator_one.symm)

variable {A:X→ ℂ→L[ℝ] ℂ}
lemma homotopic_rotation_family (c : Continuous A) (a :∀ x, (A x).IsInvertible)
    (u :∀ x, detSign (A x) = 1) :
   ∃ p : X → unitCircle, Continuous p ∧ HomotopicOn A (planeRotation ∘ p) univ (isomorphismLocus _ _) := by
 let p := fun x => radialDirection (A x 1)
 have h x : A x 1 ≠ 0 := map_ne_zero_iff (A x) (a x).injective|>.mpr one_ne_zero
 have cp : Continuous p := continuous_iff_continuousAt.mpr fun x =>
    (SmoothAt.radialDirection_smoothAt (h x)).continuousAt.comp (f := fun x => A x 1) (by fun_prop)
 let B:=fun x=>planeRotation (p x)⁻¹ ∘L A x
 have i x : B x 1 = ‖A x 1‖ • 1 := by
    change (p x).val⁻¹ * A x 1 = _
    nth_rw 1 [←scale_radialDirection (A x 1)]
    rw [show radialDirection (A x 1) = p x from rfl, mul_smul_comm, inv_mul_cancel₀ (unitSphere.ne _)]
 have j := primary_planeRotation (by fun_prop)
    (fun x => (planeRotation_invertible _).comp (a x)) (fun x => by rw[detSign_comp (planeRotation_invertible _) (a x), planeRotation_detSign, u, mul_one])
    (by fun_prop) (fun x => norm_pos_iff.mpr (h x)) i
 exact ⟨p, cp, ((HomotopicOn.refl (planeRotation_cont.comp cp).continuousOn
    (fun _ _ => show planeRotation _ ∈ isomorphismLocus _ _ from planeRotation_invertible _)).composeLinearMap j).congrNear
       (fun x _ => ContinuousLinearMap.ext fun v => by
         show A x v = (p x).val * ((p x).val⁻¹ * _)
         rw [mul_inv_cancel_left₀ (unitSphere.ne _)]; rfl)
       (fun _ _ => rfl)⟩

lemma planeRotation_loop {A:unitCircle→ ℂ→L[ℝ] ℂ}
   (c : Continuous A) (a :∀ x, (A x).IsInvertible) (u : detSign (A 1) = 1)
   {U : Set unitCircle} (o : IsOpen U) (w : U.Nonempty) :
   ∃f:unitCircle→unitCircle, (∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧ HomotopicOn A (planeRotation ∘ f) univ (isomorphismLocus _ _):=by
 obtain ⟨p, b, h⟩ := homotopic_rotation_family c a fun _ =>
   (detSign_along isPreconnected_univ c.continuousOn (fun x _ => a x) trivial trivial).trans u
 obtain ⟨f, s, t, q⟩ := localize_circleMap b o w
 exact ⟨_, s, t, h.trans <| q.join planeRotation_cont.continuousOn (fun _ _ => planeRotation_invertible _)⟩

end DifferentialTopology

end

end

end OAI
