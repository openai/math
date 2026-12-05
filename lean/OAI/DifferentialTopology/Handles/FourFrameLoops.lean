module

public import OAI.DifferentialTopology.PlaneRotations
public import OAI.DifferentialTopology.Handles.DiskSystems

namespace OAI

@[expose] public section

/-! Rotations represent oriented loops of 4-frames. Spin adjustment. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def realCoordinates : complexTwoSpace≃L[ℝ] ℝ×ℝ× ℂ := (Complex.equivRealProdCLM.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)).trans (ContinuousLinearEquiv.prodAssoc ..)

/-- Rotation of the second plane only. -/
def normalRotation (x:unitCircle) : complexTwoSpace→L[ℝ] complexTwoSpace :=
    (1:ℂ→L[ℝ] ℂ).prodMap (planeRotation x)

lemma normalRotation_eq_prodMap (x:unitCircle) : conjugateOperator realCoordinates
    (normalRotation x)= (1:ℝ→L[ℝ] ℝ).prodMap
      ((1:ℝ→L[ℝ] ℝ).prodMap (planeRotation x)):=by
 refine ContinuousLinearMap.ext fun u =>?_
 have h := Complex.equivRealProdCLM.apply_symm_apply (u.1, u.2.1)
 have y := congrArg Prod.fst h; have z := congrArg Prod.snd h
 exact Prod.ext y (Prod.ext z rfl)

lemma homotopic_to_normalRotation {A:unitCircle→complexTwoSpace→L[ℝ] complexTwoSpace}
    (c : Continuous A) (a :∀ x, (A x).IsInvertible) (u : detSign (A 1) = 1)
    {U : Set unitCircle} (o : IsOpen U) (w : U.Nonempty) :
   ∃f:unitCircle→unitCircle, (∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧ HomotopicOn A (normalRotation ∘ f) univ (isomorphismLocus _ _):=by
 let B := conjugateOperator realCoordinates ∘ A
 obtain ⟨p, b, i, h⟩ := drop_column (A := B) (cont_conjugateOperator.comp c)
   (fun x => conjugateOperator_invertible (a x)) (by simp [Complex.finrank_real_complex, finrank_prod])

 obtain ⟨q, d, j, r⟩ := drop_column b i (le_of_eq Complex.finrank_real_complex.symm)
 have t : detSign (q 1) = 1 := by
   have e := h.detSign_eq (mem_univ 1)
   have g := r.detSign_eq (mem_univ 1)
   unfold B at e
   rw [ Function.comp_apply, detSign_conjugateOperator, u, detSign_prod (iso_one _) (i _), detSign_one, one_mul, g,
        detSign_prod (iso_one _) (j _), detSign_one, one_mul] at e
   exact e.symm
 obtain ⟨f, S, T, P⟩ := planeRotation_loop d j t o w
 have l: HomotopicOn (fun _:unitCircle=>(1:ℝ→L[ℝ] ℝ)) (fun _=>1) univ (isomorphismLocus ℝ ℝ):=
    .refl continuousOn_const (fun _ _ => iso_one ℝ)
 have z := h.trans (l.prodMapLinearMap <| r.trans (l.prodMapLinearMap P))
 exact ⟨f, S, T, (z.mirror realCoordinates.symm).congrNear
      (fun _ _ => conjugateOperator_symm.symm) fun x _ => by
        simp only [Function.comp_apply,←normalRotation_eq_prodMap, conjugateOperator_symm]⟩

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Solve for a homotopy-null loop, with continuously varying basis on both sides. -/
lemma nullhomotopic_frame_composite
   {U:Set unitCircle}{T:unitCircle→E→L[ℝ] E}
   (h:∀{A:unitCircle→E→L[ℝ] E},Continuous A → (∀x,(A x).IsInvertible) → detSign (A 1)=1→
      ∃f:unitCircle→unitCircle, (∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧ HomotopicOn A (T ∘ f) univ (isomorphismLocus _ _))
   {B C:unitCircle→E→L[ℝ] E} (c:Continuous B)(d:Continuous C)(b:∀x,(B x).IsInvertible)(a:∀x,(C x).IsInvertible):
   ∃f:unitCircle→unitCircle, (∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧
     NullhomotopicIn (isomorphismLocus _ _) (fun x=>B x ∘L T (f x) ∘L C x):=by
 let L:=B 1 ∘L C 1
 have l := (b 1).comp (a 1)
 let N:=fun x=>(B x).inverse ∘L L ∘L (C x).inverse
 have cn : Continuous N := continuousOn_univ.mp <|
    (cont_glinv.comp c.continuousOn (fun x _ => b x)).clm_comp
      (continuousOn_const.clm_comp (cont_glinv.comp d.continuousOn (fun x _ => a x)))

 have e : N 1 = 1 := ContinuousLinearMap.ext fun _ => by
    simp [N, L, (b 1).inverse_apply_self, (a 1).self_apply_inverse]
 obtain ⟨f, S, T, q⟩ := h cn (fun x => (b x).inverse.comp (l.comp (a x).inverse)) (e ▸ detSign_one _)
 refine ⟨f, S, T, L, l, ((HomotopicOn.refl c.continuousOn (fun x _ => show B x ∈ isomorphismLocus _ _ from b x)).composeLinearMap
    (q.swap.composeLinearMap (HomotopicOn.refl d.continuousOn (fun x _ => a x)))).congrNear (fun _ _ => rfl) fun x _ =>?_⟩
 exact ContinuousLinearMap.ext fun _ => by simp [N, (b x).self_apply_inverse, (a x).inverse_apply_self]

lemma nullhomotopic_conjugated_planeRotation {U:Set unitCircle}{B C:unitCircle→ℂ→L[ℝ] ℂ}
   (o : IsOpen U) (w : U.Nonempty)
   (c : Continuous B) (d : Continuous C) (b :∀ x, (B x).IsInvertible) (a :∀ x, (C x).IsInvertible) :
   ∃f:unitCircle→unitCircle, (∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧
     NullhomotopicIn (isomorphismLocus _ _) (fun x=>B x ∘L planeRotation (f x) ∘L C x):=
 nullhomotopic_frame_composite (fun i j u => planeRotation_loop i j u o w) c d b a

lemma nullhomotopic_conjugated_rotation
    {U:Set unitCircle}{B C:unitCircle→complexTwoSpace→L[ℝ] complexTwoSpace}
   (o : IsOpen U) (w : U.Nonempty)
   (c : Continuous B) (d : Continuous C) (b :∀ x, (B x).IsInvertible) (a :∀ x, (C x).IsInvertible) :
   ∃f:unitCircle→unitCircle, (∀x,SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _=>1) ∧
     NullhomotopicIn (isomorphismLocus _ _) (fun x=>B x ∘L normalRotation (f x) ∘L C x):=
 nullhomotopic_frame_composite (fun i j u => homotopic_to_normalRotation i j u o w) c d b a

end DifferentialTopology.Handles

end

end

end OAI
