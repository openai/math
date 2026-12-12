import OAI.Geometry.DifferentialTopology.LinearHomotopies
import OAI.Geometry.DifferentialTopology.Surgery.ImmersedDisks

/-!
Normal rotations describe homotopies of frames along a thickened loop and give a criterion for an
untwisted framing.
-/

/-! Represent oriented loops of four-frames by rotations and adjust the framing. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def splitFirstComplex : ComplexPlanePair≃L[ℝ] ℝ×ℝ× ℂ := (Complex.equivRealProdCLM.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)).trans (ContinuousLinearEquiv.prodAssoc ..)

/-- Rotation of the second plane only. -/
def normalRotation (x : UnitCircle) : ComplexPlanePair→L[ℝ] ComplexPlanePair :=
  (1 : ℂ→L[ℝ] ℂ).prodMap (rotation x)

lemma normalRotation_eq (x : UnitCircle) :
    conjugate splitFirstComplex (normalRotation x) = (1 : ℝ→L[ℝ] ℝ).prodMap
      ((1 : ℝ→L[ℝ] ℝ).prodMap (rotation x)) := by
 refine ContinuousLinearMap.ext fun u => ?_
 have h := Complex.equivRealProdCLM.apply_symm_apply (u.1, u.2.1)
 have y := congrArg Prod.fst h; have z := congrArg Prod.snd h
 exact Prod.ext y (Prod.ext z rfl)

lemma homotopy_normalRotation_loop {A : UnitCircle→ComplexPlanePair→L[ℝ] ComplexPlanePair}
    (c : Continuous A)(a : ∀x, (A x).IsInvertible)(u : detSign (A 1) = 1)
    {U : Set UnitCircle} (o : IsOpen U)(w : U.Nonempty) :
   ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
     HomotopicOn A (normalRotation ∘ f) univ (invertibles _ _) := by
 let B := conjugate splitFirstComplex ∘ A
 obtain ⟨p, b, i, h⟩ := drop_column (A := B) (cont_conjugate.comp c)
   (fun x => invertible_conjugate (a x)) (by simp [Complex.finrank_real_complex, finrank_prod])

 obtain ⟨q, d, j, r⟩ := drop_column b i (le_of_eq Complex.finrank_real_complex.symm)
 have t : detSign (q 1) = 1 := by
   have e := h.detSign_eq (mem_univ 1)
   have g := r.detSign_eq (mem_univ 1)
   unfold B at e
   rw [ Function.comp_apply, detSign_conjugate, u, detSign_prod (invertible_one _) (i _),
       detSign_one, one_mul, g,
        detSign_prod (invertible_one _) (j _), detSign_one, one_mul] at e
   exact e.symm
 obtain ⟨f, S, T, P⟩ := rotation_loop d j t o w
 have l : HomotopicOn (fun _ : UnitCircle => (1 : ℝ→L[ℝ] ℝ)) (fun _ => 1) univ (invertibles ℝ ℝ) :=
    .refl continuousOn_const (fun _ _ => invertible_one ℝ)
 have z:=h.trans (l.prodMapCLM <| r.trans (l.prodMapCLM P))
 exact ⟨f, S, T, (z.conjugate splitFirstComplex.symm).congr
      (fun _ _ => conjugate_symm.symm) fun x _ => by
        simp only [Function.comp_apply, ←normalRotation_eq, conjugate_symm]⟩

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Make the loop nullhomotopic while allowing the bases on both sides to vary. -/
lemma nullhomotopic_adjusted_frame
   {U : Set UnitCircle}{T : UnitCircle→E→L[ℝ] E}
   (h : ∀{A : UnitCircle→E→L[ℝ] E}, Continuous A → (∀x, (A x).IsInvertible) → detSign (A 1) = 1→
      ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧ HomotopicOn A (T ∘ f) univ (invertibles _ _))
   {B C : UnitCircle→E→L[ℝ] E} (c : Continuous B)(d : Continuous C)(b : ∀x, (B x).IsInvertible)(a :
       ∀x, (C x).IsInvertible) :
   ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
     NullhomotopicOn (invertibles _ _) (fun x => B x ∘L T (f x) ∘L C x) := by
 let L := B 1 ∘L C 1
 have l := (b 1).comp (a 1)
 let N := fun x => (B x).inverse ∘L L ∘L (C x).inverse
 have cn:Continuous N:= continuousOn_univ.mp <|
    (continuousOn_inverse.comp c.continuousOn (fun x _ => b x)).clm_comp
      (continuousOn_const.clm_comp (continuousOn_inverse.comp d.continuousOn (fun x _ => a x)))

 have e : N 1 = 1 := ContinuousLinearMap.ext fun _ => by
    simp [N, L, (b 1).inverse_apply_self, (a 1).self_apply_inverse]
 obtain ⟨f, S, T, q⟩ :=
   h cn (fun x => (b x).inverse.comp (l.comp (a x).inverse)) (e ▸ detSign_one _)
 refine ⟨f, S, T, L, l, ((HomotopicOn.refl c.continuousOn (fun x _ => show B x ∈
         invertibles _ _ from b x)).compCLM
    (q.swap.compCLM (HomotopicOn.refl d.continuousOn (fun x _ => a x)))).congr (fun _ _ => rfl) fun x _ => ?_⟩
 exact ContinuousLinearMap.ext fun _=>by simp [N,(b x).self_apply_inverse,(a x).inverse_apply_self]

lemma homotopy_rotation {U : Set UnitCircle} {B C : UnitCircle→ℂ→L[ℝ] ℂ}
   (o : IsOpen U)(w : U.Nonempty)
   (c : Continuous B)(d : Continuous C)(b : ∀x, (B x).IsInvertible)(a : ∀x, (C x).IsInvertible) :
   ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
     NullhomotopicOn (invertibles _ _) (fun x => B x ∘L rotation (f x) ∘L C x) :=
 nullhomotopic_adjusted_frame (fun i j u => rotation_loop i j u o w) c d b a

lemma homotopy_normalRotation {U : Set UnitCircle}
    {B C : UnitCircle→ComplexPlanePair→L[ℝ] ComplexPlanePair}
   (o : IsOpen U)(w : U.Nonempty)
   (c : Continuous B)(d : Continuous C)(b : ∀x, (B x).IsInvertible)(a : ∀x, (C x).IsInvertible) :
   ∃f : UnitCircle→UnitCircle, (∀x, SmoothAt f x) ∧ f =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
     NullhomotopicOn (invertibles _ _) (fun x => B x ∘L normalRotation (f x) ∘L C x) :=
 nullhomotopic_adjusted_frame (fun i j u => homotopy_normalRotation_loop i j u o w) c d b a

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Untwisted framings and agreement of germs. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

/-- Circle in the zeroth slice. -/
def rootParam (x : UnitCircle) : ComplexPlanePair := (x.val, 0)

def rootCircle : Set ComplexPlanePair := range rootParam

lemma rootParam_rootCircle (x : UnitCircle) : rootParam x ∈ rootCircle := mem_range_self _

lemma inj_rootParam : Injective rootParam := fun _ _ v => Subtype.ext (congrArg Prod.fst v)

@[fun_prop] lemma smoothAt_rootParam (x : UnitCircle) : SmoothAt rootParam x := by
  unfold rootParam;fun_prop

@[fun_prop] lemma cont_rootParam : Continuous rootParam := by unfold rootParam;fun_prop

lemma rootCircle_iff {z : ComplexPlanePair} : z ∈ rootCircle ↔ ‖z.1‖ = 1 ∧ z.2 = 0 := by
 constructor
 · rintro ⟨x, rfl⟩
   exact ⟨UnitSphere.unit _, rfl⟩
 rintro ⟨i, j⟩
 exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr i⟩, Prod.ext rfl j.symm⟩

lemma isCompact_rootCircle : IsCompact rootCircle := isCompact_range cont_rootParam

/-- Nullhomotopy of the framing in standard coordinates, allowing either orientation. -/
def Untwisted (f : ChartMap) := NullhomotopicOn (invertibles _ _) (ambientDeriv f ∘ rootParam)

variable {f g : ChartMap}

lemma Untwisted.congr (s : Untwisted f) (h : f=ᶠ[𝓝ˢ rootCircle]g) : Untwisted g := by
 rw[Untwisted, show ambientDeriv g ∘ rootParam = ambientDeriv f ∘
     rootParam from funext fun x => ambientDeriv_congr
   (h.symm.filter_mono <| nhds_le_nhdsSet (rootParam_rootCircle x))]
 exact s

variable {U : Set ComplexPlanePair}

lemma untwisted_same_sign (a : Untwisted f) (b : Untwisted g)
   (e : detSign (ambientDeriv f (rootParam 1)) = detSign (ambientDeriv g (rootParam 1))) :
   HomotopicOn (ambientDeriv f ∘ rootParam) (ambientDeriv g ∘ rootParam) univ
     (invertibles _ _) := by
 have i := (b.maps (mem_univ 1))
 exact HomotopicOn.trans (a.homotopic_of_sign_eq i (mem_univ 1) e) (b.homotopic_of_sign_eq i
     (mem_univ 1) rfl).swap

local notation "R" => ℝ × ℂ
local notation "T" => UnitCircle × (ℝ × ℂ)

def rootCollar (p : T) : ComplexPlanePair := ((1+p.2.1) • p.1.val, p.2.2)

@[simp] lemma rootCollar_zero (x : UnitCircle) : rootCollar (x, 0) = rootParam x :=
  Prod.ext (by simp[rootCollar, rootParam]) rfl

def rootCoords (x : ComplexPlanePair) : T := (direction x.1, ‖x.1‖-1, x.2)

lemma rootCoords_rootCollar {x : T} (p : 0 < 1+x.2.1) : rootCoords (rootCollar x) = x := by
 refine Prod.ext ((direction_smul p _).trans (direction_at _)) (Prod.ext ?_ rfl)
 simp only [rootCollar, rootCoords, norm_smul, UnitSphere.unit, Real.norm_eq_abs, abs_of_pos p]
 ring

lemma thickeningAt_rootCollar (x : UnitCircle) : ThickeningAt rootCollar rootParam x := by
 refine ⟨(show SmoothLeftInverseAt rootCollar rootCoords (x, 0) from ?_).immersionAt.regular_of_dim
     ?_,
    Eventually.of_forall rootCollar_zero⟩
 · refine ⟨by unfold rootCollar;fun_prop, ?_, ?_⟩
   · rw[rootCollar_zero]
     have : (rootParam x).1 ≠ 0 := UnitSphere.coe_ne_zero _
     unfold rootCoords;fun_prop
   exact (continuousAt_const.add (continuousAt_snd.fst : ContinuousAt (fun p : T => p.2.1)
         (x, 0))).eventually
         (lt_mem_nhds <| by simp) |>.mono fun _=>rootCoords_rootCollar
 simp [localDim_split, localDim_unitCircle, localDim_low, Complex.finrank_real_complex]

local notation "D" => ℝ × (ℝ × ℂ)

def frameAlongCircle (J : T→ComplexPlanePair) (x : UnitCircle) : D→L[ℝ] ComplexPlanePair :=
 ambientDeriv J (x, 0) ∘L (circleFrame x).prodMap (1 : R→L[ℝ] R)

lemma axis_smoothAt (J : T→ComplexPlanePair) {x : UnitCircle} (p : SmoothAt J (x, 0)) :
    SmoothAt (frameAlongCircle J) x := by
 have a := p.ambientDeriv
 change SmoothAt (fun x => ambientDeriv J _ ∘L ContinuousLinearMap.prodMapL ℝ ℝ
     (Ambient UnitCircle) R R (circleFrame x, 1)) _
 fun_prop

variable {J K : T→ComplexPlanePair} {l : UnitCircle→ComplexPlanePair} {x : UnitCircle}

lemma invertible_axis (a : ThickeningAt J l x) : (frameAlongCircle J x).IsInvertible :=
 (isFrame_id (J (x, 0))).invertible_changeBasis (((isFrameUnitCircle x).prodMap
       (isFrame_id (0 : R))).forward a.regularAt)

lemma axis_lowerGraph (a : ThickeningAt J l x) (b : ThickeningAt K l x) :
     let Δ := (frameAlongCircle J x).inverse ∘L frameAlongCircle K x
     Δ (1, 0) = (1, 0) ∧ lowerRightBlock Δ = normalTransition K J x := by
 have v : frameAlongCircle J x (1, 0) = frameAlongCircle K x (1, 0) := by
   erw[frameAlongCircle, frameAlongCircle, ContinuousLinearMap.comp_apply,
       ContinuousLinearMap.comp_apply, a.der, b.der]
   simp
 have w := invertible_axis a
 refine ⟨?_, ContinuousLinearMap.ext fun z => ?_⟩
 · rw [ContinuousLinearMap.comp_apply, ←v, w.inverse_apply_self]
 have h (u : D) : normalComponent J x (frameAlongCircle J x u) = u.2 := a.normalComponent_d _
 change ((frameAlongCircle J x).inverse (frameAlongCircle K x (0, z))).2 = normalComponent J x
   (verticalDeriv K x z)
 rw[←h, w.self_apply_inverse]
 erw [frameAlongCircle, ContinuousLinearMap.comp_apply, b.der]
 simp; rfl

lemma homotopy_on_collar {f g : ChartMap}
    (a : ∀x, RegularAt f (rootParam x)) (b : ∀x, RegularAt g (rootParam x))
    (h : HomotopicOn (ambientDeriv f ∘ rootParam) (ambientDeriv g ∘ rootParam) univ
        (invertibles _ _))
    (v : f ∘ rootParam = g ∘ rootParam) :
    HomotopicOn 1 (normalTransition (g∘rootCollar) (f∘rootCollar)) univ (invertibles _ _) := by
 have j := fun x => (thickeningAt_rootCollar x).compWith (a x)
 have k : (∀x, ThickeningAt (g∘rootCollar) (f∘rootParam) x) :=
   v ▸ fun x => (thickeningAt_rootCollar x).compWith (b x)
 have e :
     HomotopicOn (frameAlongCircle (f∘rootCollar)) (frameAlongCircle (g∘rootCollar)) univ
       (invertibles _ _) := by
    have w (f : ChartMap)(p : ∀x, RegularAt f (rootParam x)) :
        EqOn (frameAlongCircle (f∘rootCollar)) (fun x => ambientDeriv f (rootParam x) ∘L frameAlongCircle rootCollar x) univ := by
       intro x _
       erw [frameAlongCircle, ambientDeriv_comp (thickeningAt_rootCollar x).smoothAt
            (g := f) ((rootCollar_zero x).symm ▸ (p x).smoothAt), rootCollar_zero]
       rfl
    exact (h.compCLM (.refl
      (fun _ _ => (axis_smoothAt _ (thickeningAt_rootCollar _).smoothAt).cont.continuousWithinAt)
      (fun _ _ => invertible_axis (thickeningAt_rootCollar _)))).congr (w f a) (w g b)
 have q := (HomotopicOn.refl e.cont e.maps).inverseCLM.compCLM e
 exact (homotopicOn_lowerRightBlock (by simp [Complex.finrank_real_complex, finrank_prod])
    (q.congr (fun x _ => ContinuousLinearMap.ext (fun t => ((invertible_axis (j x)).inverse_apply_self t).symm))
             (g' := _) (fun x _ => rfl))
    (fun x => (axis_lowerGraph (j x) (k x)).1)).congr (fun _ _ => rfl)
       (fun x _ => (axis_lowerGraph (j x) (k x)).2.symm)

lemma Untwisted.isotopic
    (m : InjectiveRegularOn f rootCircle)(b : ∀x ∈ rootCircle, RegularAt g x)
    (p : Untwisted f)(q : Untwisted g)
    (u : U ∈ 𝓝ˢ (f '' rootCircle))
    (h : EqOn f g rootCircle)
    (e : detSign (ambientDeriv f (rootParam 1)) = detSign (ambientDeriv g (rootParam 1))) :
    IsotopicOn f g rootCircle U ∅:=by
 have t : f ∘ rootParam = g ∘ rootParam := funext fun x => h (rootParam_rootCircle x)
 have a x : RegularAt f (rootParam x) := m.regularAt _ (rootParam_rootCircle x)
 replace b := fun x => b _ (rootParam_rootCircle x)
 have i : InjOn (f ∘ rootParam) univ := fun x _ y _ d =>
    inj_rootParam (m.inj (rootParam_rootCircle x) (rootParam_rootCircle y) d)
 replace u: U ∈ 𝓝ˢ ((f∘rootParam) '' univ):=by rw[image_univ,Set.range_comp];exact u
 obtain ⟨r, s, fz, v⟩ := isotopic_thickenings isCompact_univ (f := f∘rootParam)
    (fun _ _ => (thickeningAt_rootCollar _).compWith (a _))
    (t ▸ fun _ _ => (thickeningAt_rootCollar _).compWith (b _)) i u
    (homotopy_on_collar a b (untwisted_same_sign p q e) t)
 refine ⟨r, s, fz, mem_nhdsSet_iff_forall.mpr ?_⟩
 rintro _ ⟨x, rfl⟩
 rw[←rootCollar_zero]
 have j : (x, (0 : R)) ∈ (univ : Set UnitCircle)×ˢ {0} := ⟨trivial, rfl⟩
 filter_upwards[(thickeningAt_rootCollar x).regularAt.image_mem_nhds
     (v.filter_mono (nhds_le_nhdsSet j))]
 rintro _ ⟨_, d, rfl⟩;exact d

lemma nullhomotopicOn_ambientDeriv {p : UnitCircle→ComplexPlanePair} {U : Set ComplexPlanePair}
    (a : NullhomotopicOn U p) (b : ∀x ∈ U, RegularAt f x) :
    NullhomotopicOn (invertibles _ _) (ambientDeriv f ∘ p) :=
 a.compWith (fun x i => (b x i).smoothAt.ambientDeriv.cont.continuousWithinAt) fun x
   i => (b x i).invertible

lemma untwisted_iff_join (a : ∀x ∈ rootCircle, RegularAt f x)
   (b : ∀x ∈ U, RegularAt g x) (p : NullhomotopicOn U (f ∘ rootParam)) : Untwisted (g ∘ f) ↔
     Untwisted f := by
 have v := nullhomotopicOn_ambientDeriv p b
 have e :
     ambientDeriv (g∘f) ∘ rootParam = fun x => ambientDeriv g (f (rootParam x)) ∘L ambientDeriv f
       (rootParam x) :=
    funext fun x=>ambientDeriv_comp (a _ <|rootParam_rootCircle _).smoothAt (b _ (p.maps <| mem_univ x)).smoothAt
 unfold Untwisted;rw[e]
 refine ⟨fun q => ?_, v.compCLM⟩
 have eq(x : UnitCircle) :
     ambientDeriv f (rootParam x) = (ambientDeriv g (f (rootParam x))).inverse ∘L ambientDeriv g
       (f (rootParam x)) ∘L ambientDeriv f (rootParam x) :=
   ContinuousLinearMap.ext (fun w : ComplexPlanePair => ((b _
           (p.maps (mem_univ x))).invertible.inverse_apply_self
      (ambientDeriv f (rootParam x) w)).symm)
 exact (show ambientDeriv f ∘ rootParam = _ from funext eq).symm ▸ v.inverseCLM.compCLM q

end

end OAI.Geometry.DifferentialTopology.Surgery
