module

public import OAI.DifferentialTopology.CircleOrientation
public import OAI.DifferentialTopology.Handles.FourFrameLoops
public import OAI.DifferentialTopology.FixingAVector
public import OAI.DifferentialTopology.MatchingFrames

/-! Homotopy classes of loops of frames and their invariance under equality of germs. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Circle in the zeroth slice. -/
def circleInPlane (x : unitCircle) : complexTwoSpace := (x.val, 0)
def attachingCircle : Set complexTwoSpace := range circleInPlane

lemma circleInPlane_attachingCircle (x : unitCircle) : circleInPlane x ∈ attachingCircle :=
    mem_range_self _
lemma inj_circleInPlane : Injective circleInPlane := fun _ _ v => Subtype.ext (congrArg Prod.fst v)
@[fun_prop] lemma smoothAt_circleInPlane (x : unitCircle) : SmoothAt circleInPlane x := by unfold circleInPlane; fun_prop
@[fun_prop] lemma continuous_circleInPlane : Continuous circleInPlane := by unfold circleInPlane; fun_prop

lemma attachingCircle_iff {z : complexTwoSpace} : z ∈ attachingCircle ↔ ‖z.1‖= 1 ∧ z.2 = 0 := by
 constructor
 · rintro ⟨x, rfl⟩
   exact ⟨unitSphere.unit _, rfl⟩
 rintro ⟨i, j⟩
 exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr i⟩, Prod.ext rfl j.symm⟩
lemma isCompact_attachingCircle : IsCompact attachingCircle :=
    isCompact_range continuous_circleInPlane

/-- Nullhomotopic full framing relative to the standard parallelization
of complexTwoSpace. Either orientation allowed. -/
def HasNullFrameLoop (f : ambientSelfMap) :=
    NullhomotopicIn (isomorphismLocus _ _) (differential f ∘ circleInPlane)

variable {f g : ambientSelfMap}
lemma HasNullFrameLoop.congrNear
    (s:HasNullFrameLoop f)(h:f=ᶠ[𝓝ˢ attachingCircle]g):HasNullFrameLoop g:=by
 rw[HasNullFrameLoop, show differential g ∘ circleInPlane = differential f ∘ circleInPlane from funext fun x => differential_congrNear
   (h.symm.filter_mono <| nhds_le_nhdsSet (circleInPlane_attachingCircle x))]
 exact s

variable {U : Set complexTwoSpace}
lemma hasNullFrameLoop_same_sign (a : HasNullFrameLoop f) (b : HasNullFrameLoop g)
   (e : detSign (differential f (circleInPlane 1)) = detSign (differential g (circleInPlane 1))) :
   HomotopicOn (differential f ∘ circleInPlane) (differential g ∘ circleInPlane) univ (isomorphismLocus _ _) := by
 have i := (b.maps (mem_univ 1))
 exact HomotopicOn.trans (a.homotopic_const i (mem_univ 1) e) (b.homotopic_const i (mem_univ 1) rfl).swap

local notation "R" => ℝ × ℂ
local notation "T" => unitCircle × (ℝ × ℂ)

def circleCollar (p : T) : complexTwoSpace := ((1+p.2.1) • p.1.val, p.2.2)
@[simp] lemma circleCollar_zero (x : unitCircle) : circleCollar (x, 0) = circleInPlane x := Prod.ext (by simp[circleCollar, circleInPlane]) rfl
def collarCoordinates (x : complexTwoSpace) : T := (radialDirection x.1, ‖x.1‖-1, x.2)
lemma collarCoordinates_circleCollar {x : T} (p : 0<1+x.2.1) : collarCoordinates
    (circleCollar x) = x := by
 refine Prod.ext ((radialDirection_smul p _).trans (radialDirection_at _)) (Prod.ext ?_ rfl)
 simp only [circleCollar, collarCoordinates, norm_smul, unitSphere.unit, Real.norm_eq_abs, abs_of_pos p]
 ring
lemma thickening_circleCollar (x : unitCircle) : ThickeningAt circleCollar circleInPlane x := by
 refine ⟨(show LeftInverseGerm circleCollar collarCoordinates (x, 0) from ?_).immersionAt.localDiffeoAt_of_dim_eq ?_,
    Eventually.of_forall circleCollar_zero⟩
 · refine ⟨by unfold circleCollar; fun_prop,?_,?_⟩
   · rw[circleCollar_zero]
     have : (circleInPlane x).1 ≠ 0 := unitSphere.ne _
     unfold collarCoordinates; fun_prop
   exact (continuousAt_const.add (continuousAt_snd.fst : ContinuousAt (fun p : T => p.2.1) (x, 0))).eventually
         (lt_mem_nhds <| by simp) |>.mono fun _ => collarCoordinates_circleCollar
 simp [localDim_split, size_unitCircle, localDim_eq_finrank, Complex.finrank_real_complex]

local notation "D" => ℝ × (ℝ × ℂ)

def boundaryFrame (J:T→complexTwoSpace)(x:unitCircle) : D→L[ℝ] complexTwoSpace:=
 differential J (x,0) ∘L (circleFrame x).prodMap (1:R→L[ℝ] R)
lemma boundaryFrame_smoothAt (J : T → complexTwoSpace) {x : unitCircle}
    (p : SmoothAt J (x, 0)) : SmoothAt (boundaryFrame J) x := by
 have a := p.differential_smooth
 change SmoothAt (fun x=>differential J _ ∘L ContinuousLinearMap.prodMapL ℝ ℝ (Ambient unitCircle) R R (circleFrame x,1)) _
 fun_prop

variable {J K : T → complexTwoSpace} {l : unitCircle → complexTwoSpace} {x : unitCircle}
lemma invertible_boundaryFrame (a : ThickeningAt J l x) : (boundaryFrame J x).IsInvertible :=
 (tangentFrame_id (J (x, 0))).link (((tangentFrame_circle x).sep (tangentFrame_id (0 : R))).forward a.localDiffeoAt)
lemma boundaryFrame_lower (a : ThickeningAt J l x) (b : ThickeningAt K l x) :
     let Δ:=(boundaryFrame J x).inverse ∘L boundaryFrame K x
     Δ (1, 0) = (1, 0) ∧ secondBlock Δ = frameTransition K J x := by
 have v : boundaryFrame J x (1, 0) = boundaryFrame K x (1, 0) := by
   erw[boundaryFrame, boundaryFrame, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a.der, b.der]
   simp
 have w := invertible_boundaryFrame a
 refine ⟨?_, ContinuousLinearMap.ext fun z =>?_⟩
 · rw [ContinuousLinearMap.comp_apply, ←v, w.inverse_apply_self]
 have h (u:D):normalCoordinate J x (boundaryFrame J x u)=u.2:=a.normalCoordinate_differential _ -- defeq
 change ((boundaryFrame J x).inverse (boundaryFrame K x (0, z))).2 = normalCoordinate J x (verticalDifferential K x z)
 rw[←h, w.self_apply_inverse]
 erw [boundaryFrame, ContinuousLinearMap.comp_apply, b.der]
 simp; rfl

lemma transition_homotopy_on_collar {f g : ambientSelfMap}
    (a :∀ x, LocalDiffeoAt f (circleInPlane x)) (b :∀ x, LocalDiffeoAt g (circleInPlane x))
    (h : HomotopicOn (differential f ∘ circleInPlane) (differential g ∘ circleInPlane) univ (isomorphismLocus _ _))
    (v : f ∘ circleInPlane = g ∘ circleInPlane) :
    HomotopicOn 1 (frameTransition (g ∘ circleCollar) (f ∘ circleCollar)) univ (isomorphismLocus _ _) := by
 have j := fun x => (thickening_circleCollar x).join (a x)
 have k : (∀ x, ThickeningAt (g ∘ circleCollar) (f ∘ circleInPlane) x) := v ▸ fun x => (thickening_circleCollar x).join (b x)
 have e : HomotopicOn (boundaryFrame (f ∘ circleCollar)) (boundaryFrame (g ∘ circleCollar)) univ (isomorphismLocus _ _) := by
    have w (f : ambientSelfMap) (p :∀ x, LocalDiffeoAt f (circleInPlane x)) :
        EqOn (boundaryFrame (f∘circleCollar)) (fun x=>differential f (circleInPlane x) ∘L boundaryFrame circleCollar x) univ:=by
       intro x _
       erw [boundaryFrame, differential_comp (thickening_circleCollar x).smoothAt
            (g := f) ((circleCollar_zero x).symm ▸ (p x).smoothAt), circleCollar_zero]
       rfl
    exact (h.composeLinearMap (.refl
      (fun _ _ => (boundaryFrame_smoothAt _ (thickening_circleCollar _).smoothAt).continuousAt.continuousWithinAt)
      (fun _ _ => invertible_boundaryFrame (thickening_circleCollar _)))).congrNear (w f a) (w g b)
 have q := (HomotopicOn.refl e.cont e.maps).inverseLinearMap.composeLinearMap e
 exact (homotopicOn_lower (by simp [Complex.finrank_real_complex, finrank_prod])
    (q.congrNear (fun x _ => ContinuousLinearMap.ext (fun t => ((invertible_boundaryFrame (j x)).inverse_apply_self t).symm))
             (g' := _) (fun x _ => rfl))
    (fun x => (boundaryFrame_lower (j x) (k x)).1)).congrNear (fun _ _ => rfl)
       (fun x _ => (boundaryFrame_lower (j x) (k x)).2.symm)

lemma HasNullFrameLoop.ambientIsotopy_of_frame_condition
    (m : DiffeoOn f attachingCircle) (b :∀ x ∈ attachingCircle, LocalDiffeoAt g x)
    (p : HasNullFrameLoop f) (q : HasNullFrameLoop g)
    (u : U ∈ 𝓝ˢ (f '' attachingCircle))
    (h : EqOn f g attachingCircle)
    (e : detSign (differential f (circleInPlane 1)) = detSign (differential g (circleInPlane 1))) :
    AmbientIsotopicOn f g attachingCircle U ∅ := by
 have t : f ∘ circleInPlane = g ∘ circleInPlane := funext fun x => h (circleInPlane_attachingCircle x)
 have a x : LocalDiffeoAt f (circleInPlane x) := m.localDiffeoAt _ (circleInPlane_attachingCircle x)
 replace b := fun x => b _ (circleInPlane_attachingCircle x)
 have i : InjOn (f ∘ circleInPlane) univ := fun x _ y _ d =>
    inj_circleInPlane (m.injOn (circleInPlane_attachingCircle x) (circleInPlane_attachingCircle y) d)
 replace u : U ∈ 𝓝ˢ ((f ∘ circleInPlane) '' univ) := by rw[image_univ, Set.range_comp]; exact u
 obtain ⟨r, s, fz, v⟩ := DifferentialTopology.isotopy_of_frames isCompact_univ (f := f ∘ circleInPlane)
    (fun _ _ => (thickening_circleCollar _).join (a _))
    (t ▸ fun _ _ => (thickening_circleCollar _).join (b _)) i u
    (transition_homotopy_on_collar a b (hasNullFrameLoop_same_sign p q e) t)
 refine ⟨r, s, fz, mem_nhdsSet_iff_forall.mpr ?_⟩
 rintro _ ⟨x, rfl⟩
 rw[←circleCollar_zero]
 have j : (x, (0 : R)) ∈ (univ : Set unitCircle) ×ˢ {0} := ⟨trivial, rfl⟩
 filter_upwards[(thickening_circleCollar x).localDiffeoAt.image_mem_nhds (v.filter_mono (nhds_le_nhdsSet j))]
 rintro _ ⟨_, d, rfl⟩; exact d

lemma null_differential {p : unitCircle → complexTwoSpace} {U : Set complexTwoSpace}
    (a : NullhomotopicIn U p) (b :∀ x ∈ U, LocalDiffeoAt f x) :
    NullhomotopicIn (isomorphismLocus _ _) (differential f ∘ p) :=
 a.join (fun x i => (b x i).smoothAt.differential_smooth.continuousAt.continuousWithinAt) fun x i => (b x i).iso

lemma hasNullFrameLoop_iff_join (a :∀ x ∈ attachingCircle, LocalDiffeoAt f x)
   (b :∀ x ∈ U, LocalDiffeoAt g x) (p : NullhomotopicIn U (f ∘ circleInPlane)) : HasNullFrameLoop (g ∘ f) ↔ HasNullFrameLoop f := by
 have v := null_differential p b
 have e:differential (g∘f) ∘ circleInPlane=fun x=>differential g (f (circleInPlane x)) ∘L differential f (circleInPlane x):=
    funext fun x => differential_comp (a _ <|circleInPlane_attachingCircle _).smoothAt (b _ (p.maps <| mem_univ x)).smoothAt
 unfold HasNullFrameLoop; rw[e]
 refine ⟨fun q => ?_, v.composeLinearMap⟩
 have eq(x:unitCircle): differential f (circleInPlane x)=(differential g (f (circleInPlane x))).inverse ∘L differential g (f (circleInPlane x)) ∘L differential f (circleInPlane x) :=ContinuousLinearMap.ext (fun w:complexTwoSpace=>((b _ (p.maps (mem_univ x))).iso.inverse_apply_self
      (differential f (circleInPlane x) w)).symm)
 exact (show differential f ∘ circleInPlane = _ from funext eq).symm ▸ v.inverseLinearMap.composeLinearMap q

end DifferentialTopology.Handles

end

end

end OAI
