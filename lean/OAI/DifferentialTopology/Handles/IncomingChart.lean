module

public import OAI.DifferentialTopology.Handles.HeightTranslation

namespace OAI

@[expose] public section

/-! The equivariant incoming chart. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

namespace HeightTranslation

def translateHeight (t : ℝ) (z : X× ℂ) : X× ℂ := (z.1, z.2+Complex.I*t)
omit [TopologicalSpace X] [SmoothRetract X] in
@[simp] lemma translateHeight_zero (z : X× ℂ) : translateHeight 0 z = z := by simp[translateHeight]
omit [SmoothRetract X] [TopologicalSpace X] in
@[simp] lemma translateHeight_im (t : ℝ) (z : X× ℂ) : (translateHeight t z).2.im = z.2.im+t := by simp[translateHeight]
omit [SmoothRetract X] in
lemma translateHeight_near (z : X× ℂ) :
  Tendsto (fun p : ℝ×(X× ℂ) => translateHeight p.1 p.2) (𝓝 (0, z)) (𝓝 z) := by
 nth_rewrite 2 [← translateHeight_zero z]
 exact (show Continuous (fun p : ℝ×(X× ℂ) => translateHeight p.1 p.2) by unfold translateHeight; fun_prop).continuousAt

structure HeightChart (q : HeightTranslation) (f : X× ℂ → complexTwoSpace) (z : X× ℂ) : Prop where
   localDiffeoAt : LocalDiffeoAt f z
   height_eq:∀ᶠw in 𝓝 z,q.height (f w)=w.2.im
   intertwinesTranslations:∀ᶠs in 𝓝 (0,z), q.flow (s.1,f s.2)= f (translateHeight s.1 s.2)
variable {q r : HeightTranslation} {f g : X× ℂ → complexTwoSpace} {z : X× ℂ}

lemma HeightChart.agree (a : HeightChart q f z) (b : HeightChart r f z) : q.agrees r (f z) := by
 refine ⟨a.localDiffeoAt.eventuallyEq_of_comp_localDiffeoAt (?_), (show LocalDiffeoAt (Prod.map (id : ℝ → ℝ) f) (0, z) by
     exact (LocalDiffeoAt.id _).prodMap a.localDiffeoAt).eventuallyEq_of_comp_localDiffeoAt ?_⟩

 · filter_upwards[a.height_eq, b.height_eq] with p x y using x.trans y.symm
 · filter_upwards[a.intertwinesTranslations, b.intertwinesTranslations] with p x y using x.trans y.symm

lemma HeightChart.replace (a : HeightChart q f z) (d : r.agrees q (f z)) : HeightChart r f z := by
 refine ⟨a.localDiffeoAt,?_,?_⟩
 · filter_upwards[a.height_eq, d.1.comp_tendsto a.localDiffeoAt.smoothAt.continuousAt] with p x y using y.trans x
 filter_upwards[a.intertwinesTranslations, d.2.comp_tendsto (continuous_fst.continuousAt.prodMk_nhds
     (a.localDiffeoAt.smoothAt.continuousAt.comp continuous_snd.continuousAt))] with p x y using y.trans x

lemma HeightChart.congrNear (a:HeightChart q f z)(e:g=ᶠ[𝓝 z] f):HeightChart q g z:=by
 refine ⟨a.localDiffeoAt.congrNear e,?_,?_⟩
 · filter_upwards[a.height_eq, e] with p h t; rw [t, h]
 filter_upwards[a.intertwinesTranslations, continuous_snd.continuousAt.eventually e, (translateHeight_near _).eventually e] with p h t u
 rw[t, u, h]

variable {k : complexTwoSpace → X× ℂ}
def conjugateTranslation (f : X× ℂ → complexTwoSpace) (k : complexTwoSpace → X× ℂ) :
    HeightTranslation :=
 ⟨fun y => (k y).2.im, fun z => f (translateHeight z.1 (k z.2))⟩

lemma conjugateTranslation_in (a : InverseGerms f k z) :
    (conjugateTranslation f k).HeightChart f z := by
 refine ⟨a.localDiffeoAt,?_,?_⟩
 · exact a.leftInverseNear.mono fun w e => congrArg (fun w : X× ℂ => w.2.im) e
 filter_upwards[continuous_snd.continuousAt.eventually a.leftInverseNear] with p d
 change k (f _) = p.2 at d
 change f (translateHeight _ (k (f p.2))) = _
 rw[d]

lemma smoothAt_translateHeight (s : ℝ×(X× ℂ)) : SmoothAt
    (fun p : ℝ×(X× ℂ) => translateHeight p.1 p.2) s := by
 rw[show (fun p : ℝ×(X× ℂ) => translateHeight p.1 p.2) = fun p => (p.2.1, p.2.2+p.1 • Complex.I) by
    ext p; all_goals simp [translateHeight, Complex.real_smul, mul_comm]]
 fun_prop

lemma conjugateTranslation_localTranslation (a : InverseGerms f k z) : LocalTranslation
    (conjugateTranslation f k) (f z) := by
 have b : SmoothAt (fun p : ℝ×complexTwoSpace => translateHeight p.1 (k p.2)) (0, f z) :=
    (show SmoothAt (fun p : ℝ×complexTwoSpace => (p.1, k p.2)) (0, f z) from
         (SmoothAt.fst _).mk ((SmoothAt.snd _).thenComp a.inverseSmoothAt)).thenComp (smoothAt_translateHeight _)
 have g : translateHeight 0 (k (f z)) = z := (translateHeight_zero _).trans a.leftInverse_apply
 refine ⟨b.thenComp (show SmoothAt f (translateHeight 0 (k (f z))) from g.symm ▸ a.smoothAt),?_,?_⟩
 · filter_upwards [a.rightInverseNear] with y h
   change f (translateHeight 0 _) = _; rw[translateHeight_zero]; exact h
 have t : Tendsto (fun p : ℝ×complexTwoSpace => translateHeight p.1 (k p.2)) (𝓝 (0, f z)) (𝓝 z) := by
   nth_rewrite 2 [←g]; exact b.continuousAt.tendsto
 filter_upwards[t.eventually a.leftInverseNear] with p h
 change k (f (translateHeight p.1 (k p.2))) = translateHeight _ _ at h
 change (k (f _)).2.im = (k p.2).2.im+p.1
 rw[h, translateHeight_im]

lemma HeightChart.base (a : q.HeightChart f z) : LocalTranslation q (f z) := by
  obtain ⟨k, t⟩ := a.localDiffeoAt.inverseGerms
  exact (conjugateTranslation_localTranslation t).congrNear (a.agree (conjugateTranslation_in t))

lemma exists_adapted_translation [Nonempty X] {K : Set (X× ℂ)}
     (s : DiffeoOn f K) (c : IsCompact K) (u :∀ x ∈ K, x.2.im = 0) :
     ∃ q : HeightTranslation, (∀ x ∈ K, q.HeightChart f x) ∧ q.TranslatesNear (f '' K) (f '' K) := by
 obtain ⟨k, t⟩ := s.embeddingOn.exists_leftInverseGerms c
 have a x (m : x ∈ K) := conjugateTranslation_in ((t x m).inverseGerms_of_dim_eq (s.localDiffeoAt x m).same)
 exact ⟨_, a, fun _ ⟨x, m, e⟩ => e▸(a x m).base, fun _ _ => Eventually.of_forall fun _ ⟨x, m, e⟩ =>
   e▸((a x m).height_eq.self_of_nhds.trans (u _ m))⟩

structure PreservesHeight (g : X× ℂ → Y× ℂ) : Prop where
 height_eq :∀ z, (g z).2.im = z.2.im
 commutes :∀ t z, g (translateHeight t z) = translateHeight t (g z)

/-- Changes of coordinates preserving the height direction. -/
lemma HeightChart.inter_collar_eq
  {u : X× ℂ → Y× ℂ} {w : Y× ℂ → complexTwoSpace}
  (a : q.HeightChart w (u z)) (b : LocalDiffeoAt u z) (t : PreservesHeight u) :
  q.HeightChart (w ∘ u) z := by
 refine ⟨b.join a.localDiffeoAt, ?_,?_⟩
 · filter_upwards[b.smoothAt.continuousAt.eventually a.height_eq] with p h using h.trans (t.height_eq _)
 filter_upwards[(continuous_fst.continuousAt.prodMk_nhds
   (b.smoothAt.continuousAt.comp continuous_snd.continuousAt)).eventually a.intertwinesTranslations] with p h
 rw[comp_apply, comp_apply, t.commutes]; exact h

omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] in
lemma PreservesHeight.prodMap (v : X → Y) : PreservesHeight (Prod.map v id) :=
 ⟨fun _=>rfl, fun _ _=>rfl⟩

abbrev AdaptedCircle (q : HeightTranslation)
    (g : FramedCircle) :=∀ z ∈ attachingCircle, q.HeightChart g.chart z
lemma AdaptedCircle.congrNear {x y : FramedCircle} (a : q.AdaptedCircle x)
    (d : SameBoundaryGerm y.chart x.chart) : q.AdaptedCircle y :=
 fun z m => (a z m).congrNear (Eventually.filter_mono (nhds_le_nhdsSet m) d)

lemma AdaptedCircle.agree {x : FramedCircle} (a : q.AdaptedCircle x) (b : r.AdaptedCircle x) :
  q.SameGerm r x.support := fun _ ⟨z, m, e⟩ => e▸(a z m).agree (b z m)

lemma AdaptedCircle.replace {x : FramedCircle} (a : q.AdaptedCircle x)
    (d : r.SameGerm q x.support) : r.AdaptedCircle x :=
 fun z m => (a z m).replace (d _ ⟨z, m, rfl⟩)

end HeightTranslation
end DifferentialTopology.Handles

end

end

end OAI
