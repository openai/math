module

public import OAI.DifferentialTopology.MatchingFrames
public import OAI.DifferentialTopology.MovingPoints
public import OAI.DifferentialTopology.Orientations
public import OAI.DifferentialTopology.DiscreteSources

/-! Matching oriented germs at points by ambient isotopies. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {U : Set Y}

omit [SmoothRetract X] in
lemma HomotopicOn.single {x:X}{A:E→L[ℝ] E}(m:A.IsInvertible)(s:detSign A=1) :
    HomotopicOn (1:X→E→L[ℝ] E) (fun _=>A) {x} (isomorphismLocus E E):=
 detSign_homotopicOn (iso_one _) m (s.trans (detSign_one E).symm)

lemma pointed {f g : E → Y}
    (a : LocalDiffeoAt f 0) (b : LocalDiffeoAt g 0) (e : f 0 = g 0)
    (s:detSign (inverseDifferential f 0 ∘L differential g 0)=1)(u:U∈𝓝 (f 0)):
    AmbientIsotopicOn f g {0} U ∅ := by
 let := discreteRetract Unit
 let c (_ : Unit) := f 0
 have d := (inverseGerms_prod_discrete () (0 : E)).flip
 have h (r : E → Y) (m : LocalDiffeoAt r 0) (e : r 0 = f 0) :
     ThickeningAt (r ∘ Prod.snd) c () := ⟨d.localDiffeoAt.join m, Filter.Eventually.of_forall fun _ => e⟩
 have i := h f a rfl
 have j := h g b e.symm

 have p:frameTransition (g∘Prod.snd) (f∘Prod.snd) ()=inverseDifferential f 0 ∘L differential g 0:=by
   apply ContinuousLinearMap.ext; intro v
   rw[frameTransition_eq, normalCoordinate_eq, d.localDiffeoAt.inv_comp a, d.inverseDifferential_eq]
   simp[verticalDifferential, differentialProc, tangentProjection_eq_id]
 obtain ⟨r, m, y, z⟩ := isotopy_of_frames (K := {()}) isCompact_singleton (fun _ _ => i) (fun _ _ => j)
     (injOn_singleton ..) (U := U)
     (by rw[image_singleton, nhdsSet_singleton]; exact u)
     ((HomotopicOn.single (j.invert i) (p.symm ▸ s)).congrNear (fun _ _ => rfl) (fun _ _ => rfl))
 refine ⟨r, m, y,?_⟩
 rw[nhdsSet_singleton]
 rw[singleton_prod_singleton, nhdsSet_singleton] at z
 exact z.comp_tendsto ((continuousAt_const (x := (0 : E)) (y := ())).prodMk continuousAt_id)

lemma InverseGerms.translate (x y : E) :
    InverseGerms (fun u => u+x) (fun v => v-x) y :=
 ⟨⟨by fun_prop, by fun_prop, Filter.Eventually.of_forall fun _ => add_sub_cancel_right ..⟩,
   Filter.Eventually.of_forall fun _ => sub_add_cancel ..⟩

lemma centered_chart (x : X) (e : localDim x = finrank ℝ E) :
    ∃ (f : E → X),∃ g, InverseGerms f g 0 ∧ f 0 = x := by
 obtain ⟨a, b, h⟩ := has_chart x E e
 refine ⟨_, _, (InverseGerms.translate (a x) 0).join (k := a) (h := b)
     (by simpa using h.flip),?_⟩
 simp [h.leftInverse_apply]

lemma IsAmbientIsotopyEnd.orientationSign_eq_one (b:Orientation Y E)
    {e:Y≃ₜ Y}(a:IsAmbientIsotopyEnd e U)(x:Y):
    orientationSign b b (⇑e) x = 1 := by
 obtain ⟨p, m, u, r, _⟩ := a
 let t (s : ℝ) := orientationSign b b (fun y => p (s, y)) x
 have d(s:ℝ): t =ᶠ[𝓝 s] fun _=>t s:=
    (continuousAt_id.prodMk (continuousAt_const (y := x))).eventually (orientationSign_track b b (m.localDiffeoAt (s, x)))

 have h := isPreconnected_Icc.induction₂' (fun s r => t s = t r)
    (fun s _ => ((d s).mono fun _ e => ⟨e.symm, e⟩).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) one_mem_timeInterval zero_mem_timeInterval
 calc
    _ = t 1 := orientationSign_congrNear b b (Filter.Eventually.of_forall fun _ => (r _).symm)
    _ = t 0 := h
    _ = _ := by rw[
     show t 0 = orientationSign b b id x from orientationSign_congrNear b b (Filter.Eventually.of_forall u), orientationSign_id]

section
variable {x : X} {f g : X → Y}
lemma pointed_chart
    {L : E → X} (o : LocalDiffeoAt L 0) (l : L 0 = x)
    (a : LocalDiffeoAt f x) (b : LocalDiffeoAt g x) (e : f x = g x)
    (s:detSign (inverseDifferential (f∘ L) 0 ∘L differential (g∘ L) 0)=1) (u:U∈𝓝 (f x)):
    AmbientIsotopicOn f g {x} U ∅ := by
 obtain ⟨m, p, t, d⟩ := pointed (o.join (l.symm ▸ a)) (o.join (l.symm ▸ b))
      (by simpa [l] using e) s (by simpa [l] using u)
 refine ⟨m, p, t,?_⟩
 rw[nhdsSet_singleton] at d ⊢
 rw[←l]
 filter_upwards[o.image_mem_nhds d]
 rintro _ ⟨_, z, rfl⟩; exact z

lemma point_orientationSign
   (r : Orientation X E) (t : Orientation Y E)
   (a : LocalDiffeoAt f x) (b : LocalDiffeoAt g x) (e : f x = g x)
   (m : orientationSign r t f x = orientationSign r t g x) (u : U ∈ 𝓝 (f x)) :
   AmbientIsotopicOn f g {x} U ∅ := by
 obtain ⟨L, k, v, w⟩ := centered_chart x (r.height x)
 have h := v.localDiffeoAt.emb
 rw[w] at h
 refine pointed_chart v.localDiffeoAt w a b e ?_ u
 have d := h.forward b
 rw[←e] at d
 rw[orientationSign_eq _ _ a h, orientationSign_eq _ _ b h, mul_right_inj,←e, t.change_frame (h.forward a) d] at m
 rw [v.localDiffeoAt.inv_comp (w.symm ▸ a), differential_comp v.smoothAt (w.symm ▸ b.smoothAt), w]
 exact mul_left_cancel (m.symm.trans (mul_one _).symm)

omit [SmoothRetract X] in
lemma IsAmbientIsotopyEnd.orbit
    {M:Y≃ₜ Y}(h:IsAmbientIsotopyEnd M U)(f:X→Y)(K:Set X):
    AmbientIsotopicOn f (M ∘ f) K U ∅ :=
 ⟨M, h, fun _ i => i.elim, Filter.EventuallyEq.rfl⟩

lemma point_move
    (r : Orientation X E) (t : Orientation Y E)
    (a : LocalDiffeoAt f x) (b : LocalDiffeoAt g x)
    {Z : Set Y} (c : IsPreconnected Z) (u : U ∈ 𝓝ˢ Z) (i : f x ∈ Z) (j : g x ∈ Z)
    (m : orientationSign r t f x = orientationSign r t g x) :
    AmbientIsotopicOn f g {x} U ∅ :=
 let ⟨M, p, e⟩ := isAmbientIsotopyEnd_point c u i j
 (p.orbit _ _).trans
    (point_orientationSign r t (a.join (p.localDiffeoAt _)) b e
      (by rw[orientationSign_join r t t a (p.localDiffeoAt _), p.orientationSign_eq_one, mul_one, m])
      (show U ∈ 𝓝 (M (f x)) from e.symm ▸ nhds_le_nhdsSet j u))
end

end DifferentialTopology

end

end

end OAI
