module

public import OAI.DifferentialTopology.SmoothNorm
public import OAI.DifferentialTopology.Homotheties
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Extension of strictly increasing smooth maps of the real line. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {f g : ℝ → ℝ} {x : ℝ}

lemma det_real (p:ℝ→L[ℝ]ℝ):p.det=p 1:=by
 have :p 1 • (1:ℝ→L[ℝ]ℝ)=p:= ContinuousLinearMap.ext fun t=>by
    change (p 1)*t = p t
    rw[mul_comm]
    exact (p.map_smul t 1).symm.trans (by simp)
 conv => lhs; rw [←this]
 simp [ContinuousLinearMap.det]

structure IncreasingAt (f : ℝ → ℝ) (x : ℝ) : Prop where
 smoothAt : SmoothAt f x
 positiveDerivative : 0<differential f x 1

namespace IncreasingAt
lemma localDiffeoAt (a : IncreasingAt f x) : LocalDiffeoAt f x :=
    LocalDiffeoAt.of_iso a.smoothAt <| iso_det.mpr (det_real (differential f x) |>.trans_ne a.positiveDerivative.ne')
lemma orientationSign (a : IncreasingAt f x) :
    DifferentialTopology.orientationSign (.std ℝ) (.std ℝ) f x = 1 := by
 rw[orientationSign_flat a.localDiffeoAt]
 exact detSign_plus <| by rw [det_real]; exact a.positiveDerivative
lemma of_orientationSign (a : LocalDiffeoAt f x)
    (e : DifferentialTopology.orientationSign (.std ℝ) (.std ℝ) f x = 1) : IncreasingAt f x := by
 rw[orientationSign_flat a] at e
 exact ⟨a.smoothAt, (det_real _).symm.trans_gt ((detSign_one_iff_det_pos a.iso).mp e)⟩
lemma identity (x : ℝ) : IncreasingAt id x :=
    of_orientationSign (LocalDiffeoAt.id _) (orientationSign_id ..)
lemma join (a : IncreasingAt f x) (b : IncreasingAt g (f x)) : IncreasingAt (g ∘ f) x :=
 of_orientationSign (a.localDiffeoAt.join b.localDiffeoAt) (by rw[orientationSign_join _ (.std ℝ) _ a.localDiffeoAt b.localDiffeoAt, a.orientationSign, b.orientationSign, one_mul])

lemma congrNear (a:IncreasingAt f x)(e:g =ᶠ[𝓝 x] f):
    IncreasingAt g x:=⟨a.smoothAt.congrOfEqOnNhd e,by rw[differential_congrNear e];exact a.positiveDerivative⟩
lemma near (a:IncreasingAt f x): ∀ᶠy in 𝓝 x,IncreasingAt f y:=
 (a.localDiffeoAt.near.and (a.localDiffeoAt.orientationSign_near (.std ℝ) (.std ℝ))).mono fun _ h => of_orientationSign h.1 (h.2.trans a.orientationSign)
lemma deriv_pos (a : IncreasingAt f x) :
    0<deriv f x := by rw[←fderiv_apply_one_eq_deriv]; exact differential_eq_fderiv f x ▸ a.positiveDerivative

lemma scale {s : ℝ} (u : 0<s) (x : ℝ) : IncreasingAt (fun y => s * y) x :=
    ⟨by fun_prop, by simp [differentialProc, tangentProjection_eq_id, u]⟩
lemma aff {s : ℝ} (u : 0<s) (b x : ℝ) :
    IncreasingAt (fun y => b + s*y) x := ⟨by fun_prop, by simp [differentialProc, tangentProjection_eq_id, u]⟩

lemma along {D : Set ℝ} (m : Convex ℝ D) (a :∀ x ∈ D, IncreasingAt f x) : StrictMonoOn f D :=
 strictMonoOn_of_deriv_pos m (fun _ n => (a _ n).smoothAt.continuousAt.continuousWithinAt)
    (fun _ p => (a _ (interior_subset p)).deriv_pos)

lemma increasing (a :∀ x, IncreasingAt f x) : StrictMono f :=
 strictMono_of_deriv_pos fun x => (a x).deriv_pos

lemma diffeoOn {D : Set ℝ} (m : Convex ℝ D) (a :∀ x ∈ D, IncreasingAt f x) :
    DiffeoOn f D := ⟨fun _ d => (a _ d).localDiffeoAt, (along m a).injOn⟩
end IncreasingAt

section Extend
variable {D U : Set ℝ}

/-- Extend to the line, supported in U. -/
lemma increasingAt_extend (k : IsCompact D) (c : Convex ℝ D) (o : IsOpen U) (u : Convex ℝ U)
    (d : D ⊆ U)
    (a :∀ x ∈ D, IncreasingAt f x) (v : MapsTo f D U) :
    ∃e:ℝ≃ₜℝ,IsAmbientIsotopyEnd e U ∧ (⇑e) =ᶠ[𝓝ˢ D] f:= by
 rcases D.eq_empty_or_nonempty with q | ⟨x, h⟩
 · exact ⟨.refl _, IsAmbientIsotopyEnd.refl _, by simp [q, EventuallyEq]⟩
 have s := (a x h).localDiffeoAt
 obtain ⟨e, t, _, m⟩ := move_starConvex k (c.starConvex h) h (.id D) (IncreasingAt.diffeoOn c a)
      u.isPreconnected (o.mem_nhdsSet.mpr (Subset.rfl)) d v (.std ℝ) (by
        rw [←orientationSign_read (.std ℝ) (LocalDiffeoAt.id x), ←orientationSign_read _ s,
            orientationSign_id, (a x h).orientationSign])
 exact ⟨_, t, m⟩

lemma IsAmbientIsotopyEnd.increasingAt {e:ℝ≃ₜℝ}(m:IsAmbientIsotopyEnd e U)(x:ℝ):IncreasingAt e x :=
 IncreasingAt.of_orientationSign (m.diffeo.localDiffeoAt _) (m.orientationSign_eq_one _ x)
lemma IsAmbientIsotopyEnd.increasing {e:ℝ≃ₜℝ}(m:IsAmbientIsotopyEnd e U): StrictMono e :=
    IncreasingAt.increasing (m.increasingAt ·)

lemma increasingAt_point (o : IsOpen U) (u : Convex ℝ U) (a : IncreasingAt f x) (d : x ∈ U)
    (v : f x ∈ U) :
    ∃e:ℝ≃ₜℝ,IsAmbientIsotopyEnd e U ∧ (⇑e) =ᶠ[𝓝 x] f:= by
 simpa using increasingAt_extend (D := {x}) isCompact_singleton (convex_singleton x) o u
     (singleton_subset_iff.mpr d) (fun _ p => (mem_singleton_iff.mp p).symm ▸ a)
     (fun _ p => (mem_singleton_iff.mp p).symm ▸ v)

lemma increasingAt_pair {y : ℝ} (a : IncreasingAt f x) (b : IncreasingAt g y) (r : x<y)
    (p : f x<g y) :
    ∃e:ℝ≃ₜℝ,IsAmbientIsotopyEnd e univ ∧ (⇑e)=ᶠ[𝓝 x]f ∧ (⇑e)=ᶠ[𝓝 y]g:=by
 obtain ⟨e, s, v⟩ := increasingAt_point isOpen_univ convex_univ a (mem_univ _) (mem_univ _)
 have q := s.increasing r
 obtain ⟨h, t, w⟩ := increasingAt_point isOpen_Ioi (convex_Ioi (e x))
      ((s.symm.increasingAt (e y)).join (by simpa using b)) q (by rw [mem_Ioi, v.eq_of_nhds, comp_apply, e.symm_apply_apply]; exact p)
 refine ⟨_, s.trans (t.weaken (subset_univ _)),?_,?_⟩
 · exact (((t.germ.filter_mono <| nhds_le_nhdsSet (show e x ∈ (Ioi (e x))ᶜ by simp)).comp_tendsto
      e.continuous.continuousAt.tendsto).trans v)
 · exact (w.comp_tendsto e.continuous.continuousAt.tendsto).trans (Eventually.of_forall <|
       by simp)

end Extend
end DifferentialTopology

end

end

end OAI
