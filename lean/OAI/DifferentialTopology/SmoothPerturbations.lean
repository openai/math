module

public import OAI.DifferentialTopology.ParametricSard
public import OAI.DifferentialTopology.QuadraticPerturbation

/-! Perturbations of a map in the ambient vector space followed by retraction to the target. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

variable (f:X→Y)(n:X→S→L[ℝ] Ambient Y)(b:X→ℝ)
def ambientPerturbation (w : S×X) := embed (f w.2) + (b w.2*b w.2) • n w.2 w.1

def perturbation (w : S×X) : Y := retract (h := ⟨f w.2⟩) (ambientPerturbation f n b w)
def perturbedMap (s : S) (x : X) : Y := perturbation f n b (s, x)

section
omit [TopologicalSpace X] [SmoothRetract X] [FiniteDimensional ℝ S]
@[simp] lemma ambientPerturbation_zero (x : X) : ambientPerturbation f n b (0, x) = embed (f x) := by simp[ambientPerturbation]
@[simp] lemma perturbation_zero (x : X) : perturbation f n b (0, x) = f x := by simp [perturbation]
@[simp] lemma perturbedMap_zero : perturbedMap f n b 0 = f := funext (perturbation_zero f n b)
lemma perturbation_apply (s : S) (x : X) : perturbation f n b (s, x) = perturbedMap f n b s x := rfl

end
structure RegularPerturbation (s : S) (x : X) : Prop where
 smoothMap : SmoothAt f x
 smoothPerturbation : SmoothAt n x
 smoothCutoff : SmoothAt b x
 smoothRetraction : SmoothAt (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x))
 spansTangent : SurjectiveDifferential (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x))

variable {f n b} {s : S} {x : X} {K : Set X}

section
omit [TopologicalSpace X] [SmoothRetract X] [FiniteDimensional ℝ S]
@[simp] lemma ambientPerturbation_of_cutoff_zero (f:X→Y)(n:X→S→L[ℝ] Ambient Y)(s:S)(h:b x=0):
    ambientPerturbation f n b (s, x) = embed (f x) := by simp [ambientPerturbation, h]
lemma perturbedMap_of_cutoff_zero (f:X→Y)(n:X→S→L[ℝ] Ambient Y)(s:S)(h:b x=0):
    perturbedMap f n b s x = f x := by simp [perturbedMap, perturbation, h]

end
lemma ambientPerturbation_smoothAt (s : S) (a : SmoothAt f x) (h : SmoothAt n x)
    (w : SmoothAt b x) : SmoothAt (ambientPerturbation f n b) (s, x) := by
 unfold ambientPerturbation; fun_prop
lemma RegularPerturbation.smooth_ambientPerturbation (p : RegularPerturbation f n b s x) :
    SmoothAt (ambientPerturbation f n b) (s, x) :=
 ambientPerturbation_smoothAt s p.smoothMap p.smoothPerturbation p.smoothCutoff

lemma RegularPerturbation.smoothAt (p : RegularPerturbation f n b s x) : SmoothAt
    (perturbation f n b) (s, x) := p.smooth_ambientPerturbation.thenComp p.smoothRetraction
lemma RegularPerturbation.smooth_perturbedMap (p : RegularPerturbation f n b s x) : SmoothAt
    (perturbedMap f n b s) x := p.smoothAt.right

lemma RegularPerturbation.near (p:RegularPerturbation f n b s x):∀ᶠw in 𝓝
    (s,x), RegularPerturbation f n b w.1 w.2:=by
 have t := continuousAt_snd (p := (s, x))
 filter_upwards[t.eventually p.smoothMap.eventually, t.eventually p.smoothPerturbation.eventually, t.eventually p.smoothCutoff.eventually,
    p.smooth_ambientPerturbation.continuousAt.eventually p.smoothRetraction.eventually, p.smooth_ambientPerturbation.continuousAt.eventually (p.spansTangent.near p.smoothRetraction)]
    using fun _ a h w m n => ⟨a, h, w, m, n⟩

lemma surjectiveDifferential_retract [Nonempty X] (x : X) : SurjectiveDifferential
    (retract (X := X)) (embed x) :=
 (show LeftInverseGerm _ _ x from ⟨SmoothAt.smooth_embed x, SmoothAt.smooth_retract x, Eventually.of_forall (@SmoothRetract.retract_embed X _ _)⟩).surjectiveDifferential
lemma regularPerturbation_zero (a : SmoothAt f x) (h : SmoothAt n x) (w : SmoothAt b x) :
    RegularPerturbation f n b 0 x := by
 have : Nonempty Y := ⟨f x⟩; refine ⟨a, h, w,?_,?_⟩
 all_goals rw [ambientPerturbation_zero]
 · exact SmoothAt.smooth_retract _
 · exact surjectiveDifferential_retract _

lemma RegularPerturbation.differential_of_cutoff_zero (p : RegularPerturbation f n b s x)
    (z : b x = 0) :
    differential (perturbedMap f n b s) x = differential f x := by
 have : Nonempty Y := ⟨f x⟩
 refine ContinuousLinearMap.ext fun v =>?_
 rw [show perturbedMap f n b s = retract ∘ (fun u => ambientPerturbation f n b (s, u)) from rfl,
    differential_apply_comp p.smooth_ambientPerturbation.right p.smoothRetraction, ambientPerturbation_of_cutoff_zero _ _ _ z, d_retract]
 have i := p.smoothMap
 have h := p.smoothPerturbation
 have g := p.smoothCutoff
 simp [differentialProc, ambientPerturbation, z, differential_comp_embed, i.project_differential]

lemma RegularPerturbation.slope (p : RegularPerturbation f n b s x) (d : S) :
    differential (fun t => perturbedMap f n b t x) s d =
    differential (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x)) ((b x*b x) • n x d) := by
 have : Nonempty Y := ⟨f x⟩
 rw [show (fun t => perturbedMap f n b t x) = retract ∘ (fun t => ambientPerturbation f n b (t, x)) from rfl,
    differential_apply_comp p.smooth_ambientPerturbation.left p.smoothRetraction]
 congr
 simp [differentialProc, ambientPerturbation]

lemma RegularPerturbation.exists_direction_at_three_points (p : RegularPerturbation f n b s x)
    (a : PerturbationFamily n) (e : b x ≠ 0)
    {w} (h : w ∈ tangentSpace (perturbedMap f n b s x)) (y z : X) :
    ∃ d : S,
        differential (fun t => perturbedMap f n b t x) s d = w ∧
        (x ≠ y → n y d = 0) ∧ (x ≠ z → n z d = 0) := by
 obtain ⟨v, r⟩ := p.spansTangent _ h
 obtain ⟨d, c, l, m⟩ := a.prescribesValues x y z ((b x*b x)⁻¹ • v)
 exact ⟨d, p.slope d |>.trans (by rw [c, smul_inv_smul₀ (mul_ne_zero e e), r]), l, m⟩

lemma RegularPerturbation.opens (p : RegularPerturbation f n b s x) (a : PerturbationFamily n)
    (e : b x ≠ 0) :
    SurjectiveDifferential (fun t => perturbedMap f n b t x) s :=
 fun _ h => let ⟨d, r, _⟩ := p.exists_direction_at_three_points a e h x x; ⟨d, r⟩

lemma RegularPerturbation.trivialTransport (p : RegularPerturbation f n b s x) {d : S}
    (m : n x d = 0) :
    differential (fun t => perturbedMap f n b t x) s d = 0 := by rw[p.slope, m, smul_zero, map_zero]

lemma perturbedMap_closeness (c :∀ x ∈ K, SmoothAt f x) (d : PerturbationFamily n)
    (w :∀ x ∈ K, SmoothAt b x) :
    Tendsto (perturbedMap f n b) (𝓝 0) (compactOpenNhds K f) := by
 apply reach_compactOpenNhds
 intro x m
 let a := regularPerturbation_zero (c x m) (d.smoothAt x) (w x m)
 exact (perturbation_zero f n b x ▸ a.smoothAt.continuousAt.tendsto.mono_left
    ((Filter.prod_mono le_rfl nhdsWithin_le_nhds).trans (nhds_prod_eq.symm.le)))

lemma RegularPerturbation.tilt_smoothAt (p : RegularPerturbation f n b s x) :
    SmoothAt (fun v : S×X => differential (perturbedMap f n b v.1) v.2) (s, x) :=
 p.smoothAt.d_right_smoothAt

lemma RegularPerturbation.turn (p : RegularPerturbation f n b s x)
    (v : Ambient X) (d : S) (h : n x d = 0) :
    differential (fun t => differential (perturbedMap f n b t) x v) s d =
      differential (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x)) ((b x*b x) • differential n x v d) := by
 have : Nonempty Y := ⟨f x⟩
 let B := fun x => b x*b x
 have c := p.smoothCutoff
 have q := p.smoothMap
 have u := p.smoothPerturbation
 have a : SmoothAt B x := c.mul c
 let H := differential (retract (X := Y)) (ambientPerturbation f n b (s, x))
 let l : ℝ → S := fun r => s+r • d
 have e : l 0 = s := by simp [l]
 have m :∀ r, ambientPerturbation f n b (l r, x) = ambientPerturbation f n b (s, x) := by intro; simp[ambientPerturbation, l, h]
 let F := fun t : S => differential (perturbedMap f n b t) x v
 have t : SmoothAt F (l 0) := by rw[e]; exact p.tilt_smoothAt.left.clm (SmoothAt.const _ _)
 have y (r : ℝ) : F (l r) = H
      (differential f x v+ (B x • differential n x v (l r) + differential B x v • n x s)) := by
    have z : SmoothAt (retract (X := Y)) (ambientPerturbation f n b (l r, x)) := by rw[m]; exact p.smoothRetraction
    show differential (retract ∘ (fun w => ambientPerturbation f n b (l r, w))) x v = _
    rw[differential_apply_comp (ambientPerturbation_smoothAt (l r) q u c).right z, m]
    congr
    simp [differentialProc, ambientPerturbation, B, differential_comp_embed, l, h]; exact add_right_comm ..
 have A : SmoothAt l 0 := by unfold l; fun_prop
 have d0 := differential_apply_comp A t 1
 have d1 : differential l 0 1 = d := by simp [l, differentialProc, tangentProjection_eq_id]
 rw[e, d1] at d0
 rw[←d0, show (F ∘ l) = _ from funext y]
 simp only [differentialProc, d1]
 simp
 rfl

lemma RegularPerturbation.prescribe_mixed_differential (p : RegularPerturbation f n b s x)
    (d : PerturbationFamily n) (t : b x ≠ 0)
    (v : Ambient X) (h : tangentProjection x v ≠ 0) {w : Ambient Y}
    (q : w ∈ tangentSpace (perturbedMap f n b s x)) :
    ∃ z : S, differential (fun z => differential (perturbedMap f n b z) x v) s z = w := by
 obtain ⟨i, e⟩ := p.spansTangent _ q
 obtain ⟨z, g, r⟩ := d.prescribesDerivative x (tangentSpace_eq.2 (tangentProjection_tangentProjection _ _)) h ((b x*b x)⁻¹ • i)
 use z
 rw[p.turn v z g,←p.smoothPerturbation.differential_project v, r, smul_inv_smul₀ (mul_ne_zero t t), e]

end DifferentialTopology

end

end

end OAI
