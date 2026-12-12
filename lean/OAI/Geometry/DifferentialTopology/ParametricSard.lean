import Mathlib.MeasureTheory.Function.Jacobian
import OAI.Geometry.DifferentialTopology.LocalSmoothMaps

/-!
Parametric Sard estimates give negligible sets of exceptional parameters. Quadratic perturbations
prescribe first derivatives and separate points.
-/

/-! A filter of generic parameters. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {S : Type}
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
open MeasureTheory

/-- The filter of almost-everywhere statements for Haar measure. -/
def haarAE (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] :
    Filter S := by
 letI := borel S
 letI : BorelSpace S := ⟨rfl⟩
 exact ae (Measure.addHaar (G := S))

instance : CountableInterFilter (haarAE S) := by
 unfold haarAE
 let : MeasurableSpace S := borel S
 infer_instance

instance neBot_nhds_inf_haarAE (x : S) : (𝓝 x ⊓ haarAE S).NeBot := by
 let := borel S
 let : BorelSpace S := ⟨rfl⟩
 refine ⟨fun e => ?_⟩
 obtain ⟨U, u, V, v, h⟩ := mem_inf_iff.mp (show ∅∈𝓝 x ⊓ haarAE S from e.symm ▸ (mem_bot))
 obtain ⟨r, b, j⟩ := Metric.mem_nhds_iff.mp u
 have q : ball x r ⊆ Vᶜ := fun t m n => (by
    have : t ∈ U∩V := ⟨j m, n⟩;rwa[←h] at this)
 let μ := Measure.addHaar (G := S)
 have l : μ Vᶜ = 0 := mem_ae_iff.mp v
 exact lt_irrefl _ ((measure_ball_pos μ _ b).trans_le ((measure_mono q).trans l.le))

instance : (haarAE S).NeBot := neBot_of_le (inf_le_right (a := 𝓝 (0 : S)))

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]

lemma haarAE_local {p : S→X→Prop}
    (a : ∀z : S×X,
       ∃U∈𝓝 z, ∀ᶠs in haarAE S, ∀x, (s, x) ∈ U→p s x) :
    ∀ᶠs in haarAE S, ∀x, p s x := by
 choose U h k using a
 obtain ⟨r, m, w⟩ := TopologicalSpace.countable_cover_nhds h
 filter_upwards[(eventually_countable_ball m
    (p := fun s z _ => ∀x, (s, x) ∈ U z→p s x)).2 (fun z _ => k z)] with s d
 intro x
 have q : (s,x)∈⋃ z ∈ r, U z:=by rw [w];trivial
 obtain ⟨z, b, i⟩ := mem_iUnion₂.mp q
 exact d z b _ i

lemma haarAE_avoid (B : Set (S×X))
    (a : ∀z ∈ B, ∃U∈𝓝[B] z, ∀ᶠs in haarAE S, ∀x, (s, x) ∉ U) :
    ∀ᶠs in haarAE S, ∀x, (s, x) ∉ B := by
 classical
 let U(z) := if h : z ∈ B then (a z h).choose else ∅
 obtain ⟨r, v, m, w⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := B) (f := U)
    (fun z t => show U z∈𝓝[B] z by
       simpa [U, t] using (a z t).choose_spec.1)
 filter_upwards[(eventually_countable_ball m
    (p:=fun s z _=>∀x, (s,x)∉U z)).2 (fun z l=>by simpa[U,v l] using (a z (v l)).choose_spec.2)] with s d
 intro x c
 obtain ⟨z, b, i⟩ := mem_iUnion₂.mp (w c)
 exact d z b _ i

lemma clm_det_zero (h : S→L[ℝ] S) (q:¬Surjective ⇑h) : h.det = 0 :=
   LinearMap.det_eq_zero_iff_ker_ne_bot.2
     (fun e => q ((LinearMap.injective_iff_surjective).1 (LinearMap.ker_eq_bot.mp e)))

lemma haarAE_low (g : S→S) :
    ∀ᶠs in haarAE S, ∀x, g x = s→SmoothAt g x→SurjectiveDeriv g x := by
 let := borel S
 let : BorelSpace S := ⟨rfl⟩
 let A:={x:S| SmoothAt g x ∧ ¬SurjectiveDeriv g x}
 have h : ∀ᶠs in haarAE S, s ∉ g '' A := by
    have y (x : S) (p : x ∈ A) : HasFDerivWithinAt g (ambientDeriv g x) A x := by
       have m := p.1.hasFDerivAt_ambientMap;rw[ambientMap_euclidean] at m;exact m.hasFDerivWithinAt
    apply mem_ae_iff.mpr
    change Measure.addHaar ((g '' A)ᶜ)ᶜ = 0; rw[compl_compl]
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      _ y fun x d => clm_det_zero _ (fun z => d.2 (SurjectiveDeriv.iff_surjective.2 z))
 exact h.mono fun s p x e t => by_contra fun c => p ⟨_, ⟨t, c⟩, e⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma haarAE_euclideanRetract (g : E→S) (n : finrank ℝ E ≤ finrank ℝ S) :
    ∀ᶠs in haarAE S, ∀x, g x = s→SmoothAt g x→SurjectiveDeriv g x := by
 obtain ⟨M, c⟩ := finrank_le_iff_exists_linearMap.mp n
 obtain ⟨l, r⟩ := split_left M c
 filter_upwards[haarAE_low (g∘l)] with _ d
 intro x m a
 have b:SmoothAt g (l (M x)):=by rw [r]; exact a
 have h := d (M x) ((congrArg g (r x)).trans m)
                   ((SmoothAt.lin _ _).compWith b)
 apply SurjectiveDeriv.iff_surjective.2
 intro v
 obtain ⟨y, e⟩ := SurjectiveDeriv.iff_surjective.mp h v
 rw [d_comp (SmoothAt.lin _ _) b, r x] at e
 exact ⟨_, e⟩

end

end OAI.Geometry.DifferentialTopology

/-! Regular values of a family on its zero locus. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X S E F : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma SurjectiveDeriv.congr {Y : Type} [TopologicalSpace Y][SmoothRetract Y] {f g : X→Y} {x : X}
    (a : SurjectiveDeriv f x)(e : g=ᶠ[𝓝 x]f) : SurjectiveDeriv g x := by
 intro v m
 rw [ambientDeriv_congr e];rw[e.eq_of_nhds] at m;exact a v m

lemma SurjectiveDeriv.of_comp {Y Z : Type}[TopologicalSpace Y][SmoothRetract Y][TopologicalSpace
      Z][SmoothRetract Z]
    {f : X→Y}{g : Y→Z}{x : X}
    (h : SurjectiveDeriv (g∘f) x)(a : SmoothAt f x)(b : SmoothAt g (f x)) : SurjectiveDeriv g
      (f x) := by
 intro v m;obtain ⟨u, t⟩ := h v m
 rw[d_comp a b] at t;exact ⟨_, t⟩

lemma smoothInverseAt_swap {X Y : Type}[TopologicalSpace X][SmoothRetract X][TopologicalSpace
      Y][SmoothRetract Y]
    (u : X×Y) : SmoothInverseAt Prod.swap Prod.swap u := by
 refine ⟨⟨?_, ?_, Eventually.of_forall fun _ => rfl⟩, Eventually.of_forall fun _ => rfl⟩
 · exact (SmoothAt.snd _).mk (SmoothAt.fst _)
 exact (SmoothAt.snd _).mk (SmoothAt.fst _)

variable {f : S×X→F} {g : S×X→E} {h : F×E→S×X} {z : S×X}

lemma surjective_slice_of_chart (d : SmoothInverseAt (fun v => (f v, g v)) h z)
    (t : SurjectiveDeriv (fun v => (h (f z, v)).1) (g z)) :
    SurjectiveDeriv (fun u => f (z.1, u)) z.2 := by
 have e : h (f z, g z) = z := d.toSmoothLeftInverseAt.left_apply
 have a : SmoothAt f z := d.smoothAt.compWith (SmoothAt.fst _)
 let k : F×E→S := Prod.fst∘h
 have y : SmoothAt k (f z, g z) := d.smooth_inverse.compWith (SmoothAt.fst _)
 have r : SurjectiveDeriv (Prod.swap ∘ track k) (f z, g z) :=
   ((track_surjectiveDeriv y).2 t).comp y.track (smoothInverseAt_swap _).smoothAt (smoothInverseAt_swap _).regularAt.surjectiveDeriv
 have q : SurjectiveDeriv (track f∘h) (f z, g z) :=
   r.congr (d.right.mono fun _ i => Prod.ext rfl (congrArg Prod.fst i))
 have b : SurjectiveDeriv (track f) z := e ▸ q.of_comp d.smooth_inverse (e.symm ▸ a.track)
 exact (track_surjectiveDeriv a).1 b

lemma sard_patch (a : DifferentialTopology.RegularAt (fun v => (f v, g v)) z)
    (m : localDim z.2 ≤ finrank ℝ F) :
    ∃U∈𝓝 z, ∀ᶠs in haarAE S, ∀x, (s, x) ∈ U→f (s, x) = 0→SurjectiveDeriv (fun u => f (s, u)) x := by
 have d : finrank ℝ E ≤ finrank ℝ S := by
    have e := a.dim_eq
    simp only[localDim_split, localDim_low, Module.finrank_prod] at e
    omega
 obtain ⟨h, n⟩ := a.smoothInverseAt
 refine ⟨_, n.eventually, ?_⟩
 filter_upwards [haarAE_euclideanRetract (fun u => (h (0, u)).1) d] with s H x b q
 change SmoothInverseAt _ _ _ at b
 apply surjective_slice_of_chart b
 have a : SmoothAt (fun u => (h (u)).1) (f (s, x), g (s, x)) :=
   b.smooth_inverse.compWith (SmoothAt.fst _)
 have v := a.right
 have e := congrArg Prod.fst b.toSmoothLeftInverseAt.left_apply
 simp only at e
 rw [q] at *
 exact H _ e v

lemma parametric_sard (f : S×X→F) :
    ∀ᶠs in haarAE S, ∀x, localDim x ≤ finrank ℝ F → f (s, x) = 0→SmoothAt f (s, x)→SurjectiveDeriv f
      (s, x)→SurjectiveDeriv (fun u => f (s, u)) x := by
 let B := {p:S×X|localDim p.2 ≤ finrank ℝ F∧f p=0 ∧ SmoothAt f p ∧ SurjectiveDeriv f p∧ ¬ SurjectiveDeriv (fun u=>f (p.1,u)) p.2}
 have d := haarAE_avoid B (by
    rintro z ⟨n, l, c, r, u⟩
    obtain ⟨g, t⟩ := r.exists_kernel_chart c
    obtain ⟨U, v, a⟩ := sard_patch t n
    refine ⟨B∩U, inter_mem_nhdsWithin _ v, a.mono ?_⟩
    rintro s P x ⟨⟨_, q, _, _, e⟩, w⟩
    exact e (P _ w q))
 exact d.mono fun _ p x n l c r => by_contra fun h => p _ ⟨n, l, c, r, h⟩

lemma parametric_sard_avoid (f : S×X→F) :
    ∀ᶠs in haarAE S, ∀x, localDim x < finrank ℝ F→SmoothAt f (s, x)→SurjectiveDeriv f (s, x)→f
      (s, x) ≠ 0 := by
 filter_upwards [parametric_sard f] with _ a x m c h e
 have b := (a _ m.le e c h).localDim_le c.right
 rw[localDim_low] at b
 exact m.not_ge b

end

end OAI.Geometry.DifferentialTopology

/-! Evaluate a quadratic perturbation. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X E S : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

lemma exists_dual_apply_one {v : E} (e : v ≠ 0) :
    ∃l : E→L[ℝ]ℝ, l v = 1 := by
 obtain ⟨l, h⟩ := split_left ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight v)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 (fun _ i => (smul_eq_zero.1 i).resolve_right e)))
 exact ⟨l, (congrArg l (one_smul ℝ v).symm).trans (h 1)⟩

structure JetPerturbation (n : X→S→L[ℝ] E) : Prop where
 smoothAt (x : X) : SmoothAt n x
 separates (x y z : X)(w : E) :
    ∃r : S, n x r = w ∧ (x ≠ y→n y r = 0) ∧ (x ≠ z→n z r = 0)
 prescribes_deriv (x : X){v : Ambient X}(h : v ∈ Tangent x)(i : v ≠ 0)(w : E) :
    ∃r : S, n x r = 0 ∧ ambientDeriv n x v r = w

@[reducible] private def instTopologyOfNormedGroup (G : Type)[NormedAddCommGroup G] :
    TopologicalSpace G :=
  inferInstance
attribute [local instance high] instTopologyOfNormedGroup

@[reducible] private def instAddCommMonoidOfNormedGroup (G : Type)[NormedAddCommGroup G] :
    AddCommMonoid G :=
  inferInstance
attribute [local instance high] instAddCommMonoidOfNormedGroup
@[reducible] private def instModuleOfNormedSpace (G : Type)[NormedAddCommGroup G][NormedSpace ℝ G] :
    Module ℝ G :=
  inferInstance
attribute [local instance high] instModuleOfNormedSpace

abbrev AffineAmbient (X : Type)[TopologicalSpace X][SmoothRetract X] := ℝ×Ambient X

abbrev QuadraticFamily (X E : Type)[TopologicalSpace X][SmoothRetract X]
 [NormedAddCommGroup E][NormedSpace ℝ E] :=
 AffineAmbient X→L[ℝ]AffineAmbient X→L[ℝ]E

def quadraticEvaluation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : X) : QuadraticFamily X E →L[ℝ] E :=
 (ContinuousLinearMap.apply ℝ E (1, embed x)).comp (ContinuousLinearMap.apply ℝ _ (1, embed x))

lemma affine_x (x y : X) :
    ∃l : AffineAmbient X→L[ℝ] ℝ, l (1, embed x) = 1 ∧ (x ≠ y→l (1, embed y) = 0) := by
 by_cases e : x = y
 · exact ⟨ContinuousLinearMap.fst ℝ _ _, rfl, fun q => (q e).elim⟩
 obtain ⟨j, k⟩ := exists_dual_apply_one (sub_ne_zero.mpr (SmoothRetract.isEmbedding.injective.ne e))
 let L := j.comp (ContinuousLinearMap.snd ℝ ℝ (Ambient X) -
                   (ContinuousLinearMap.fst ℝ _ _).smulRight (embed y))
 refine ⟨L, ?_, fun _ => ?_⟩
 all_goals simp [L, ←map_sub]
 exact k

private lemma smoothAt_quadraticEvaluation
    (x : X) : SmoothAt (quadraticEvaluation E) x := by
 unfold quadraticEvaluation;fun_prop

lemma exists_separating_affine (x : X) {u : Ambient X} (v : u ≠ 0) :
    ∃l : AffineAmbient X→L[ℝ]ℝ, l (1, embed x) = 0 ∧ l (0, u) = 1 := by
 obtain ⟨L, e⟩ := exists_dual_apply_one v
 exact ⟨L.comp (ContinuousLinearMap.snd ℝ _ _ -
            (ContinuousLinearMap.fst ℝ _ _).smulRight (embed x)),
            by simp,by simp[e]⟩

omit [FiniteDimensional ℝ E] in
lemma exists_separating_quadratic (x y z : X) (w : E) :
    ∃r : QuadraticFamily X E, quadraticEvaluation E x r = w ∧ (x ≠ y→quadraticEvaluation E y r =
        0) ∧ (x ≠ z→quadraticEvaluation E z r = 0) := by
 obtain ⟨l, d, k⟩ := affine_x x y
 obtain ⟨m, e, h⟩ := affine_x x z
 refine ⟨l.smulRight (m.smulRight w), ?_, fun o => ?_, fun o => ?_⟩
 · simp [quadraticEvaluation, d, e]
 · simp [quadraticEvaluation, k o]
 · simp [quadraticEvaluation, h o]

lemma quadraticEvaluation_jetPerturbation : JetPerturbation (quadraticEvaluation E (X := X)) := by
 refine ⟨smoothAt_quadraticEvaluation, exists_separating_quadratic, ?_⟩
 intro x v h p w
 obtain ⟨l, a, b⟩ := exists_separating_affine x p
 let r : QuadraticFamily X E := l.smulRight ((ContinuousLinearMap.fst ℝ _ _).smulRight w)
 use r
 have d (y:X):quadraticEvaluation E y r=l (1,embed y) • w:=by simp [quadraticEvaluation,r]
 refine ⟨by simp[d, a], ?_⟩
 have e :=
   d_clm (p := quadraticEvaluation E (X := X)) (q := fun _ => r) (smoothAt_quadraticEvaluation x)
     (SmoothAt.away x r) v
 rw[show (fun z => quadraticEvaluation E z r) = (fun z => l (1, embed z) • w) from funext d,
     d_const] at e
 simp [ambientDerivProc, b, tangent_eq.1 h] at e
 exact e.symm

/-- Choose a finite-dimensional family that separates points and prescribes derivatives. -/
lemma exists_jetPerturbation (X : Type)[TopologicalSpace X][SmoothRetract X]
 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃(S : Type)(_n : NormedAddCommGroup S)(_r : NormedSpace ℝ S)(_h : FiniteDimensional ℝ S),
      ∃n : X→S→L[ℝ] E, JetPerturbation n := ⟨QuadraticFamily X E, inferInstance, inferInstance,
          inferInstance, _, quadraticEvaluation_jetPerturbation⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

variable (f : X→Y) (n : X→S→L[ℝ] Ambient Y) (b : X→ℝ)

def ambientPerturbation (w : S×X) := embed (f w.2) + (b w.2*b w.2) • n w.2 w.1

def perturbFamily (w : S×X) : Y := retract (h := ⟨f w.2⟩) (ambientPerturbation f n b w)

def perturb (s : S) (x : X) : Y := perturbFamily f n b (s, x)

section
omit [TopologicalSpace X] [SmoothRetract X] [FiniteDimensional ℝ S]
@[simp] lemma ambientPerturbation_zero (x : X) :
    ambientPerturbation f n b (0, x) = embed (f x) := by
  simp[ambientPerturbation]

@[simp] lemma perturbFamily_zero (x : X) : perturbFamily f n b (0, x) = f x := by
  simp [perturbFamily]

lemma waves (s : S) (x : X) : perturbFamily f n b (s, x) = perturb f n b s x := rfl

end

structure RegularPerturbationAt (s : S) (x : X) : Prop where
 smooth_map : SmoothAt f x
 smooth_family : SmoothAt n x
 smooth_cutoff : SmoothAt b x
 smooth_retract : SmoothAt (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x))
 surjectiveDeriv : SurjectiveDeriv (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x))

variable {f n b} {s : S} {x : X} {K : Set X}

section
omit [TopologicalSpace X] [SmoothRetract X] [FiniteDimensional ℝ S]
@[simp] lemma ambientPerturbation_of_zero (f : X→Y) (n : X→S→L[ℝ] Ambient Y) (s : S) (h : b x = 0) :
    ambientPerturbation f n b (s,x)=embed (f x):=by simp [ambientPerturbation,h]

lemma perturb_of_zero (f : X→Y) (n : X→S→L[ℝ] Ambient Y) (s : S) (h : b x = 0) :
    perturb f n b s x=f x:=by simp [perturb,perturbFamily,h]

end

lemma ambientPerturbation_smoothAt (s : S) (a : SmoothAt f x) (h : SmoothAt n x)
    (w : SmoothAt b x) :
    SmoothAt (ambientPerturbation f n b) (s, x) := by
 unfold ambientPerturbation; fun_prop

lemma RegularPerturbationAt.smooth_ambientPerturbation (p : RegularPerturbationAt f n b s x) :
    SmoothAt (ambientPerturbation f n b) (s, x) :=
 ambientPerturbation_smoothAt s p.smooth_map p.smooth_family p.smooth_cutoff

lemma RegularPerturbationAt.smoothAt (p : RegularPerturbationAt f n b s x) :
    SmoothAt (perturbFamily f n b) (s, x) :=
  p.smooth_ambientPerturbation.compWith p.smooth_retract

lemma RegularPerturbationAt.smooth_slice (p : RegularPerturbationAt f n b s x) :
    SmoothAt (perturb f n b s) x :=
  p.smoothAt.right

lemma RegularPerturbationAt.eventually (p : RegularPerturbationAt f n b s x) :
    ∀ᶠw in 𝓝 (s, x), RegularPerturbationAt f n b w.1 w.2 := by
 have t := continuousAt_snd (p := (s, x))
 filter_upwards[t.eventually p.smooth_map.eventually, t.eventually p.smooth_family.eventually,
     t.eventually p.smooth_cutoff.eventually,
    p.smooth_ambientPerturbation.cont.eventually p.smooth_retract.eventually, p.smooth_ambientPerturbation.cont.eventually (p.surjectiveDeriv.eventually p.smooth_retract)]
    using fun _ a h w m n => ⟨a, h, w, m, n⟩

lemma surjectiveDeriv_retract [Nonempty X] (x : X) : SurjectiveDeriv (retract (X := X)) (embed x) :=
 (show SmoothLeftInverseAt _ _ x from ⟨SmoothAt.embed x, SmoothAt.retract x,
       Eventually.of_forall (@SmoothRetract.retract_embed X _ _)⟩).surjectiveDeriv

lemma regularPerturbationAt_zero (a : SmoothAt f x) (h : SmoothAt n x) (w : SmoothAt b x) :
    RegularPerturbationAt f n b 0 x := by
 have : Nonempty Y := ⟨f x⟩; refine ⟨a, h, w, ?_, ?_⟩
 all_goals rw [ambientPerturbation_zero]
 · exact SmoothAt.retract _
 · exact surjectiveDeriv_retract _

lemma RegularPerturbationAt.deriv_eq_of_cutoff_zero (p : RegularPerturbationAt f n b s x)
    (z : b x = 0) :
    ambientDeriv (perturb f n b s) x = ambientDeriv f x := by
 have : Nonempty Y := ⟨f x⟩
 refine ContinuousLinearMap.ext fun v => ?_
 rw [show perturb f n b s = retract ∘ (fun u => ambientPerturbation f n b (s, u)) from rfl,
    d_comp p.smooth_ambientPerturbation.right p.smooth_retract, ambientPerturbation_of_zero _ _ _ z, d_retract]
 have i := p.smooth_map
 have h := p.smooth_family
 have g := p.smooth_cutoff
 simp [ambientDerivProc, ambientPerturbation, z, deriv_embed_apply, i.tangentProj_deriv]

lemma RegularPerturbationAt.paramDeriv_eq (p : RegularPerturbationAt f n b s x) (d : S) :
    ambientDeriv (fun t => perturb f n b t x) s d =
    ambientDeriv (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x))
      ((b x*b x) • n x d) := by
 have : Nonempty Y := ⟨f x⟩
 rw [show (fun t => perturb f n b t x) = retract ∘ (fun t => ambientPerturbation f n b
       (t, x)) from rfl,
    d_comp p.smooth_ambientPerturbation.left p.smooth_retract]
 congr
 simp [ambientDerivProc, ambientPerturbation]

lemma RegularPerturbationAt.prescribes_value (p : RegularPerturbationAt f n b s x)
    (a : JetPerturbation n)(e : b x ≠ 0)
    {w}(h : w ∈ Tangent (perturb f n b s x))(y z : X) :
    ∃d : S,
        ambientDeriv (fun t => perturb f n b t x) s d = w ∧
        (x ≠ y→n y d = 0) ∧ (x ≠ z→n z d = 0) := by
 obtain ⟨v, r⟩ := p.surjectiveDeriv _ h
 obtain ⟨d, c, l, m⟩ := a.separates x y z ((b x*b x)⁻¹ • v)
 exact ⟨d, p.paramDeriv_eq d |>.trans (by rw [c, smul_inv_smul₀ (mul_ne_zero e e), r]), l, m⟩

lemma RegularPerturbationAt.surjective_paramDeriv (p : RegularPerturbationAt f n b s x)
    (a : JetPerturbation n) (e : b x ≠ 0) :
    SurjectiveDeriv (fun t => perturb f n b t x) s :=
 fun _ h => let ⟨d, r, _⟩ := p.prescribes_value a e h x x; ⟨d, r⟩

lemma RegularPerturbationAt.paramDeriv_eq_zero (p : RegularPerturbationAt f n b s x) {d : S}
    (m : n x d = 0) :
    ambientDeriv (fun t=>perturb f n b t x) s d=0:=by rw[p.paramDeriv_eq,m,smul_zero,map_zero]

lemma perturb_closeness (c : ∀x ∈ K, SmoothAt f x) (d : JetPerturbation n)
    (w : ∀x ∈ K, SmoothAt b x) :
    Tendsto (perturb f n b) (𝓝 0) (compactOpenNhds K f) := by
 apply tendsto_compactOpenNhds
 intro x m
 let a := regularPerturbationAt_zero (c x m) (d.smoothAt x) (w x m)
 exact (perturbFamily_zero f n b x ▸ a.smoothAt.cont.tendsto.mono_left
    ((Filter.prod_mono le_rfl nhdsWithin_le_nhds).trans (nhds_prod_eq.symm.le)))

lemma RegularPerturbationAt.smoothAt_perturb_deriv (p : RegularPerturbationAt f n b s x) :
    SmoothAt (fun v : S×X => ambientDeriv (perturb f n b v.1) v.2) (s, x) :=
 p.smoothAt.d_right_smoothAt

lemma RegularPerturbationAt.mixedDeriv_eq (p : RegularPerturbationAt f n b s x)
    (v : Ambient X)(d : S)(h : n x d = 0) :
    ambientDeriv (fun t => ambientDeriv (perturb f n b t) x v) s d =
      ambientDeriv (retract (X := Y) (h := ⟨f x⟩)) (ambientPerturbation f n b (s, x))
        ((b x*b x) • ambientDeriv n x v d) := by
 have : Nonempty Y := ⟨f x⟩
 let B := fun x => b x*b x
 have c := p.smooth_cutoff
 have q := p.smooth_map
 have u := p.smooth_family
 have a : SmoothAt B x := c.mul c
 let H := ambientDeriv (retract (X := Y)) (ambientPerturbation f n b (s, x))
 let l : ℝ→S := fun r => s+r • d
 have e:l 0=s:=by simp [l]
 have m:∀r,ambientPerturbation f n b (l r,x)=ambientPerturbation f n b (s,x):=by intro;simp[ambientPerturbation,l,h]
 let F := fun t : S => ambientDeriv (perturb f n b t) x v
 have t: SmoothAt F (l 0):=by rw[e]; exact p.smoothAt_perturb_deriv.left.clm (SmoothAt.away _ _)
 have y(r : ℝ) : F (l r) = H
      (ambientDeriv f x v+ (B x • ambientDeriv n x v (l r) + ambientDeriv B x v • n x s)) := by
    have z: SmoothAt (retract (X:=Y)) (ambientPerturbation f n b (l r,x)):=by rw[m];exact p.smooth_retract
    show ambientDeriv (retract ∘ (fun w => ambientPerturbation f n b (l r, w))) x v = _
    rw[d_comp (ambientPerturbation_smoothAt (l r) q u c).right z, m]
    congr
    simp [ambientDerivProc, ambientPerturbation, B, deriv_embed_apply, l, h];exact add_right_comm ..
 have A:SmoothAt l 0:=by unfold l;fun_prop
 have d0 := d_comp A t 1
 have d1: ambientDeriv l 0 1=d:=by simp [l,ambientDerivProc,tangentProj_euclidean]
 rw[e, d1] at d0
 rw[←d0, show (F∘l) = _ from funext y]
 simp only [ambientDerivProc, d1]
 simp
 rfl

lemma RegularPerturbationAt.prescribes_deriv (p : RegularPerturbationAt f n b s x)
    (d : JetPerturbation n)(t : b x ≠ 0)
    (v : Ambient X)(h : tangentProj x v ≠ 0){w : Ambient Y}
    (q : w ∈ Tangent (perturb f n b s x)) :
    ∃z : S, ambientDeriv (fun z => ambientDeriv (perturb f n b z) x v) s z = w := by
 obtain ⟨i, e⟩ := p.surjectiveDeriv _ q
 obtain ⟨z, g, r⟩ :=
   d.prescribes_deriv x (tangent_eq.2 (tangentProj_tangentProj _ _)) h ((b x*b x)⁻¹•i)
 use z
 rw[p.mixedDeriv_eq v z g, ←p.smooth_family.deriv_tangentProj v, r,
     smul_inv_smul₀ (mul_ne_zero t t), e]

end

end OAI.Geometry.DifferentialTopology
