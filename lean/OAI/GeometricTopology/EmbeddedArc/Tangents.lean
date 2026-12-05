module

public import OAI.GeometricTopology.SmoothEmbedding.ExceptionalSets
public import OAI.GeometricTopology.EmbeddedArc.SmoothArc

/-! Small perturbations of a family of arcs avoid an exceptional set, singular derivatives and double points. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding Module
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev parameterPlane := ℝ × ℝ
def weightedParameter (a : parameterPlane → ℝ) (x : parameterPlane) := a x * x.2
def perturb (f : parameterPlane → E) (a : parameterPlane → ℝ) (r : E × E)
    (x : parameterPlane) := f x+(a x • r.1+weightedParameter a x • r.2)

namespace ArcPerturbation
variable {f : parameterPlane → E} {a : parameterPlane → ℝ} (h : ContDiff ℝ ∞ f) (u : ContDiff ℝ ∞ a) (n : 3< finrank ℝ E)

include h u
omit [FiniteDimensional ℝ E] in
lemma smooth_perturb (r : E × E) : ContDiff ℝ ∞ (perturb f a r) :=
    h.add ((u.smul contDiff_const).add ((u.mul contDiff_snd).smul contDiff_const))
omit [FiniteDimensional ℝ E] in
lemma smooth_family : ContDiff ℝ ∞ (uncurry (perturb f a)) :=
 (h.comp contDiff_snd).add (((u.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add
     (((u.mul contDiff_snd).comp contDiff_snd).smul (contDiff_snd.comp contDiff_fst)))

def sliceDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : parameterPlane → E) (x : parameterPlane) :=
 deriv (curry f x.1) x.2
omit u [FiniteDimensional ℝ E] in
theorem smooth_sliceDerivative : ContDiff ℝ ∞ (sliceDerivative f) :=
  (show ContDiff ℝ ∞ (fun x : parameterPlane => fderiv ℝ (curry f x.1) x.2 1) from
    ContDiff.fderiv_apply (f := fun x : parameterPlane => curry f x.1) (h.comp (f := fun x : parameterPlane × ℝ => (x.1.1, x.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd contDiff_const (by simp))
omit u [FiniteDimensional ℝ E] in
theorem hasDerivAt_slice (x : parameterPlane) : HasDerivAt (curry f x.1) (sliceDerivative f x) x.2 :=
 ((h.comp (f := fun y => (x.1, y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt.hasDerivAt
omit [FiniteDimensional ℝ E] in
theorem derivative_perturb r x : sliceDerivative
    (perturb f a r) x = sliceDerivative f x+(sliceDerivative a x • r.1+sliceDerivative (weightedParameter a) x • r.2) :=
 ((hasDerivAt_slice h x).add (((hasDerivAt_slice u x).smul_const r.1).add ((hasDerivAt_slice (f := weightedParameter a) (u.mul contDiff_snd) x).smul_const r.2))).deriv
include n
theorem thin_singular_parameters : HasLowerHausdorffDimension
    {r| ∃ x ∈ support a, deriv (curry (perturb f a r) x.1) x.2 = 0} := by
 refine HasLowerHausdorffDimension.mono (exceptionalPairs (f := fun x =>-sliceDerivative f x) (U := support a) (a := sliceDerivative a) (b := sliceDerivative (weightedParameter a))
    (fun _ _ => ((smooth_sliceDerivative h).neg.of_le (by simp)).contDiffAt) (fun _ _ => ((smooth_sliceDerivative u).of_le (by simp)).contDiffAt)
    (fun _ _ => ((smooth_sliceDerivative (f := weightedParameter a) (u.mul contDiff_snd)).of_le (by simp)).contDiffAt) (fun x w => ?_) ?_) ?_
 · by_cases v : sliceDerivative a x = 0
   · apply Or.inr; rw [(show sliceDerivative (weightedParameter a) x = _ from ((hasDerivAt_slice u x).mul (hasDerivAt_id x.2)).deriv), v]
     simpa using (show a x ≠ 0 from w)
   exact Or.inl v
 · simp [parameterPlane]; omega
 intro r h'; obtain ⟨x, v, e⟩ := h'; refine ⟨x, v, neg_eq_iff_add_eq_zero.mpr ?_⟩
 exact derivative_perturb h u r x ▸ e

abbrev exceptionalParameters (a : parameterPlane × ℝ) := (a.1.1, a.2)

theorem thin_double_points : HasLowerHausdorffDimension
    {r | ∃ x ∈ support a,∃ y : ℝ, y ≠ x.2 ∧ perturb f a r x = perturb f a r (x.1, y)} := by
 let W := {x : parameterPlane × ℝ| x.1 ∈ support a ∧ x.2 ≠ x.1.2}
 let g : ContDiff ℝ 1 exceptionalParameters := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
 have Δ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : parameterPlane → E) (u : ContDiff ℝ ∞ b) (x : parameterPlane × ℝ) :
       ContDiffAt ℝ 1 (fun x : parameterPlane×ℝ => b x.1-b (exceptionalParameters x)) x :=
    (((u.of_le (by simp)).comp contDiff_fst).sub ((u.of_le (by simp)).comp g)).contDiffAt
 have ΔR (b : parameterPlane → ℝ) (u : ContDiff ℝ ∞ b) (x : parameterPlane × ℝ) :
       ContDiffAt ℝ 1 (fun x : parameterPlane×ℝ => b x.1-b (exceptionalParameters x)) x :=
    (((u.of_le (by simp)).comp contDiff_fst).sub ((u.of_le (by simp)).comp g)).contDiffAt

 refine HasLowerHausdorffDimension.mono (exceptionalPairs (U := W) (fun x _ => (Δ f h x).neg) (fun x _ => ΔR a u x) (fun x _ => ΔR (weightedParameter a) (u.mul contDiff_snd) x) (fun x v => ?_) ?_) (fun r w =>?_)
 · rcases ne_or_eq (a x.1) (a (exceptionalParameters x)) with i|i; exact Or.inl (sub_ne_zero.mpr i)
   apply Or.inr; refine sub_ne_zero.mpr ?_; unfold weightedParameter; rw [← i]; exact fun h => v.2 (mul_left_cancel₀ (show a x.1 ≠ 0 from v.1) h.symm)
 · simpa [parameterPlane, show 1+1+1 = 3 from rfl] using n
 obtain ⟨x, v, y, w, h⟩ := w
 refine ⟨(x, y), ⟨v, w⟩,?_⟩; replace h : f x+ _ = _ := h
 dsimp [exceptionalParameters]; rw [sub_smul, sub_smul]; grind [perturb]

theorem thin_intersections (K : Set E) (k : CurveUnion E K) : HasLowerHausdorffDimension
    {r|∃ x ∈ support a, perturb f a r x ∈ K} := by
 induction k with
 | none =>
   have x : 0 < finrank ℝ (E×E) := by simp; omega
   refine HasLowerHausdorffDimension.mono (U := {r|_}) (V := (∅: Set (E × E))) (by rw [HasLowerHausdorffDimension, dimH_empty]; exact Nat.cast_pos.mpr x) (by simp)
 | one z y k c =>
   refine HasLowerHausdorffDimension.mono (exceptionalPairs (a := fun x : parameterPlane × ℝ => a x.1) (b := fun x : parameterPlane × ℝ => weightedParameter a x.1)
     (U := support a ×ˢ y) (f := fun x => z x.2-f x.1)
     (fun x v => (((c _ v.2).contDiffAt.of_le (by simp)).comp x contDiffAt_snd).sub ((h.of_le (by simp)).contDiffAt.comp x contDiffAt_fst))
     (fun x _ => (u.of_le (by simp)).contDiffAt.comp x contDiffAt_fst)
     (fun x _ => ((u.mul contDiff_snd).of_le (by simp)).contDiffAt.comp x contDiffAt_fst)
     (fun x v => Or.inl v.1) (by simpa [parameterPlane, show 1+1+1 = 3 from rfl] using n)) (fun r w =>?_)
   obtain ⟨x, v, i, k, e⟩ := w; refine ⟨(x, i), ⟨v, k⟩, sub_eq_iff_eq_add.mpr ?_⟩; rw [e, perturb, add_comm]
 | join p q H W => exact (H.union W).mono fun r ⟨x, p, q⟩ => q.elim (fun a => Or.inl ⟨x, p, a⟩) (fun a => Or.inr ⟨x, p, a⟩)

theorem exists_regular_injective_perturbation (K : Set E) (k : CurveUnion E K) {N : Set (E × E)}
    (d : N ∈ 𝓝 0) :
    ∃ r ∈ N, ∀ x ∈ support a, perturb f a r x ∉ K ∧ deriv (curry (perturb f a r) x.1) x.2 ≠ 0 ∧
       ∀ y, perturb f a r x = perturb f a r (x.1, y) → x.2 = y := by
 have A := (((thin_intersections h u n K k).union (thin_singular_parameters h u n)).union (thin_double_points h u n)).dense
 obtain ⟨x, N, H⟩ := mem_closure_iff_nhds.mp (A 0) N d
 exact ⟨x, N, fun y q => ⟨fun p => H (Or.inl (Or.inl ⟨y, q, p⟩)), fun p => H (Or.inl (Or.inr ⟨y, q, p⟩)), fun z p =>
     Classical.byContradiction (fun t => H (Or.inr ⟨y, q, z, Ne.symm t, p⟩))⟩⟩

/- At the quiet points of a *squared* amplitude. -/
omit h n in
lemma deriv_sq_at_zero (x : parameterPlane) (v : x ∉ support a) : deriv
    (fun y => (a (x.1, y))^2) x.2 = 0 := by
 rw [show deriv (fun y => a (x.1, y)^2) _ = _ from ((hasDerivAt_slice u x).pow 2).deriv]; simp [Function.curry, notMem_support.mp v]

omit n [FiniteDimensional ℝ E] in
lemma perturbation_eq_of_zero (x : parameterPlane) (v : x ∉ support a) (r : E × E) :
    perturb f (fun x => a x^2) r x = f x ∧ deriv (curry (perturb f (fun x => a x^2) r) x.1) x.2 = deriv (curry f x.1) x.2 := by
 refine ⟨by simp [perturb, weightedParameter, notMem_support.mp v],?_⟩
 let g (x : parameterPlane) := a x^2
 change sliceDerivative (perturb f g r) x = _; rw [derivative_perturb h (u.pow 2), (show sliceDerivative (weightedParameter g) x = _ from
    ((hasDerivAt_slice (f := g) (u.pow _) x).mul (hasDerivAt_id x.2)).deriv), (show sliceDerivative g x = 0 from deriv_sq_at_zero u x v)]
 simp [g, notMem_support.mp v, sliceDerivative]

end ArcPerturbation
end
end GeometricTopology.EmbeddedArc

end

end OAI
