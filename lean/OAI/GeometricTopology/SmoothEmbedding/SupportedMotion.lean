module

public import OAI.GeometricTopology.SmoothEmbedding.LocalRegularity

namespace OAI

@[expose] public section

namespace GeometricTopology.SmoothEmbedding
open Set Function Filter Metric Topology TopologicalSpace
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E}

structure SmoothHomeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  homeomorph : E ≃ₜ E
  regularAt (x) : RegularAt (⇑homeomorph) x

namespace SmoothHomeomorph
instance : CoeFun (SmoothHomeomorph E) (fun _ => E → E) := ⟨fun f => f.homeomorph⟩

variable (a b : SmoothHomeomorph E)

lemma regularEmbedding (U : Set E) : RegularEmbedding (⇑a) U :=
    ⟨fun x _ => a.regularAt x, a.homeomorph.injective.injOn⟩
@[fun_prop]
lemma cont {n : WithTop ℕ∞} (u : n ≤ ∞) : ContDiff ℝ n (⇑a) :=
    (SmoothNear.contDiff (fun x => (a.regularAt x).smoothNear)).of_le u

def identity : SmoothHomeomorph E := ⟨.refl _, fun _ => RegularAt.id⟩
def compose : SmoothHomeomorph E :=
    ⟨a.homeomorph.trans b.homeomorph, fun x => (a.regularAt x).comp (b.regularAt _)⟩

/-- Actual compact support inside U (not just a bound on displacement). -/
def SupportedIn (U : Set E) : Prop := ∃ K ⊆ U, IsCompact K ∧ ∀ x, x ∉ K → a x = x
lemma SupportedIn.apply_of_notMem (t : a.SupportedIn U) {x} (d : x ∉ U) : a x = x := by
 obtain ⟨k, b, _, p⟩ := t; exact p _ (fun x => d (b x))
variable {a b}
lemma SupportedIn.mono (t : a.SupportedIn U) (d : U ⊆ V) : a.SupportedIn V := by
 obtain ⟨k, w, x⟩ := t; exact ⟨k, w.trans d, x⟩
lemma SupportedIn.mem_iff (t : a.SupportedIn U) (x : E) : a x ∈ U ↔ x ∈ U := by
 constructor
 · intro v; by_contra h; exact h (by rwa [t.apply_of_notMem a h] at v)
 intro h; by_contra v; rw [show a x = x from a.homeomorph.injective (t.apply_of_notMem a v)] at v; exact v h
lemma SupportedIn.compose (x : a.SupportedIn U) (y : b.SupportedIn U) :
    (a.compose b).SupportedIn U := by
 obtain ⟨l, d, h, c⟩ := x; obtain ⟨k, m, v, w⟩ := y
 refine ⟨_, union_subset d m, h.union v, fun z q =>?_⟩
 change b (a z) = _
 rw [c z (mt Or.inl q), w z (mt Or.inr q)]
lemma supported_identity : identity.SupportedIn U :=
    ⟨∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩
variable [CompleteSpace E]
def inverse (a : SmoothHomeomorph E) : SmoothHomeomorph E := ⟨a.homeomorph.symm, fun x =>
 RegularAt.inverse (e := a.homeomorph.toOpenPartialHomeomorph) (fun x _ => a.regularAt x) (mem_univ x)⟩
lemma SupportedIn.inverse (t : a.SupportedIn U) : a.inverse.SupportedIn U := by
 obtain ⟨k, u, v, w⟩ := t; exact ⟨k, u, v, fun x t => a.homeomorph.symm_apply_eq.mpr (w x t).symm⟩
lemma of_gluing (v : E → E) (d : Continuous v) (b : Bijective v) (h : ∀ x, RegularAt v x) :
    ∃ p : SmoothHomeomorph E, ⇑p = v := by
 let e := Equiv.ofBijective v b
 have g := isOpenMap_iff_nhds_le.mpr (fun x => (h x).map_nhds.ge)
 exact ⟨⟨e.toHomeomorphOfContinuousOpen d g, h⟩, rfl⟩

/-- Small ambient pushes specified by *any* smooth vector field displacement of sufficiently small constant. -/
theorem from_lip [Nontrivial E] {V : E → E} (v : ContDiff ℝ ∞ V)
    {K : ℝ≥0} (w : LipschitzWith K V) (k : K<1) : ∃ a : SmoothHomeomorph E, ∀ x, a x=x+V x := by
 let A := ContinuousLinearEquiv.refl ℝ E
 let f (x : E) := x+V x
 have F : ApproximatesLinearOn f (A : E →L[ℝ] E) univ K := w.lipschitzOnWith |> fun t =>
   LipschitzOnWith.approximatesLinearOn (show LipschitzOnWith K (f-⇑(A:E→L[ℝ] E)) univ from
    (show f-⇑(A:E→L[ℝ] E)=V by ext; simp [f,A]).symm ▸ t)
 have x : K < ‖(A.symm:E→L[ℝ] E)‖₊⁻¹ := by
   change K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹; simpa using k
 let L := F.toHomeomorph _ (Or.inr x)
 have W : ⇑L = f := rfl
 refine ⟨⟨L,?_⟩, fun x => ?_⟩
 rotate_left; · exact congrFun W x
 intro x; rw [W]; unfold f; constructor
 · exact SmoothNear.of (contDiff_id.add v)
 let q := fderiv ℝ V x
 have u : ‖q‖<1 := lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ w) k
 let X := Units.add (1 : (E →L[ℝ] E)ˣ) q (by simpa using u)
 exact ⟨ContinuousLinearEquiv.ofUnit X, (hasFDerivAt_id x).add ((v.differentiable (by simp)).differentiableAt.hasFDerivAt)⟩

/-- Compile foreach small positive OR negative real amount. -/
theorem exists_small_perturbation [Nontrivial E] {V : E → E} (v : ContDiff ℝ ∞ V)
    (s : HasCompactSupport V) (u : tsupport V ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∃ b : SmoothHomeomorph E, b.SupportedIn U ∧ ∀ x, b x = x+t • V x := by
 obtain ⟨k, w⟩ := ContDiff.lipschitzWith_of_hasCompactSupport s v (by simp)
 have e : ∀ᶠ t:ℝ in 𝓝 0, ‖t‖₊*k<1 :=
   (continuous_nnnorm.mul_const k).continuousAt.eventually_lt continuousAt_const (by simp)
 filter_upwards [e] with t e
 obtain ⟨b, v⟩ := from_lip (E := E) (show ContDiff ℝ ∞ (fun x => t • V x) from contDiff_const.smul v)
   ((lipschitzWith_smul t).comp w) e
 exact ⟨b, ⟨_, u, s, fun x d => by rw [v, image_eq_zero_of_notMem_tsupport d]; simp⟩, v⟩
end SmoothHomeomorph
end
end GeometricTopology.SmoothEmbedding

end

end OAI
