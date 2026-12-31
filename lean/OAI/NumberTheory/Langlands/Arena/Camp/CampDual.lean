module

public import OAI.NumberTheory.Langlands.Arena.Camp
import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.BoundAverage
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Pairing with coefficients on compact invariant spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena.Camp

open PTensor HeckeLFunctions RAct
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {A : Arena} {Γ : Type} [Group Γ] {j : JHom A} {tr : A →L[ℂ] ℂ} (c : Camp A Γ j tr)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (r : RAct Γ E)

variable [FiniteDimensional ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (s : RAct Γ F) {n : ℤ} {a : A}

/-- One side of duality: injectivity, and surjectivity of the adjoint in the perfect case. -/
def Side (p : E ⊗π[ℂ] A →L[ℂ] F ⊗π[ℂ] A →L[ℂ] ℂ) (n : ℤ) :=
  ∀ d,
  (∀ x ∈ c.part r d, x ≠ 0 → ∃ y ∈ c.part s (2*n-d), p x y ≠ 0) ∧
  (A.Perfect tr n → ∀ f : c.part r d →L[ℂ] ℂ,
    ∃ y ∈ c.part s (2*n-d), ∀ x : c.part r d, p x y = f x)

private lemma averageAux (ht : ∀ y, Tight (fun g => r g y))
    (d : ℤ) {y} (hy : (A.gr.twist E).Homog d y) :
    ∃ z ∈ c.part r d, ∀ f : E ⊗π[ℂ] A →L[ℂ] ℂ,
      (∀ g x, f (r.tensor c.core g x) = f x) → f z = f y := by
  let := FiniteDimensional.complete ℂ E
  have tight x : Tight (fun g => r.tensor c.core g x) := tight_tensor ht c.tight x
  have tame : (r.tensor c.core).Tame := ⟨.id _ _,tight,fun _ _ => rfl⟩
  obtain ⟨q,hq,_,k⟩ := tame.project
  refine ⟨_, CGrade.proj_fixedPiece _ _ (c.pres r) (hq y) d, fun f hf => ?_⟩
  have e := k (f.comp ((A.gr.twist E).proj d)) (by
    intro g x
    simp only [ContinuousLinearMap.comp_apply,(c.pres r g).proj,hf]) y (tight y).bound
  simpa [hy.proj_self] using e

private lemma side_aux (h : A.Positive j tr n a)
    (ht : ∀ y, Tight (fun g => s g y))
    (p : E ⊗π[ℂ] A →L[ℂ] F ⊗π[ℂ] A →L[ℂ] ℂ)
    (hp : ∀ g x y, p (r.tensor c.core g x) (s.tensor c.core g y) = p x y)
    (test : ∀ d (l : E →L[ℂ] ℂ) y, A.gr.Homog (2*n-d) y →
      ∃ v, (A.gr.twist F).Homog (2*n-d) v ∧
        ∀ x, (A.gr.twist E).Homog d x → p x v = tr (leftSlice l x * y)) :
    c.Side r s p n := by
  intro d
  have get (l : E →L[ℂ] ℂ) y (hy : A.gr.Homog (2*n-d) y) :
      ∃ v ∈ c.part s (2*n-d), ∀ x ∈ c.part r d, p x v = tr (leftSlice l x * y) := by
    obtain ⟨v,hv,k⟩ := test d l y hy
    obtain ⟨z,hz,h⟩ := c.averageAux s ht _ hv
    refine ⟨z,hz,fun x hx => Eq.trans (h _ (fun g w => ?_)) (k _ hx.1)⟩
    simpa only [hx.2 g] using hp g x w
  constructor
  · intro x hx hne
    obtain ⟨l,hl⟩ : ∃ l, leftSlice l x ≠ 0 := by
      by_contra! e
      exact hne (leftSlice_ext fun l => (e l).trans (map_zero _).symm)
    obtain ⟨y,hy,k,_⟩ := h.nondeg (CGrade.pres_leftSlice _ hx.1) hl
    obtain ⟨v,hv,u⟩ := get l y hy
    exact ⟨v,hv,(u x hx).trans_ne k⟩
  · intro hperf f
    obtain ⟨e,he⟩ := hperf d
    obtain ⟨g,hg,_⟩ := exists_extension_norm_eq _ f
    let b := Module.finBasis ℂ E
    have k i : ∃ v ∈ c.part s (2*n-d), ∀ x ∈ c.part r d,
        p x v = g (b i ⊗πₜ[ℂ] leftSlice (coeff b i) x) := by
      obtain ⟨y,hy⟩ := e.surjective ((g.comp (tmul ℂ (b i))).comp (Submodule.subtypeL _))
      obtain ⟨v,hv,h⟩ := get (coeff b i) y y.prop
      refine ⟨v,hv,fun x hx => ?_⟩
      rw [h x hx]
      refine (he y ⟨_, CGrade.pres_leftSlice _ hx.1⟩).symm.trans ?_
      rw [hy]; rfl
    choose v hv k using k
    refine ⟨∑ i, v i, Submodule.sum_mem _ (fun _ _ => hv _),fun x => ?_⟩
    simp only [map_sum,k _ x.val x.prop]
    rw [← map_sum,sum_leftSlice,hg]

private lemma eval_surj :
    Function.Surjective (ContinuousLinearMap.apply ℂ ℂ (E := E)) := by
  intro L
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℂ E).surjective
    (L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap)
  exact ⟨x,ContinuousLinearMap.ext fun l => DFunLike.congr_fun hx l.toLinearMap⟩

/-- Both sides of duality. -/
theorem sides (h : A.Positive j tr n a) (t : r.Frame) :
    c.Side r r.dual (pair tr) n ∧ c.Side r.dual r (pair tr).flip n := by
  constructor
  · refine c.side_aux _ _ h t.dual_tight _ (c.pair_run r) (fun _ l y hy =>
      ⟨_,hy.twist l,fun x _ => pair_left ..⟩)
  · refine c.side_aux _ _ h t.tight _ (fun g x y => c.pair_run r g y x) ?_
    intro d l y hy
    obtain ⟨u,rfl⟩ := eval_surj l
    let z := Hyper.sgn ℂ ((2*n-d)*d)
    refine ⟨_, (hy.twist u).smul z,fun x hx => ?_⟩
    rw [map_smul,ContinuousLinearMap.flip_apply,pair_right,
      A.comm hy (CGrade.pres_leftSlice _ hx),map_smul,smul_smul]
    rw [show z * _ = 1 from Hyper.sgn_sq _,one_smul]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem perfect_side
    (p : E ⊗π[ℂ] A →L[ℂ] F ⊗π[ℂ] A →L[ℂ] ℂ)
    (left : c.Side r s p n)
    (right : c.Side s r p.flip n)
    (h : A.Perfect tr n)
    (d) :
    ∃ e : c.part s (2*n-d) ≃L[ℂ] (c.part r d →L[ℂ] ℂ),
      ∀ y x, e y x = p x y := by
  let q := p.flip.bilinearComp (c.part s (2*n-d)).subtypeL (c.part r d).subtypeL
  refine ⟨ContinuousLinearEquiv.ofBijective q
    (LinearMap.ker_eq_bot.mpr ((injective_iff_map_eq_zero _).mpr ?_))
    (LinearMap.range_eq_top.mpr ?_), fun _ _ => rfl⟩
  · intro y hy
    ext
    by_contra hne
    obtain ⟨x,hx,k⟩ := (right _).1 _ y.prop hne
    rw [show 2*n-(2*n-d)=d by ring] at hx
    exact k (DFunLike.congr_fun hy ⟨x,hx⟩)
  · intro f
    obtain ⟨y,hy,k⟩ := (left _).2 h f
    exact ⟨⟨y,hy⟩,ContinuousLinearMap.ext k⟩

end OAI.NumberTheory.Langlands.Arena.Camp
