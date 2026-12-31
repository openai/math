module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Cost calculus for polynomial maps

Polynomial operations occurring in the split system preserve the
jet budgets **even on unbounded sets** (inputs budgeted at one need
not be standard bounded).

`IsPolyMap`: polynomial test using preservation of subalgebras; can
often be discharged by `poly_fam` (see `CEFE.Polynomial` for compiled
rules).
`PairAt.polyMap`, `JetAt.polyMap`: postcomposition.
`PairAt.polyBlend`: polynomial interpolation defect is quadratic.

All estimates in this file are at fixed finite order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped PolyFamily

section

open PolyFamily

section
variable {E F G : Type}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup G] [Module ℝ G]

/-- Polynomial operations, via closure of families in arbitrary
coefficient algebras. -/
def IsPolyMap (p : E → F) : Prop :=
  ∀ ⦃X : Type⦄ ⦃T : Test X⦄ ⦃a : X → E⦄,
    Good T .k a → Good T .k (fun x => p (a x))

namespace IsPolyMap
variable {p r : E → F}

theorem linear (hp : IsLinearMap ℝ p) : IsPolyMap p :=
  fun _ _ _ h => h.map (IsLinearMap.mk' p hp)

theorem comp {q : F → G} (hq : IsPolyMap q) (hp : IsPolyMap p) :
    IsPolyMap (fun a => q (p a)) :=
  fun _ _ _ h => hq (hp h)

theorem prodMk {q : E → G} (hp : IsPolyMap p) (hq : IsPolyMap q) :
    IsPolyMap (fun a => (p a, q a)) :=
  fun _ _ _ h => (hp h).pair (hq h)

theorem const (c : F) : IsPolyMap (fun _ : E => c) :=
  fun _ _ _ _ => Good.const c

theorem add (hp : IsPolyMap p) (hr : IsPolyMap r) :
    IsPolyMap (fun x => p x + r x) :=
  fun _ _ _ h => (hp h).add_self_grade (hr h)

theorem smul {q : E → ℝ} (hq : IsPolyMap q) (hp : IsPolyMap p) :
    IsPolyMap (fun x => q x • p x) :=
  fun _ _ _ h => (hq h).smul (hp h)

theorem sum {I : Type} (s : Finset I) {q : I → E → F} (hq : ∀ i, IsPolyMap (q i)) :
    IsPolyMap (fun x => ∑ i ∈ s, q i x) := by
  intro X T a h
  exact Good.sum (fun x i => q i (a x)) (fun i => hq i h) s

theorem pi {I : Type} [Finite I] {q : I → E → F} (hq : ∀ i, IsPolyMap (q i)) :
    IsPolyMap (fun x i => q i x) :=
  fun _ _ _ h => Good.pi _ (fun i => hq i h)

theorem bilinear [FiniteDimensional ℝ E] {q : E → F → G} (hq : IsBilinearMap ℝ q) :
    IsPolyMap (fun x : E × F => q x.1 x.2) := by
  let b := Module.finBasis ℝ E
  have := IsPolyMap.sum Finset.univ (fun i =>
    (linear ((b.coord i).comp (LinearMap.fst ℝ E F)).isLinear).smul
      ((linear (hq.toLinearMap (b i)).isLinear).comp (linear (LinearMap.snd ℝ E F).isLinear)))
  convert this using 1
  funext x
  change q x.1 x.2 = ∑ i, b.repr x.1 i • q (b i) x.2
  let f := hq.toLinearMap.flip x.2
  simpa only [map_sum, map_smul] using! congrArg f (b.sum_repr x.1).symm

/-- Prove a predicate for every scalar component of a polynomial map. -/
theorem induction (hp : IsPolyMap p)
    (P : (E → ℝ) → Prop) (lin : ∀ l : E →ₗ[ℝ] ℝ, P l)
    (kon : ∀ c, P (fun _ => c))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P a → P b → P (a*b)) :
    ∀ l : F →ₗ[ℝ] ℝ, P (l ∘ p) := by
  let c : Submodule ℝ (E → ℝ) := {
    carrier := Set.ofPred P
    zero_mem' := kon 0
    add_mem' := fun {a b} => add a b
    smul_mem' := fun x a ha => mul _ a (kon x) ha }
  let T : Test E := {
    coeff := c
    high := c
    allows := fun a => ∃ x, a = fun _ => x
    const := kon
    mul := fun {a b} => mul a b
    act := fun {a b} => mul a b
    allows_const := fun x => ⟨x,rfl⟩
    inv := by
      rintro a _ ⟨x,rfl⟩
      exact kon x⁻¹ }
  exact hp (show Good T .k id from lin)

end IsPolyMap
end

open scoped ContDiff FastInstances FastInstances.Normed

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem IsPolyMap.contDiff {p : F → G} (hp : IsPolyMap p) {n : ℕ∞ω} :
    ContDiff ℝ n p := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact Regularity.finish (m := .smooth n) (hp Regularity.identity)

omit [FiniteDimensional ℝ G] in
theorem IsPolyMap.clm {q : E → F →L[ℝ] G}
    (h : ∀ v : F, IsPolyMap (fun x => q x v)) : IsPolyMap q := by
  let b := Module.finBasis ℝ F
  let entry (i : Fin (Module.finrank ℝ F)) : G →ₗ[ℝ] (F →L[ℝ] G) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp ((b.coord i).smulRightₗ)
  have := IsPolyMap.sum Finset.univ (fun i =>
    (linear (entry i).isLinear).comp (h (b i)))
  convert this using 1
  funext x
  ext v
  rw [sum_apply]
  simpa only [map_sum, map_smul] using! congrArg (q x) (b.sum_repr v).symm

namespace Ultra

variable {b : Budget} {k : ℕ} {A : Hy ℝ}
  {f g : Hy (E → F)} {x y : Hy E}

private theorem JetAt.dualsTest
    (h : ∀ l : F →ₗ[ℝ] ℝ, JetAt b k A (fun t => l (f t)) x) :
    JetAt b k A f x := by
  let e := (Module.finBasis ℝ F).equivFun
  have h' : JetAt b k A (fun t => e (f t)) x :=
    JetAt.pi fun i => h ((LinearMap.proj i).comp e.toLinearMap)
  apply (h'.map e.symm.toLinearMap.toContinuousLinearMap).congr
  exact .of_forall fun [_] => Filter.Eventually.of_forall fun t => (e.symm_apply_apply _).symm

private theorem PairAt.dualsTest
    (h : ∀ l : F →ₗ[ℝ] ℝ, PairAt b k A (fun t => l (f t)) (fun t => l (g t)) x y) :
    PairAt b k A f g x y := by
  let e := (Module.finBasis ℝ F).equivFun
  have h' : PairAt b k A (fun t => e (f t)) (fun t => e (g t)) x y :=
    PairAt.pi fun i => h ((LinearMap.proj i).comp e.toLinearMap)
  apply (h'.map e.symm.toLinearMap.toContinuousLinearMap).congr <;>
    exact .of_forall fun [_] => Filter.Eventually.of_forall fun t => (e.symm_apply_apply _).symm

variable {p : F → G}

theorem PairAt.polyMap (h : PairAt b k A f g x y) (hp : IsPolyMap p) :
    PairAt b k A (fun t => p (f t)) (fun t => p (g t)) x y := by
  apply PairAt.dualsTest
  refine hp.induction (fun q =>
    PairAt b k A (fun t => q (f t)) (fun t => q (g t)) x y)
    (fun l => h.map l.toContinuousLinearMap) ?_ (fun _ _ => PairAt.add)
    (fun _ _ => PairAt.mul)
  intro c
  exact PairAt.const (.const _) (.const _) (by simp only [sub_self, norm_zero]; exact .zero)

theorem JetAt.polyMap (h : JetAt b k 1 f x) (hp : IsPolyMap p) :
    JetAt b k 1 (fun t => p (f t)) x :=
  ((PairAt.refl (A := 0) h).polyMap hp).left

/-! ## Interpolation -/

private def blend {V : Type} [AddCommGroup V] [Module ℝ V] (t : ℝ) (a c : V) :=
  a + t • (c - a)

omit [FiniteDimensional ℝ F] in
private theorem blend_jet {s : Hy (E → ℝ)} (hs : JetAt b k 1 s x)
    (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g x) :
    JetAt b k 1 (fun t => blend (s t) (f t) (g t)) x := by
  apply hf.add
  simpa only [one_mul] using hs.smul (hg.sub hf) (.const k)

private structure Triangle (b : Budget) (k : ℕ) (A : Hy ℝ) (s f g m : Hy (E → ℝ))
    (x : Hy E) : Prop where
  ends : PairAt b k A f g x x
  middle : JetAt b k 1 m x
  error : JetAt b k (A^2) (fun t => m t - blend (s t) (f t) (g t)) x

section
variable {s a c m a' c' m' : Hy (E → ℝ)}

private theorem Triangle.add (h : Triangle b k A s a c m x) (h' : Triangle b k A s a' c' m' x) :
    Triangle b k A s (a + a') (c + c') (m + m') x where
  ends := h.ends.add h'.ends
  middle := h.middle.add h'.middle
  error := by
    apply (h.error.add h'.error).congr
    exact .of_forall fun [_] => Filter.Eventually.of_forall fun t => by
      simp only [Pi.add_apply, blend, smul_eq_mul]
      ring

private theorem Triangle.mul (hs : JetAt b k 1 s x)
    (h : Triangle b k A s a c m x) (h' : Triangle b k A s a' c' m' x) :
    Triangle b k A s (a * a') (c * c') (m * m') x where
  ends := h.ends.mul h'.ends
  middle := by simpa only [one_mul] using! h.middle.mul h'.middle (.const k)
  error := by
    have l := blend_jet hs h.ends.left h.ends.right
    have one : JetAt b k 1 (fun _ => (1:ℝ)) x := .const (.const _)
    have err1 := h.error.mul h'.middle (.const k)
    have err2 := l.mul h'.error (.const k)
    have err3 := (hs.mul (one.sub hs) (.const k)).mul
      (h.ends.sub_jet.mul h'.ends.sub_jet (.const k)) (.const k)
    simp only [mul_one, one_mul, ← sq, one_pow] at err1 err2 err3
    apply ((err1.add err2).sub err3).congr
    exact .of_forall fun [_] => Filter.Eventually.of_forall fun t => by
      simp only [Pi.mul_apply, blend, smul_eq_mul]
      ring

private theorem Triangle.const (z : ℝ) :
    Triangle b k A s (fun _ => z) (fun _ => z) (fun _ => z) x where
  ends := PairAt.refl (.const (.const _))
  middle := .const (.const _)
  error := by simp only [blend, sub_self, smul_zero, add_zero]; exact .zero

end

theorem PairAt.polyBlend {s : Hy (E → ℝ)}
    (h : PairAt b k A f g x x) (hp : IsPolyMap p)
    (hs : JetAt b k 1 s x) :
    JetAt b k (A^2) (fun t => p (f t + s t • (g t - f t)) -
      (p (f t) + s t • (p (g t) - p (f t)))) x := by
  apply JetAt.dualsTest
  intro l
  have hr := hp.induction (fun q =>
      Triangle b k A s (fun t => q (f t)) (fun t => q (g t))
        (fun t => q (blend (s t) (f t) (g t))) x)
    ?_ Triangle.const (fun _ _ => Triangle.add)
    (fun _ _ => Triangle.mul hs) l
  · apply hr.error.congr
    exact .of_forall fun [_] => Filter.Eventually.of_forall fun t => by
      simp only [blend, Function.comp_apply, map_sub, map_add, map_smul]
  · intro l'
    refine ⟨h.map l'.toContinuousLinearMap,
      (blend_jet hs h.left h.right).map l'.toContinuousLinearMap, ?_⟩
    simp only [blend, map_add, map_sub, map_smul, sub_self]
    exact .zero

end Ultra
end

namespace IsPolyMap

/-- Try proving `IsPolyMap` by structural polynomiality
(`poly_fam`); remaining goals are terminal hypotheses. -/
scoped macro "poly_fam_map" : tactic =>
  `(tactic| (intro _ _ _ h; poly_fam <;> try exact h))

end IsPolyMap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
