module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTag
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Powers with lanes shuffled

The payload of a twist is a tensor power, but with lanes independently
permuted at each site. We implement these permutations for arbitrary
layouts. Importantly the *same* restriction applies before and after
shuffling: the restriction kernel for a power can be constructed to
respect all independent lane permutations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {S T N X Y : Type} (L : Layout S X) (M : Layout S Y)

abbrev repeated (L : Layout S X) (N : Type) : Layout S (N → X) :=
  Layout.pi (fun _ => L)

/-- Pull a sequence of coordinates back through a site-dependent lane permutation.
Lane `n` receives its `s`-component from lane `π s n`. -/
def pullLanes (π : S → Perm N) (x : N → X) : N → X :=
  fun n => (L.glue (x n) (fun s => x (π s n))).choose

lemma pull_rel (π : S → Perm N) (x : N → X) (s : S) (n : N) :
    L.rel s (pullLanes L π x n) (x (π s n)) :=
  (L.glue (x n) (fun s => x (π s n))).choose_spec s

lemma pull_const (σ : Perm N) (x : N → X) :
    pullLanes L (fun _ => σ) x = x ∘ σ :=
  funext fun _ => L.separate fun _ => pull_rel L _ _ _ _

lemma pull_one (x : N → X) : pullLanes L 1 x = x := pull_const L 1 x

lemma pull_pull (π σ : S → Perm N) (x : N → X) :
    pullLanes L π (pullLanes L σ x) = pullLanes L (σ * π) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel L π _ s n)
    (L.trans (pull_rel L σ x _ _) (L.symm (pull_rel L (σ * π) x s n)))

/-- As an equivalence. -/
abbrev pullEquiv (π : S → Perm N) : Perm (N → X) where
  toFun := pullLanes L π
  invFun := pullLanes L π⁻¹
  left_inv x := by rw [pull_pull, mul_inv_cancel, pull_one]
  right_inv x := by rw [pull_pull, inv_mul_cancel, pull_one]

lemma pull_related {π σ : S → Perm N} {x y : N → X} {s : S}
    (h : π s = σ s) (hxy : (repeated L N).rel s x y) :
    (repeated L N).rel s (pullLanes L π x) (pullLanes L σ y) := by
  intro n
  refine L.trans (pull_rel L _ _ _ _) ?_
  rw [h]
  exact L.trans (hxy _) (L.symm (pull_rel L _ _ _ _))

lemma pull_local (π : S → Perm N) :
    (repeated L N).Local (repeated L N) (pullLanes L π) :=
  fun _ _ _ => pull_related L rfl

lemma pull_map (f : S → T) (π : T → Perm N) (x : N → X) :
    pullLanes (L.map f) π x = pullLanes L (π ∘ f) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel (L.map f) π x (f s) n s rfl) (L.symm (pull_rel L _ _ _ _))

lemma pull_prod (π : S → Perm N) (z : N → X × Y) :
    pullLanes (L.prod M) π z = fun n =>
      (pullLanes L π (Prod.fst ∘ z) n, pullLanes M π (Prod.snd ∘ z) n) := by
  funext n
  apply (L.prod M).separate
  intro s
  refine (L.prod M).trans (pull_rel _ _ _ s n) ((L.prod M).symm ?_)
  exact ⟨pull_rel L _ _ s n, pull_rel M _ _ s n⟩

lemma pull_atom (s : S) (π : S → Perm N) (x : N → X) :
    pullLanes (Layout.atom s X) π x = x ∘ π s :=
  funext fun n => pull_rel (Layout.atom s X) π x s n rfl

lemma pull_shared {I : Type} (f : I → S) (π : S → Perm N) (x : N → I → X) (n : N) (i : I) :
    pullLanes (Layout.shared f X) π x n i = x (π (f i) n) i :=
  pull_rel (Layout.shared f X) π x (f i) n i rfl

lemma pull_intertwine {N' : Type} (a : N' → N) {π : S → Perm N} {σ : S → Perm N'}
    (h : ∀ s i, π s (a i) = a (σ s i)) (x : N → X) (i : N') :
    pullLanes L π x (a i) = pullLanes L σ (x ∘ a) i := by
  apply L.separate
  intro s
  refine L.trans (pull_rel L _ _ s _) ?_
  rw [h]
  exact L.symm (pull_rel L σ (x ∘ a) s i)

variable {K : Type} [Field K] [Fintype N]

/-- Payload of a lane-shuffled tensor power. -/
def shuffle (t : X → K) (π : S → Perm N) : (N → X) → K :=
  fun x => ∏ n, t (pullLanes L π x n)

lemma shuffle_ne {t : X → K} (ht : t ≠ 0) (π : S → Perm N) :
    shuffle L t π ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, t v ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨x, hx⟩ : ∃ x, pullLanes L π x = fun _ => v :=
    (pullEquiv L π).surjective _
  intro h
  have hz : ∏ _ : N, t v = 0 := by
    simpa only [shuffle, hx, Pi.zero_apply] using congrFun h x
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hv)) hz

lemma shuffle_pure {t : X → K} (ht : L.Pure t) (π : S → Perm N) (x : N → X) :
    ∏ n, t (pullLanes L π x n) = ∏ n, t (x n) := by
  obtain ⟨b, c, f, hf, e⟩ := ht
  simp only [e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv => rhs; rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro s _
  exact Fintype.prod_equiv (π s) _ _ (fun n => hf s _ _ (pull_rel L _ _ _ n))

/-- Monotonicity under restriction for the twist construction.

A single restriction works for powers shuffled by every `π`. Therefore
we can apply it in all branches of the tagged tensor, even after merging
some sites via a common map `g`. -/
lemma shuffle_res {t : X → K} {u : Y → K} [Finite X] [Finite Y]
    {B I : Type} [Finite B] [Nonempty B] [Finite I]
    (h : L.Res t M u) (π : I → S → Perm N)
    (g : S → T) (b : B → T) :
    (tagObj b ((repeated L N).map g) (fun i => shuffle L t (π i))).Res
      (tagObj b ((repeated M N).map g) (fun i => shuffle M u (π i))) := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨f, hf, e⟩ := h
  let d (z : (N → X) × (N → Y)) := ∏ n, f (z.1 n, z.2 n)
  -- Power the restriction kernel (as for Layout.res_tpi).
  have hd : ((repeated L N).prod (repeated M N)).Pure d := by
    let v n (z : (N → X) × (N → Y)) := (z.1 n, z.2 n)
    have hv (n) : ((repeated L N).prod (repeated M N)).Local (L.prod M) (v n) :=
      fun _ _ _ r => ⟨r.1 n, r.2 n⟩
    exact Layout.pure_prod (fun n _ => hf.pull (hv n))
  have hmap := hd.map g
  rw [Layout.map_prod] at hmap
  apply tagObj_res _ _ _ hmap
  intro i y
  simp only [shuffle, e, Fintype.prod_sum, Finset.prod_mul_distrib]
  symm
  apply Fintype.sum_equiv (pullEquiv L (π i))
  intro x
  have hxy := (shuffle_pure (L.prod M) hf (π i) (fun n => (x n, y n))).symm
  rw [pull_prod] at hxy
  exact congrArg _ hxy

lemma shuffle_shift (t : X → K) (π σ : S → Perm N) (x : N → X) :
    shuffle L t (σ * π) x = shuffle L t π (pullLanes L σ x) := by
  rw [shuffle, shuffle, pull_pull]

lemma shuffle_const (t : X → K) (σ : Perm N) :
    shuffle L t (fun _ => σ) = tpi (fun _ : N => t) := by
  funext x
  rw [shuffle, pull_const]
  exact Equiv.prod_comp σ (fun n => t (x n))

lemma shuffle_map (t : X → K) (f : S → T) (π : T → Perm N) :
    shuffle (L.map f) t π = shuffle L t (π ∘ f) := by
  funext x
  rw [shuffle, shuffle, pull_map]

/-- Separate payloads for a product. -/
lemma shuffle_prod {B I : Type} [Finite B] [Nonempty B] [Finite I] [Finite X] [Finite Y]
    (t : X → K) (u : Y → K)
    (π : I → S → Perm N) (g : S → T) (b : B → T) :
    tagObj b ((repeated (L.prod M) N).map g)
        (fun i => shuffle (L.prod M) (tmul t u) (π i)) =
      tagObj b (((repeated L N).map g).prod ((repeated M N).map g))
        (fun i => tmul (shuffle L t (π i)) (shuffle M u (π i))) := by
  refine tagObj_congr (Equiv.arrowProdEquivProdArrow N (fun _ => X) (fun _ => Y))
    (fun _ _ _ h => ⟨fun _ hs n => (h _ hs n).1, fun _ hs n => (h _ hs n).2⟩) ?_
  intro i z
  simp only [shuffle, pull_prod, tmul_apply, Finset.prod_mul_distrib]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
