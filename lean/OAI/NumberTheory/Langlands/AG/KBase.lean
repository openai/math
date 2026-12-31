module

public import OAI.NumberTheory.Langlands.AG.Net.K
import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Base change of maps up to homotopy

`post_bc`: flat base change of target induces base change
on homotopy classes of maps from a perfect complex.
First BC all maps via dual basis. Chain and homotopy maps
satisfy finitely many linear tests; thus preserve flat BC.
Then use the presentation of homotopy classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex

namespace Net.K
variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}
  {P : BComplex A} {Q : BComplex B} {R : BComplex C}
  {φ : A ⟶ B} {ψ : B ⟶ C}

lemma hit_cart (φ : A ⟶ B) (f : Map (ring φ) P Q) :
    Cart (hit φ f) ↔ f.IsCart := by
  constructor
  · intro h
    apply Map.isCart_of_universal
    · intro Q' a
      obtain ⟨b, e, m⟩ := h.lift (𝟙 _) (hit φ a) (Category.comp_id _)
      obtain ⟨g, rfl⟩ := exists_hit b e
      exact ⟨g, (hit_eq φ).mp ((hit_comp ..).symm.trans m)⟩
    · intro a b r
      refine (hit_eq (𝟙 B)).mp (h.ext rfl ?_)
      erw [hit_comp, hit_comp]
      exact (hit_eq φ).mpr r
  · intro h
    constructor
    · intro C R ψ b e
      obtain ⟨a, rfl⟩ := exists_hit b (φ := φ ≫ ψ) e.symm
      obtain ⟨g, r⟩ := h.lift (ring ψ) a
      exact ⟨hit ψ g, rfl, (hit_comp ..).trans ((hit_eq _).mpr r)⟩
    · intro C R a b e m
      obtain ⟨ψ, g, rfl⟩ := hit_repr a
      obtain ⟨g', rfl⟩ := exists_hit b (φ := ψ) e.symm
      erw [hit_comp, hit_comp] at m
      exact (hit_eq ψ).mpr (h.ext ((hit_eq (φ ≫ ψ)).mp m))

instance : Moves (complexes k) where
  move P φ := by
    obtain ⟨Q, f, hf⟩ := exists_bc P (ring φ)
    exact ⟨Q, hit φ f, rfl, (hit_cart ..).mpr (isCart_of_isBC hf)⟩

private def linPost (φ : A ⟶ B) (ψ : B ⟶ C) (g : Map (ring ψ) Q R) :
    Linear φ P Q →ₛₗ[ring ψ] Linear (φ ≫ ψ) P R :=
  have : RingHomCompTriple (ring φ) (ring ψ) (ring (φ ≫ ψ)) := ⟨rfl⟩
  { toFun := fun f => g.m.comp f
    map_add' := fun _ _ => LinearMap.ext fun _ => map_add g.m _ _
    map_smul' := fun _ _ => LinearMap.ext fun _ => g.m.map_smulₛₗ .. }

section Dual
variable {n : ℕ} (φ : A ⟶ B)

private def samples (v : Fin n → P.M) :
    Linear φ P Q →ₗ[B] (Fin n → Q.M) where
  toFun f i := f (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def combine (d : Fin n → (P.M →ₗ[A] A)) :
    (Fin n → Q.M) →ₗ[B] Linear φ P Q where
  toFun u := {
    toFun x := ∑ i, ring φ (d i x) • u i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  map_add' u w := LinearMap.ext fun x => by
    change ∑ i, ring φ (d i x) • (u i + w i) =
      (∑ i, ring φ (d i x) • u i) + ∑ i, ring φ (d i x) • w i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' b u := LinearMap.ext fun x => by
    change ∑ i, ring φ (d i x) • (b • u i) = b • ∑ i, ring φ (d i x) • u i
    simp [Finset.smul_sum, smul_comm b]

private lemma combine_samples (v : Fin n → P.M) (d : Fin n → (P.M →ₗ[A] A))
    (e : ∀ x, ∑ i, d i x • v i = x) (f : Linear φ P Q) :
    combine φ d (samples φ v f) = f := by
  refine LinearMap.ext fun x => ?_
  change (∑ i, ring φ (d i x) • f (v i)) = f x
  simpa using! congrArg f (e x)

private lemma linBC (ψ : B ⟶ C) (hp : P.IsPerf) (g : Map (ring ψ) Q R)
    (hg : IsBC g.m) :
    IsBC (linPost (P := P) φ ψ g) := by
  obtain ⟨m, v, d, e⟩ := hp.exists_dual_basis
  have h := IsBC.piMap (fun _ : Fin m => hg)
  intro T _ _ k
  let l := h.lift (k.comp (combine φ d))
  refine ⟨l.comp (samples _ v), ?_, ?_⟩
  · intro f
    exact (h.lift_apply _ (samples φ v f)).trans (congrArg k (combine_samples φ v d e f))
  · intro u hu
    have eq : u.comp (combine (φ ≫ ψ) d) = l := by
      refine h.ext fun w => ?_
      have key : linPost φ ψ g (combine φ d w) =
          combine (φ ≫ ψ) d (piMapSL (fun _ => g.m) w) := by
        refine LinearMap.ext fun x => ?_
        change g.m (∑ i, ring φ (d i x) • w i) =
          ∑ i, ring ψ (ring φ (d i x)) • g.m (w i)
        rw [map_sum]
        exact Finset.sum_congr rfl fun _ _ => g.m.map_smulₛₗ ..
      rw [LinearMap.comp_apply, ← key, hu]
      exact (h.lift_apply (k.comp (combine φ d)) w).symm
    rw [← eq]
    exact LinearMap.ext fun f => (congrArg u (combine_samples _ v d e f)).symm

end Dual

section Tests

private lemma target_m (ψ : B ⟶ C) (g : Map (ring ψ) Q R) (j : Kind) (i : Option ℤ) (x) :
    target R j i (g.m x) = g.m (target Q j i x) := by
  cases i with
  | some t => exact g.p_m t x
  | none => cases j; exact g.d_m x; exact (map_zero g.m).symm

private def testPost (φ : A ⟶ B) (ψ : B ⟶ C) (g : Map (ring ψ) Q R) (j : Kind) :
    tests φ P Q j →ₛₗ[ring ψ] tests (φ ≫ ψ) P R j where
  toFun f := ⟨linPost φ ψ g f.val, fun i x =>
    (target_m ψ g j i _).trans (congrArg g.m (f.property i x))⟩
  map_add' _ _ := Subtype.ext (map_add (linPost φ ψ g) _ _)
  map_smul' _ _ := Subtype.ext ((linPost φ ψ g).map_smulₛₗ ..)

private def obstruction (φ : A ⟶ B) (P : BComplex A) (Q : BComplex B)
    (j : Kind) (I : Finset (Option ℤ)) :
    Linear φ P Q →ₗ[B] (I → Linear φ P Q) where
  toFun f i := (target Q j i).comp f - f.comp (source P j i)
  map_add' f g := funext fun i => LinearMap.ext fun x => by
    let t := target Q j i
    let y := source P j i x
    change t (f x + g x) - (f y + g y) = (t (f x) - f y) + (t (g x) - g y)
    rw [map_add, add_sub_add_comm]
  map_smul' b f := funext fun i => LinearMap.ext fun x => by
    let t := target Q j i
    let y := source P j i x
    change t (b • f x) - b • f y = b • (t (f x) - f y)
    rw [map_smul, smul_sub]

private def keep (P : BComplex A) : Finset (Option ℤ) :=
  insert none ((P.grades ∪ (P.grades.image (· - 1))).image some)

private lemma discard {i : Option ℤ} (h : i ∉ keep P) (j : Kind) (x) :
    target P j i x = 0 ∧ source P j i x = 0 := by
  cases i with
  | none => simp [keep] at h
  | some t =>
    have a : P.p t x = 0 := p_of_notMem (fun p => h (by simp [keep, p])) x
    refine ⟨a, ?_⟩
    cases j
    · exact a
    · refine p_of_notMem (n := t + 1) (fun p => h ?_) x
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, p, by simp⟩), rfl⟩)

private lemma ob_exact (φ : A ⟶ B) (j : Kind) {I : Finset (Option ℤ)}
    (s : keep P ⊆ I) (t : keep Q ⊆ I) :
    Function.Exact (tests φ P Q j).subtype (obstruction φ P Q j I) := by
  intro f
  constructor
  · intro h
    refine ⟨⟨f, fun i x => ?_⟩, rfl⟩
    by_cases e : i ∈ I
    · exact sub_eq_zero.mp (congrArg (fun v : I → Linear φ P Q => v ⟨i, e⟩ x) h)
    rw [(discard (mt (@t i) e) j _).1, (discard (mt (@s i) e) j _).2, map_zero]
  · rintro ⟨g, rfl⟩
    exact funext fun i => LinearMap.ext fun x => sub_eq_zero.mpr (g.property i x)

private lemma testBC (φ : A ⟶ B) (ψ : B ⟶ C) (hp : P.IsPerf) (g : Map (ring ψ) Q R)
    (hg : IsBC g.m) (ff : FF ψ) (j : Kind) :
    IsBC (testPost (P := P) φ ψ g j) := by
  let I := keep P ∪ (keep Q ∪ keep R)
  have s : keep P ⊆ I := Finset.subset_union_left
  have h := linBC φ ψ hp g hg
  refine h.of_left_exact (IsBC.piMap (fun _ : I => h)) ff
    (ob_exact φ j s (Finset.subset_union_left.trans Finset.subset_union_right))
    (Submodule.subtype_injective _)
    (ob_exact (φ ≫ ψ) j s (Finset.subset_union_right.trans Finset.subset_union_right))
    (Submodule.subtype_injective _) (fun _ => rfl) ?_
  intro f
  refine funext fun i => LinearMap.ext fun x => ?_
  change g.m (target Q j i (f x) - f (source P j i x)) =
    target R j i (g.m (f x)) - g.m (f (source P j i x))
  rw [map_sub, target_m]

end Tests

private lemma post_strict (φ : A ⟶ B) (ψ : B ⟶ C) (hp : P.IsPerf)
    (g : Map (ring ψ) Q R) (hg : IsBC g.m) (ff : FF ψ) :
    IsBC (post (P := P) (φ := φ) (hit ψ g) (base_hit ..) rfl) := by
  refine (testBC φ ψ hp g hg ff .witness).of_right_exact
    (testBC φ ψ hp g hg ff .cycle)
    exact_proj proj_surj exact_proj proj_surj ?_ ?_
  · intro h
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change g.m (Q.d (h.val x) + h.val (P.d x)) =
      R.d (g.m (h.val x)) + g.m (h.val (P.d x))
    rw [map_add, g.d_m]
  · intro f
    exact post_hit φ ψ (unchain f) g

lemma _root_.OAI.NumberTheory.Langlands.AG.Fluid.Cart.inverse {F : Fluid k} {x y : F.obj A} {a : F.hom x y}
    (h : Cart a) (e : ⌊a⌋ₐ = 𝟙 A) :
    ∃ b, ⌊b⌋ₐ = 𝟙 A ∧ a ≫ₐ b = F.id _ ∧ b ≫ₐ a = F.id _ := by
  obtain ⟨b, m, l⟩ := h.lift (𝟙 A) (F.id x) (by simp [e])
  exact ⟨b, m, l, h.ext (by simp [e, m]) (by rw [← Fluid.assoc, l, id_comp, comp_id])⟩

variable {Y : BComplex B}

def postId (φ : A ⟶ B) (b : ArrK Q Y) (e : ⌊b⌋ₐ = 𝟙 B) :
    maps φ P Q →ₗ[B] maps φ P Y :=
  post b e (Category.comp_id _)

lemma launch_postId (b : ArrK Q Y) (e : ⌊b⌋ₐ = 𝟙 B) (u : maps φ P Q) :
    launch (postId φ b e u) = launch u ≫ₐ b := launch_post ..

lemma postId_bijective (φ : A ⟶ B) (b : ArrK Q Y) (e : ⌊b⌋ₐ = 𝟙 B) (h : Cart b) :
    Function.Bijective (postId (P := P) φ b e) := by
  obtain ⟨c, m, l, r⟩ := h.inverse e
  constructor
  · intro x y eq
    have s := congrArg (fun v => launch v ≫ₐ c) eq
    erw [launch_postId, launch_postId, Fluid.assoc, Fluid.assoc, l, comp_id, comp_id] at s
    exact launch_injective s
  · intro y
    refine ⟨postId φ c m y, launch_injective ?_⟩
    erw [launch_postId, launch_postId, Fluid.assoc, r, comp_id]

/-- Base change of maps up to homotopy. -/
lemma post_bc (hp : P.IsPerf) {ω : A ⟶ C} (b : ArrK Q R) (p : ⌊b⌋ₐ = ψ)
    (e : φ ≫ ψ = ω) (ff : FF ψ) (h : Cart b) :
    IsBC (post (P := P) b p e) := by
  subst ω
  obtain ⟨Y, g, hg⟩ := exists_bc Q (ring ψ)
  have k := (hit_cart ..).mpr (isCart_of_isBC hg)
  obtain ⟨c, m, n⟩ := k.lift (𝟙 C) b (by rw [base_hit, p, Category.comp_id])
  have hc := k.of_comp (g := c) (by rwa [n])
  have bij := postId_bijective (P := P) (φ ≫ ψ) c m hc
  have eq : post (P := P) (φ := φ) b p rfl =
      (postId _ c m).comp (post (hit ψ g) (base_hit ..) rfl) := by
    refine LinearMap.ext fun x => launch_injective ?_
    erw [LinearMap.comp_apply, launch_postId, launch_post, launch_post, Fluid.assoc, n]
  rw [eq]
  exact (IsBC.bijective_iff.mpr bij).comp (post_strict φ ψ hp g hg ff)

lemma pre_bijective {ω : A ⟶ C} (a : ArrK P Q) (h : Cart a) (e : ⌊a⌋ₐ ≫ ψ = ω) :
    Function.Bijective (pre (R := R) a e) := by
  constructor
  · intro u v w
    have eq := congrArg launch w
    rw [launch_pre, launch_pre] at eq
    exact launch_injective (h.ext rfl eq)
  · intro u
    obtain ⟨b, m, t⟩ := h.lift _ (launch u) e
    obtain ⟨f, rfl⟩ := exists_hit b m
    exact ⟨send ψ f, launch_injective ((launch_pre ..).trans t)⟩

end Net.K
end OAI.NumberTheory.Langlands.AG
