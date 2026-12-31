module

public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic

/-!
# Chern calculation by projective splitting

Only requires Chern basic rules and injectivity of projective pull in
cohomology; in particular no full projective bundle law.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace PB

open QC Finset

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

variable (k) in
/-- Injectivity input. -/
def Split : Prop :=
  ∀ ⦃X : Space k⦄ ⦃E : QC X⦄ ⦃n : ℕ⦄, E.HasRank (n+1) →
    Function.Injective (A.pull (Grass.π E 1))

variable {X Y : Space k} {E F G : QC X} {n : ℕ}

/-- Pointwise short exactness, as in the Whitney formula. -/
abbrev Short (f : E ⟶ F) (g : F ⟶ G) : Prop :=
  ∀ ⦃R⦄ (x : X R), Function.Injective (f.app x) ∧
    Function.Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x)

omit [ChowBM k] [Biv (Space k)] in
lemma short_grass (E : QC X) (r : ℕ) :
    Short (Grass.ι E r) (Grass.q E r) :=
  fun _ x => ⟨Grass.injective_ι x, Grass.exact_ι_q x, Grass.surjective_q_app x⟩

omit [ChowBM k] [Biv (Space k)] in
lemma Short.tensor {f : E ⟶ F} {g : F ⟶ G} (h : Short f g) (L : Line X) :
    Short (tensorHom f (𝟙 L.sheaf)) (tensorHom g (𝟙 L.sheaf)) := by
  intro R x
  obtain ⟨hf, e, hg⟩ := h x
  have := (L.isLine x).projective
  exact ⟨Module.Flat.rTensor_preserves_injective_linearMap
      (M := L.sheaf.obj x) (f.appL x) hf,
    Module.Flat.rTensor_exact (L.sheaf.obj x) (f := f.appL x) (g := g.appL x) e,
    LinearMap.rTensor_surjective (L.sheaf.obj x) (g := g.appL x) hg⟩

omit [ChowBM k] [Biv (Space k)] in
lemma rank_mul (he : E.HasRank n) (L : Line X) :
    (E.tensor L.sheaf).HasRank n := by simpa using he.tensor L.isLine

lemma sum_step {R : Type*} [CommRing R] (a b : ℕ → R)
    (hz : b 0 = 1) (h : ∀ i, 1 < i → b i = 0) (i : ℕ) :
    ∑ p ∈ antidiagonal (i+1), a p.1 * b p.2 =
      a (i+1) + a i * b 1 := by
  rw [Finset.Nat.sum_antidiagonal_succ', sum_eq_single_of_mem (i,0) (by simp)]
  · simp only [hz, mul_one]
  · rintro ⟨x,y⟩ hxy hn
    simp only [mem_antidiagonal] at hxy
    cases y
    · simp_all
    · rw [h _ (by dsimp; omega), mul_zero]

private lemma sum_poly {R : Type*} [CommRing R] (a b : ℕ → R) (c x : R)
    (hz : b 0 = a 0) (hs : ∀ i, b (i+1) = a (i+1) + a i * c)
    (he : a (n+1) = 0) :
    ∑ i ∈ range (n+2), b i * x^(n+1-i) =
      (∑ i ∈ range (n+1), a i * x^(n-i)) * (x + c) := by
  have eq : ∑ i ∈ range (n+1), a (i+1) * x^(n-i) + a 0 * x^(n+1)
      = (∑ i ∈ range (n+1), a i * x^(n-i)) * x := by
    calc
      _ = ∑ i ∈ range (n+2), a i * x^(n+1-i) := by rw [sum_range_succ' _ (n+1)]; simp
      _ = _ := by
        rw [sum_range_succ, he, zero_mul, add_zero, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega, pow_succ, mul_assoc]
  rw [sum_range_succ', hz, _root_.mul_add, ← eq, sum_mul]
  simp only [hs, Nat.succ_sub_succ, add_mul, sum_add_distrib, Nat.sub_zero]
  rw [add_right_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  exact mul_right_comm ..

variable [Orientation k]

/-- Reverse Chern polynomial, evaluated. -/
def cpoly (E : QC X) (n : ℕ) (x : A X) : A X :=
  ∑ i ∈ range (n+1), chern E i * x^(n-i)

lemma cpoly_reverse (E : QC X) (n : ℕ) (x : A X) :
    cpoly E n x = ∑ i ∈ range (n+1), x^i * chern E (n-i) := by
  rw [cpoly, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (by have := mem_range.mp hi; omega), mul_comm]

variable [ChernAPI k]

lemma cpoly_pull (he : E.IsBundle) (f : Y ⟶ X) (x : A X) (n : ℕ) :
    cpoly ((pull f).obj E) n (A.pull f x) = A.pull f (cpoly E n x) := by
  simp only [cpoly, chern_pull he, map_sum, map_mul, map_pow]

section
variable (L : Line X) {i : E ⟶ F} {p : F ⟶ L.sheaf}

lemma chern_step (he : E.IsBundle) (hf : F.IsBundle) (h : Short i p) (t : ℕ) :
    chern F (t+1) = chern E (t+1) + chern E t * c1 L := by
  rw [chern_ses he hf L.isLine.isBundle i p h]
  exact sum_step _ _ (chern_zero L.isLine.isBundle) (fun _ => chern_above L.isLine) _

lemma chern_top (he : E.HasRank n) (hf : F.IsBundle) (h : Short i p) :
    chern F (n+1) = chern E n * c1 L := by
  rw [chern_step L he.isBundle hf h, chern_above he (by omega), zero_add]

lemma cpoly_step (he : E.HasRank n) (hf : F.IsBundle) (h : Short i p) (x : A X) :
    cpoly F (n+1) x = cpoly E n x * (x + c1 L) :=
  sum_poly _ _ _ _ ((chern_zero hf).trans (chern_zero he.isBundle).symm)
    (chern_step L he.isBundle hf h) (chern_above he (by omega))

end

/-- Top Chern class after tensoring with a line. -/
lemma chern_tensor_top (split : Split k) (he : E.HasRank n) (L : Line X) :
    chern (E.tensor L.sheaf) n = cpoly E n (c1 L) := by
  induction n generalizing X with
  | zero =>
    simp [cpoly, chern_zero he.isBundle, chern_zero (rank_mul he L).isBundle]
  | succ n ih =>
    let p := Grass.π E 1
    let H := ProjB.O1 E
    have hk : (Grass.K E 1).HasRank n := Grass.hasRank_K 1 he
    apply split he
    rw [← cpoly_pull he.isBundle, ← c1_pull,
      cpoly_step H hk (he.pull p).isBundle (short_grass E 1),
      ← chern_pull (rank_mul he L).isBundle]
    change chern (((pull p).obj E).tensor (L.pull p).sheaf) _ = _
    rw [chern_top (H.mul (L.pull p)) (rank_mul hk (L.pull p))
        (rank_mul (he.pull p) (L.pull p)).isBundle ((short_grass E 1).tensor (L.pull p)),
      c1_mul, ih hk, add_comm]

end PB
end OAI.NumberTheory.Langlands.AG
