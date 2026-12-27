module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Term

/-!
# Controlled rearrangements via equality test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

-- Uniform blocks of assumptions in this proof.

variable {d : Type} {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]
    [Length C] [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C]
variable {p : SVal d} {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}
  {Y Z U V : C} {s t : Finset (Point d)}
  {x y z : Term d C} {q : Term d C → ℝ} {a b c r k : ℝ}

abbrev Tags (s : Finset (Point d)) (D : Type) := s → D

def flags (s : Finset (Point d)) (D : Type) [Finite D] : Format (Point d) (Tags s D) :=
  pi (fun x => x.1)

variable {D D' : Type} [Fintype D] [Fintype D']

def indicator (τ : Tags s D) : ℚ := ∑ i, if τ = fun _ => i then 1 else 0

variable (C) in
def token (s : Finset (Point d)) (D : Type) [Fintype D] : Term d C :=
  term (flags s D) (fun τ => indicator τ • 𝟙 (𝟙_ C))

lemma with_token {d : Type} {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]
    [Length C] [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C] {I : Type} {Y Z : C} {s : Finset (Point d)}
    {D : Type} [Fintype D] (F : Format (Point d) I) (A : I → (Y ⟶ Z)) :
    token C s D * term F A =
      term ((flags s D).prod F) (fun z => indicator z.1 • A z.2) := by
  rw [token,term_mul]
  refine term_eq.mpr ⟨.refl _,λ_ _,λ_ _,fun _ _ _ => .rfl,?_⟩
  simp [prodArr,q_tensor]

private lemma select (h : F.On s) (f : D → I → I) (hf : ∀ i, F.Morph F (f i)) :
    ∃ g, ((flags s D).prod F).Morph F g ∧ ∀ i j, g (fun _ => i,j) = f i j := by
  have ex (z : Tags s D × I) : ∃ j, ∀ x : s, F.agrees x j (f (z.1 x) z.2) := by
    obtain ⟨j,hj⟩ := F.splice
      (fun x => if h : x ∈ s then f (z.1 ⟨x,h⟩) z.2 else z.2) ⟨z.2⟩
    exact ⟨j,fun x => by simpa [x.2] using hj x⟩
  choose g hg using ex
  refine ⟨g,?_,?_⟩
  · intro x z z' eq
    by_cases hx : x ∈ s
    · let y : s := ⟨x,hx⟩
      apply (F.equivalence x).trans (hg z y)
      rw [eq.1 y rfl]
      exact (F.equivalence x).trans (hf _ eq.2) ((F.equivalence x).symm (hg z' y))
    · exact h.off hx _ _
  · intro i j
    apply F.sep
    intro x
    by_cases hx : x ∈ s
    · exact hg _ ⟨x,hx⟩
    · exact h.off hx _ _

lemma controlled (o : D) (hs : OK s) (h : F.On s)
    (B : D → I → (Y ⟶ Z)) (eB : ∀ i, term F (B i) = x) :
    Yields (token C s D * x) (term F (∑ i, B i)) := by
  choose f a b hf eq using
    (fun i => term_eq.mp ((eB i).trans (eB o).symm))
  rw [← eB o, with_token]
  obtain ⟨g,hg,diagonal⟩ := select h (fun i j => f i j) (fun i _ _ _ => (hf i ..).mp)
  have := F.finite
  let := Fintype.ofFinite I
  refine .gets ⟨fun z => if g (z.2.1,z.1) = z.2.2 then 1 else 0,
    fun z => (a (z.2.1 ⟨e,hs.1⟩)).hom,
    fun z => (b (z.2.1 ⟨0,hs.2⟩)).inv,?_,?_,?_,?_⟩
  · exact Sep.eq_test (G:=F) _ _ (fun v => hg ⟨v.2.1,v.1⟩) (fun v => v.2.2)
  · intro z z' v; dsimp only; rw [v.2.1 ⟨_,hs.1⟩ rfl]
  · intro z z' v; dsimp only; rw [v.2.1 ⟨_,hs.2⟩ rfl]
  · intro j
    rw [Finset.sum_apply,Fintype.sum_prod_type]
    simp
    simp only [indicator,Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
    rw [diagonal, ← Category.assoc, ← eq]
    simp

def toll (p : SVal d) (s : Finset (Point d)) (D : Type) [Fintype D] : ℝ :=
  p (flags s D) indicator

lemma indicator_at (τ : Tags s D) (x : s) :
    indicator τ = if ∀ y, τ y = τ x then 1 else 0 := by
  unfold indicator
  rw [Fintype.sum_eq_single (τ x)]
  · simp [funext_iff]
  · exact fun i h => _root_.ite_eq_right (fun g => h (congrFun g x).symm)

lemma toll_one (hp : Scalar p) (hs : OK s) [Nonempty D] : 1 ≤ toll p s D := by
  apply hp.one_le
  intro h
  let τ : Tags s D := fun _ => Classical.ofNonempty
  simpa [indicator_at _ ⟨_,hs.1⟩,τ] using congrFun h τ

lemma toll_embedding (hp : Scalar p) (hs : OK s) (f : D ↪ D') : toll p s D ≤ toll p s D' := by
  have h : (flags s D).Morph (flags s D') (fun τ x => f (τ x)) :=
    fun k x e => congrArg f (k x e)
  have g (τ : Tags s D) : indicator (fun x => f (τ x)) = indicator τ := by
    simp only [indicator_at _ ⟨_,hs.1⟩,f.injective.eq_iff]
  simpa only [toll,g] using hp.comp_le indicator _ h

lemma toll_unit (hp : Scalar p) (hs : OK s) : toll p s Unit = 1 := by
  have g : indicator = fun _ : Tags s Unit => 1 := by
    funext; simp [indicator_at _ ⟨_,hs.1⟩]
  rw [toll,g,hp.one]

lemma toll_prod (hp : Scalar p) (hs : OK s) :
    toll p s (D × D') = toll p s D * toll p s D' := by
  unfold toll
  rw [← hp.mul]
  refine hp.reindex_of_eq (Equiv.arrowProdEquivProdArrow ..) ?_ ?_
  · simp [flags, Prod.ext_iff, forall_and]
  · intro
    simp [indicator_at _ ⟨_,hs.1⟩, Prod.ext_iff, forall_and]
    simp only [← ite_and, and_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
