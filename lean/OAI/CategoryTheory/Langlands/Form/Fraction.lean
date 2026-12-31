module

public import OAI.CategoryTheory.Langlands.Form.Expr

/-!
# Fraction expressions and Schur elimination

Let `M i : G ⥤q C i` be models of a quiver in a family of additive categories.
`Fraction M x y` is a predicate on families of arrows from `x` to `y`.
It means that the family can be written as `l ≫ inv d ≫ r`, where `l,d,r` are
expressions and `d` evaluates invertible in all models. (Matrix fractions:
`d` may itself be a map between large sums.)

This criterion is closed under all additive operations and inversion. Thus
any arrow obtained by repeated inversion is already a single fraction.
We use the corresponding calculation on cones to compare measurements
with unit denominators (P5, `window:block`).
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Form

open _root_.CategoryTheory Limits

/-- We keep the intermediate lift `h` in the definition; this is convenient
for checking the formulas without writing inverses of triangular systems. -/
def Reads {C : Type*} [Category* C] {A B X Y : C}
    (d : A ⟶ B) (l : X ⟶ B) (r : A ⟶ Y) (f : X ⟶ Y) : Prop :=
  IsIso d ∧ ∃ h : X ⟶ A, h ≫ d = l ∧ h ≫ r = f

section

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
variable {A A' B B' X Y Z : C}

lemma gaussian {d : A ⟶ B} (r : A ⟶ Y) (l : X ⟶ B) (s : X ⟶ Y) [IsIso d] :
    ∃ (L : A ⊞ X ≅ A ⊞ X) (R : B ⊞ Y ≅ B ⊞ Y),
      L.hom ≫ Biprod.ofComponents d r l s ≫ R.hom = biprod.map d (s - l ≫ inv d ≫ r) :=
  ⟨_, _, (Biprod.gaussian' d r l s).2.2.2⟩

lemma isIso_block {A₁ A₂ B₁ B₂ : C} {h : A₁ ⊞ A₂ ⟶ B₁ ⊞ B₂}
    {d : A₁ ⟶ B₁} {f : A₂ ⟶ B₂} [IsIso d] [IsIso f]
    (hh : ∃ (L : A₁ ⊞ A₂ ≅ A₁ ⊞ A₂) (R : B₁ ⊞ B₂ ≅ B₁ ⊞ B₂),
      L.hom ≫ h ≫ R.hom = biprod.map d f) : IsIso h := by
  obtain ⟨L, R, H⟩ := hh
  have e : L.inv ≫ biprod.map d f ≫ R.inv = h := by simp [← H]
  rw [← e]
  exact (L.symm ≪≫ (biprod.mapIso (asIso d) (asIso f) ≪≫ R.symm)).isIso_hom

lemma isIso_upper {d : A ⟶ B} {d' : A' ⟶ B'} (r : A ⟶ B') [IsIso d] [IsIso d'] :
    IsIso (Biprod.ofComponents d r 0 d') := by
  apply isIso_block (d := d) (f := d')
  simpa using (gaussian (d := d) r 0 d')

lemma lift_ofComponents (h : Z ⟶ A) (k : Z ⟶ X)
    (d : A ⟶ B) (r : A ⟶ Y) (l : X ⟶ B) (s : X ⟶ Y) :
    biprod.lift h k ≫ Biprod.ofComponents d r l s =
      biprod.lift (h ≫ d + k ≫ l) (h ≫ r + k ≫ s) := by
  ext <;> simp

variable {d : A ⟶ B} {d' : A' ⟶ B'} {l : X ⟶ B} {r : A ⟶ Y} {f : X ⟶ Y}

lemma Reads.gaussian (H : Reads d l r f) :
    ∃ (L : A ⊞ X ≅ A ⊞ X) (R : B ⊞ Y ≅ B ⊞ Y),
      L.hom ≫ Biprod.ofComponents d r (-l) 0 ≫ R.hom = biprod.map d f := by
  rcases H with ⟨hd, h, rfl, rfl⟩
  simpa using (gaussian (d := d) r (-(h ≫ d)) 0)

lemma Reads.add {l' : X ⟶ B'} {r' : A' ⟶ Y} {g : X ⟶ Y}
    (H : Reads d l r f) (H' : Reads d' l' r' g) :
    Reads (Biprod.ofComponents d 0 0 d') (biprod.lift l l') (biprod.desc r r') (f + g) := by
  rcases H with ⟨hd, h, rfl, rfl⟩
  rcases H' with ⟨hd', k, rfl, rfl⟩
  exact ⟨isIso_upper _, biprod.lift h k, by simp [lift_ofComponents], biprod.lift_desc⟩

lemma Reads.comp {l' : Y ⟶ B'} {r' : A' ⟶ Z} {g : Y ⟶ Z}
    (H : Reads d l r f) (H' : Reads d' l' r' g) :
    Reads (Biprod.ofComponents d (-(r ≫ l')) 0 d') (biprod.lift l 0) (biprod.desc 0 r') (f ≫ g) := by
  rcases H with ⟨hd, h, rfl, rfl⟩
  rcases H' with ⟨hd', k, rfl, rfl⟩
  exact ⟨isIso_upper _, biprod.lift h (h ≫ r ≫ k),
    by simp [lift_ofComponents], by simp [biprod.lift_desc]⟩

lemma Reads.inverse [IsIso f] (H : Reads d l r f) :
    Reads (Biprod.ofComponents d r (-l) 0) biprod.inr biprod.snd (inv f) := by
  have hd := H.1
  refine ⟨isIso_block H.gaussian, ?_⟩
  rcases H with ⟨-, h, rfl, he⟩
  refine ⟨biprod.lift (inv f ≫ h) (inv f), ?_, biprod.lift_snd _ _⟩
  rw [lift_ofComponents]
  ext <;> simp [he]

end

variable {G : Type*} [Quiver G] {x y z : Term G}
variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)]
  [∀ i, Preadditive (C i)] [∀ i, HasZeroObject (C i)] [∀ i, HasBinaryBiproducts (C i)]

/-- A single fraction represents the family of arrows in every component. -/
def Fraction (M : ∀ i, G ⥤q C i) (x y : Term G)
    (f : ∀ i, x.eval (M i) ⟶ y.eval (M i)) : Prop :=
  ∃ (a b : Term G) (d : Expr a b) (l : Expr x b) (r : Expr a y),
    ∀ i, Reads (d.eval (M i)) (l.eval (M i)) (r.eval (M i)) (f i)

namespace Fraction

variable (M : ∀ i, G ⥤q C i)

lemma eval (e : Expr x y) : Fraction M x y (fun i => e.eval (M i)) :=
  ⟨y, y, .id _, e, .id _, fun _ =>
    ⟨IsIso.id _, _, Category.comp_id _, Category.comp_id _⟩⟩

lemma edge {x y : G} (e : x ⟶ y) : Fraction M (.var x) (.var y) (fun i => (M i).map e) :=
  eval M (.edge e)

lemma id (x : Term G) : Fraction M x x (fun _ => 𝟙 _) := eval M (.id x)

lemma zero (x y : Term G) : Fraction M x y (fun _ => 0) := eval M .zero

variable {M} {f : ∀ i, x.eval (M i) ⟶ y.eval (M i)}

lemma add {g} (hf : Fraction M x y f) (hg : Fraction M x y g) :
    Fraction M x y (fun i => f i + g i) := by
  rcases hf with ⟨a, b, d, l, r, h⟩; rcases hg with ⟨a', b', d', l', r', h'⟩
  refine ⟨_, _, .block d .zero .zero d', .lift l l', .desc r r', fun i => ?_⟩
  rw [Expr.eval_block]
  exact (h i).add (h' i)

lemma neg (hf : Fraction M x y f) : Fraction M x y (fun i => -f i) := by
  rcases hf with ⟨a, b, d, l, r, h⟩
  refine ⟨_, _, d, l, .neg r, fun i => ?_⟩
  rcases h i with ⟨hd, u, hu, hf⟩
  exact ⟨hd, u, hu, by simp [Expr.eval, hf]⟩

lemma comp {g} (hf : Fraction M x y f) (hg : Fraction M y z g) :
    Fraction M x z (fun i => f i ≫ g i) := by
  rcases hf with ⟨a, b, d, l, r, h⟩; rcases hg with ⟨a', b', d', l', r', h'⟩
  refine ⟨_, _, .block d (.neg (.comp r l')) .zero d', .lift l .zero, .desc .zero r', fun i => ?_⟩
  rw [Expr.eval_block]
  exact (h i).comp (h' i)

lemma inv [∀ i, IsIso (f i)] (hf : Fraction M x y f) :
    Fraction M y x (fun i => inv (f i)) := by
  rcases hf with ⟨a, b, d, l, r, h⟩
  refine ⟨_, _, .block d r (.neg l) .zero, .inr, .snd, fun i => ?_⟩
  rw [Expr.eval_block, Expr.eval_inr, Expr.eval_snd]
  exact (h i).inverse

lemma congr {g} (hf : Fraction M x y f) (he : ∀ i, f i = g i) : Fraction M x y g :=
  (funext he) ▸ hf

variable (M)

lemma fst (x y : Term G) : Fraction M (.sum x y) x (fun _ => biprod.fst) :=
  (eval M .fst).congr (fun _ => Expr.eval_fst _)

lemma snd (x y : Term G) : Fraction M (.sum x y) y (fun _ => biprod.snd) :=
  (eval M .snd).congr (fun _ => Expr.eval_snd _)

lemma inl (x y : Term G) : Fraction M x (.sum x y) (fun _ => biprod.inl) :=
  (eval M .inl).congr (fun _ => Expr.eval_inl _)

lemma inr (x y : Term G) : Fraction M y (.sum x y) (fun _ => biprod.inr) :=
  (eval M .inr).congr (fun _ => Expr.eval_inr _)

variable {M}

lemma lift {g} (hf : Fraction M x y f) (hg : Fraction M x z g) :
    Fraction M x (.sum y z) (fun i => biprod.lift (f i) (g i)) := by
  refine ((hf.comp (inl M y z)).add (hg.comp (inr M y z))).congr (fun i => ?_)
  exact biprod.lift_eq.symm

lemma desc {g} (hf : Fraction M x y f) (hg : Fraction M z y g) :
    Fraction M (.sum x z) y (fun i => biprod.desc (f i) (g i)) := by
  refine (((fst M x z).comp hf).add ((snd M x z).comp hg)).congr (fun i => ?_)
  exact biprod.desc_eq.symm

end Fraction
end OAI.CategoryTheory.Langlands.Form

