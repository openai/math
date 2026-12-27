module

public import Mathlib.CategoryTheory.Endomorphism


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Compare.Returns

structure Control (C : Type*) [Category* C] where
  Good {X Y : C} : (ℕ → (X ⟶ Y)) → Prop
  comp {X Y Z : C} {f : ℕ → (X ⟶ Y)} {g : ℕ → (Y ⟶ Z)} :
    Good f → Good g → Good (fun k => f k ≫ g k)
  reindex {X Y : C} {f : ℕ → (X ⟶ Y)} (p : ℕ → ℕ) :
    Good f → (∀ k, p k ≤ k+1) → Good (fun k => f (p k))
  Rel {X Y : C} : (ℕ → (X ⟶ Y)) → (ℕ → (X ⟶ Y)) → Prop
  symm {X Y : C} {f g : ℕ → (X ⟶ Y)} : Rel f g → Rel g f
  trans {X Y : C} {f g h : ℕ → (X ⟶ Y)} : Rel f g → Rel g h → Rel f h
  pre {X Y Z : C} {p : ℕ → (X ⟶ Y)} {f g : ℕ → (Y ⟶ Z)} :
    Good p → Rel f g → Rel (fun k => p k ≫ f k) (fun k => p k ≫ g k)
  post {X Y Z : C} {f g : ℕ → (X ⟶ Y)} {p : ℕ → (Y ⟶ Z)} :
    Rel f g → Good p → Rel (fun k => f k ≫ p k) (fun k => g k ≫ p k)
  subseq {X Y : C} {f g : ℕ → (X ⟶ Y)} (p : ℕ → ℕ) :
    Rel f g → (∀ k, p k ≤ k+1 ∧ k ≤ 3 * p k + 6) →
    Rel (fun k => f (p k)) (fun k => g (p k))
  eqTail {X Y : C} {f g : ℕ → (X ⟶ Y)} :
    Good f → Good g → (∀ k ≥ 10, f k = g k) → Rel f g

variable {C : Type*} [Category* C] (c : Control C) {X Y Z : C}

/-- A single positive power step (n ↦ T^(n+1)). -/
def iter (T : End X) (n : ℕ) : X ⟶ X :=
  T ^ (n+1)

def Powered (T : End X) : Prop :=
  c.Good (iter T)

structure Gives (S : End X) (T : End Y) (f : X ⟶ Y) (L : ℕ → (Y ⟶ X)) : Prop where
  good : c.Good L
  pre : c.Rel (iter S) (fun k => f ≫ L k)
  post : c.Rel (fun k => L k ≫ f) (iter T)

structure Coherent (S : End X) (T : End Y) (L : ℕ → (Y ⟶ X)) : Prop where
  pre : c.Rel (fun k => L (k+1)) (fun k => T ≫ L k)
  post : c.Rel (fun k => L (k+1)) (fun k => L k ≫ S)

structure Inter (S : End X) (T : End Y) (f : X ⟶ Y) : Prop where
  good : c.Good (fun _ => f)
  move : S ≫ f = f ≫ T

@[reassoc]
theorem iter_add (T : End X) (a b d : ℕ) (h : d = a+b+1) :
    iter T a ≫ iter T b = iter T d := by
  unfold iter
  rw [show d + 1 = (b+1)+(a+1) by omega, pow_add T _ (a+1), End.mul_def]

theorem iter_zero (T : End X) : iter T 0 = T := pow_one T

variable {c}
variable {S : End X} {T : End Y} {U : End Z} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Powered.good (h : Powered c S) : c.Good (fun _ => (S : X ⟶ X)) := by
  simpa only [iter_zero] using c.reindex (fun _ => 0) h (by simp)

theorem Inter.comp (hf : Inter c S T f) (hg : Inter c T U g) : Inter c S U (f ≫ g) where
  good := c.comp hf.good hg.good
  move := by rw [← Category.assoc, hf.move, Category.assoc, hg.move, Category.assoc]

@[reassoc]
theorem Inter.move_iter (hf : Inter c S T f) (n : ℕ) :
    iter S n ≫ f = f ≫ iter T n := by
  induction n with
  | zero => simpa only [iter_zero] using hf.move
  | succ n ih =>
    rw [← iter_add _ 0 n _ (by omega), ← iter_add T 0 n _ (by omega), Category.assoc, ih,
      iter_zero, iter_zero, ← Category.assoc, hf.move, Category.assoc]

variable {L : ℕ → (Y ⟶ X)} {M : ℕ → (Z ⟶ Y)}

theorem Gives.comp (hL : Gives c S T f L) (hM : Gives c T U g M)
    (hS : Powered c S) (hU : Powered c U) (hf : Inter c S T f) (hg : Inter c T U g) :
    ∃ N, Gives c S U (f ≫ g) N := by
  let a := fun k : ℕ => k/2
  let b := fun k => k - a k - 1
  have ha : ∀ k, a k ≤ k+1 ∧ k ≤ 3*a k + 6 := by intro k; unfold a; omega
  have hb : ∀ k, b k ≤ k+1 ∧ k ≤ 3*b k + 6 := by intro k; unfold b a; omega
  have P := c.reindex a hM.good (fun k => (ha k).1)
  have Q := c.reindex b hL.good (fun k => (hb k).1)
  refine ⟨_, c.comp P Q, ?_, ?_⟩

  · have A := c.reindex a hS (fun k => (ha k).1)
    have B := c.reindex b hS (fun k => (hb k).1)
    refine c.trans (c.eqTail hS (c.comp A B) (fun k hk => (iter_add _ _ _ _ ?_).symm))
      (c.trans (c.pre A (c.subseq b hL.pre hb)) ?_)
    · unfold b a; omega
    · simpa only [Category.assoc, hf.move_iter_assoc] using
        c.pre hf.good (c.post (c.subseq a hM.pre ha) Q)
  · have A := c.reindex a hU (fun k => (ha k).1)
    have B := c.reindex b hU (fun k => (hb k).1)
    refine c.trans (c.trans ?_ (c.post (c.subseq a hM.post ha) B))
      (c.eqTail (c.comp A B) hU (fun k hk => iter_add _ _ _ _ ?_))
    · simpa only [Category.assoc, hg.move_iter] using
        c.pre P (c.post (c.subseq b hL.post hb) hg.good)
    · unfold b a; omega

/- The two ways to slide a return to total iterate d agree, in the
regime allowing a positive-length spacer between the subiterates. -/
private theorem slide (hL : Gives c S T f L) (hS : Powered c S) (hT : Powered c T)
    (hf : Inter c S T f) (a b a' b' : ℕ → ℕ)
    (ha : ∀ k, a k ≤ k+1 ∧ k ≤ 3*a k + 6)
    (hb : ∀ k, b k ≤ k+1)
    (ha' : ∀ k, a' k ≤ k+1 ∧ k ≤ 3*a' k + 6)
    (hb' : ∀ k, b' k ≤ k+1)
    (h : ∀ k ≥ 10, a k + b k = b' k + a' k ∧ a' k < b k) :
    c.Rel (fun k => L (a k) ≫ iter S (b k)) (fun k => iter T (b' k) ≫ L (a' k)) := by
  let m k := b k - a' k - 1
  have hm : ∀ k, m k ≤ k+1 := by intro k; unfold m; specialize hb k; omega
  have v : c.Rel (fun k => iter S (b k)) (fun k => iter S (m k) ≫ f ≫ L (a' k)) := by
    refine c.trans ?_ (c.pre (c.reindex _ hS hm) (c.subseq _ hL.pre ha'))
    exact c.eqTail (c.reindex _ hS hb)
      (c.comp (c.reindex _ hS hm) (c.reindex _ hS fun k => (ha' k).1))
      (fun k hk => (iter_add _ _ _ _ (by specialize h k hk; unfold m; omega)).symm)

  have w : c.Rel (fun k => (L (a k) ≫ f) ≫ iter T (m k)) (fun k => iter T (b' k)) := by
    refine c.trans (c.post (c.subseq _ hL.post ha) (c.reindex _ hT hm)) ?_
    exact c.eqTail (c.comp (c.reindex _ hT fun k => (ha k).1) (c.reindex _ hT hm))
      (c.reindex _ hT hb') (fun k hk => iter_add _ _ _ _ (by specialize h k hk; unfold m; omega))
  refine c.trans (c.pre (c.reindex _ hL.good fun k => (ha k).1) v) ?_
  simpa only [hf.move_iter_assoc, Category.assoc] using
    c.post w (c.reindex _ hL.good fun k => (ha' k).1)

theorem iter_succ (T : End X) (n : ℕ) :
    iter T (n+1) = iter T n ≫ T := by
  rw [← iter_add _ _ 0 _ rfl, iter_zero]

theorem iter_succ' (T : End X) (n : ℕ) :
    iter T (n+1) = T ≫ iter T n := by
  rw [← iter_add _ 0 n _ (by omega), iter_zero]

/-- Coherification. -/
theorem Gives.coherent (hL : Gives c S T f L) (hS : Powered c S) (hT : Powered c T)
    (hf : Inter c S T f) :
    ∃ N, Gives c S T f N ∧ Coherent c S T N := by
  let a := fun k : ℕ => k/3
  let b := fun k => k - a k - 1
  have ha : ∀ k, a k ≤ k+1 ∧ k ≤ 3*a k + 6 := by intro k; unfold a; omega
  have hb : ∀ k, b k ≤ k+1 := by intro k; unfold b; omega
  have hb1 : ∀ k, b k + 1 ≤ k+1 := by intro k; unfold b; omega
  have hab : ∀ k ≥ 10, k = a k + b k + 1 := by intro k hk; unfold b a; omega
  let N := fun k => L (a k) ≫ iter S (b k)
  refine ⟨N, ?_, ?_⟩
  · have P := c.reindex _ hS hb
    have Q := c.reindex _ hT hb
    refine ⟨c.comp (c.reindex _ hL.good fun k => (ha k).1) P, ?_, ?_⟩
    · refine c.trans (c.eqTail hS (c.comp (c.reindex _ hS fun k => (ha k).1) P)
        (fun k hk => (iter_add _ _ _ _ (hab k hk)).symm)) ?_
      simpa only [Category.assoc] using c.post (c.subseq _ hL.pre ha) P
    · refine c.trans ?_ (c.eqTail (c.comp (c.reindex _ hT fun k => (ha k).1) Q) hT
        (fun k hk => iter_add _ _ _ _ (hab k hk)))
      simpa only [N, Category.assoc, hf.move_iter] using c.post (c.subseq _ hL.post ha) Q
  · have v : c.Rel N (fun k => iter T (b k) ≫ L (a k)) :=
      slide hL hS hT hf _ _ _ _ ha hb ha hb (by intro k hk; unfold b a; omega)
    have v1 : c.Rel (fun k => N (k+1)) (fun k => iter T (b k+1) ≫ L (a k)) := by
      refine slide hL hS hT hf (fun k => a (k+1)) (fun k => b (k+1)) _ _
        ?_ ?_ ha hb1 ?_
      all_goals intro k; dsimp [b, a]; omega
    constructor
    · refine c.trans v1 ?_
      simpa only [iter_succ', Category.assoc] using c.pre hT.good (c.symm v)
    · refine c.trans v1 (c.symm ?_)
      simpa only [N, iter_succ, Category.assoc] using
        slide hL hS hT hf _ _ _ _ ha hb1 ha hb1 (by intro k hk; dsimp [b,a]; omega)

end BSD.P4.Compare.Returns

end OAI.NumberTheory.BirchSwinnertonDyer
