module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree

open scoped BigOperators

/-- Address of a leaf (or coins at all levels), starting from root. -/
def Path : ℕ → Type
 | 0 => Unit
 | n+1 => Bool × Path n

instance pathFinite : ∀ {n}, Fintype (Path n)
 | 0 => inferInstanceAs (Fintype Unit)
 | n+1 =>
   let _ := (show Fintype (Path n) from pathFinite)
   inferInstanceAs (Fintype (Bool × Path n))

variable {n : ℕ}

instance : Nonempty (Path n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n h => exact h.map (fun x => (false,x))

def cons (b : Bool) (x : Path n) : Path (n+1) := (b,x)

lemma start (f : Path 0 → ℝ) : 𝔼 x, f x = f () := by
  rw [show f = fun _ => f () by funext x; cases x; rfl, Fintype.expect_const]

lemma average (f : Path (n+1) → ℝ) :
    𝔼 x, f x = (𝔼 x, (f (cons false x) + f (cons true x)))/2 := by
  change 𝔼 x : Bool × Path n, f x = _
  rw [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_eq_sum_div_card,
    Fintype.sum_bool, Finset.expect_add_distrib]
  norm_num [cons, add_comm]

variable {L : Type*} [Lattice L]

def fork : Bool → L → L → L
 | false => (· ⊓ ·)
 | true => (· ⊔ ·)

lemma swap (b) (x y : L) : fork b x y = fork b y x := by
  cases b
  · exact inf_comm ..
  · exact sup_comm ..

def root : {n : ℕ} → (Path n → L) → Path n → L
 | 0, f, _ => f ()
 | _+1, f, (b,x) => fork b (root (f ∘ cons false) x) (root (f ∘ cons true) x)

lemma root_empty (f : Path 0 → L) (x) : root f x = f () := rfl

lemma root_cons (f : Path (n+1) → L) (b x) :
    root f (cons b x) = fork b (root (f ∘ cons false) x) (root (f ∘ cons true) x) := rfl

lemma rel {K : Type*} [Lattice K] (R : L → K → Prop)
    (hi : ∀ {x y z w}, R x z → R y w → R (x ⊓ y) (z ⊓ w))
    (hs : ∀ {x y z w}, R x z → R y w → R (x ⊔ y) (z ⊔ w))
    {f : Path n → L} {g} (h : ∀ i, R (f i) (g i)) (x) :
    R (root f x) (root g x) := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have p (b) := ih (f := f ∘ cons b) (g := g ∘ cons b) (fun _ => h _) x
    cases b
    · exact hi (p false) (p true)
    · exact hs (p false) (p true)

lemma mono {f g : Path n → L} (h : ∀ i, f i ≤ g i) (x) : root f x ≤ root g x :=
  rel (· ≤ ·) inf_le_inf sup_le_sup h x

lemma mean (m : L → ℝ) (h : ∀ x y, m (x ⊓ y) + m (x ⊔ y) = m x + m y)
    (f : Path n → L) : 𝔼 x, m (root f x) = 𝔼 i, m (f i) := by
  induction n with
  | zero => rw [start,start,root_empty]
  | succ n ih =>
    rw [average, average (fun i => m (f i))]
    simp only [root_cons,fork,h,Finset.expect_add_distrib,ih,Function.comp_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree
