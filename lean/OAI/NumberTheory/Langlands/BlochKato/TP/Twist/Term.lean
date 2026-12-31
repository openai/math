module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Request
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Evaluating and relabeling request terms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

variable {μ ν : Type}

namespace Term

def map (f : Base μ × Tw μ → Base ν × Tw ν) : Term μ → Term ν
  | box p t => .box (f (p, t)).1 (f (p, t)).2
  | bot => .bot
  | inf s t => .inf (s.map f) (t.map f)
  | sup s t => .sup (s.map f) (t.map f)

lemma map_fan (f : Base μ × Tw μ → Base ν × Tw ν) (n : ℕ) (v : ℕ → Term μ) :
    (fan n v).map f = fan n (fun i => (v i).map f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fan, map, ih]

variable {L M : Type} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]

lemma eval_map (f : Base μ × Tw μ → Base ν × Tw ν) (B : Base ν × Tw ν → L) (t : Term μ) :
    (t.map f).eval B = t.eval (B ∘ f) := by
  induction t <;> simp [map, eval, *]

lemma eval_rel {B : Base μ × Tw μ → L} {C : Base μ × Tw μ → M}
    (R : L → M → Prop) (bot : R ⊥ ⊥)
    (inf : ∀ {x y x' y'}, R x x' → R y y' → R (x ⊓ y) (x' ⊓ y'))
    (sup : ∀ {x y x' y'}, R x x' → R y y' → R (x ⊔ y) (x' ⊔ y'))
    (t : Term μ) (h : ∀ x, R (B x) (C x)) :
    R (t.eval B) (t.eval C) := by
  induction t with
  | box p a => exact h (p, a)
  | bot => exact bot
  | inf _ _ is it => exact inf is it
  | sup _ _ is it => exact sup is it

lemma eval_hom {B : Base μ × Tw μ → L} {C : Base μ × Tw μ → M}
    (f : L → M) (bot : f ⊥ = ⊥)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (t : Term μ) (h : ∀ x, f (B x) = C x) :
    f (t.eval B) = t.eval C :=
  eval_rel (fun x y => f x = y) bot (by rintro x y _ _ rfl rfl; apply inf)
    (by rintro x y _ _ rfl rfl; apply sup) t h

lemma eval_fan (B : Base μ × Tw μ → L) (n : ℕ) (v : ℕ → Term μ) :
    (fan n v).eval B = (Finset.range n).sup (fun i => (v i).eval B) := by
  induction n with
  | zero => simp [fan, eval]
  | succ n ih =>
    rw [fan, eval, ih, Finset.range_add_one, Finset.sup_insert]
    exact sup_comm _ _

end Term

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
