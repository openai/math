module

import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Diamond
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

/-!
# Arrow monoid

Quotient by identical values under all diamond gauges (Sylvester budgets)
gives a convenient commutative monoid model of the arrows. Used for
regrouping factors in the proof of rank additivity via tensor words.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac
namespace Entropy.Moment

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}
variable {q : ∀ {X Y : C}, Mor X Y → ℝ}

lemma shifted (d : Diamond q) (g : Mor Z W) :
    Diamond (fun f => q (f ⊗ₐ g)) where
  zero _ _ := by rw [zero_tMap, d.zero]
  cost f h t p r k l e := by
    have u := d.cost (f ⊗ₐ g) (h ⊗ₐ g) (t ▷ₐ Z) (p ▷ₐ W) (r ▷ₐ W) (k ▷ₐ W) (l ▷ₐ W)
    simp only [tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq] at u
    rw [add_tMap]
    exact u (by rw [e])

structure Box (C : Ac.{0}) where
  {src dst : C}
  arr : Mor src dst

instance : Setoid (Box C) :=
  ⟨fun f g => ∀ q : ∀ {X Y : C}, Mor X Y → ℝ, Diamond q → q f.arr = q g.arr,
    ⟨fun _ _ _ => rfl, fun h q d => (h q d).symm, fun h k q d => (h q d).trans (k q d)⟩⟩

def Gem (C : Ac.{0}) := Quotient (α := Box C) inferInstance
def gem (f : Mor X Y) : Gem C := Quotient.mk' ⟨f⟩

variable {f : Mor X Y} {g : Mor Z W}

omit [Tensor C] in
lemma eq_of_gem (h : gem f = gem g) (d : Diamond q) : q f = q g :=
  Quotient.exact h q d

omit [Tensor C] in
lemma iso (s : IsoA X Z) (t : IsoA Y W)
    (h : f ≫ₐ t.hom = s.hom ≫ₐ g) : gem f = gem g := by
  apply Quotient.sound
  intro q d
  change q f = q g
  apply le_antisymm
  · have a := d.post (f ≫ₐ t.hom) t.inv
    rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, h] at a
    exact a.trans (d.pre ..)
  · have a := d.pre s.inv (s.hom ≫ₐ g)
    rw [← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq, ← h] at a
    exact a.trans (d.post ..)

lemma swap (f : Mor X Y) (g : Mor Z W) : gem (f ⊗ₐ g) = gem (g ⊗ₐ f) :=
  iso _ _ (tBraid_nat ..)

lemma right_congr (h : gem f = gem g) {U V : C} (k : Mor U V) :
    gem (f ⊗ₐ k) = gem (g ⊗ₐ k) :=
  Quotient.sound (fun _ d => by have v := eq_of_gem h (shifted d k); exact v)

instance : Mul (Gem C) :=
  ⟨Quotient.lift₂ (fun f g => gem (f.arr ⊗ₐ g.arr))
    (fun _ _ _ _ h k => by rw [right_congr (Quotient.sound h), swap,
      right_congr (Quotient.sound k), swap])⟩

omit [Tensor C] in
@[elab_as_elim]
lemma pure {P : Gem C → Prop} (x : Gem C)
    (h : ∀ {X Y : C} (f : Mor X Y), P (gem f)) : P x :=
  Quotient.inductionOn x (fun b => h b.arr)

instance : CommMonoid (Gem C) where
  one := gem (aid (tUnit C))
  one_mul x := pure x fun f => iso _ _ (tLUnit_nat f)
  mul_one x := pure x fun f => iso _ _ (tRUnit_nat f)
  mul_assoc x y z := pure x fun f => pure y fun g => pure z fun h =>
    iso _ _ (tAssoc_nat f g h)
  mul_comm x y := pure x fun f => pure y (swap f)

lemma gem_mul (f : Mor X Y) (g : Mor Z W) : gem (f ⊗ₐ g) = gem f * gem g := rfl

lemma gem_pow (f : Mor X Y) (n : ℕ) : gem (powArr f n) = gem f ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

end Entropy.Moment

end OAI.NumberTheory.Langlands.BlochKato.Price
