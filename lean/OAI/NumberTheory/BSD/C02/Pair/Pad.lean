module

public import OAI.NumberTheory.BSD.C02.Studio.PanelMore

/-! # Padding calculus

Padding in the row panel is natural and monoidal. -/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Panel

universe u
variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {cat : Catalog S}
variable (P : Panel a cat)
variable {A B C D : Row I} {r s t : Rack cat}

public section

@[simp] theorem pad_one (x : P.T 1 A) : P.pad 1 x = x := by
  have e : Rack.Iso.leftUnit (1 : Rack cat) = Rack.Iso.rightUnit 1 := by
    ext (i|i) <;> exact nomatch i
  rw [pad, e, ten_o_one]

theorem via_pad (e : Rack.Iso r s) (x : P.T 1 A) :
    P.via e (P.pad r x) = P.pad s x := by
  have h : (Rack.Iso.leftUnit r).trans e =
      ((Rack.Iso.refl 1).prod e).trans (Rack.Iso.leftUnit s) := by
    ext (i|i)
    · exact nomatch i
    · rfl
  rw [pad, via_post, ← via_trans, h, via_trans, via_prod_ten, via_refl, via_o, pad]

@[simp] theorem pad_o (r) (A) : P.pad r (P.o 1 A) = P.o r A := by
  rw [pad, ten_o, via_o, post_perm_o]

theorem pad_sup (r) (x y : P.T 1 A) : P.pad r (x ⊔ y) = P.pad r x ⊔ P.pad r y := by
  rw [pad, ten_sup_left, via_sup, post_sup, pad, pad]

theorem pad_mono (r) : Monotone (P.pad r : P.T 1 A → _) := by
  intro x y h
  rw [← sup_eq_right, ← pad_sup, sup_eq_right.mpr h]

@[simp] theorem pad_bot (r) : P.pad r (⊥ : P.T 1 A) = ⊥ := by
  rw [pad, bot_ten, via_bot, post_bot]

theorem pad_post (r) (m : Mat a B A) (x : P.T 1 A) :
    P.pad r (P.post m x) = P.post m (P.pad r x) := by
  have h :
      Mat.perm a (Row.prodUnit B) * m.kron (1 : Mat a 1 1) =
        m * Mat.perm a (Row.prodUnit A) := by
    ext i j ⟨k,⟨⟩⟩
    rw [Mat.perm_mul_apply, Mat.mul_perm_apply]
    change m i j k * ((1 : Mat a 1 1) i () ()) = m i j k
    simp only [Mat.one_apply, Matrix.one_apply_eq, mul_one]
  rw [pad, ten_post_left, via_post, ← post_mul, h, post_mul, pad]

theorem pad_act (r) (g : Change a A B) (x : P.T 1 A) :
    P.pad r (P.act g x) = P.act g (P.pad r x) :=
  P.pad_post ..

theorem pad_shift [CharZero K] [a.Air] (r) (x : P.T 1 A) (b : ℝ) :
    P.pad r (P.shift x b) = P.shift (P.pad r x) b :=
  P.pad_act ..

theorem pad_sum (r) (x : P.T 1 A) (y : P.T 1 B) :
    P.pad r (P.sum x y) = P.sum (P.pad r x) (P.pad r y) := by
  rw [sum, pad_sup, pad_post, pad_post, sum]

end

/-! For tensor compatibility introduce a local relation tracking
a row permutation accurately but ignoring the particular rack iso. -/

namespace PadProof

variable {P}

private def Permute (e : Row.Iso A B) (x : P.T r A) (y : P.T s B) : Prop :=
  ∃ g : Rack.Iso r s, P.post (Mat.perm a e) (P.via g x) = y

private lemma Permute.trans {e : Row.Iso A B} {f : Row.Iso B C}
    {x : P.T r A} {y : P.T s B} {z : P.T t C}
    (h : Permute e x y) (k : Permute f y z) : Permute (e.trans f) x z := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨g',rfl⟩ := k
  exact ⟨g.trans g', by rw [via_trans, via_post, ← post_mul, Mat.perm_mul_perm]⟩

private lemma Permute.symm {e : Row.Iso A B} {x : P.T r A} {y : P.T s B}
    (h : Permute e x y) : Permute e.symm y x := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨g.symm, ?_⟩
  rw [via_post, via_symm_via, ← post_mul]
  rw [show Mat.perm a e.symm * Mat.perm a e = 1 from (Change.perm a e).inv_hom, post_one]

private lemma Permute.prod {e : Row.Iso A B} {f : Row.Iso C D} {r' s' : Rack cat}
    {x : P.T r A} {y : P.T s B} {x' : P.T r' C} {y' : P.T s' D}
    (h : Permute e x y) (k : Permute f x' y') :
    Permute (e.prod f) (P.ten x x') (P.ten y y') := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨g',rfl⟩ := k
  refine ⟨g.prod g', ?_⟩
  rw [via_prod_ten, Mat.perm_prod, post_kron_ten]

private lemma rotate (x : P.T r A) (y : P.T s B) (z : P.T t C) :
    Permute (Row.prodAssoc A B C) (P.ten (P.ten x y) z) (P.ten x (P.ten y z)) :=
  ⟨_, P.ten_assoc ..⟩

private lemma swap (x : P.T r A) (y : P.T s B) :
    Permute (Row.prodComm A B) (P.ten x y) (P.ten y x) :=
  ⟨_, P.ten_comm ..⟩

private lemma stay (x : P.T r A) : Permute (.refl A) x x :=
  ⟨.refl r, by rw [via_refl, Mat.perm_refl, post_one]⟩

private lemma padding (r) (x : P.T 1 A) :
    Permute (Row.prodUnit A) (P.ten x (P.o r 1)) (P.pad r x) :=
  ⟨_, rfl⟩

private lemma rerack (e : Rack.Iso r s) (x : P.T r A) :
    Permute (.refl A) x (P.via e x) :=
  ⟨e, by rw [Mat.perm_refl, post_one]⟩

private lemma origins (P : Panel a cat) (r s) :
    Permute (Row.prodUnit 1) (P.ten (P.o r 1) (P.o s 1)) (P.o (r*s) 1) :=
  ⟨.refl _, by rw [via_refl, ten_o, post_perm_o]⟩

private lemma finish {e : Row.Iso A A} {x : P.T r A} {y : P.T 1 A}
    (h : Permute e x (P.pad r y)) (he : ∀ i j, e i j = j) : x = P.pad r y := by
  have ee : e = .refl A := funext fun i => Equiv.ext (he i)
  obtain ⟨g,h⟩ := h
  rw [ee, Mat.perm_refl, post_one] at h
  exact P.via_injective g (h.trans (P.via_pad ..).symm)

end PadProof
open PadProof

/-- Monoidality of padding. -/
public theorem ten_pad (r s) (x : P.T 1 A) (y : P.T 1 B) :
    P.ten (P.pad r x) (P.pad s y) =
      P.pad (r*s) (P.via (Rack.Iso.rightUnit 1) (P.ten x y)) := by
  let u := P.o r 1
  let v := P.o s 1
  have braid := ((rotate u y v).symm.trans ((swap u y).prod (stay v))).trans (rotate ..)
  have h₁ := ((padding r x).symm.prod (padding s y).symm).trans (rotate ..)
  have h₂ := (h₁.trans ((stay x).prod braid)).trans (rotate x y (P.ten u v)).symm
  have h₃ := h₂.trans ((rerack (Rack.Iso.rightUnit 1) (P.ten x y)).prod (origins P r s))
  refine finish (h₃.trans (padding _ _)) ?_
  intro i j
  rfl

end OAI.NumberTheory.BSD.C02.Panel
