module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Patch
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import Mathlib.Data.Fintype.BigOperators

/-!
# Strands: thin compatible restrictions

Basic constructors (structural maps are strands), composition and product.
Consequently the number of strands needed for a restriction is submultiplicative
both in composition and product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements

variable {C : Ac.{0}} [Tensor C] {K : Canvas C}

variable {X X' Y Y' Z : Panel K}
variable {f : Mat X.space Y.space}

omit [Tensor C] in
theorem Mat.seq_ne {A B D : Space C} {f : Mat A B} {g : Mat B D} {x z}
    (h : (f ≫ₛ g) x z ≠ 0) :
    ∃ y, f x y ≠ 0 ∧ g y z ≠ 0 := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, fun e => hy (by simp [e]), fun e => hy (by simp [e])⟩

namespace Strand

variable (hv : K.Valid)
include hv

theorem make (hx : X.Good) (hy : Y.Good)
    (row : ∀ x y y', f x y ≠ 0 → f x y' ≠ 0 → y = y')
    (col : ∀ x x' y, f x y ≠ 0 → f x' y ≠ 0 → x = x')
    (cost : ∀ x y, f x y ≠ 0 → K.allows (f x y) (Y.score y - X.score x))
    (state : ∀ {I : Type} [Finite I] (l : I → X.space.abc) (r : I → Y.space.abc),
      (∀ i, f (l i) (r i) ≠ 0) → X.state.pull l = Y.state.pull r) :
    Strand X Y f := by
  refine ⟨row _ _ _, col _ _ _, ?_, state⟩
  intro x y
  by_cases h : f x y = 0
  · rw [h]; exact hv.zero hx.port hy.port _
  · exact cost x y h

theorem zero (hx : X.Good) (hy : Y.Good) : Strand X Y 0 := by
  refine make hv hx hy (by simp) (by simp) (by simp) ?_
  intro I _ l r h
  have : IsEmpty I := ⟨fun i => h i rfl⟩
  exact Subsingleton.elim _ _

theorem seq {g : Mat Y.space Z.space} (hf : Strand X Y f) (hg : Strand Y Z g)
    (hx : X.Good) (hy : Y.Good) (hz : Z.Good) :
    Strand X Z (f ≫ₛ g) := by
  refine make hv hx hz ?_ ?_ ?_ ?_
  · intro x z z' h h'
    obtain ⟨y, h1, h2⟩ := Mat.seq_ne h
    obtain ⟨y', h1', h2'⟩ := Mat.seq_ne h'
    obtain rfl := hf.row h1 h1'
    exact hg.row h2 h2'
  · intro x x' z h h'
    obtain ⟨y, h1, h2⟩ := Mat.seq_ne h
    obtain ⟨y', h1', h2'⟩ := Mat.seq_ne h'
    obtain rfl := hg.col h2 h2'
    exact hf.col h1 h1'
  · intro x z h
    obtain ⟨y, h1, -⟩ := Mat.seq_ne h
    rw [Mat.seq_apply, Finset.sum_eq_single y]
    · have w := hv.seq hx.port hy.port hz.port (hf.cost x y) (hg.cost y z)
      rwa [add_comm, sub_add_sub_cancel] at w
    · intro y' _ hy'
      rw [show f x y' = 0 by by_contra ne; exact hy' (hf.row ne h1), Mor.zero_seq]
    · simp
  · intro I _ x z h
    choose y h1 h2 using fun i => Mat.seq_ne (h i)
    exact (hf.state x y h1).trans (hg.state y z h2)

theorem tensor {g : Mat X'.space Y'.space} (hf : Strand X Y f) (hg : Strand X' Y' g)
    (hx : X.Good) (hy : Y.Good) (hx' : X'.Good) (hy' : Y'.Good) :
    Strand (X*X') (Y*Y') (f ⊗ₛ g) := by
  have ne {x y} (h : (f ⊗ₛ g) x y ≠ 0) : f x.1 y.1 ≠ 0 ∧ g x.2 y.2 ≠ 0 :=
    ⟨fun e => h (by simp [Mat.tensor_apply, e]), fun e => h (by simp [Mat.tensor_apply, e])⟩
  constructor
  · intro _ _ _ h h'
    exact Prod.ext (hf.row (ne h).1 (ne h').1) (hg.row (ne h).2 (ne h').2)
  · intro _ _ _ h h'
    exact Prod.ext (hf.col (ne h).1 (ne h').1) (hg.col (ne h).2 (ne h').2)
  · intro x y
    have w := hv.mul hx.port hx'.port hy.port hy'.port (hf.cost x.1 y.1) (hg.cost x.2 y.2)
    rwa [← add_sub_add_comm] at w
  · intro I _ x y h
    simp only [Panel.mul_state, State.pull_sup, ← State.pull_comp]
    exact congrArg₂ _ (hf.state _ _ fun i => (ne (h i)).1) (hg.state _ _ fun i => (ne (h i)).2)

theorem shift (hf : Strand X Y f) {a b : ℝ} (h : a ≤ b) :
    Strand (X.shift a) (Y.shift b) f := by
  refine ⟨hf.row, hf.col, ?_, hf.state⟩
  intro x y
  apply hv.mono _ (hf.cost x y)
  change _ ≤ Y.score y + b - (X.score x + a)
  rw [add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr h)

/-- Enough to check the state on a larger label correspondence. -/
theorem graph (hx : X.Good) (hy : Y.Good) {I : Type} [Finite I]
    {l : I → X.space.abc} {r : I → Y.space.abc}
    (il : Function.Injective l) (ir : Function.Injective r)
    (st : X.state.pull l = Y.state.pull r)
    (cost : ∀ i, K.allows (f (l i) (r i)) (Y.score (r i) - X.score (l i)))
    (support : ∀ x y, f x y ≠ 0 → ∃ i, l i = x ∧ r i = y) :
    Strand X Y f := by
  refine make hv hx hy ?_ ?_ ?_ ?_
  · intro x y y' h h'
    obtain ⟨i,rfl,rfl⟩ := support _ _ h
    obtain ⟨j,hj,rfl⟩ := support _ _ h'
    rw [il hj]
  · intro x x' y h h'
    obtain ⟨i,rfl,rfl⟩ := support _ _ h
    obtain ⟨j,rfl,hj⟩ := support _ _ h'
    rw [ir hj]
  · intro x y h
    obtain ⟨i,rfl,rfl⟩ := support _ _ h
    exact cost i
  · intro J _ x y h
    choose e he he' using fun j => support _ _ (h j)
    rw [← show l ∘ e = x from funext he, ← show r ∘ e = y from funext he',
      State.pull_comp, State.pull_comp, st]

theorem jump (hx : X.Good) (hy : Y.Good) {e : X.space.abc → Y.space.abc}
    {a : Mor X.space.port Y.space.port} (inj : Function.Injective e)
    (st : X.state = Y.state.pull e) (cost : ∀ x, K.allows a (Y.score (e x) - X.score x)) :
    Strand X Y (.jump e a) :=
  graph hv hx hy Function.injective_id inj (by simpa) (by simpa [Mat.jump])
    fun x y h => ⟨x, rfl, by by_contra ne; exact h (by simp [Mat.jump, ne])⟩

theorem jump_of_score (hx : X.Good) (hy : Y.Good) {e : X.space.abc → Y.space.abc}
    {a : Mor X.space.port Y.space.port} (inj : Function.Injective e)
    (st : X.state = Y.state.pull e) (score : ∀ x, X.score x = Y.score (e x)) (cost : K.allows a 0) :
    Strand X Y (.jump e a) :=
  jump hv hx hy inj st fun x => by rwa [score, sub_self]

theorem id (hx : X.Good) : Strand X X (.id _) :=
  jump_of_score hv hx hx Function.injective_id (State.pull_id _).symm (fun _ => rfl) (hv.id hx.port)

theorem inl (hx : X.Good) (hy : Y.Good) :
    Strand X (X.sum Y) .inl :=
  jump_of_score hv hx (hx.sum hy hv) Sum.inl_injective
    (by rw [Panel.sum_state, Mosaic.paste_inl]) (fun _ => rfl) (hv.inl hx.port hy.port)

theorem fst (hx : X.Good) (hy : Y.Good) :
    Strand (X.sum Y) X .fst := by
  refine graph hv (hx.sum hy hv) hx Sum.inl_injective Function.injective_id
    (by rw [Panel.sum_state, Mosaic.paste_inl, State.pull_id]) ?_ ?_
  · intro i
    simp only [id_eq, Mat.fst, ↓reduceIte]
    change K.allows _ (X.score i - X.score i)
    rw [sub_self]
    exact hv.fst hx.port hy.port
  · intro x y h
    exact ⟨y, Eq.symm (by by_contra ne; exact h (ite_eq_right ne)), rfl⟩

theorem inr (hx : X.Good) (hy : Y.Good) :
    Strand Y (X.sum Y) .inr :=
  jump_of_score hv hy (hx.sum hy hv) Sum.inr_injective
    (by rw [Panel.sum_state, Mosaic.paste_inr]) (fun _ => rfl) (hv.inr hx.port hy.port)

theorem snd (hx : X.Good) (hy : Y.Good) :
    Strand (X.sum Y) Y .snd := by
  refine graph hv (hx.sum hy hv) hy Sum.inr_injective Function.injective_id
    (by rw [Panel.sum_state, Mosaic.paste_inr, State.pull_id]) ?_ ?_
  · intro i
    simp only [id_eq, Mat.snd, ↓reduceIte]
    change K.allows _ (Y.score i - Y.score i)
    rw [sub_self]
    exact hv.snd hx.port hy.port
  · intro x y h
    exact ⟨y, Eq.symm (by by_contra ne; exact h (ite_eq_right ne)), rfl⟩

theorem iso (hx : X.Good) (hy : Y.Good) {e : X.space.Iso Y.space}
    (st : X.state = Y.state.pull e.re)
    (score : ∀ x, X.score x = Y.score (e.re x)) (free : K.Free e.port) :
    Strand X Y e.hom ∧ Strand Y X e.inv := by
  refine ⟨jump_of_score hv hx hy e.re.injective st score free.1,
    jump_of_score hv hy hx (e := e.re.symm) e.re.symm.injective ?_ ?_ free.2⟩
  · rw [st, ← State.pull_comp, Equiv.self_comp_symm, State.pull_id]
  · intro y
    rw [score, Equiv.apply_symm_apply]

theorem assoc (hx : X.Good) (hy : Y.Good) (hz : Z.Good) :
    Strand ((X*Y)*Z) (X*(Y*Z)) (Space.Iso.assoc ..).hom ∧
    Strand (X*(Y*Z)) ((X*Y)*Z) (Space.Iso.assoc ..).inv := by
  refine iso hv ((hx.mul hy hv).mul hz hv) (hx.mul (hy.mul hz hv) hv)
    ?_ ?_ (hv.assoc hx.port hy.port hz.port)
  · simp only [Panel.mul_state, State.pull_sup, ← State.pull_comp, sup_assoc]
    rfl
  · intro x
    exact add_assoc (X.score x.1.1) (Y.score x.1.2) (Z.score x.2)

theorem braid (hx : X.Good) (hy : Y.Good) :
    Strand (X*Y) (Y*X) (Space.Iso.braid ..).hom ∧
    Strand (Y*X) (X*Y) (Space.Iso.braid ..).inv := by
  refine iso hv (hx.mul hy hv) (hy.mul hx hv) ?_ ?_ (hv.braid hx.port hy.port)
  · simp only [Panel.mul_state, State.pull_sup, ← State.pull_comp]
    rw [sup_comm]
    rfl
  · intro x
    exact add_comm (X.score x.1) (Y.score x.2)

theorem lunit (hx : X.Good) :
    Strand (1*X) X (Space.Iso.lunit _).hom ∧ Strand X (1*X) (Space.Iso.lunit _).inv := by
  refine iso hv ((Panel.Good.one hv).mul hx hv) hx ?_ ?_ (hv.lunit hx.port)
  · rw [Panel.mul_state, Panel.one_state, State.pull_bot, bot_sup_eq]
    rfl
  · intro x
    exact zero_add (X.score x.2)

theorem runit (hx : X.Good) :
    Strand (X*1) X (Space.Iso.runit _).hom ∧ Strand X (X*1) (Space.Iso.runit _).inv := by
  refine iso hv (hx.mul (Panel.Good.one hv) hv) hx ?_ ?_ (hv.runit hx.port)
  · rw [Panel.mul_state, Panel.one_state, State.pull_bot, sup_bot_eq]
    rfl
  · intro x
    exact add_zero (X.score x.1)

end Strand

namespace Mat

variable {A B D A' B' : Space C} {I : Type} [Fintype I]

omit [Tensor C] in
theorem sum_seq (f : I → Mat A B) (g : Mat B D) :
    (∑ i, f i) ≫ₛ g = ∑ i, f i ≫ₛ g :=
  map_sum (show Mat A B →+ Mat A D from .mk' (· ≫ₛ g) (fun _ _ => add_seq ..)) _ _

omit [Tensor C] in
theorem seq_sum (f : Mat A B) (g : I → Mat B D) :
    f ≫ₛ (∑ i, g i) = ∑ i, f ≫ₛ g i :=
  map_sum (show Mat B D →+ Mat A D from .mk' (f ≫ₛ ·) (fun _ _ => seq_add ..)) _ _

theorem sum_tensor (f : I → Mat A B) (g : Mat A' B') :
    (∑ i, f i) ⊗ₛ g = ∑ i, f i ⊗ₛ g :=
  map_sum (show Mat A B →+ Mat (A*A') (B*B') from .mk' (· ⊗ₛ g) (fun _ _ => add_tensor ..)) _ _

theorem tensor_sum (f : Mat A B) (g : I → Mat A' B') :
    f ⊗ₛ (∑ i, g i) = ∑ i, f ⊗ₛ g i :=
  map_sum (show Mat A' B' →+ Mat (A*A') (B*B') from .mk' (f ⊗ₛ ·) (fun _ _ => tensor_add ..)) _ _

omit [Tensor C] in
theorem sum_apply (f : I → Mat A B) (x y) :
    (∑ i, f i) x y = ∑ i, f i x y :=
  map_sum (AddMonoidHom.mk' (fun g : Mat A B => g x y) (fun _ _ => rfl)) _ _

end Mat

omit [Tensor C] in
theorem Strand.weave (hf : Strand X Y f) : Weave X Y f 1 :=
  ⟨fun _ => f, fun _ => hf, by simp⟩

namespace Weave

variable {m n : ℕ}

omit [Tensor C] in
theorem of_sum {I : Type} [Fintype I] (hc : Fintype.card I = n)
    (g : I → Mat X.space Y.space) (hg : ∀ i, Strand X Y (g i)) (he : f = ∑ i, g i) :
    Weave X Y f n :=
  let e := (Fintype.equivFinOfCardEq hc).symm
  ⟨fun i => g (e i), fun _ => hg _, he.trans (e.sum_comp g).symm⟩

omit [Tensor C] in
theorem add {g} (hf : Weave X Y f m) (hg : Weave X Y g n) : Weave X Y (f + g) (m+n) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  exact of_sum (by simp) (Sum.elim u v) (by rintro (_|_); exact hu _; exact hv _) (by simp)

variable (hv : K.Valid)
include hv

theorem zero (hx : X.Good) (hy : Y.Good) (n) : Weave X Y 0 n :=
  ⟨fun _ => 0, fun _ => Strand.zero hv hx hy, by simp⟩

theorem mono (hf : Weave X Y f m) (hx : X.Good) (hy : Y.Good) (h : m ≤ n) : Weave X Y f n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hf.add (zero hv hx hy k)

theorem seq {g} (hf : Weave X Y f m) (hg : Weave Y Z g n)
    (hx : X.Good) (hy : Y.Good) (hz : Z.Good) :
    Weave X Z (f ≫ₛ g) (m*n) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv',rfl⟩ := hg
  refine of_sum (by simp) (fun i : Fin m × Fin n => u i.1 ≫ₛ v i.2)
    (fun i => (hu i.1).seq hv (hv' i.2) hx hy hz) ?_
  rw [Mat.sum_seq, Fintype.sum_prod_type]
  simp only [Mat.seq_sum]

theorem tensor {g} (hf : Weave X Y f m) (hg : Weave X' Y' g n)
    (hx : X.Good) (hy : Y.Good) (hx' : X'.Good) (hy' : Y'.Good) :
    Weave (X*X') (Y*Y') (f ⊗ₛ g) (m*n) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv',rfl⟩ := hg
  refine of_sum (by simp) (fun i : Fin m × Fin n => u i.1 ⊗ₛ v i.2)
    (fun i => (hu i.1).tensor hv (hv' i.2) hx hy hx' hy') ?_
  rw [Mat.sum_tensor, Fintype.sum_prod_type]
  simp only [Mat.tensor_sum]

theorem shift (hf : Weave X Y f n) {a b : ℝ} (h : a ≤ b) :
    Weave (X.shift a) (Y.shift b) f n := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨u, fun i => (hu i).shift hv h, rfl⟩

end Weave
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
