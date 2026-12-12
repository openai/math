module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {E D : Type}

/-- The knowledge rules. See the file header for their meaning. -/
inductive Knows (V : View Plane E) (q : ℕ) :
    {G : Type} → [AddCommGroup G] → (E → G) → (Plane → ℝ) → Prop where
  | zero {G : Type} [AddCommGroup G] {f : Plane → ℝ} :
      Knows V q (0 : E → G) f
  | of_holds {G : Type} [AddCommGroup G] {x : E → G} {f : Plane → ℝ}
      (s : Finset Plane) (hx : ∀ a ∈ s, V.center.Holds a x)
      (hf : ∀ P, f P ≤ 0 ∨ ∃ a ∈ s, f P ≤ ⟪a, P⟫) :
      Knows V q x f
  | weaken_homogeneous {G : Type} [AddCommGroup G] {x : E → G} {f g : Plane → ℝ}
      (hx : Knows V q x f) (hg : ∀ P, g P ≤ 0 ∨ ∃ t : ℝ, 0 < t ∧ t * g P ≤ f (t • P)) :
      Knows V q x g
  | add {G : Type} [AddCommGroup G] {x y : E → G} {f : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y f) : Knows V q (x + y) f
  | neg {G : Type} [AddCommGroup G] {x : E → G} {f : Plane → ℝ}
      (hx : Knows V q x f) : Knows V q (-x) f
  | map {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
      {x : E → G} {f : Plane → ℝ} (hx : Knows V q x f)
      (u : G →+ H) : Knows V q (fun e => u (x e)) f
  | bilinear {G H I : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
      [Finite G] [Finite H] {x : E → G} {y : E → H} {f g h : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y g)
      (u : G →+ H →+ I)
      (hh : ∀ P Q, h (P + Q) ≤ f P + g Q) :
      Knows V q (fun e => u (x e) (y e)) h
  | sup {n : ℕ} {x : E → ZMod (q ^ n)} {f g : Plane → ℝ}
      (hf : Knows V q x f) (hg : Knows V q x g) : Knows V q x (f ⊔ g)

namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}

lemma congr (hx : V.Knows q x f) (heq : ∀ e, x e = y e) : V.Knows q y f :=
  (funext heq : x = y) ▸ hx

lemma weaken_pos (hx : V.Knows q x f) (hg : ∀ P, g P ≤ max (f P) 0) : V.Knows q x g := by
  refine hx.weaken_homogeneous fun P => ?_
  rcases le_sup_iff.mp (hg P) with h | h
  · exact Or.inr ⟨1, zero_lt_one, by simpa using h⟩
  · exact Or.inl h

lemma weaken (hx : V.Knows q x f) (hfg : ∀ P, g P ≤ f P) : V.Knows q x g :=
  hx.weaken_pos (fun P => le_sup_of_le_left (hfg P))

lemma sub (hx : V.Knows q x f) (hy : V.Knows q y f) : V.Knows q (x - y) f := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma at_zero : V.Knows q x 0 :=
  .of_holds ∅ (by simp) (fun _ => Or.inl le_rfl)

lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)

lemma add_inf (hx : V.Knows q x f) (hy : V.Knows q y g) : V.Knows q (x + y) (f ⊓ g) :=
  (hx.weaken (fun _ => inf_le_left)).add (hy.weaken (fun _ => inf_le_right))

lemma sum {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx

lemma sum_apply {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (fun e => ∑ i ∈ s, x i e) f :=
  (sum hx).congr (fun _ => Finset.sum_apply ..)

lemma pi {ι : Type} [Finite ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] {x : E → ∀ i, G i}
    (hx : ∀ i, V.Knows q (fun e => x e i) f) : V.Knows q x f := by
  classical
  let := Fintype.ofFinite ι
  refine (sum_apply (s := Finset.univ)
    (fun i _ => (hx i).map (AddMonoidHom.single G i))).congr ?_
  intro e
  exact Finset.univ_sum_single _

lemma sup_base {x : E → ZMod q} (hf : V.Knows q x f) (hg : V.Knows q x g) :
    V.Knows q x (f ⊔ g) := by
  have hs := fun {x : E → ZMod (q ^ 1)} => Knows.sup (V := V) (x := x) (f := f) (g := g)
  rw [pow_one] at hs
  exact hs hf hg

lemma mul {R : Type} [Ring R] [Finite R] {x y : E → R}
    (hx : V.Knows q x f) (hy : V.Knows q y g)
    (hh : ∀ P Q, h (P + Q) ≤ f P + g Q) :
    V.Knows q (x * y) h :=
  hx.bilinear hy AddMonoidHom.mul hh

lemma const_mul {R : Type} [Ring R] [Finite R] {x : E → R}
    (hx : V.Knows q x f) (a : R) : V.Knows q (fun e => a * x e) f :=
  hx.map (AddMonoidHom.mul a)

lemma zsmul [Finite G] (hx : V.Knows q x f) (n : ℤ) :
    V.Knows q (n • x) f :=
  hx.map (n • AddMonoidHom.id G)

/-- Survives extension of context. -/
lemma comap_of_le (hx : V.Knows q x f)
    (t : D → E) {W : View Plane D} (h : V.comap t ≤ W.center) :
    W.Knows q (x ∘ t) f := by
  induction hx with
  | zero => exact .zero
  | of_holds s hx hf => exact .of_holds s (fun _ ha => (hx _ ha).pull_center h) hf
  | weaken_homogeneous _ hg ih => exact ih.weaken_homogeneous hg
  | add _ _ ih ig => exact ih.add ig
  | neg _ ih => exact ih.neg
  | map _ u ih => exact ih.map u
  | bilinear _ _ u hh ih ig => exact ih.bilinear ig u hh
  | sup _ _ ih ig => exact ih.sup ig

/-- Recovering a summand where the other summands are known.

Specifically we know `x i` on `h` if at each momentum it is already
known there to the required extent, or else the sum and every other
summand are.
-/
lemma recover {ι : Type*} [Fintype ι] {n : ℕ}
    {x : ι → E → ZMod (q ^ n)} {f : ι → Plane → ℝ}
    (hs : V.Knows q (∑ i, x i) g) (hx : ∀ i, V.Knows q (x i) (f i))
    (i : ι)
    (hh : ∀ P, h P ≤ f i P ∨ (h P ≤ g P ∧ ∀ j, j ≠ i → h P ≤ f j P)) :
    V.Knows q (x i) h := by
  classical
  let a P := if h P ≤ f i P then 0 else h P
  have hs' : V.Knows q (∑ i, x i) a := hs.weaken_pos <| by
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left ((hh P).resolve_left hP).1
  have hr : V.Knows q (∑ j ∈ Finset.univ.erase i, x j) a := by
    refine sum fun j hj => (hx j).weaken_pos ?_
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left (((hh P).resolve_left hP).2 j (Finset.mem_erase.mp hj).1)
  have hi : V.Knows q (x i) a := by
    simpa using hs'.sub hr
  refine ((hx i).sup hi).weaken ?_
  intro P
  change h P ≤ max (f i P) (a P)
  unfold a
  split_ifs with hP
  · exact le_sup_of_le_left hP
  · exact le_sup_right

lemma mono_center {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W.center) :
    W.Knows q x f :=
  hx.comap_of_le id h

lemma mono {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W) :
    W.Knows q x f :=
  hx.mono_center (h.trans le_sup_left)

lemma comap (hx : V.Knows q x f) (t : D → E) :
    (V.comap t).Knows q (x ∘ t) f :=
  hx.comap_of_le t le_sup_left

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
