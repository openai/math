module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size

/-! Changing palettes and times for all ports. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable {A B : Ports C} {L : Type} [Finite L] {F : Format (H × ℝ) L} {s : L → ℝ}

@[elab_as_elim]
private theorem oneFun {α : Type} {motive : (Shape.one.pos → α) → Prop}
    (f : Shape.one.pos → α) (h : motive Empty.elim) : motive f := by
  rw [Subsingleton.elim f Empty.elim]
  exact h

namespace Price.Law
variable {p : Price C H} (hp : p.Law good)
include hp

theorem cost_shape {r : Shape} {X Y : r.pos → C}
    (hx : ∀ i, good (X i)) (hy : ∀ i, good (Y i))
    (f : ∀ i, Mor (X i) (Y i)) {t u : r.pos → ℝ} (c d : r.pos → ℝ≥0) (h : t ≤ u) :
    p.cost ⟨r, X, t, c⟩ ⟨r, Y, u, d⟩ (r.map f) =
      ∑ i, p.cost (.leaf (X i) (t i) (c i)) (.leaf (Y i) (u i) (d i)) (f i) := by
  induction r with
  | one =>
    induction X using oneFun
    induction Y using oneFun
    induction t using oneFun
    induction u using oneFun
    induction c using oneFun
    induction d using oneFun
    rw [Fintype.sum_empty]
    exact hp.unit
  | leaf =>
    rw [Fintype.sum_unique]
    rfl
  | pair r s hr hs =>
    induction X using Runs.sumFun
    induction Y using Runs.sumFun
    induction t using Runs.sumFun
    induction u using Runs.sumFun
    induction c using Runs.sumFun
    induction d using Runs.sumFun
    rename_i X X' Y Y' t t' u u' c c' d d'
    have h₁ : t ≤ u := fun i => h (.inl i)
    have h₂ : t' ≤ u' := fun i => h (.inr i)
    have x₁ : ∀ i, good (X i) := fun i => hx (.inl i)
    have y₁ : ∀ i, good (Y i) := fun i => hy (.inl i)
    have x₂ : ∀ i, good (X' i) := fun i => hx (.inr i)
    have y₂ : ∀ i, good (Y' i) := fun i => hy (.inr i)
    let f₁ : ∀ i, Mor (X i) (Y i) := fun i => f (.inl i)
    let f₂ : ∀ i, Mor (X' i) (Y' i) := fun i => f (.inr i)
    refine (hp.cost_tensor (by exact x₁) (by exact y₁) (by exact x₂) (by exact y₂)
       (.shape f₁ c d h₁) (.shape f₂ c' d' h₂)).trans ?_
    refine (congrArg₂ (· + ·) (hr x₁ y₁ f₁ c d h₁) (hs x₂ y₂ f₂ c' d' h₂)).trans ?_
    symm; exact Fintype.sum_sum_type _

theorem cost_adjust (a : A.Good good) {t u : A.pos → ℝ} (c d : A.pos → ℝ≥0) (h : t ≤ u) :
    p.cost ((A.retime t).recolor c) ((A.retime u).recolor d) (aid A.obj) =
      ∑ i, p.cost (.leaf (A.wire i) (t i) (c i)) (.leaf (A.wire i) (u i) (d i)) (aid _) := by
  rw [← show A.shape.map (fun i => aid (A.wire i)) = aid A.obj from Shape.map_aid _ _]
  exact hp.cost_shape a a _ c d h

theorem adjust_le {f} (hf : Allowed good A B F s f) {t u} (ht : t ≤ A.time) (hu : B.time ≤ u)
    (c : A.pos → ℝ≥0) (d : B.pos → ℝ≥0) :
    p.val ((A.retime t).recolor c) ((B.retime u).recolor d) F s f ≤ p.val A B F s f +
      (∑ i, p.cost (.leaf (A.wire i) (t i) (c i))
        (.leaf (A.wire i) (A.time i) (A.color i)) (aid _)) +
      (∑ i, p.cost (.leaf (B.wire i) (B.time i) (B.color i))
        (.leaf (B.wire i) (u i) (d i)) (aid _)) := by
  let D := (A.retime t).recolor c
  let E := (B.retime u).recolor d
  have a : Runs D A (aid _) := .adjust A _ _ ht
  have b : Runs B E (aid _) := .adjust B _ _ hu
  have hf' : Allowed good D B F s f :=
    ⟨hf.source, hf.target, hf.scores, fun i => by simpa using a.seq (hf.runs i)⟩
  rw [← hp.cost_adjust hf.source _ _ ht, ← hp.cost_adjust hf.target _ _ hu,
    add_comm (p.val A B ..)]
  have h₁ := hp.pre_cost hf hf'.source a
  have h₂ := hp.post_cost hf' (D := E) hf.target b
  simp only [Mor.aid_seq, Mor.seq_aid] at h₁ h₂
  exact h₂.trans (add_le_add_left h₁ _)

theorem recolor_le {f} (hf : Allowed good A B F s f)
    (c : A.pos → ℝ≥0) (d : B.pos → ℝ≥0) :
    p.val (A.recolor c) (B.recolor d) F s f ≤ p.val A B F s f +
      (∑ i, p.size (c i) (A.color i) (aid (A.wire i))) +
      (∑ i, p.size (B.color i) (d i) (aid (B.wire i))) := by
  refine (hp.adjust_le hf le_rfl le_rfl c d).trans_eq ?_
  refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_
  · exact Finset.sum_congr rfl fun i _ =>
      hp.cost_of_at (.leaf (hf.source i)) (.leaf (hf.source i)) .leaf .leaf _
  · exact Finset.sum_congr rfl fun i _ =>
      hp.cost_of_at (.leaf (hf.target i)) (.leaf (hf.target i)) .leaf .leaf _

theorem paint_le {f} (hf : Allowed good A B F s f) (c d : ℝ≥0) :
    p.val (A.paint d) (B.paint d) F s f ≤ p.val (A.paint c) (B.paint c) F s f +
      (∑ i, p.size d c (aid (A.wire i))) + (∑ i, p.size c d (aid (B.wire i))) := by
  have h : Allowed good (A.paint c) (B.paint c) F s f :=
    ⟨hf.source, hf.target, hf.scores, fun i => (hf.runs i).paint c⟩
  simpa only [Ports.vectors_eq]
    using hp.recolor_le h (A.paint d).color (B.paint d).color

end Price.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
