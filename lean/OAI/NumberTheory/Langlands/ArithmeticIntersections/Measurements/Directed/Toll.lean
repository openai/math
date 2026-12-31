module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.MultiCost

/-!
# Valuation comparison via wire costs

Also D:prices(3), precomposition and postcomposition rules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
  {p : Price C H} {A B : Ports C} {L : Type} [Finite L] {F : Format (H × ℝ) L} {s : L → ℝ}

/-- Change wires and colors. -/
abbrev Ports.refit (A : Ports C) (x : A.pos → C) (c : A.pos → ℝ≥0) : Ports C :=
  ⟨A.shape,x,A.time,c⟩

namespace Price.Law

variable (hp : p.Law good)
include hp

/-- Precompose on each input wire. -/
theorem pre_wires {f} (hf : Allowed good A B F s f)
    {x : A.pos → C} (hx : ∀ i, good (x i)) (c) (g : ∀ i, Mor (x i) (A.wire i)) :
    p.val (A.refit x c) B F s (fun l => A.shape.map g ≫ₐ f l) ≤
      (∑ i, p.size (c i) (A.color i) (g i)) + p.val A B F s f := by
  have run : Runs (A.refit x c) A (A.shape.map g) :=
    Runs.shape _ _ _ (le_refl A.time)
  apply (hp.pre_cost (D := A.refit x c) hf hx run).trans
  apply le_of_eq
  congr 1
  refine (hp.cost_shape hx hf.1 _ _ _ (le_refl A.time)).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    hp.cost_of_at (.leaf (hx i)) (.leaf (hf.1 i)) .leaf .leaf _

/-- Postcompose on each output wire. -/
theorem post_wires {f} (hf : Allowed good A B F s f)
    {y : B.pos → C} (hy : ∀ i, good (y i)) (d) (g : ∀ i, Mor (B.wire i) (y i)) :
    p.val A (B.refit y d) F s (fun l => f l ≫ₐ B.shape.map g) ≤
      p.val A B F s f + ∑ i, p.size (B.color i) (d i) (g i) := by
  have run : Runs B (B.refit y d) (B.shape.map g) :=
    Runs.shape _ _ _ (le_refl B.time)
  apply (hp.post_cost (D := B.refit y d) hf hy run).trans
  apply le_of_eq
  congr 1
  refine (hp.cost_shape hf.2 hy _ _ _ (le_refl B.time)).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    hp.cost_of_at (.leaf (hf.2 i)) (.leaf (hy i)) .leaf .leaf _

/-- Last input, WLOG by rewire. -/
theorem pre_last {x y : C} {t d f}
    (hf : Allowed good (A ⊗ₚ .leaf y t d) B F s f)
    (hx : good x) (c) (g : Mor x y) :
    p.val (A ⊗ₚ .leaf x t c) B F s (fun l => A.obj ◁ₐ g ≫ₐ f l) ≤
      p.size c d g + p.val (A ⊗ₚ .leaf y t d) B F s f := by
  have run : Runs (.leaf x t c) (.leaf y t d) g := .instant .leaf .leaf _
  apply (hp.pre_cost hf (hf.1.left.pair (.leaf hx)) ((Runs.id A).tensor run)).trans
  rw [hp.cost_tensor hf.1.left hf.1.left (.leaf hx) hf.1.right (Runs.id A) run,
    hp.cost_of_at (.leaf hx) hf.1.right .leaf .leaf]
  gcongr
  exact add_le_of_nonpos_left (hp.cost_id hf.1.left)

/-- Last output. -/
theorem post_last {x y : C} {t c f}
    (hf : Allowed good A (B ⊗ₚ .leaf x t c) F s f)
    (hy : good y) (d) (g : Mor x y) :
    p.val A (B ⊗ₚ .leaf y t d) F s (fun l => f l ≫ₐ B.obj ◁ₐ g) ≤
      p.val A (B ⊗ₚ .leaf x t c) F s f + p.size c d g := by
  have run : Runs (.leaf x t c) (.leaf y t d) g := .instant .leaf .leaf _
  apply (hp.post_cost hf (hf.2.left.pair (.leaf hy)) ((Runs.id B).tensor run)).trans
  rw [hp.cost_tensor hf.2.left hf.2.left hf.2.right (.leaf hy) (Runs.id B) run,
    hp.cost_of_at hf.2.right (.leaf hy) .leaf .leaf]
  gcongr
  exact add_le_of_nonpos_left (hp.cost_id hf.2.left)

theorem refit_le {f} (hf : Allowed good A B F s f)
    {x : A.pos → C} {y : B.pos → C}
    (hx : ∀ i, good (x i)) (hy : ∀ i, good (y i)) (c d)
    (g : ∀ i, Mor (x i) (A.wire i)) (k : ∀ i, Mor (B.wire i) (y i))
    {u : A.pos → ℝ} {v : B.pos → ℝ} (hg : ∀ i, p.size (c i) (A.color i) (g i) ≤ ↑(u i : ℝ))
    (hk : ∀ i, p.size (B.color i) (d i) (k i) ≤ ↑(v i : ℝ)) :
    p.val (A.refit x c) (B.refit y d) F s (fun l =>
      A.shape.map g ≫ₐ f l ≫ₐ B.shape.map k) ≤
        p.val A B F s f + ↑((∑ i, u i) + ∑ i, v i) := by
  have h : Allowed good A (B.refit y d) F s (fun l => f l ≫ₐ B.shape.map k) :=
    ⟨hf.source,hy,hf.scores,fun l => (hf.runs l).seq (.shape _ _ _ (le_refl B.time))⟩
  rw [WithBot.coe_add,WithBot.coe_sum,WithBot.coe_sum, add_left_comm]
  exact (hp.pre_wires h hx c g).trans (add_le_add
    (Finset.sum_le_sum fun i _ => hg i)
    ((hp.post_wires hf hy d k).trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hk i))))

theorem refit_near {f} (hf : Allowed good A B F s f)
    {x : A.pos → C} {y : B.pos → C}
    (hx : ∀ i, good (x i)) (hy : ∀ i, good (y i)) (c d)
    (g : ∀ i, IsoA (x i) (A.wire i)) (k : ∀ i, IsoA (y i) (B.wire i))
    {u : A.pos → ℝ} {v : B.pos → ℝ}
    (hg : ∀ i, p.size (c i) (A.color i) (g i).hom ≤ ↑(u i) ∧
      p.size (A.color i) (c i) (g i).inv ≤ ↑(u i))
    (hk : ∀ i, p.size (d i) (B.color i) (k i).hom ≤ ↑(v i) ∧
      p.size (B.color i) (d i) (k i).inv ≤ ↑(v i)) :
    let a := p.val A B F s f
    let b := p.val (A.refit x c) (B.refit y d) F s (fun l =>
      (A.shape.iso g).hom ≫ₐ f l ≫ₐ (B.shape.iso k).inv)
    let e := (∑ i, u i) + ∑ i, v i
    b ≤ a + ↑e ∧ a ≤ b + ↑e := by
  refine ⟨hp.refit_le hf hx hy c d _ _ (fun i => (hg i).1) (fun i => (hk i).2), ?_⟩
  let f' := fun l => (A.shape.iso g).hom ≫ₐ f l ≫ₐ (B.shape.iso k).inv
  have hf' : Allowed good (A.refit x c) (B.refit y d) F s f' :=
    ⟨hx,hy,hf.scores, fun l =>
      (Runs.shape (fun i => (g i).hom) c _ (le_refl A.time)).seq
        ((hf.runs l).seq (Runs.shape (fun i => (k i).inv) _ d (le_refl B.time)))⟩
  have eq : (fun l => (A.shape.iso g).inv ≫ₐ f' l ≫ₐ (B.shape.iso k).hom) = f := by
    ext; simp [f']
  exact le_trans (le_of_eq (congrArg (p.val A B F s) eq.symm))
    (hp.refit_le hf' hf.source hf.target _ _ _ _ (fun i => (hg i).2) (fun i => (hk i).1))

end Price.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
