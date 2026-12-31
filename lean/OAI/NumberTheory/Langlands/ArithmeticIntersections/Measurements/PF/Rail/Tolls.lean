module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Generic restriction tolls
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open Analysis.Langlands

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}
variable (p : Scene C H good)
variable {L I : Type} [Finite L] [Finite I]

/-- Aggregate toll as the sum of maximal singular numbers. -/
theorem tolls {s : Shape} {X Y : s.pos → C} (f : ∀ i, Mor (X i) (Y i))
    (t : s.pos → ℝ) (c d : s.pos → ℝ≥0)
    (hx : ∀ i, good (X i)) (hy : ∀ i, good (Y i)) :
    p.cost ⟨s,X,t,c⟩ ⟨s,Y,t,d⟩ (s.map f) =
      ∑ i, p.size (c i) (d i) (f i) := by
  induction s with
  | one =>
    obtain rfl : X = fun i => i.elim := Subsingleton.elim ..
    obtain rfl : Y = fun i => i.elim := Subsingleton.elim ..
    obtain rfl : t = fun i => i.elim := Subsingleton.elim ..
    obtain rfl : c = fun i => i.elim := Subsingleton.elim ..
    obtain rfl : d = fun i => i.elim := Subsingleton.elim ..
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact p.law.unit
  | leaf =>
    rw [Fintype.sum_unique]
    exact p.law.cost_of_at (t := t ()) (c := c ()) (d := d ())
      (.leaf (hx ())) (.leaf (hy ())) .leaf .leaf (f ())
  | pair a b ha hb =>
    induction X using Runs.sumFun
    induction Y using Runs.sumFun
    induction t using Runs.sumFun
    induction c using Runs.sumFun
    induction d using Runs.sumFun
    rename_i X X' Y Y' t t' c c' d d'
    refine (p.law.cost_tensor (fun i => hx (.inl i)) (fun i => hy (.inl i))
      (fun i => hx (.inr i)) (fun i => hy (.inr i))
      (Runs.shape (X := X) (Y := Y) (fun i => f (.inl i)) (t := t) c d le_rfl)
      (Runs.shape (X := X') (Y := Y') (fun i => f (.inr i)) (t := t') c' d' le_rfl)).trans ?_
    rw [ha _ _ _ _ (fun i => hx (.inl i)) (fun i => hy (.inl i)),
        hb _ _ _ _ (fun i => hx (.inr i)) (fun i => hy (.inr i))]
    symm; exact Fintype.sum_sum_type _


variable {A B A' B' : Ports C}

private theorem value {a} (ha : A.Good good) (hb : B.Good good) (h : Runs A B a) :
    p.arrow A B (fun _ : L => a) = Probe.scalar (wExtend (p.cost A B a)) := by
  have k : Runnable good A B (fun _ : Unit => a) := ⟨ha, hb, fun _ => h⟩
  rw [← p.pull_arrow k (fun _ => ()), Probe.pull_const, p.point_arrow k]

variable {F : Format (H × ℝ) I} {s : I → ℝ}

theorem token_le {f : L → I → Mor A.obj B.obj} (hf : Legal good A B F s f)
    (ha : A'.Good good) (hb : B'.Good good)
    {a b} (hi : Runs A' A a) (ho : Runs B B' b) :
    p.token A' B' F s (fun l i => a ≫ₐ f l i ≫ₐ b) ≤
      (p.token A B F s f).shift (wExtend (p.cost A' A a + p.cost B B' b)) := by
  have k : Legal good A B' F s (fun l i => f l i ≫ₐ b) :=
    ⟨hf.source,hb,hf.scores,fun _ _ => (hf.runs ..).seq ho⟩
  refine (p.arrow_token_seq ⟨ha,hf.source,fun _ => hi⟩ k).trans ?_
  refine (mul_le_mul' le_rfl (p.token_arrow_seq hf ⟨hf.target,hb,fun _ => ho⟩)).trans ?_
  rw [value p ha hf.source hi, value p hf.target hb ho,
    wExtend_add, mul_left_comm, ← Probe.scalar_add, ← Probe.shift_eq]

/-- Restriction along ports, charged by the individual log sizes. -/
theorem token_restrict {X Y : Shape} {x x' : X.pos → C} {y y' : Y.pos → C}
    {t : X.pos → ℝ} {u : Y.pos → ℝ}
    {a a' : X.pos → ℝ≥0} {b b' : Y.pos → ℝ≥0}
    {f : L → I → Mor (X.eval x) (Y.eval y)}
    (hf : Legal good ⟨X,x,t,a⟩ ⟨Y,y,u,b⟩ F s f)
    (hx : ∀ i, good (x' i)) (hy : ∀ i, good (y' i))
    (g : ∀ i, Mor (x' i) (x i)) (h : ∀ i, Mor (y i) (y' i)) (c : ℝ)
    (hc : (∑ i, p.size (a' i) (a i) (g i)) + ∑ i, p.size (b i) (b' i) (h i) ≤ ↑c) :
    p.token ⟨X,x',t,a'⟩ ⟨Y,y',u,b'⟩ F s
      (fun l i => X.map g ≫ₐ f l i ≫ₐ Y.map h) ≤
    (p.token ⟨X,x,t,a⟩ ⟨Y,y,u,b⟩ F s f).shift ↑c := by
  refine (token_le p hf (A' := ⟨_,_,_,_⟩) (B' := ⟨_,_,_,_⟩)
    hx hy (.shape g a' a le_rfl) (.shape h b b' le_rfl)).trans ?_
  apply Probe.shift_mono le_rfl
  rw [tolls p g _ _ _ hx hf.source, tolls p h _ _ _ hf.target hy,
    ← wExtend_coe, wExtend_le]
  exact hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
