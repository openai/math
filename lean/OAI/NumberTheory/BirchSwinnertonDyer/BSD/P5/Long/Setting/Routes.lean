module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fit

/-!
# Routes and other estimates from long tag quality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
open P3.Stars P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound CategoryTheory

lemma Setting.stock_fit {I : Type} (H : I → Setting) {u : I → ℝ} {n : I → ℤ}
    (hn : Lin u (fun i => (n i : ℝ)))
    (hT : Lin u (fun i => (H i).T))
    {p : I → Aster ℝ Unit → Prop} {a : ∀ i, Slice.Test (p i)}
    (h : ∀ i, (H i).Stock (n i) (a i)) :
    Slice.Test.Fit u a :=
  .of_control (stock_control H hn.poly hT h) (stock_lin H hn h)
    ⟨_, fun i _ => (h i).mass⟩

namespace Setting

section Eval

variable {C : Type*} [Category* C] [Preadditive C]
  {g : Setting} (X : g.Brine C)

lemma eval_cast {c} {a b} (p : Expr (g.StepAt c) a b) :
    (g.castExpr p).eval X.val = p.eval (g.localize c X).val := by
  rw [castExpr,Expr.eval_reindex]
  apply Expr.collect_congr
  suffices ∀ w : Word (g.StepAt c) a b, w.eval (X.val.pre g.global
      (Pond.Step.restrict (g.on_le c))) = w.eval (g.localize c X).val from
    fun _ _ => this _

  clear p
  intro w
  induction w with
  | nil => rfl
  | snoc w e ih =>
    rw [Word.eval,Word.eval,ih]
    congr 1
    exact (X.restrict_step _ _).symm

lemma Taste.eval_expr {n} {i j} (p : g.Taste n i j) :
    p.expr.eval X.val =
      p.pre.eval (g.localize _ X).val ≫ X.arr p.entrance ≫
      p.middle.eval (g.localize _ X).val ≫ X.arr p.exit ≫
      p.post.eval (g.localize _ X).val := by
  erw [expr,Expr.eval_comp,Expr.eval_comp,Expr.eval_comp,Expr.eval_comp,Expr.eval_single,
    Expr.eval_single,eval_cast,eval_cast,eval_cast]
  rfl

lemma eval_whole (n : ℤ) (i j : Rope.Center n) :
    (g.whole n i j).eval X.val = ∑ t, (g.taste n i j t).expr.eval X.val :=
  Expr.eval_sum ..

end Eval

namespace Taste.Quality
variable {g : Setting} {n : ℤ} {i j : Rope.Center n} {p : g.Taste n i j} (q : p.Quality)
include q

/-- Integer delay decomposition, satisfying the strict upper bounds
also after padding short intervals. -/
lemma delays :
    ∃ a b : ℤ, a < p.enter.lo ∧ p.enter.upper < a + 2 ∧
      b < p.leave.lo ∧ p.leave.upper < b + 2 ∧
      (a : ℝ) + b ∈ Set.Icc (0.08 * g.T) (2 * g.T - 6) := by
  let int (x : ℝ) : ℤ := ⌈x⌉ - 1
  have d (x : ℝ) : (int x : ℝ) < x ∧ x ≤ int x + 1 := by
    unfold int
    push_cast
    constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]
  obtain ⟨e,f⟩ := d p.enter.lo
  obtain ⟨u,v⟩ := d p.leave.lo
  rw [Pond.Step.upper_move _ q.enter.change, Pond.Step.upper_move _ q.leave.change]
  refine ⟨_,_,e, by apply max_lt <;> linarith [q.enter.narrow],
    u, by apply max_lt <;> linarith [q.leave.narrow], ?_, ?_⟩
  · linarith [q.enter_early,q.leave_lo]
  · linarith [q.enter_late,q.leave_late,p.enter.lo_le_hi,p.leave.lo_le_hi]

lemma gap : 0.08 * g.T ≤ p.enter.lo + p.leave.lo := by
  obtain ⟨_,_,a,-,b,-,c,-⟩ := q.delays
  linarith

lemma tight : p.enter.upper + p.leave.upper ≤ 2 * g.T := by
  obtain ⟨_,_,-,a,-,b,-,c⟩ := q.delays
  linarith

end Taste.Quality

variable {I : Type}

/-- Uniformity parameters for fixed or varying horizons. -/
structure Guide (u v : I → ℝ) (g : I → Setting) (n : I → ℤ) : Prop where
  hv : Poly u v
  hT : Lin v (fun i => (g i).T)
  hn : Poly u (fun i => (n i : ℝ))

namespace Guide

variable {u v : I → ℝ} {g : I → Setting} {n : I → ℤ}
    (h : Guide u v g n)
include h

lemma comp {J : Type} (f : J → I) : Guide (u ∘ f) (v ∘ f) (g ∘ f) (n ∘ f) :=
  ⟨h.hv.comp f,h.hT.comp f,h.hn.comp f⟩

lemma poly_T : Poly u (fun i => (g i).T) := h.hT.poly.mono h.hv

lemma low : Poly u (fun i => 0.08 * (g i).T) := (Poly.const _ _).mul h.poly_T
lemma high : Poly u (fun i => 2 * (g i).T) := (Poly.const _ _).mul h.poly_T

lemma tag_card : Poly u (fun i => (Fintype.card (g i).Tags : ℝ)) :=
  (Horizon.lin_tags.poly.comp (fun i => (g i).toHorizon)).mono h.poly_T

lemma control {p : I → Aster ℝ Unit → Prop} {a : ∀ i, Slice.Test (p i)}
    (ha : ∀ i, (g i).Stock (n i) (a i)) : Slice.Test.Control u v a :=
  Setting.stock_control _ h.hn h.hT ha

section FixedCenter

variable {c : I → ℝ} {a b : ∀ i, ((g i).rack (c i)).Test}
    {p : ∀ i, Expr ((g i).StepAt (c i)) (a i) (b i)}
    (s : ∀ i, (g i).Size (n i) (budget (n i)) (p i))
include s

lemma local_route : Pond.Route u v (fun _ => 0) (fun _ => 0) p := by
  refine .fixed (h.control fun i => (s i).src) (h.control fun i => (s i).dst)
    ?_ (poly_budget h.hn) (fun i => (s i).card) (fun i => (s i).length) ?_
  · intro J f x y e he
    have k j := (s _).edge _ (he j)
    exact ⟨(h.comp f).control (fun j => (k j).2.1),
      (h.comp f).control (fun j => (k j).2.2), fun j => (k j).1⟩

  · intro i
    rw [Expr.all_edges]
    exact fun _ _ => (Rack.Test.root _).trans (Rack.Test.root _).symm

lemma fixed : Pond.Route u v (fun _ => 0) (fun _ => 0)
    (fun i => (g i).castExpr (p i)) := by
  refine .fixed (h.control fun i => stock_global (s i).src)
    (h.control fun i => stock_global (s i).dst) ?_ (poly_budget h.hn) ?_ ?_ ?_
  · intro J f x y e he
    have k j := (s _).cast_edge _ (he j)
    exact ⟨(h.comp f).control (fun j => (k j).2.1),
      (h.comp f).control (fun j => (k j).2.2), fun j => (k j).1⟩
  · intro i; simpa [castExpr] using (s i).card
  · intro i; simpa [castExpr,Expr.all_reindex] using (s i).length
  · intro i
    rw [Expr.all_edges,castExpr,Expr.edges_reindex]
    intro x y _ _
    exact (Rack.Test.root x).trans (Rack.Test.root y).symm

end FixedCenter

variable {src dst : ∀ i, Rope.Center (n i)}
section Quality

variable {p : ∀ i, (g i).Taste (n i) (src i) (dst i)} (q : ∀ i, (p i).Quality)
include q

lemma enter : Pond.Route u v (fun i => (p i).enter.lo) (fun i => (p i).enter.upper)
    (fun i => Expr.single (p i).enter) :=
  .single h.hv _ (h.control fun i => (q i).enter.src) (h.control fun i => (q i).enter.dst)
    (fun _ => Pond.Step.simple_arr _)

lemma leave : Pond.Route u v (fun i => (p i).leave.lo) (fun i => (p i).leave.upper)
    (fun i => Expr.single (p i).leave) :=
  .single h.hv _ (h.control fun i => (q i).leave.src) (h.control fun i => (q i).leave.dst)
    (fun _ => Pond.Step.simple_arr _)

lemma pre : Pond.Route u v (fun _ => 0) (fun _ => 0)
    (fun i => (g i).castExpr (p i).pre) :=
  h.fixed (fun i => (q i).pre)

lemma middle : Pond.Route u v (fun _ => 0) (fun _ => 0)
    (fun i => (g i).castExpr (p i).middle) :=
  h.fixed (fun i => (q i).middle)

lemma post : Pond.Route u v (fun _ => 0) (fun _ => 0)
    (fun i => (g i).castExpr (p i).post) :=
  h.fixed (fun i => (q i).post)


lemma expr_turns : Pond.Route u v (fun i => (p i).enter.lo + (p i).leave.lo)
    (fun i => (p i).enter.upper + (p i).leave.upper) (fun i => (p i).expr) := by
  have w := (h.pre q).comp <| (h.enter q).comp <| (h.middle q).comp <|
    (h.leave q).comp (h.post q)
  simp only [zero_add,add_zero] at w
  exact w

lemma expr : Pond.Route u v (fun i => 0.08 * (g i).T)
    (fun i => 2 * (g i).T) (fun i => (p i).expr) :=
  (h.expr_turns q).widen h.low h.high (fun i => (q i).gap) (fun i => (q i).tight)

end Quality

variable (src dst)

lemma taste (t : ∀ i, (g i).Tags) :
    Pond.Route u v (fun i => 0.08 * (g i).T)
      (fun i => 2 * (g i).T) (fun i => ((g i).taste _ (src i) (dst i) (t i)).expr) :=
  h.expr (fun i => (g i).taste_quality ..)

lemma cell : Slice.Test.Control u v (fun i => (g i).cell (n i) (src i)) :=
  h.control fun i => (g i).cell_stock ..

lemma whole :
    Pond.Route u v (fun i => 0.08 * (g i).T)
      (fun i => 2 * (g i).T) (fun i => (g i).whole (n i) (src i) (dst i)) :=
  .sum (h.cell src) (h.cell dst) h.low h.high (fun i => by linarith [(g i).large]) h.tag_card
    (fun i t => ((g i).taste (n i) (src i) (dst i) t).expr)
    ((h.comp (fun x : Σ i, (g i).Tags => x.1)).taste (fun x => src x.1)
      (fun x => dst x.1) (fun x => x.2))

end Guide
end Setting
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
