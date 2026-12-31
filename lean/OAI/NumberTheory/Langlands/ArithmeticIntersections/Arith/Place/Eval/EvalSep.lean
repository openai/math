module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Band

/-!
# Separating lengths
Lengths on windows of bounded-slope bundles separate evaluations.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac
variable {R : Arith} {v : R.Place}

private theorem size (e : v.Eval) (a b : ℝ) (A : R.Bundle) :
    e.len (v.reduce a b A.obj) = width a b * A.rank := by
  rw [v.reduce_obj, e.len_tensor A (v.isLocal_window a b),
    e.isState.window, mul_comm]

private def Delta (e f : v.Eval) (a b : ℝ) (A : R.Bundle) (D : ℝ) : Prop :=
  ∀ {X} (p : Mor (v.reduce a b A.obj) X), p.Epic → |e.len X - f.len X| ≤ D

private theorem epi (e : v.Eval) {a b : ℝ} {A : R.Bundle} {X}
    (p : Mor (v.reduce a b A.obj) X) (hp : p.Epic) :
    e.len p.ker.obj + e.len X = width a b * A.rank := by
  have s : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  rw [← e.len_exact (v.isLocal_reduce ..) s, size]

private theorem basic (e f : v.Eval) (a b : ℝ) (A : R.Bundle) :
    Delta e f a b A (width a b * A.rank) := by
  intro X p hp
  rw [abs_le]
  constructor
  · linarith [e.len_nonneg X, epi f p hp, f.len_nonneg p.ker.obj]
  · linarith [f.len_nonneg X, epi e p hp, e.len_nonneg p.ker.obj]

private theorem step {e f : v.Eval} {a b : ℝ} {A B C : R.Bundle}
    {i : Mor A.obj B.obj} {q : Mor B.obj C.obj} (s : ShortExactA i q)
    {x y : ℝ} (ha : Delta e f a b A x) (hc : Delta e f a b C y) :
    Delta e f a b B (x + y) := by
  intro X p hp
  obtain ⟨hi,hq⟩ := v.reduce_rightExact a b s.exact s.epic
  let r := (v.reduce a b).map i ≫ₐ p
  have h : (v.reduce a b).map i ≫ₐ p ≫ₐ r.range.proj = 0 := by
    rw [← Mor.seq_assoc]
    exact r.seq_range_proj
  have epi : (hi.desc hq _ h).Epic := by
    apply Mor.Epic.of_seq (f := (v.reduce a b).map q)
    rw [ExactA.seq_desc]
    exact hp.seq r.range.proj_epic
  have hX := (v.isLocal_reduce ..).of_epic hp
  rw [e.len_exact hX r.range.short, f.len_exact hX r.range.short, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (ha _ r.factor_epic) (hc _ epi))

private theorem spread [Coherent R] {e f : v.Eval} {a b : ℝ}
    (h : ∀ (A : R.Bundle), A.BoundedSlopes → ∀ P : Sb (v.reduce a b A.obj),
      e.len P.obj = f.len P.obj)
    (A : R.Bundle) {X} (p : Mor (v.reduce a b A.obj) X) (hp : p.Epic) :
    e.len X = f.len X := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have w : 0 ≤ width a b := le_max_right _ _
  let c := ε / 2 / (width a b + 1)
  obtain ⟨B, bh, bl⟩ := A.exists_band (show 0 < c by unfold c; positivity)
  have bm : Delta e f a b B.mid 0 := by
    intro Y q hq
    rw [abs_nonpos_iff]
    linarith [epi e q hq, epi f q hq, h _ B.bounded q.ker]
  refine (step B.up (basic e f a b _) (step B.down bm (basic e f a b _)) p hp).trans ?_
  have tail {r} (hr : r < c) : width a b * r ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_left hr.le w).trans
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith [tail bh, tail bl]

/-- Lengths on windows of bounded-slope bundles separate evaluations. -/
theorem ext_reductions [Coherent R] {e f : v.Eval}
    (h : ∀ (a : ℝ), a ≤ 0 → ∀ (A : R.Bundle), A.BoundedSlopes →
      ∀ P : Sb (v.reduce a 0 A.obj), e.len P.obj = f.len P.obj) : e = f := by
  apply ext
  rintro X ⟨d, hd⟩
  obtain ⟨A,p,hA,hp⟩ := R.cover' X
  have : IsBundle A := ⟨hA⟩
  have a := neg_nonpos.mpr hd.1
  have k : v.trans (-d) 0 X ≫ₐ (v.shiftUnit X).hom = 0 := by
    rw [(v.killed_iff_trans hd.1 (neg_add_cancel d)).mp hd, Mor.zero_seq]
  let g := (v.proj_exact a X).desc (v.proj_epic _ _ _) _ k
  have hg : g.Epic := by
    apply Mor.Epic.of_seq (f := v.proj (-d) 0 X)
    unfold g
    rw [ExactA.seq_desc]
    exact (v.shiftUnit X).hom_epic
  exact spread (h _ a) (Bundle.of A) _ (((v.reduce_rightExact _ _).map_epic hp).seq hg)

theorem exists_reduction [Coherent R] {e f : v.Eval} (hne : e ≠ f) :
    ∃ (A : R.Bundle), A.BoundedSlopes ∧ 0 < A.rank ∧
      ∃ (a : ℝ), a ≤ 0 ∧ ∃ P : Sb (v.reduce a 0 A.obj), e.len P.obj ≠ f.len P.obj := by
  by_contra! h
  apply hne
  refine ext_reductions fun a ha A hA P => ?_
  by_cases hp : 0 < A.rank
  · exact h A hA hp a ha P
  have hz (g : v.Eval) : g.len P.obj = 0 := by
    have hg := g.len_exact (v.isLocal_reduce ..) P.short
    rw [size] at hg
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ width a 0 from le_max_right _ _)
      (not_lt.mp hp)
    linarith [g.len_nonneg P.obj, g.len_nonneg P.quot]
  rw [hz e, hz f]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
