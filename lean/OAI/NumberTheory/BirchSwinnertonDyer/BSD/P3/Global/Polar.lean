module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polar tree height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

variable {S : Series σ} {t : Stats C}

open Polar
open scoped Topology BigOperators

/-- Height error when the rank loss is at most a fraction `s²`. -/
lemma Height.smooth (w : Height t Y) {ι : Type} [Fintype ι]
    (u : Rows ι X Y) (U V : Subobject X)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (loss : t.r.size U - t.r.size (U ⊓ V) ≤ s^2 * t.r X) :
    w.val u (U ⊓ V) + w.val u (U ⊔ V) ≤ w.val u U + w.val u V + 2*s*t.r X := by
  rcases hs.eq_or_lt with rfl|hp
  · have e := le_antisymm (by simpa using loss) ((t.fin X).size_mono inf_le_left)
    obtain ⟨f,-,p,g⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    rw [mul_zero, zero_mul, ← zero_mul (t.r.size (U ⊔ V))]
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((g.mul_const _).const_add _) fun i => ?_
    have h := w.radii u U V (Height.shrink (p i))
    rw [e, sub_self, zero_mul, add_zero] at h
    exact h
  · let a := -(2 * Real.log s)
    have ha : 0 ≤ a := by have := Real.log_nonpos hs hs'; unfold a; linarith
    have l := Real.add_one_le_exp (-Real.log s)
    rw [Real.exp_neg, Real.exp_log hp, ← one_div, le_div_iff₀ hp] at l
    have r : Real.exp (-a) + 1 ≤ Real.exp (s^2) := by
      rw [show -a = Real.log s + Real.log s by unfold a; ring,
        Real.exp_add,Real.exp_log hp, ← sq]
      exact Real.add_one_le_exp _
    have k : s^2 + s^2 * a ≤ 2*s := by
      unfold a; linarith [mul_le_mul_of_nonneg_left l hs, sq_nonneg s]
    apply (w.radii u U V r).trans
    linarith only [mul_le_mul_of_nonneg_right loss ha,
      mul_le_mul_of_nonneg_right k (t.r.nonneg X),
      mul_le_mul_of_nonneg_left (t.size_le (U ⊔ V)) (sq_nonneg s)]

namespace Series.Batch.Common

variable {d : ℕ} {G : S.Batch t.r A d}
variable [Uncountable I] [S.Bond C]
variable (w : Height t X)
variable {j : ℤ} {a : Profile}

/-- Upper bound from pair inequality. The positive term added to
the score pays for this round and has enough left for the next. -/
lemma high (h : G.Common j a) (c) :
    let g := G.grid j
    let H := w.val (g.rows X)
    𝔼 x, H (G.result A j c x) ≤
      (𝔼 i, H (G.leaf A j c i)) + 10 * v a.p * t.r (g.obj X) := by
  intro g H
  let M := t.r (g.obj X)
  let score p U := H U + 10 * v p * M
  let good p (U : Subobject (g.obj X)) := p ∈ Set.Icc (0:ℝ) 1 ∧ t.r.size U = p * M
  have nn : 0 ≤ M := t.r.nonneg _
  calc
    _ ≤ 𝔼 x, score (z a.p x) (G.result A j c x) :=
      Finset.expect_le_expect (fun x _ => le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) (v_nonneg _)) nn))
    _ ≤ 𝔼 i, score a.p (G.leaf A j c i) := by
      refine Polar.upper good score ?_ (G.leaf A j c) _ ?_ Function.injective_id
      · intro p U V gu _ gi _
        have b : H (U ⊓ V) + H (U ⊔ V) ≤ H U + H V + 2*v p*M := by
          refine w.smooth _ _ _ (v_nonneg p) (v_le gu.1) ?_
          rw [gu.2,gi.2,sq_v gu.1]
          exact le_of_eq (by ring)
        unfold score
        linarith [mul_le_mul_of_nonneg_right (v_contract gu.1) nn]
      · intro _ _ inj x
        refine ⟨z_mem h.interval x, ?_⟩
        unfold M
        rw [h.sub_tree c inj, t.r.tray]
    _ = _ := by rw [Finset.expect_add_distrib,Fintype.expect_const]

variable (S A)

/-- Expected height at the root also has an asymptotic lower bound
of zero (per coordinate). -/
lemma low (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ (G : S.Batch t.r A d) {j a}, G.Common j a → ∀ c,
      -ε * (G.grid j).n ≤ 𝔼 x, w.val ((G.grid j).rows X) (G.result A j c x) := by
  obtain ⟨K,k,l⟩ := w.left_all _ (half_pos he)
  obtain ⟨J,j',r⟩ := w.right_all _ (half_pos he)
  let L := max K J
  have nn : 0 ≤ L := k.trans (le_max_left ..)
  have tend := (decay.const_mul (L * t.r X))
  rw [mul_zero] at tend
  filter_upwards [tend.eventually (ge_mem_nhds (half_pos he))] with d hd
  intro G i p h c
  let g := G.grid i
  let M := t.r (g.obj X)
  have m := t.r.nonneg (g.obj X)
  have bound (x) :
      -w.val (g.rows X) (G.result A i c x) ≤
        g.n * (ε/2) + L * (v (z p.p x) * M) := by
    have s : t.r.size (G.result A i c x) = z p.p x * M := by
      unfold M
      rw [h.size,t.r.tray]
    rcases min_le_iff.mp (min_le_v (z_mem h.interval x)) with e|e
    · apply (l _ _).trans (add_le_add le_rfl _)
      exact mul_le_mul (le_max_left ..)
        (s.le.trans (mul_le_mul_of_nonneg_right e m)) (t.r.size_nonneg _) nn
    · apply (r _ _).trans (add_le_add le_rfl _)
      exact mul_le_mul (le_max_right ..)
        (by linarith [mul_le_mul_of_nonneg_right e m])
        (sub_nonneg.mpr (t.size_le _)) nn
  rw [neg_mul, neg_le, ← Finset.expect_neg_distrib]
  apply (Finset.expect_le_expect fun x _ => bound x).trans
  rw [Finset.expect_add_distrib,Fintype.expect_const,
      ← Finset.mul_expect, ← Finset.expect_mul]
  have l₁ := mul_le_mul_of_nonneg_left (polar h.interval d) (mul_nonneg nn m)
  unfold M
  rw [t.r.tray] at *
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) g.n)]

lemma leaf_bound (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ (G : S.Batch t.r A d) {j a}, G.Common j a → ∀ c,
      a.n * (-ε - 10 * t.r X) ≤
        𝔼 i, w.val (S.row (G.b i) X j) (S.probe (G.b i) A j c) := by
  filter_upwards [low A S w ε he] with d hd
  intro G j a h c
  have k := (hd G h c).trans (h.high w c)
  rw [t.r.tray] at k
  refine h.readout (u := fun i => w.val ((G.grid j).rows X) (G.leaf A j c i)) ?_
    (fun i => w.replicate ((G.axis j i).grid _) _) ?_
  · linarith [mul_le_mul_of_nonneg_right (v_le h.interval)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.grid j).n) (t.r.nonneg X))]
  · intro e i
    have b := w.bounds (S.row (G.b i) X j) (S.probe (G.b i) A j c)
    rwa [← Series.n, h.n i, e, zero_mul, neg_nonpos] at b

end Series.Batch.Common
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
