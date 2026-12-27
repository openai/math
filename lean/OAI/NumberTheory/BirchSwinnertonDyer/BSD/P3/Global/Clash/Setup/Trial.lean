module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Clash.Setup.Symmetry


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

open scoped BigOperators
open Real

namespace Clash.Setup

universe d v
variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {t : Stats C} {D : Clash.{d,v} σ t} {n i : ℕ}
variable (p : D.Setup)

def last (n : ℕ) := ⌊p.a*n/2⌋₊

lemma last_le : (p.last n : ℝ) ≤ p.a*n/2 :=
  Nat.floor_le (by have := p.pos; positivity)

abbrev Band (n) := Fin (p.last n + 1)

lemma band (m : p.Band n) : (m.val : ℝ) ≤ p.a*n/2 :=
  (Nat.cast_le.mpr (Nat.le_of_lt_succ m.isLt)).trans p.last_le

namespace Run

variable {p} (r : p.Run n)

lemma count : 0 < (r.c.n:ℝ) :=
  r.L.positive (fun i => (r.sel.fit i).width)

/-- Band threshold, tree coins and grading coordinate. -/
abbrev Trial := p.Band n × p.Coin n × Fin r.c.n

lemma hasTrial : Nonempty r.Trial :=
  ⟨0,Classical.ofNonempty,0,Nat.cast_pos.mp r.count⟩

def X (t : r.Trial) :=
  (r.c.rows _).part t.2.2 (r.S (r.first + t.1.val) t.2.1)

def bin (j : p.Index i) (t : r.Trial) :=
  (r.c.rows _).part t.2.2 (r.Q j (r.first + t.1.val) t.2.1)

def Z (i) (t : r.Trial) := Finset.univ.sup (fun j : p.Index i => r.bin j t)

def Y (i) (t : r.Trial) := (r.Z i t).pull D.U.proj

lemma recover (i x) : D.recovers (p.b.B i) (r.X x) (r.Y i x) := by
  apply r.recovers
  intro a ha
  obtain ⟨j,h⟩ := r.action a ha (r.first + x.1.val) x.2.1
  apply a.sends_part h
  have base := (r.c.uniform D.U.proj).part (r.descend j (r.first+x.1.val) x.2.1) x.2.2
  have e : r.bin j x ≤ r.Z i x := Finset.le_sup (f := fun j => r.bin j x) (Finset.mem_univ j)
  exact (base.mono_right e).le_pull

lemma cost (i x) :
    p.b.B i * D.c₀ ≤
      p.b.B i * ((1-t.r.size (r.X x)) * D.price + t.e.size (r.Z i x)) +
      D.K + D.h.one (r.X x) := by
  have h : D.U ≤ r.Y i x := by
    simpa only [Y,Subobject.kernel_proj] using Subobject.kernel_le_pull D.U.proj (r.Z i x)
  simpa only [D.one,Mass.size,Y,Subobject.grade,Subobject.push_pull_of_epi] using
    D.cost _ _ _ h (r.recover i x)

lemma sample (f : r.Trial → ℝ) (b : p.Band n → p.Coin n → ℝ) (s : ℝ)
    (h : ∀ j x, ∑ l, f (j,x,l) ≤ b j x)
    (hb : 𝔼 j, 𝔼 x, b j x ≤ r.c.n * s) :
    𝔼 t, f t ≤ s := by
  rw [← Finset.univ_product_univ, ← Finset.univ_product_univ]
  simp_rw [Finset.expect_product]
  apply le_of_mul_le_mul_left _ r.count
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect (fun j _ => ?_)) hb
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect (fun x _ => ?_)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ r.count.ne']
  exact h j x

lemma source_rank : 𝔼 x, (1-t.r.size (r.X x)) ≤ p.gap n := by
  refine r.sample _ (fun j x => r.c.n - t.r.size (r.S (r.first+j.val) x)) _ ?_
    (Finset.expect_le Finset.univ_nonempty (fun j _ => r.S_bound (p.band j)))
  intro j x
  simp [Finset.sum_sub_distrib,X,(t.fin _).sum_size_part]

lemma bin_length (j : p.Index i) :
    𝔼 x, t.e.size (r.bin j x) ≤ p.decay n := by
  refine r.sample _ (fun k x => t.e.size (r.Q j (r.first+k.val) x)) _
    ?_
    (Finset.expect_le Finset.univ_nonempty (fun k _ => r.Q_bound j (p.band k)))
  intro k x
  simp [bin,(D.fin.tray _).sum_size_part]

lemma target_length (i) :
    𝔼 x, t.e.size (r.Z i x) ≤ (p.b.p i * p.k) * p.decay n := by
  refine le_trans (b := ∑ j : p.Index i, 𝔼 x, t.e.size (r.bin j x)) ?_ ?_
  · rw [← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro x _
    unfold Z
    generalize (Finset.univ : Finset (p.Index i)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.sup_insert,Finset.sum_insert h]
      exact (D.fin.size_sup_le ..).trans (add_le_add le_rfl ih)
  · refine (Finset.sum_le_sum (fun j _ => r.bin_length j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Index, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (p.b.size i) (by positivity))
      (mul_nonneg (t.e.nonneg _) (exp_pos _).le)

lemma mean_height : 𝔼 x, D.h.one (r.X x) ≤ (2/p.a) * p.fee n := by
  refine r.sample _ (fun j x => r.bill j x) _ ?_ ?_
  · intro j x
    simp only [X,bill]
    exact D.h.cost_vs_parts ..
  · rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
      ← Finset.sum_range (fun j => 𝔼 x, r.bill j x), div_le_iff₀ (by positivity)]
    refine (r.budget p.last_le).trans ?_
    have h : (n:ℝ) ≤ 2/p.a * (p.last n + 1 : ℕ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ p.pos,last,Nat.cast_add,Nat.cast_one]
      linarith only [Nat.lt_floor_add_one (p.a*n/2)]
    have nn : 0 ≤ p.fee n :=
      add_nonneg p.Hpos (mul_nonneg (by positivity) (add_nonneg zero_le_one (log_nn r.pos)))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h nn)
      (by positivity)).trans_eq ?_
    ring

end Run

lemma inequality [Uncountable I] (hn : 0 < n) (i) :
    D.c₀ ≤ p.gap n * D.price + p.b.p i * p.k * p.decay n +
      (D.K + 2/p.a * p.fee n) / p.b.B i := by
  obtain ⟨r⟩ := p.run hn
  have := r.hasTrial
  have h := Finset.expect_le_expect (s := Finset.univ) (fun x _ => r.cost i x)
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_mul,
    Fintype.expect_const] at h
  have pos := (Nat.cast_pos (α := ℝ)).mpr (p.b.pos i)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, mul_div_cancel₀ _ pos.ne', ← add_assoc]
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right r.source_rank D.price_pos.le) (r.target_length i)) pos.le)
    le_rfl) r.mean_height)

end Clash.Setup
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
