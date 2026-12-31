module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowQP
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Parcel

/-!
# Spending pocket money

Arithmetic and transfer conveniences. If we can solve cellwise,
getting a vector which becomes small after an entropy expense
`1000 vol/H` for an arbitrary chosen `H`, with radius inflation
`(100 H)^3`, the raw relation of representatives actually
has a low solution. Needs QP row sums of volumes.

This is just the transfer principle, paying for all cells in a row
and using QP tolerance in the output radius.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Scale Filter
open scoped ENNReal Topology

structure BudgetedAt (r : ℕ → ℝ) (s : HR) : Prop where
  bottom : 1 ≤ s
  one : ∀ᶠ n in uf.f, 1 ≤ r n
  qp : QP (uf.cls r / s)

namespace BudgetedAt

variable {r : ℕ → ℝ} {s : HR}

theorem pos (h : BudgetedAt r s) : 0 < s := one_pos.trans_le h.bottom

theorem nonneg (h : BudgetedAt r s) : 0 ≤ uf.cls r := by
  have : 1 ≤ uf.cls r := by ultra; exact h.one
  exact zero_le_one.trans this

theorem mul (h : BudgetedAt r s) {f : ℕ → ℝ} (qp : QP' f)
    (one : ∀ᶠ n in uf.f, 1 ≤ f n) : BudgetedAt (fun n => f n * r n) s := by
  refine ⟨h.bottom,(one.and h.one).mono fun _ k => one_le_mul_of_one_le_of_one_le k.1 k.2,?_⟩
  change QP (uf.cls f * uf.cls r / s)
  rw [mul_div_assoc]
  exact QP.mul qp h.qp

theorem self (hs : 1 ≤ s) : BudgetedAt s.rep s := by
  have e : uf.cls s.rep = s := by simp
  refine ⟨hs,?_,?_⟩
  · have k := hs.trans e.ge
    ultra [k] with n h
    exact h
  rw [e, div_self (one_pos.trans_le hs).ne']
  exact qp_one

variable {I : ℕ → Type}

/-- Given integer labels z with a QP bound in top and s
units, a budget at d×top can be charged cellwise to
give a budget at d×s. Zero labels have zero expense. -/
theorem charges {t d : HR} (ht : 1 ≤ t) (hd : 1 ≤ d)
    (h : BudgetedAt r (d*t)) (hs : 1 ≤ s)
    (z : ∀ n, I n → ℤ)
    (k : ∀ g : Selector I, QP ((g.eval z).intReal * t / s)) :
    ∃ r', BudgetedAt r' (d*s) ∧ ∀ᶠ n in uf.f, ∀ i, 4 * |(z n i : ℝ)| * r n ≤ r' n := by
  let f n i := 4 * (z n i : ℝ) * r n / (d*s).rep n
  have qp : RowQP f := by
    rw [rowQP_iff,mem_Aqp]
    intro g
    have e : g.eval f = 4 * (g.eval z).intReal * uf.cls r / (d*s) := by
      rw [← (d*s).cls_rep]
      ultra [g.large,g.eval_eq z,g.eval_eq f] with n hn h h'
      rw [h hn,h' hn]
    have e' : g.eval f =
        4 * ((g.eval z).intReal * t / s) * (uf.cls r / (d*t)) := by
      have tp := one_pos.trans_le ht
      have dp := one_pos.trans_le hd
      have sp := one_pos.trans_le hs
      rw [e]
      field_simp
    rw [e']
    exact QP.mul (QP.mul (by growth [huge_N]) (k g)) h.qp
  obtain ⟨_,q,b,hb⟩ := qp.bound
  have u := self (one_le_mul_of_one_le_of_one_le hd hs)
  refine ⟨_,u.mul q (Eventually.of_forall b),?_⟩
  filter_upwards [hb,u.one,h.one] with n hn d r i
  have t := hn i
  unfold f at t
  rw [abs_div, abs_of_pos (one_pos.trans_le d), abs_mul, abs_mul,
    abs_of_pos (show (0:ℝ) < 4 from by norm_num), abs_of_pos (one_pos.trans_le r)] at t
  exact (div_le_iff₀ (one_pos.trans_le d)).mp t

end BudgetedAt

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}}
variable (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]

theorem ticket (P : ∀ n, ℝ → Set (V n)) {s} (hs : 1 ≤ s) X :
    T.Low P s X ↔ ∃ r, BudgetedAt r s ∧ ∀ᶠ ω in T.env, T.rep X ω ∈ P _ (r (T.idx ω)) := by
  constructor
  · rintro ⟨r,c,h,-,q,b,x⟩
    refine ⟨_,⟨hs,h,QP.of_abs_le q ?_⟩,x⟩
    have : 1 ≤ uf.cls r := by ultra; exact h
    rw [abs_of_pos (div_pos (one_pos.trans_le this) (one_pos.trans_le hs))]
    exact (div_le_iff₀ (one_pos.trans_le hs)).mpr b
  · rintro ⟨r,h,x⟩
    exact ⟨r,_,h.one,div_nonneg h.nonneg h.pos.le,h.qp,
      (div_mul_cancel₀ _ h.pos.ne').ge, x⟩

variable {I : ℕ → Type}

/-- Pay all copies of the volume/H bill. -/
private theorem rich (v : ∀ n, I n → ℝ)
    (q : QP' (fun n => ∑ᶠ i, v n i)) :
    ∃ H, QP' H ∧ (∀ n, 1 < H n) ∧
      Tendsto (fun n => weight n * ENNReal.ofReal (∑ᶠ i, 1000 * v n i / H n)) uf.f (𝓝 0) := by
  let V n := ∑ᶠ i, v n i
  let H n := max 2 (1000 * V n)
  have pos n : 1 < H n := (by norm_num : (1:ℝ) < 2).trans_le (le_max_left ..)
  refine ⟨H,?_,pos,?_⟩
  · have e : uf.cls H = max 2 (1000 * uf.cls V) := by
      ultra
      exact Eventually.of_forall fun _ => rfl
    change QP (uf.cls H)
    rw [e]
    change QP (uf.cls V) at q
    growth [q,huge_N]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds weight_tendsto
    (fun _ => bot_le) (fun n => mul_le_of_le_one_right' ?_)
  rw [ENNReal.ofReal_le_one]
  simp_rw [div_eq_mul_inv, ← finsum_mul, ← mul_finsum, ← div_eq_mul_inv]
  exact (div_le_one (one_pos.trans (pos n))).mpr (le_max_right ..)

variable [∀ n, Finite (I n)]

theorem pocket
    (P : ∀ n, I n → ℝ → Set (V n))
    (stable : ∀ᶠ n in uf.f, ∀ i r, 1 ≤ r → (src n).Stable (P n i r))
    (rel : ∀ n, I n → V n → V n → Prop)
    (moves : ∀ᶠ n in uf.f, ∀ i x y, rel n i x y → ∀ g : (src n).M, rel n i (g • x) (g • y))
    (v : ∀ n, I n → ℝ) (q : QP' (fun n => ∑ᶠ i, v n i))
    {r s} (cost : BudgetedAt r s)
    (X : T.Obj (fun n => I n → V n))
    (small : ∀ᶠ ω in T.env, ∀ i H, 1 < H →
      ∃ y, rel _ i (T.rep X ω i) y ∧
        (src (T.idx ω)).Force (1000 * v _ i / H)
          (fun g => g • y ∈ P _ i ((100*H)^3 * r (T.idx ω)))) :
    ∃ Y : T.Obj (fun n => I n → V n),
      T.Low (fun n r => {y | ∀ i, y i ∈ P n i r}) s Y ∧
      ∀ᶠ ω in T.env, ∀ i, rel _ i (T.rep X ω i) (T.rep Y ω i) := by
  obtain ⟨H,qH,h,rent⟩ := rich v q
  let r' n := (100 * H n)^3 * r n
  have b : BudgetedAt r' s := by
    refine cost.mul ?_ (Eventually.of_forall fun n => one_le_pow₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) (h n).le))
    rw [QP', show uf.cls (fun n => (100 * H n)^3) = (100 * uf.cls H)^3 from by ultra; simp]
    change QP (uf.cls H) at qH
    growth [qH,huge_N]
  obtain ⟨Y,k⟩ := T.solve_many rent
    (fun n i (x : I n → V n) y => rel n i (x i) y ∧ y ∈ P n i (r' n))
    (by
      filter_upwards [moves, stable, b.one] with _ m s t i x y e g
      exact ⟨m i _ _ e.1 g, s i _ t g e.2⟩)
    X (by
      filter_upwards [small,T.eventually moves] with _ t m i
      obtain ⟨_,r,f⟩ := t i _ (h _)
      exact f.imp fun g p => ⟨_,m i _ _ r g,p⟩)
  exact ⟨Y,(ticket _ _ cost.bottom _).mpr ⟨_,b,k.mono fun _ t i => (t i).2⟩,
    k.mono fun _ t i => (t i).1⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
