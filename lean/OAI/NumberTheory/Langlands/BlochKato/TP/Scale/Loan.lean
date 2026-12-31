module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanData

/-!
# Algebraic operations on loans
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter

variable {R : Type} [Ring R]

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V V' : ℕ → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
  [∀ i, AddCommGroup (V' i)] [∀ i, Module (src i).R (V' i)]
  {P : ∀ i, ℝ → Set (V i)} {P' : ∀ i, ℝ → Set (V' i)}
  {h : Gauge src P} {h' : Gauge src P'}
variable {X Y : Type}
  [AddCommGroup X] [Module T.target.R X]
  [AddCommGroup Y] [Module T.target.R Y]
variable {V'' : ℕ → Type} [∀ i, AddCommGroup (V'' i)] [∀ i, Module (src i).R (V'' i)]
  {P'' : ∀ i, ℝ → Set (V'' i)} {h'' : Gauge src P''}
  {Z : Type} [AddCommGroup Z] [Module T.target.R Z]
  {W : Window (h.ball T) X} {W' : Window (h'.ball T) Y} {W'' : Window (h''.ball T) Z}
  {a b : HR} {F G : X →ₗ[T.target.R] Y} {d e : HZ}
  {f g : ∀ i, V i →ₗ[(src i).R] V' i}

theorem Loan.one (r : Receipts src P) : Loan W W (1 : Module.End T.target.R X) 1 := by
  refine ⟨qp_one, r, r, fun i => 1, 1, fun _ => 1, fun _ => 0, .one, by growth, by growth,
    r.mono fun _ h => Expense.one h, fun x => ?_⟩
  rw [T.lin_one_eq]
  obtain ⟨v, hv⟩ := W.exists_rep 1 x
  exact ⟨v, hv, hv⟩

theorem Loan.zero_with (r : Receipts src P) (s : Receipts src P')
    (ha : QP a) (hd : Dyad d) (hle : 1 ≼ₙ a * d.intReal) :
    Loan W W' 0 a := by
  refine ⟨ha, r, s, fun _ => 0, d, fun _ => 1, fun _ => 0, hd, hle, by growth,
    (r.and s).mono fun _ h => Expense.zero h.1 h.2, fun x => ?_⟩
  rw [T.lin_zero_eq]
  obtain ⟨v, hv⟩ := W.exists_rep 1 x
  exact ⟨v, hv, W'.rep_zero d⟩

theorem Loan.neg (hF : Loan W W' F a) : Loan W W' (-F) a := by
  obtain ⟨ha, l, r, f, d, ρ, c, hd, hl, hc, hh, rep⟩ := hF
  refine ⟨ha, l, r, fun i => -f i, d, fun i => 4 * ρ i, c, hd, ?_, hc,
    (hh.and r).mono fun _ h => h.1.neg h.2, fun x => ?_⟩
  · have : uf.cls (fun i => 4 * ρ i) = 4 * uf.cls ρ := by ultra; simp
    rw [this]; exact (limited_ofNat _).mul_leO hl
  · obtain ⟨v, hv, g⟩ := rep x
    rw [T.lin_neg_eq]
    refine ⟨v, hv, ?_⟩
    simpa using (W'.rep_zero d).sub g

private theorem neg_add {c p : ℕ → ℝ} (hc : Negligible N (uf.cls c))
    (hp : Negligible N (uf.cls p)) : Negligible N (uf.cls (fun i => c i + p i)) := by
  rw [show uf.cls (fun i => c i + p i) = uf.cls c + uf.cls p by ultra; simp]
  exact hc.add hp

theorem Pledge.comp {g : ∀ i, V' i →ₗ[(src i).R] V'' i} {G : Y →ₗ[T.target.R] Z}
    (hg : Pledge W' W'' g e G b) (hf : Pledge W W' f d F a) :
    Pledge W W'' (fun i => g i ∘ₗ f i) (e*d) (G ∘ₗ F) (b*a) := by
  obtain ⟨r, c, hf', hc, ff⟩ := hf.expense
  obtain ⟨s, p, hg', hp, gg⟩ := hg.expense
  refine ⟨⟨hg.qp.mul hf.qp, hf.left, hg.right, hg.dyad.mul hf.dyad,
    fun i => s i * r i, _, ?_, neg_add hp hc, ?_⟩, ?_⟩
  · rw [show uf.cls (fun i => s i * r i) = uf.cls s * uf.cls r by ultra; simp,
      intReal_mul, mul_mul_mul_comm]
    exact hg'.mul hf'
  · filter_upwards [hf.left, ff, gg] with _ h e t using t.comp h e
  · intro u hu v x hv
    rw [T.lin_comp_eq, mul_assoc]
    exact hg.rep (hf.dyad.den.mul hu) (hf.rep hu hv)

theorem Loan.comp {G : Y →ₗ[T.target.R] Z}
    (hg : Loan W' W'' G b) (hf : Loan W W' F a) :
    Loan W W'' (G ∘ₗ F) (b*a) := by
  obtain ⟨_, _, hg⟩ := hg.pledged
  obtain ⟨_, _, hf⟩ := hf.pledged
  exact (hg.comp hf).loan

theorem Pledge.clear (r : Receipts src P) (hd : Dyad d) :
    Pledge W W (fun i => (d.rep i : Module.End (src i).R (V i))) d LinearMap.id 1 := by
  refine ⟨⟨qp_one, r, r, hd, fun i => 4 * max |(d.rep i:ℝ)| 1, fun _ => 0, ?_, by growth,
    r.mono fun _ h => Expense.intCast h _⟩, ?_⟩
  · have he : uf.cls (fun i => 4 * max |(d.rep i:ℝ)| 1) = 4 * max |d.intReal| 1 := by ultra; simp
    rw [he, one_mul, abs_of_nonneg (zero_le_one.trans hd.den.one_le), max_eq_left hd.den.one_le]
    exact (limited_ofNat _).mul_leO .rfl
  · intro e he v x hv
    rw [T.lin_intCast_eq, d.cls_rep]
    exact hv.mul_left hd.den he

theorem Pledge.expand (hf : Pledge W W' f d F a) (he : Dyad e) :
    ∃ g, Pledge W W' g (e*d) F a :=
  ⟨_, one_mul a ▸ (Pledge.clear hf.right he).comp hf⟩

theorem Pledge.add (hf : Pledge W W' f d F a) (hg : Pledge W W' g d G a) :
    Pledge W W' (fun i => f i + g i) d (F+G) a := by
  obtain ⟨r, c, hf', hc, ff⟩ := hf.expense
  obtain ⟨s, p, hg', hp, gg⟩ := hg.expense
  refine ⟨⟨hf.qp, hf.left, hg.right, hf.dyad,
    fun i => 4 * max (r i) (s i), _, ?_, neg_add hc hp, ?_⟩, ?_⟩
  · rw [show uf.cls (fun i => 4 * max (r i) (s i)) = 4 * max (uf.cls r) (uf.cls s) by ultra; simp]
    refine (limited_ofNat _).mul_leO ?_
    rcases le_total (uf.cls s) (uf.cls r) with h | h
    · rwa [max_eq_left h]
    · rwa [max_eq_right h]
  · filter_upwards [hf.left, hg.right, ff, gg] with _ h j e t using e.add h j t
  · intro u hu v x hv
    rw [T.lin_add_eq]
    exact (hf.rep hu hv).add (hg.rep hu hv)

theorem Loan.add (hF : Loan W W' F a) (hG : Loan W W' G a) : Loan W W' (F+G) a := by
  obtain ⟨_, d, hf⟩ := hF.pledged
  obtain ⟨_, e, hg⟩ := hG.pledged
  obtain ⟨_, hf'⟩ := hf.expand hg.dyad
  obtain ⟨_, hg'⟩ := hg.expand hf.dyad
  rw [mul_comm d e] at hg'
  exact (hf'.add hg').loan

theorem Loan.sub (hF : Loan W W' F a) (hG : Loan W W' G a) : Loan W W' (F-G) a :=
  sub_eq_add_neg F G ▸ hF.add hG.neg

theorem Loan.zero_Q (r : Receipts src P) (s : Receipts src P') :
    Loan W W' 0 Q.intReal⁻¹ :=
  .zero_with r s (by growth [den_Q.one_le, huge_N]) Dyad.q (by
    rw [inv_mul_cancel₀ (zero_lt_one.trans_le den_Q.one_le).ne'])

theorem SignalRed.zero (r : Receipts src P) :
    SignalRed W 0 := ⟨_, by growth unfold [q] [huge_N], Loan.zero_Q r r⟩

theorem Loan.sum {ι : Type*} (S : Finset ι) (K : ι → X →ₗ[T.target.R] Y)
    (hz : Loan W W' 0 a) (hk : ∀ i, Loan W W' (K i) a) :
    Loan W W' (∑ i ∈ S, K i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | insert i S hi h => rw [Finset.sum_insert hi]; exact (hk _).add h

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
