module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Reserve

@[expose] public noncomputable section

/-!
# Price after a move

We first obtain good lower pricing for subcuts of a new high level by
auxiliary comparison, hence good incremental upper pricing, which we
apply with yet another saving (from the test comparison).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real SharedCat P2 Primary

variable {ι : Type} [Fintype ι] {r : Round ι}

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

variable {V : Type}

namespace Move

open MeasureTheory

variable {s : Stage r} {e : Effects X V} {G : Score X → Score Y}
variable {M : ℝ} {i : WithBot ι} {d : ℝ} {P Q : Bank X} {f g : Score X}

namespace Ledger

variable (A : Ledger s e G M)

lemma finite_join (j)
    (h : ∀ F ∈ Q.set, A.finite (s.hi G F j)) : A.finite (Q.join s G j) := by
  classical
  rw [Bank.join]
  generalize Q.set = u at *
  induction u using Finset.induction_on with
  | empty => simpa using A.bot
  | @insert F u _ ih =>
    rw [Finset.iSup_insert]
    exact A.sup (h F (Finset.mem_insert_self ..)) (ih (fun _ hg =>
      h _ (Finset.mem_insert_of_mem hg)))

/-- Telescope bounds on (scaled) incremental cost over a bank.
The main term tracks exact size increments, not sums of sizes. -/
lemma telescope (j) (x : Y) (hx : A.finite x)
    (K d : ℝ) (b : Score X → ℝ)
    (hf : ∀ F ∈ Q.set, A.finite (s.hi G F j))
    (h : ∀ F ∈ Q.set, ∀ y, A.finite y → x ≤ y →
      K * (A.cost (y ⊔ s.hi G F j) - A.cost y) ≤ d * dirDist (s.hi G F j) y + b F) :
    K * (A.cost (x ⊔ Q.join s G j) - A.cost x) ≤
      d * dirDist (Q.join s G j) x + ∑ F ∈ Q.set, b F := by
  classical
  rw [Bank.join]
  generalize Q.set = u at *
  induction u using Finset.induction_on with
  | empty => simp
  | @insert F u hF ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hF, dirDist_sup, sup_comm (s.hi G F j),
      ← sup_assoc]
    have hf' := fun g hg => hf g (Finset.mem_insert_of_mem hg)
    have hu := A.finite_join (Q := ⟨u,0⟩) j hf'
    rw [Bank.join] at hu
    dsimp only at hu
    have a := ih hf' (fun g hg => h g (Finset.mem_insert_of_mem hg))
    have c := h F (Finset.mem_insert_self ..) _ (A.sup hx hu) le_sup_left
    linear_combination a + c

lemma cheap_join (hQ : Q.Good s)
    (h : ∀ F ∈ Q.set, e.cheap F (M*r.tiny)) (j) :
    A.finite (Q.join s G j) ∧ A.cost (Q.join s G j) ≤ (Q.set.card : ℝ) * r.tiny := by
  have hh := fun F hF => A.cheap (hQ.std hF).lo (hQ.std hF).hi (h F hF) (s.threshold j)
  have hf := fun F hF => (hh F hF).1
  refine ⟨A.finite_join j hf, ?_⟩
  have hz := A.telescope j ⊥ A.bot 1 0 (fun _ => r.tiny) (Q := Q) hf (by
    intro F hF y hy _
    simp only [zero_mul, zero_add, one_mul]
    rw [sub_le_iff_le_add']
    exact (le_add_of_nonneg_right (A.nonneg (A.inf hy (hf F hF)))).trans <|
      (A.submod hy (hf F hF)).trans (add_le_add le_rfl (hh F hF).2))
  simpa [A.zero] using hz

end Ledger

lemma mean_le_const {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {b : ℝ}
    (h : ∀ t ∈ Set.Icc 0 1, f t ≤ b) :
    (∫ t in (0:ℝ)..1, f t) ≤ b := by
  simpa using intervalIntegral.integral_mono_on zero_le_one hf intervalIntegrable_const h

lemma gap_integrable (y : Y) (g : Score Y) {p : ℝ → ℝ} (hp : Monotone p) :
    IntervalIntegrable (fun t => dirDist y (g.level (p t))) volume 0 1 :=
  Monotone.intervalIntegrable (fun _ _ h => dirDist_mono le_rfl (g.antitone (hp h)))

lemma ramp_mono (a : ℝ) {d : ℝ} (h : 0 < d) : Monotone (fun t => a + d*t) :=
  fun _ _ h' => add_le_add le_rfl (mul_le_mul_of_nonneg_left h' h.le)

namespace Switch

variable (hw : Switch s e M i d P Q f g)
include hw
variable (A : Ledger s e G M)

lemma d_pos (hr : r.Ready) : 0 < d :=
  (one_div_pos.mpr hr.N_pos).trans_le hw.d_lo

lemma rate_test (hr : r.Ready) : (1-r.fee) / d ≤ r.N := by
  rw [div_le_iff₀ (hw.d_pos hr), mul_comm]
  exact (sub_le_self _ hr.fee_pos.le).trans ((div_le_iff₀ hr.N_pos).mp hw.d_lo)

lemma new_one_finite {F} (hF : F ∈ Q.set) {j : ℝ} (hj : |j| ≤ log r.L) :
    A.finite (s.hi G F j) :=
  (A.high (hw.new.std hF) (hw.new_price F hF) hj).1

lemma new_finite {j : ℝ} (hj : |j| ≤ log r.L) : A.finite (Q.join s G j) :=
  A.finite_join j fun _ hF => hw.new_one_finite A hF hj

lemma test_cheap (u) :
    A.finite ((s.zoom G f).level u) ∧ A.cost ((s.zoom G f).level u) ≤ r.tiny :=
  A.cheap hw.old_test.1 hw.old_test.2.1 hw.old_test.2.2 u

variable [CompleteSpace X] [CompleteSpace Y]
variable (hr : r.Ready) (ht : Trusted s e G)
include hr ht

/-- Lower pricing on any subcut of a new high cut, by the auxiliary
comparison. -/
lemma new_lower {F} (hF : F ∈ Q.set) {j : ℝ} (hj : |j| ≤ log r.L) {y : Y}
    (hy : A.finite y) (hy' : y ≤ s.hi G F j) :
    (1-4*r.fee) * size y - 4*s.τ ≤ A.cost y := by
  obtain ⟨a, ha0, ha1, ha, ha', off⟩ := hw.aux
  let x := (s.zoom G a).level r.fee
  obtain ⟨hx,cx⟩ : A.finite x ∧ A.cost x ≤ r.tiny := A.cheap ha0 ha1 ha r.fee
  have hp {b : Score X} (lo : 0 ≤ b) (hi : b ≤ Score.const 1) :=
    ht.tails.prediction (hw.new.std hF)
      ((Score.const_mono (neg_nonpos.mpr hr.N_pos.le)).trans lo)
      (hi.trans (Score.const_mono hr.one_le_N)) hj
  have dist : size y - s.τ ≤ dirDist y x := by
    rw [dirDist, sub_le_sub_iff_left]
    refine (size_mono (inf_le_inf hy' ((s.zoom G a).antitone ?_))).trans (hp ha0 ha1).2.1
    linarith only [ha' F hF, hr.tol_fee]

  have q0 := hr.less_fee
  let q := 1-r.fee
  let h := 1-3*r.fee
  have h0 : 0 < h := by dsimp [h]; linarith only [hr.ε4,hr.fee_le,r.ε_pos]
  have reb := A.rebate hx hy off q0.le r.fee h0 s.τ (by
    rintro a' b ⟨rfl,lo,hi,hb⟩
    rw [dirDist_self, zero_add]
    refine mean_le_const (gap_integrable _ _ (ramp_mono _ h0)) ?_
    intro t ht'
    refine (dirDist_mono hy' ((s.zoom G b).antitone ?_)).trans (hp lo hi).1
    apply (add_le_add le_rfl (mul_le_of_le_one_right h0.le ht'.2)).trans
    dsimp [h]; linarith only [hb F hF, hr.tol_fee])

  have q1 : q ≤ 1 := sub_le_self _ hr.fee_pos.le
  have qh1 : q*h ≤ 1 :=
    (mul_le_of_le_one_left h0.le q1).trans (sub_le_self _ (mul_nonneg (by norm_num) hr.fee_pos.le))
  have qh0 : 1-4*r.fee ≤ q*h := by
    dsimp [q,h]; linear_combination 3 * (sq_nonneg r.fee)
  change _ ≤ _ - q * _ at reb
  have : 0 < q := q0
  have := hr.τ_pos s
  have := size_nonneg y
  have d := A.nonneg (A.sup hx hy)
  have e' := A.nonneg (A.inf hx hy)
  have b := hr.tiny_τ s
  linear_combination reb + d + e' + cx + q*h*dist + size y * qh0 +
    2*s.τ * qh1 + q*b + b + s.τ * q1

lemma new_one_increment {F} (hF : F ∈ Q.set) {j : ℝ} (hj : |j| ≤ log r.L) {x : Y} (hx : A.finite x) :
    A.cost (x ⊔ s.hi G F j) - A.cost x ≤
      dirDist (s.hi G F j) x + (6*r.fee * size (s.hi G F j) + 6*s.τ) := by
  obtain ⟨hf,upper⟩ := A.high (hw.new.std hF) (hw.new_price F hF) hj
  have sub := A.submod hx hf
  have lower := hw.new_lower A hr ht hF hj (A.inf hx hf) inf_le_right
  have hs : size (x ⊓ s.hi G F j) ≤ _ := size_mono inf_le_right
  have := hr.fee_pos
  rw [dirDist, inf_comm]
  linear_combination upper + sub + lower + 4*r.fee*hs

/-- Upper price of any increment to the new join. -/
lemma new_increment {j : ℝ} (hj : |j| ≤ log r.L) {x : Y} (hx : A.finite x) :
    A.cost (x ⊔ Q.join s G j) - A.cost x ≤
      dirDist (Q.join s G j) x + 12*r.fee * Q.reserve s := by
  have hd := A.telescope j x hx 1 1 (fun F => 6*r.fee * size (s.hi G F j) + 6*s.τ)
    (fun _ hF => hw.new_one_finite A hF hj) (by
      intros F hF y hy _
      rw [one_mul, one_mul]
      exact hw.new_one_increment A hr ht hF hj hy)
  rw [one_mul, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hd
  have hs := hw.new.sum_le hr ht.tails hj
  have hb := (Q.sum_τ s hr).trans (Q.pay_one s hr)
  have := hr.fee_pos
  linear_combination hd + 6*r.fee*hs + 6*hb

/-- Price of the new join together with a test level. This uses
the rebate from the test comparison. -/
lemma after_price {j : ℝ} (hj : |j| ≤ log r.L) (u) :
    A.cost ((s.zoom G f).level u ⊔ Q.join s G j) ≤
      (∫ t in (0:ℝ)..1, dirDist (Q.join s G j) ((s.zoom G g).level (u + d*t + r.ε))) +
      20*r.fee * Q.reserve s := by
  let x := (s.zoom G f).level u
  let y := Q.join s G j
  let m := ∫ t in (0:ℝ)..1, dirDist y ((s.zoom G g).level (u + d*t + r.ε))
  have m0 : 0 ≤ m := intervalIntegral.integral_nonneg zero_le_one fun _ _ => dirDist_nonneg ..
  change A.cost (x ⊔ y) ≤ m + _
  obtain ⟨hx,cx⟩ : A.finite x ∧ A.cost x ≤ r.tiny := hw.test_cheap A u
  have hy : A.finite y := hw.new_finite A hj
  have hd := hw.d_pos hr
  have reb := A.rebate hx hy hw.test (div_pos hr.less_fee hd).le u hd
    (m + 2*r.N * Q.dust s) (by
      rintro a b ⟨rfl,hle,hi⟩
      rw [dirDist_self, zero_add]
      have h1 := gap_integrable y (s.zoom G b) (ramp_mono u hd)
      have h2 := gap_integrable y (s.zoom G g) ((ramp_mono u hd).add_const r.ε)
      have h3 := intervalIntegral.integral_mono_on zero_le_one h1
        (h2.add intervalIntegrable_const) (fun t _ =>
          hw.new.order hr ht hj hw.nonneg hi hle hw.comp _)
      rw [intervalIntegral.integral_add h2 intervalIntegrable_const] at h3
      simpa using h3)

  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hd.ne'] at reb
  have inc := hw.new_increment A hr ht hj (A.inf hx hy)
  change A.cost (x ⊓ y ⊔ y) - _ ≤ dirDist y _ + _ at inc
  rw [sup_eq_right.mpr inf_le_right, show dirDist y (x ⊓ y) = dirDist y x from
    (inf_comm x y).symm ▸ dirDist_inf_of_le x (le_refl y)] at inc

  have hs := (dirDist_le_size y x).trans (hw.new.size_le hr ht.tails hj)
  have hb := (hr.tiny_τ s).trans (Q.τ_le_dust s hr)
  have h1 := cx.trans (hb.trans (Q.pay_one s hr))
  have h2 := mul_le_mul (hw.rate_test hr) hb r.tiny_pos.le hr.N_pos.le
  have h3 := Q.pay_N s hr
  have nn := mul_nonneg hr.N_pos.le (Q.dust_nonneg s hr)
  have := hr.fee_pos
  linear_combination reb + inc + r.fee*hs + r.fee*m0 + 2*r.fee*nn +
    h1 + h2 + 6*h3 + 57*nn

end Switch
end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
