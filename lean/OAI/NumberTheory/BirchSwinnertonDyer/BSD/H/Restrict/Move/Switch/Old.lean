module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.New

@[expose] public noncomputable section

/-!
# Saving back the price

Now into the new join with the test level we can steeply sell old
witness levels at higher thresholds. This bounds lower sums of old directed
gaps by the averages of new gaps.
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

namespace Switch

variable (hw : Switch s e M i d P Q f g)
include hw
variable (A : Ledger s e G M)

lemma old_one {F} (hF : F ∈ P.set) (k) :
    A.finite (s.hi G F k) ∧ A.cost (s.hi G F k) ≤ r.tiny :=
  A.cheap (hw.old.std hF).lo (hw.old.std hF).hi (hw.old_price F hF) (s.threshold k)

lemma old_finite (k) : A.finite (P.join s G k) :=
  A.finite_join k fun _ hF => (hw.old_one A hF k).1

variable [CompleteSpace X] [CompleteSpace Y]
variable (hr : r.Ready) (ht : Trusted s e G)
include hr ht

/-- Adding one old witness level. -/
lemma sale_one {j k : ℝ} (hj : |j| ≤ log r.L) (hjk : r.ε ≤ k - j) (hk : k - j ≤ s.T^2)
    {x : Y} (hx : A.finite x) (hx' : Q.join s G j ≤ x) {F} (hF : F ∈ P.set) :
    s.K i * (A.cost (x ⊔ s.hi G F k) - A.cost x) ≤
      -((1-5*r.ε) * (k - j)) * dirDist (s.hi G F k) x + 4*s.K i * s.τ := by
  let y := s.hi G F k
  obtain ⟨hy,cy⟩ : A.finite y ∧ A.cost y ≤ r.tiny := hw.old_one A hF k
  let h := s.threshold k - s.raised j
  let q := (1-4*r.ε) * s.v i
  have h0 : 0 < h := sub_pos.mpr (hr.raised_lt s hjk)
  have q0 : 0 < q := mul_pos hr.ε4 (hr.v_pos s i)

  have reb := A.rebate hx hy (hw.raise F hF) q0.le (s.raised j) h0 s.τ (by
    rintro a b ⟨rfl,ha,F',hF',hc⟩
    conv_rhs => rw [← add_zero s.τ]
    apply add_le_add
    · exact (dirDist_mono le_rfl ((Q.hi_le_join s G hF' j).trans hx')).trans
        (ht.tails.cover ha (hw.new.std hF') hc hj)
    · refine mean_le_const (gap_integrable _ _ (ramp_mono _ h0)) ?_
      intro t ht'
      apply le_of_eq
      apply dirDist_of_le
      apply (s.zoom G _).antitone
      exact (add_le_add le_rfl (mul_le_of_le_one_right h0.le ht'.2)).trans
        (add_sub_cancel ..).le)
  change _ ≤ _ - q * _ at reb
  have hv : q ≤ s.v i :=
    mul_le_of_le_one_left (hr.v_pos s i).le (sub_le_self _ (mul_nonneg (by norm_num) r.ε_pos.le))
  have q1 := hv.trans (hr.v_one s i)
  have qh : q*h ≤ 1 :=
    (mul_le_mul_of_nonneg_right hv h0.le).trans (hr.fee_raise s i hk)
  have t := hr.tiny_τ s
  have qt := mul_le_mul q1 t r.tiny_pos.le zero_le_one
  have := hr.τ_pos s
  have sale : A.cost (x ⊔ y) - A.cost x ≤
      -(q*h) * dirDist y x + 4*s.τ := by
    have cn := A.nonneg (A.inf hx hy)
    have tn := (hr.τ_pos s).le
    linear_combination reb + cn + cy + t + qt + s.τ*qh + tn
  have rate := hr.rebate_raise s i hjk
  change _ ≤ _ * q * h at rate
  have := hr.K_pos s i
  have := dirDist_nonneg y x
  linear_combination s.K i * sale + dirDist y x * rate

lemma sale {j k : ℝ} (hj : |j| ≤ log r.L) (hjk : r.ε ≤ k - j) (hk : k - j ≤ s.T^2)
    {x : Y} (hx : A.finite x) (hx' : Q.join s G j ≤ x) :
    s.K i * (A.cost (x ⊔ P.join s G k) - A.cost x) ≤
      -((1-5*r.ε) * (k - j)) * dirDist (P.join s G k) x + 4*s.K i * P.dust s := by
  apply (A.telescope k x hx _ _ (fun _ => 4*s.K i * s.τ) (Q := P)
    (fun _ hF => (hw.old_one A hF k).1)
    (fun _ hF _ hy hy' => hw.sale_one A hr ht hj hjk hk hy (hx'.trans hy') hF)).trans
  rw [← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.sum_τ s hr)
    (mul_nonneg (by norm_num) (hr.K_pos s i).le))

open Cascade

/-- Sell from high to low to pay for a lower sum of directed gaps
to y. At a sale we get credit for the whole threshold difference
back to z; only one mesh width of this has to go into the sum at
the current threshold. -/
lemma sale_many {z : ℝ} (hz : |z| ≤ log r.L)
    {h} (hh : r.ε ≤ h) (n : ℕ) (hn : h*n ≤ s.T^2)
    {x : Y} (hx : A.finite x) (hx' : Q.join s G z ≤ x) (y : Y) :
    (1-5*r.ε) * right z h n (fun t => dirDist (P.join s G t) y) ≤
      s.K i * A.cost x + 4*s.K i * n * P.dust s +
      (1-5*r.ε) * (h*n) * dirDist x y := by
  induction n generalizing x with
  | zero =>
    simpa [right] using mul_nonneg (hr.K_pos s i).le (A.nonneg hx)
  | succ n ih =>
    push_cast at hn ⊢
    have hh' := r.ε_pos.trans_le hh
    let t := z + h*(n+1)
    have e : t-z = h*(n+1) := add_sub_cancel_left ..
    have low : r.ε ≤ t-z := by
      rw [e]
      exact hh.trans
        (le_mul_of_one_le_right hh'.le (le_add_of_nonneg_left (by positivity)))
    let x' := x ⊔ P.join s G t
    have k : A.finite x' := A.sup hx (hw.old_finite A _)
    have p := ih (by linarith) k (hx'.trans le_sup_left)
    have sold := hw.sale A hr ht hz low (e.le.trans hn) hx hx'
    rw [e] at sold
    have tri := dirDist_triangle x' x y
    rw [show dirDist x' x = dirDist (P.join s G t) x by
      unfold x'; rw [sup_comm]; exact dirDist_sup_of_le _ le_rfl] at tri
    have tri' := dirDist_triangle (P.join s G t) x y
    have := hr.ε5
    rw [right_succ]
    linear_combination p + sold + (1-5*r.ε)*h*n*tri + (1-5*r.ε)*h*tri'

/-- Selling with the new join already included; m budgets the
starting cost up to allowable errors. -/
lemma spend {z h n} (k : Profile.Test r.ε (log r.L) z h n)
    (y : Y) (hy : A.finite y) (m : ℝ)
    (start : A.cost (y ⊔ Q.join s G z) ≤ m + 20*r.fee * Q.reserve s) :
    (1-5*r.ε) * right z h n (fun t => dirDist (P.join s G t) y / P.target) ≤
      m / Q.target + r.ε := by
  have hx := A.sup hy (hw.new_finite A k.window)
  have kn := k.count.trans (hr.window_T s)
  have span : h*n ≤ s.T^2 := by
    rw [sq]
    exact mul_le_mul (k.hi.trans (hr.window_T s)) kn (by positivity) (hr.T_pos s).le
  have sale := hw.sale_many A hr ht k.window k.lo n span hx le_sup_right y
  have dist : dirDist (y ⊔ Q.join s G z) y ≤ Q.reserve s := by
    rw [sup_comm,dirDist_sup_of_le _ le_rfl]
    exact (dirDist_le_size ..).trans (hw.new.size_le hr ht.tails k.window)
  have factor : (1-5*r.ε) * (h*n) ≤ s.K i * r.fee :=
    (mul_le_of_le_one_left (mul_nonneg (r.ε_pos.le.trans k.lo) (by positivity))
      (sub_le_self _ (mul_nonneg (by norm_num) r.ε_pos.le))).trans
      (span.trans (hr.T_sq_fee s i))
  have cost := mul_le_mul factor dist (dirDist_nonneg ..)
    (mul_nonneg (hr.K_pos s i).le hr.fee_pos.le)
  have dust := P.pay_dust s hr (hr.tax_qty s i kn)
  have o := hw.old.charge hr (by norm_num : (2:ℝ) ≤ 1000)
  rw [hw.ratio] at o
  have p := hw.new.charge hr (by norm_num : (42:ℝ) ≤ 1000)
  simp_rw [div_eq_inv_mul _ P.target, right_mul]
  rw [← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ hw.old.pos,
      add_mul, hw.ratio, mul_comm (s.K i), ← mul_assoc, div_mul_cancel₀ _ hw.new.pos.ne']
  have := hr.K_pos s i
  linear_combination sale + s.K i * start + cost + dust + o/2 + s.K i*p/2

lemma step : Profile.Step (P.profile s G f) (Q.profile s G g) r.ε (log r.L) d := by
  obtain ⟨C⟩ := ht.ledgers M hw.pos
  refine ⟨hw.old.sound hr G f, hw.d_pos hr, fun z h n k => ?_, fun z h n k u => ?_⟩
  · have b := hw.new_increment C hr ht k.window C.bot
    rw [C.zero,sub_zero,dirDist_bot] at b
    have start : C.cost (⊥ ⊔ Q.join s G z) ≤ size (Q.join s G z) + 20*r.fee * Q.reserve s :=
      b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hr.fee_pos.le) (Q.reserve_nn s hr)))
    simpa only [Bank.profile, dirDist_bot] using hw.spend C hr ht k ⊥ C.bot _ start
  · simp only [Bank.profile, intervalIntegral.integral_div]
    exact hw.spend C hr ht k _ (hw.test_cheap C u).1 _ (hw.after_price C hr ht k.window u)

end Switch
end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
