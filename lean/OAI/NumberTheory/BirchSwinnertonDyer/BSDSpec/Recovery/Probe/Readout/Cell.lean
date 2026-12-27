module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.DFT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp

/-!
One unit disk's worth of recovery, algorithm and estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open FP Real

/-! ## Error book-keeping -/

def loss (b : ℕ) (x : ℝ) (d : ℕ) := (b:ℝ)^d * Real.exp (-x)

variable {b d d' : ℕ} {x : ℝ} {h : ℕ → ℝ}

lemma loss_nonneg : 0 ≤ loss b x d := by unfold loss; positivity

lemma loss_zero : loss b x 0 = exp (-x) := by simp [loss]

lemma loss_succ : (b:ℝ) * loss b x d = loss b x (d+1) := by unfold loss; ring

lemma loss_add_left : (b:ℝ)^d' * loss b x d = loss b x (d'+d) := by unfold loss; ring

lemma loss_step {k : ℝ} (hk : k ≤ b) : k * loss b x d ≤ loss b x (d+1) :=
  (mul_le_mul_of_nonneg_right hk loss_nonneg).trans_eq loss_succ

lemma loss_mono (hb : (2:ℝ) ≤ b) (h : d ≤ d') : loss b x d ≤ loss b x d' :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) h) (by positivity)

lemma loss_add (hb : (2:ℝ) ≤ b) {k : ℕ} (hk : max d d' < k) :
    loss b x d + loss b x d' ≤ loss b x k := by
  calc
    _ ≤ loss b x (max d d') + loss b x (max d d') :=
      add_le_add (loss_mono hb (le_max_left ..)) (loss_mono hb (le_max_right ..))
    _ ≤ _ := by rw [← two_mul]; exact (loss_step hb).trans (loss_mono hb hk)

lemma loss_final (hp : Pace h) (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, loss b (h b) k ≤ exp (-(1/2) * h b) := by
  filter_upwards [hp.lower (2*k), eventually_gt_atTop 0] with b hb hb'
  have hb0 : (0:ℝ) < b := by positivity
  unfold loss
  nth_rw 1 [← Real.exp_log hb0]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith

lemma loss_tendsto (hp : Pace h) (k : ℕ) :
    Tendsto (fun b => loss b (h b) k) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => loss_nonneg) (loss_final hp k) ?_
  have ht : Tendsto h atTop atTop := by
    apply tendsto_atTop_mono' _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    change ∀ᶠ b : ℕ in atTop, log (b:ℝ) ≤ h b
    simpa only [one_mul] using hp.lower 1
  exact Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by norm_num))

lemma grows (C : ℝ) : ∀ᶠ b : ℕ in atTop, C ≤ (b:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

lemma loss_ulp (hp : Pace h) :
    ∀ᶠ b : ℕ in atTop, ulp (b^4) ≤ loss b (h b) 0 := by
  filter_upwards [hp.upper, eventually_ge_atTop 2] with b hb hb2
  have he : b^2 + b^2 ≤ b^4 := by
    nlinarith [show 2 ≤ b^2 by nlinarith]
  rw [loss_zero]
  refine (antitone_ulp he).trans ((ulp_le_exp_neg _).trans ?_)
  simpa using exp_le_exp.mpr (neg_le_neg hb)

lemma shrinking {δ : ℝ} (hδ : 0 < δ) (C : ℝ) : ∀ᶠ b : ℕ in atTop, C/(b:ℝ) ≤ δ :=
  (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hδ)

def outer (b : ℕ) := (1-1/(b:ℝ)^2)⁻¹

lemma outer_bounds (hb : (2:ℝ) ≤ b) : 1 < outer b ∧ outer b ≤ 2 := by
  have h : 0 < 1/(b:ℝ)^2 := by
    have : (0:ℝ) < b := by linarith
    positivity
  have h' : 1/(b:ℝ)^2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hp : 0 < 1-1/(b:ℝ)^2 := by linarith
  rw [outer, ← one_div, lt_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

def span (b : ℕ) := b^5

lemma span_big (hb : (2:ℝ) ≤ b) : 2*b ≤ span b := by
  have h : 2 ≤ b := by exact_mod_cast hb
  rw [span, pow_succ]
  gcongr
  exact (by norm_num : 2 ≤ 2^4).trans (by gcongr)

private lemma exp_tail (hp : Pace h) (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, (b:ℝ)^k * exp (-(b:ℝ)^3) ≤ loss b (h b) 0 := by
  filter_upwards [hp.upper, grows 2, grows k] with b hb hb2 hk
  have hb0 : (0:ℝ) < b := by linarith
  rw [loss_zero]
  nth_rw 1 [← exp_log hb0]
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have := log_le_sub_one_of_pos hb0
  nlinarith [mul_nonneg (show 0 ≤ (b:ℝ)-2 by linarith) (sq_nonneg (b:ℝ))]

private lemma tail_bound (hp : Pace h) (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, (b:ℝ)^k * (outer b)⁻¹^(span b) / (1-(outer b)⁻¹)
      ≤ loss b (h b) 0 := by
  filter_upwards [exp_tail hp (k+2), grows 2] with b htail hb
  have hb0 : (0:ℝ) < b := by linarith
  have h0 : 0 ≤ (outer b)⁻¹ := inv_nonneg.mpr (by linarith [(outer_bounds hb).1])
  have h1 : (outer b)⁻¹ ≤ exp (-(1/(b:ℝ)^2)) := by
    rw [outer, inv_inv]
    linarith [add_one_le_exp (-(1/(b:ℝ)^2))]
  refine le_trans ?_ htail
  rw [show 1-(outer b)⁻¹ = 1/(b:ℝ)^2 by simp [outer], one_div, div_inv_eq_mul, pow_add,
    mul_right_comm]
  gcongr
  apply (pow_le_pow_left₀ h0 h1 _).trans
  rw [← exp_nat_mul, span, Nat.cast_pow, exp_le_exp]
  apply le_of_eq
  field

/-! ## Cell readout -/

variable {α : Type} {T : Target} {C : ℝ}

/-- For a coefficient algorithm with arguments `((b, input), center, radius, index)`,
the regular modes. -/
def clear (g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss) (t : ℕ × α) (c : Gauss) (r : ℚ) (n : ℕ) :=
  embed (g (t,c,r,span t.1 + n))

/-- The principal-part modes; multiplied by radius, so that they give moments
of the residues in the original chart. -/
def echo (g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss) (t : ℕ × α) (c : Gauss) (r : ℚ) (n : ℕ) :=
  (r:ℂ) * embed (g (t,c,r,span t.1 - 1 - n))

@[fun_prop] lemma fc_clear [Code α] {β : Type} [Code β] {g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss}
    {t : β → ℕ × α} {c : β → Gauss} {r : β → ℚ} {n : β → ℕ}
    (hg : F g) (ht : F t) (hc : F c) (hr : F r) (hn : F n) :
    FC (fun x => clear g (t x) (c x) (r x) (n x)) := by
  unfold clear span
  with_reducible_and_instances fun_prop

@[fun_prop] lemma fc_echo [Code α] {β : Type} [Code β] {g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss}
    {t : β → ℕ × α} {c : β → Gauss} {r : β → ℚ} {n : β → ℕ}
    (hg : F g) (ht : F t) (hc : F c) (hr : F r) (hn : F n) :
    FC (fun x => echo g (t x) (c x) (r x) (n x)) := by
  unfold echo span
  with_reducible_and_instances fun_prop

structure Cell (T : Target) (C : ℝ) (b : ℕ) (c : ℂ) (r : ℝ)
    (f : ℂ → ℂ) {d : ℕ} (l m : Fin d → ℂ) : Prop where
  radius : |r| ≤ b
  analytic : AnalyticOnNhd ℂ f (closedBall 0 (outer b))
  bound : ∀ z ∈ closedBall (0:ℂ) (outer b), ‖f z‖ ≤ (b:ℝ)^20
  roots : ∀ i, ‖l i‖ ≤ (outer b)⁻¹
  residues : ∑ i, ‖m i‖ ≤ (b:ℝ)^20
  eqn : ∀ z, ‖z‖ = 1 → T.Q (c+r*z) = f z + ∑ i, m i / (z-l i)
  near : ∀ z, ‖z‖ = 1 → Near T C b (c+r*z)

def Reliable (g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss) (t : ℕ × α)
    (T : Target) (C x : ℝ) : Prop :=
  ∀ {c : Gauss} {r : ℚ} {f : ℂ → ℂ} {d : ℕ} {l m : Fin d → ℂ},
    Cell T C t.1 (embed c) r f l m →
    (∀ w, ‖w‖ ≤ 1 → ‖cut (span t.1) (clear g t c r) w - f w‖ ≤ loss t.1 x 10) ∧
    (∀ n < span t.1, ‖echo g t c r n - ∑ i, ((r:ℂ) * m i) * l i ^ n‖ ≤ loss t.1 x 10)

private lemma reliable_of {g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss} {u : α}
    (hb : (2:ℝ) ≤ b)
    (htail : (b:ℝ)^20 * (outer b)⁻¹^(span b) / (1-(outer b)⁻¹) ≤ loss b x 0)
    (hs : ∀ (c : Gauss) (r : ℚ), ∃ Y : ℕ → ℂ,
      (∀ j, let z := embed c + ((r:ℝ):ℂ) * node (2*span b) j
            Near T C b z → ‖Y j - T.Q z‖ ≤ loss b x 0) ∧
      ∀ i, ‖embed (g ((b,u),c,r,i)) - dft (span b) Y i‖ ≤ loss b x 0) :
    Reliable g (b,u) T C x := by
  intro c r f d l m hf
  obtain ⟨Y, hY, hG⟩ := hs c r
  have hR := (outer_bounds hb).1
  obtain ⟨A, hA⟩ := approx_cut (span b) hR hf.analytic hf.bound
  let B (n) := ∑ i, m i * l i ^ n
  have hg (i : ℕ) (hi : i < 2 * span b) :
      ‖embed (g ((b,u),c,r,i)) - band (span b) A B i‖ ≤ loss b x 3 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dft (span b) Y i) _).trans
      ((add_le_add (hG i) (dft_band (e := loss b x 2) ?_ hi)).trans (loss_add hb (by decide)))
    intro j
    let w := node (2 * span b) j
    have hw : ‖w‖ = 1 := node_norm ..
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hY j (hf.near w hw)) (show _ ≤ loss b x 1 from ?_)).trans
        (loss_add hb (by decide)))
    rw [hf.eqn w hw, norm_sub_rev, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add ((hA w hw.le).trans htail)
      ((approx_invcut _ hR hf.roots hf.residues hw).trans htail)).trans (loss_add hb (by decide)))
  constructor
  · intro w hw
    refine (norm_sub_le_norm_sub_add_norm_sub _ (cut (span b) A w) _).trans
      ((add_le_add (cut_bound (e := loss b x 3) ?_ hw) ((hA w hw).trans htail)).trans ?_)
    · intro i hi
      have hi : i < span b := hi
      simpa [band, clear] using hg (span b + i) (by omega)
    · change (span b : ℝ) * _ + _ ≤ loss b x 10
      rw [span, Nat.cast_pow, loss_add_left]
      exact loss_add hb (by decide)
  · intro n hn
    have hn : n < span b := hn
    have H := hg (span b - 1 - n) (by omega)
    rw [band, _root_.ite_eq_left (by omega), show span b - 1 - (span b - 1 - n) = n by omega] at H
    simp only [mul_assoc, ← Finset.mul_sum, echo, ← mul_sub, norm_mul]
    have hr : ‖(r:ℂ)‖ ≤ b := by simpa using hf.radius
    refine (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans ?_
    exact (loss_step hr).trans (loss_mono hb (by decide))

@[fun_prop] lemma f_span [Code α] {b : α → ℕ} (hb : F b) :
    F (fun x => span (b x)) := by
  unfold span
  with_reducible_and_instances fun_prop

@[fun_prop] lemma ac_node [Code α] {b j : α → ℕ} (hb : F b) (hj : F j) :
    AC (fun x => node (b x) (j x)) := by
  change AC (fun x => expI (2*π*(b x : ℝ)⁻¹) ^ j x)
  with_reducible_and_instances fun_prop

theorem recorder [Code α] (a : (ℕ × α) × Gauss → Gauss) (ha : F a) :
    ∃ g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss, F g ∧
      ∀ (T : Target) (C : ℝ) (θ : ℕ → α) (h : ℕ → ℝ),
        Pace h → Good T C θ a h → ∀ᶠ b : ℕ in atTop, Reliable g (b, θ b) T C (h b) := by
  obtain ⟨point,hpt,hpt'⟩ : AC (fun x : ℕ × Gauss × ℚ × ℕ =>
    embed x.2.1 + ((x.2.2.1:ℝ):ℂ) * node (2*span x.1) x.2.2.2) := by
    with_reducible_and_instances fun_prop
  let Y (t : ℕ × α) (c r j) := embed (a (t, point ((t.1, c, r, j), t.1^4)))
  obtain ⟨G,hG,eG⟩ : AC (fun x : (ℕ × α) × Gauss × ℚ × ℕ =>
    dft (span x.1.1) (Y x.1 x.2.1 x.2.2.1) x.2.2.2) := by
    dsimp only [dft, Y]
    with_reducible_and_instances fun_prop
  refine ⟨fun x => G (x,x.1.1^4), by with_reducible_and_instances fun_prop, ?_⟩
  intro T C θ h hp hg
  filter_upwards [hg, grows 2, tail_bound hp 20, loss_ulp hp] with b hb hb2 ht hu
  apply reliable_of hb2 ht
  intro c r
  exact ⟨Y (b, θ b) c r, fun j hj =>
    (hb _ hj _ (hpt' (b,c,r,j) (b^4))).trans (le_of_eq loss_zero.symm),
    fun i => (eG ((b, θ b),c,r,i) (b^4)).trans hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
