module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Vox

/-!
# Ray crossing calculus

`Cross` tests, at **all** separations and all large tape indices,
the price of a pair of bills. These are Dusk tests (real equalities),
after the temperature limit, **before** any outer averaging or
passes to metric spaces. Crossings with one's self and origin as in
`Echo` will yield alignment and hence printed points.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Filter Topology OAI.NumberTheory.RankCircuits
open CT Fan Dusk

/-- Batch of repetitions as a fraction of the standard count N. -/
def Fraction (d : ℕ → ℕ) (t : ℝ) : Prop :=
  Tendsto (fun n => (d n : ℝ) / N n) Tape.limFilter (𝓝 t)

lemma Fraction.full : Fraction N 1 := by
  unfold Fraction
  have h (n) : (N n : ℝ) ≠ 0 := by exact_mod_cast (N_pos n).ne'
  simp_rw [div_self (h _)]
  exact tendsto_const_nhds

/-- Mass per unit separation of the through wire. -/
def logCard (α : Type) : ℝ := Real.log (Nat.card α)

lemma logCard_equiv {α β : Type} (e : α ≃ β) : logCard α = logCard β := by
  rw [logCard, logCard, Nat.card_congr e]

lemma logCard_prod (α β : Type) [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul] <;>
    exact (Nat.cast_pos.mpr Nat.card_pos).ne'

lemma logCard_fun (α β : Type) [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl

variable {M : Tape.WeightPlan} {D : TPM.Deck E} {p : Nat.Primes} {A B : Rows ℕ}
  {k : ℕ → ℕ} {v w : ℝ}

namespace Vox

/-- Bills meet at horizontal separation H. -/
def price (D : TPM.Deck E) (x y : Vox p A) (n : ℕ) (d : Day D.S p) (ι : Tilt)
    (H : ℝ) : EReal :=
  cost d (x.bill D n ι (-H • z ι) + y.bill D n ι 0)

/-- Price criterion for squared distance `v`, after multiplying excess by k. -/
def Cross (D : TPM.Deck E) (M : Tape.WeightPlan) (k : ℕ → ℕ)
    (x y : Vox p A) (v : ℝ) : Prop :=
  ∀ J : ℝ, 0 < J → ∃ b : ℕ → ℝ,
    Tendsto (fun n => k n * b n) Tape.limFilter (𝓝 (v/(2*J))) ∧
    ∀ᶠ n in Tape.limFilter, ∀ d ι,
      price D x y n d ι (J * U M n) = ↑(U M n * (J * logCard (A n) + b n))

/-- Self-calibration and crossed calibrations against origin. -/
structure Echo (D : TPM.Deck E) (M : Tape.WeightPlan) (k : ℕ → ℕ)
    (x : Vox p A) (v : ℝ) : Prop where
  close : x.Close
  self : x.Cross D M k x 0
  left : x.Cross D M k (origin p A) v
  right : (origin p A).Cross D M k x v

variable {x y x' y' : Vox p A}

lemma Cross.like (h : x.Cross D M k y v) (hx : x.Like D x') (hy : y.Like D y') :
    x'.Cross D M k y' v := by
  intro J hJ
  obtain ⟨b,t,e⟩ := h J hJ
  refine ⟨b,t,?_⟩
  filter_upwards [hx, hy, e] with n hx hy e d ι
  rw [← e d ι, price, price, hx, hy]

lemma Cross.act (h : x.Cross D M k y v) (g : A.Gate B) :
    (x.act g).Cross D M k (y.act g) v := by
  intro J hJ
  obtain ⟨b,t,e⟩ := h J hJ
  refine ⟨b,t,?_⟩
  filter_upwards [e] with n e d ι
  rw [← logCard_equiv (g n), ← e d ι, price, bill_act, bill_act, ← map_add, cost_equiv]
  rfl

lemma Cross.tensor {u z : Vox p B}
    (h : x.Cross D M k y v) (h' : u.Cross D M k z w) :
    (x.tensor u).Cross D M k (y.tensor z) (v+w) := by
  intro J hJ
  obtain ⟨b,t,e⟩ := h J hJ
  obtain ⟨b',t',e'⟩ := h' J hJ
  refine ⟨fun n => b n + b' n, ?_, ?_⟩
  · simp_rw [mul_add, add_div]
    exact t.add t'
  filter_upwards [e,e'] with n e e' d ι
  specialize e d ι
  specialize e' d ι
  have hl : logCard (A.prod B n) = logCard (A n) + logCard (B n) := logCard_prod ..
  unfold price at *
  rw [hl, bill_tensor, bill_tensor, add_add_add_comm, ← map_add, ← map_add, cost_prod, e, e',
    ← EReal.coe_add]
  · congr 1; ring
  · exact Or.inl (e.trans_ne (EReal.coe_ne_top _))
  · exact Or.inl (e.trans_ne (EReal.coe_ne_bot _))

lemma price_origin (n : ℕ) (d : Day D.S p) (ι : Tilt) {H : ℝ} (h : 0 ≤ H) :
    price D (origin p A) (origin p A) n d ι H = ↑(H * logCard (A n)) := by
  rw [price, bill_origin, bill_origin, cost_stamp_pair _ (.apt D.a ..), dist_zero_right,
    norm_smul, norm_z, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg h, logCard]

lemma cross_origin : (origin p A).Cross D M k (origin p A) 0 := by
  intro J hJ
  refine ⟨fun _ => 0, ?_, Eventually.of_forall fun n d ι => ?_⟩
  · simp_rw [mul_zero, zero_div]
    exact tendsto_const_nhds
  rw [price_origin _ _ _ (mul_pos hJ (U_pos ..)).le, add_zero, mul_comm J (U ..), mul_assoc]

lemma Cross.rep {r : ℕ → ℕ} {θ : ℝ}
    (h : x.Cross D M N y v) (hr : Fraction r θ) :
    (x.rep r).Cross D M 1 (y.rep r) (θ * v) := by
  intro J hJ
  obtain ⟨b,t,e⟩ := h J hJ
  refine ⟨fun n => r n * b n, ?_, ?_⟩
  · rw [mul_div_assoc]
    refine ((show Tendsto .. from hr).mul t).congr fun n => ?_
    rw [Pi.one_apply, Nat.cast_one, one_mul, ← mul_assoc, div_mul_cancel₀]
    exact (Nat.cast_ne_zero.mpr (N_pos _).ne')
  filter_upwards [e] with n e d ι
  specialize e d ι
  have hl : logCard (copies r A n) = r n * logCard (A n) := by
    simpa only [Nat.card_fin] using logCard_fun (Fin (r n)) (A n)
  unfold price at *
  rw [bill_rep, bill_rep, ← map_add, cost_repeatBy, Fintype.card_fin, e,
    EReal.nsmul_eq_mul, ← EReal.coe_natCast, ← EReal.coe_mul, hl]
  congr 1; ring

lemma echo_origin : (origin p A).Echo D M k 0 :=
  ⟨close_origin, cross_origin, cross_origin, cross_origin⟩

lemma Echo.act (h : x.Echo D M k v) (g : A.Gate B) :
    (x.act g).Echo D M k v where
  close := h.close.act g
  self := h.self.act g
  left := (h.left.act g).like .refl (like_origin_act g)
  right := (h.right.act g).like (like_origin_act g) .refl

lemma Echo.tensor (h : x.Echo D M k v) {u : Vox p B} (j : u.Echo D M k w) :
    (x.tensor u).Echo D M k (v+w) where
  close := h.close.tensor j.close
  self := by simpa only [zero_add] using h.self.tensor j.self
  left := (h.left.tensor j.left).like .refl like_origin_tensor
  right := (h.right.tensor j.right).like like_origin_tensor .refl

lemma Echo.like (h : x.Echo D M k v) (e : x.Like D y) (hy : y.Close) :
    y.Echo D M k v :=
  ⟨hy, h.self.like e e, h.left.like e .refl, h.right.like .refl e⟩

lemma Echo.rep {d : ℕ → ℕ} {θ : ℝ} (h : x.Echo D M N v) (hd : Fraction d θ) :
    (x.rep d).Echo D M 1 (θ*v) where
  close := h.close.rep d
  self := by simpa only [mul_zero] using h.self.rep hd
  left := (h.left.rep hd).like .refl (like_origin_rep d)
  right := (h.right.rep hd).like (like_origin_rep d) .refl

end Vox

lemma tendsto_N : Tendsto (fun n => (N n : ℝ)) Tape.limFilter atTop := by
  simp_rw [N, Nat.cast_pow]
  exact (tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp Tape.tendsto_n_real

lemma Fraction.nonneg {d : ℕ → ℕ} {θ : ℝ} (h : Fraction d θ) : 0 ≤ θ :=
  ge_of_tendsto' h (fun _ => by positivity)

lemma Fraction.split {d : ℕ → ℕ} {θ : ℝ} (h : Fraction d θ) :
    ∃ d₁ d₂, Fraction d₁ (θ/2) ∧ Fraction d₂ (θ/2) ∧ ∀ n, d n = d₁ n + d₂ n := by
  have h₂ := (show Tendsto .. from h).div_const 2
  have lo : Fraction (fun n => d n / 2) (θ/2) := by
    have h₁ := h₂.sub (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_N)
    rw [sub_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_ <;> intro n <;>
      dsimp only <;> rw [div_right_comm (d n : ℝ)]
    · rw [← sub_div]
      have : (d n : ℝ) ≤ 2 * ((d n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : d n ≤ 2 * (d n / 2) + 1)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have : 2 * ((d n / 2 : ℕ) : ℝ) ≤ d n := by exact_mod_cast Nat.mul_div_le (d n) 2
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨_, fun n => d n - d n / 2, lo, ?_, fun n => by dsimp only; omega⟩
  have hs := (show Tendsto .. from h).sub lo
  rw [sub_half] at hs
  refine hs.congr (fun n => ?_)
  rw [Nat.cast_sub (Nat.div_le_self ..), sub_div]

lemma U_sq (M : Tape.WeightPlan) (n : ℕ) :
    U M n ^ 2 = N n * (Tape.n n : ℝ)^3 * M.val n / 2 := by
  rw [U, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- The units grow faster than the fifth power. -/
lemma tends_support (M : Tape.WeightPlan) :
    Tendsto (fun n => (Tape.n n : ℝ)^5 / U M n) Tape.limFilter (𝓝 0) := by
  have h : Tendsto (fun n => 2 / (Tape.n n : ℝ)^3) Tape.limFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp Tape.tendsto_n_real)
  have tz (n) : 0 < U M n := U_pos ..
  refine squeeze_zero (fun n => div_nonneg (by positivity) (tz n).le) ?_
    (show Tendsto (fun n => Real.sqrt (2 / (Tape.n n : ℝ)^3)) Tape.limFilter (𝓝 0) from
      Real.sqrt_zero ▸ h.sqrt)
  intro n
  rw [Real.le_sqrt (div_nonneg (by positivity) (tz n).le) (by positivity), div_pow,
    div_le_div_iff₀ (sq_pos_of_pos (tz n)) (pow_pos (Tape.n_pos_real n) _)]
  have hb : (1:ℝ) ≤ M.val n := by exact_mod_cast M.pos n
  rw [U_sq, N, Nat.cast_pow, mul_comm 2, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← pow_mul]
  exact le_mul_of_one_le_right (by positivity) hb

lemma tends_height (M : Tape.WeightPlan) :
    Tendsto (fun n => (Tape.n n : ℝ) / U M n) Tape.limFilter (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (by positivity) (U_pos M n).le) ?_ (tends_support M)
  intro n
  exact div_le_div_of_nonneg_right
    (le_self_pow₀ (by exact_mod_cast Tape.n_pos n) (by decide)) (U_pos ..).le

end OAI.NumberTheory.BSD.RADCOM.Rays
