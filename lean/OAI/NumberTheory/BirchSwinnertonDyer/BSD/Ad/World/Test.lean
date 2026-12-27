module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Cost

/-!
The phase test as a supremum over modulations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open CAT Info

variable {S : World} {X Y G H : Type}

section tone

variable (S) [Finite G]
variable (e g : X → G → ℂ)

@[simp] theorem tone_zero : S.tone (0 : X → G → ℂ) = 1 := by
  funext
  simp [tone]

theorem tone_add : S.tone (e+g) = S.tone e * S.tone g := by
  funext
  simp [tone, mul_add, expU_add, ← MatU.diag_mul]

theorem tone_neg : S.tone (-e) = (S.tone e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← tone_add])

theorem tone_modulate (q : X → ℂ) (w : G → ℂ) (x : X) :
    S.tone (modulate q w) x =
      MatU.block (fun b => MatU.spin (expU (S.k * (w b * q x)))) := by
  simp only [tone, modulate, MatU.spin_expU, MatU.block_diag, mul_assoc]

theorem charge_tone_re (x : X) :
    (S.tone e x).charge ≤ (S.k : ℝ)^2 * avg (fun b => ((e x b).re)^2) := by
  refine (MatU.charge_diag_le _).trans ?_
  simp [Complex.norm_exp, mul_pow, avg_mul]

theorem charge_tone (x : X) :
    (S.tone e x).charge ≤ (S.k : ℝ)^2 * avg (fun b => ‖e x b‖^2) :=
  (S.charge_tone_re ..).trans (mul_le_mul_of_nonneg_left
    (avg_mono fun _ => sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))) (sq_nonneg _))

end tone

theorem scale_charge_le {a b : ℝ} (h : a ≤ (S.k : ℝ)^2 * b) :
    S.μ * √a ≤ √2 * √b := by
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) S.μ_pos.le).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq S.k_pos.le, ← mul_assoc, μ,
    div_mul_cancel₀ _ S.k_pos.ne']

variable [Finite G] [Finite X]

theorem avg_tone_re (e : X → G → ℂ) :
    S.μ * √(avg (fun a => (S.tone e a).charge)) ≤
      √2 * √(avg (fun a => avg (fun b => ((e a b).re)^2))) :=
  scale_charge_le (by rw [← avg_mul]; exact avg_mono (S.charge_tone_re _))

theorem avg_tone (e : X → G → ℂ) :
    S.μ * √(avg (fun a => (S.tone e a).charge)) ≤
      √2 * √(avg (fun a => avg (fun b => ‖e a b‖^2))) :=
  scale_charge_le (by rw [← avg_mul]; exact avg_mono (S.charge_tone _))

theorem avg_modulate [Nonempty G] (q : X → ℂ) {w : G → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1) :
    avg (fun a => avg (fun c => ‖modulate q w a c‖^2)) ≤ avg (fun a => ‖q a‖^2) := by
  refine avg_mono fun a => avg_le fun c => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa [modulate] using mul_le_mul_of_nonneg_right (hw c.1) (norm_nonneg (q a))

variable [Nonempty G] [Nonempty X] [Finite Y] [Nonempty Y] [Finite H] [Nonempty H]

namespace Sky

variable (x : S.Sky X) (y : S.Sky Y)

section phase

variable (e g : X → G → ℂ)

theorem phase_nonneg : 0 ≤ x.phase e := x.cost_nonneg ..

@[simp] theorem phase_zero : x.phase (0 : X → G → ℂ) = 0 := by simp [phase]

theorem phase_add_le : x.phase (e+g) ≤ x.phase e + x.phase g := by
  rw [phase, tone_add]; exact x.cost_mul_le ..

theorem phase_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → X → G → ℂ) :
    x.phase (fun a b => ∑ i ∈ s, f i a b) ≤ ∑ i ∈ s, x.phase (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact (x.phase_zero (G:=G)).le
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (x.phase_add_le (f i) _).trans (add_le_add le_rfl ih)

@[simp] theorem phase_neg : x.phase (-e) = x.phase e := by simp [phase, tone_neg]

theorem lipschitz_phase : LipschitzWith 2 (fun x : S.Sky X => x.phase e) :=
  lipschitz_cost _ _

theorem phase_mix (x' : S.Sky X) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (mix s x x').phase e ≤ (1-s)*x.phase e + s*x'.phase e :=
  x.cost_mix _ _ x' hs

theorem phase_le (x' : S.Sky X) : x.phase e ≤ x'.phase e + 2 * dist x x' :=
  x.cost_le _ _ x'

theorem phase_perm (r : X ≃ Y) (e : Y → G → ℂ) :
    (r ◂ₛ x).phase e = x.phase (fun a => e (r a)) :=
  x.cost_perm 1 r (S.tone e)

theorem phase_relabel (r : H ≃ G) :
    x.phase (fun a b => e a (r b)) = x.phase e := by
  unfold phase
  rw [← x.cost_reindex _ (S.tone e) r.symm]
  unfold tone
  simp [MatU.reindex_diag]

theorem phase_ten_fst :
    (x ⊗ₛ y).phase (fun a => e a.1) = x.phase e :=
  x.cost_ten_fst y 1 (S.tone e)

theorem phase_ten_snd :
    (y ⊗ₛ x).phase (fun a => e a.2) = x.phase e :=
  x.cost_ten_snd y 1 (S.tone e)

theorem phase_fst :
    x.phase (fun a (b : G × H) => e a b.1) = x.phase e := by
  unfold phase
  rw [← x.cost_kron_one (H:=H) _ (S.tone e)]
  unfold tone
  simp [MatU.diag_kron_one]

theorem phase_snd :
    x.phase (fun a (b : H × G) => e a b.2) = x.phase e := by
  unfold phase
  rw [← x.cost_one_kron (H:=H) _ (S.tone e)]
  unfold tone
  simp [MatU.one_kron_diag]

theorem phase_ten_sq (f : Y → H → ℂ) :
    (x ⊗ₛ y).phase (fun a (b:G × H) => e a.1 b.1 + f a.2 b.2) ^ 2 =
      x.phase e ^ 2 + y.phase f ^ 2 := by
  unfold phase
  rw [← cost_ten_sq]
  unfold tone
  simp [MatU.diag_kron_diag, mul_add, expU_add]

theorem phase_beacon {l : ℝ} (hl : 1 ≤ l) :
    (S.beacon X l).phase e ≤ √2 * √(avg (fun a => avg (fun b => ‖e a b‖^2))) :=
  (cost_beacon _ _ hl).trans (avg_tone e)

theorem phase_beacon_re {l : ℝ} (hl : 1 ≤ l) :
    (S.beacon X l).phase e ≤ √2 * √(avg (fun a => avg (fun b => ((e a b).re)^2))) :=
  (cost_beacon _ _ hl).trans (avg_tone_re e)

theorem phase_ghost (f : G → ℂ) :
    x.phase (fun _ => f) ≤ √2 * √(avg (fun b => ‖f b‖ ^ 2)) :=
  let e : Unit → G → ℂ := fun _ => f
  (x.cost_ghost 1 (S.tone e ())).trans (scale_charge_le (S.charge_tone e ()))

end phase

variable (q : X → ℂ)

private theorem modulated_beacon {l : ℝ} (hl : 1 ≤ l) {w : G → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1) :
    (S.beacon X l).phase (modulate q w) ≤ √2 * √(avg (fun a => ‖q a‖^2)) :=
  (phase_beacon _ hl).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (avg_modulate q hw))
    (Real.sqrt_nonneg _))

theorem trials_nonempty : (x.trials q).Nonempty :=
  ⟨_, Unit, inferInstance, inferInstance, fun _ => 0, by simp, rfl⟩

theorem trials_bddAbove : BddAbove (x.trials q) := by
  use √2 * √(avg (fun a => ‖q a‖^2)) + 2 * dist x (S.beacon X 1)
  rintro c ⟨_, _, _, w, hw, rfl⟩
  exact (x.phase_le _ _).trans (add_le_add (modulated_beacon q le_rfl hw) le_rfl)

theorem phase_le_test (w : G → ℂ) (hw : ∀ b, ‖w b‖ ≤ 1) :
    x.phase (modulate q w) ≤ x.test q :=
  le_csSup (x.trials_bddAbove q) ⟨G, inferInstance, inferInstance, w, hw, rfl⟩

theorem test_le_of {x : S.Sky X} {q : X → ℂ} {c : ℝ}
    (h : ∀ (P : Type) [Finite P] [Nonempty P] (w : P → ℂ),
      (∀ b, ‖w b‖ ≤ 1) → x.phase (modulate q w) ≤ c) :
    x.test q ≤ c := by
  apply csSup_le (x.trials_nonempty q)
  rintro a ⟨_, _, _, w, hw, rfl⟩
  exact h _ w hw

theorem test_nonneg : 0 ≤ x.test q :=
  (phase_nonneg ..).trans (x.phase_le_test q (fun _ : Unit => 0) (by simp))

@[simp] theorem test_zero : x.test 0 = 0 := by
  refine le_antisymm (test_le_of ?_) (x.test_nonneg _)
  intro P _ _ w _
  rw [show modulate 0 w = (0:X→_) by funext; simp [modulate], phase_zero]

theorem test_beacon {l : ℝ} (hl : 1 ≤ l) :
    (S.beacon X l).test q ≤ √2 * √(avg (fun a => ‖q a‖^2)) :=
  test_le_of (fun _ _ _ _ => modulated_beacon q hl)

theorem test_add_le (r : X → ℂ) : x.test (q+r) ≤ x.test q + x.test r := by
  refine test_le_of fun P _ _ w hw => ?_
  rw [show modulate (q+r) w = modulate q w + modulate r w by
    funext; simp [modulate, mul_add, add_mul]]
  exact (x.phase_add_le ..).trans (add_le_add (x.phase_le_test _ w hw) (x.phase_le_test _ w hw))

@[simp] theorem test_neg : x.test (-q) = x.test q := by
  have aux (r : X → ℂ) : x.test (-r) ≤ x.test r := by
    refine test_le_of fun P _ _ w hw => ?_
    rw [show modulate (-r) w = -modulate r w by funext; simp [modulate], phase_neg]
    exact x.phase_le_test r w hw
  exact le_antisymm (aux q) (by simpa using aux (-q))

theorem abs_test_sub_le (r : X → ℂ) :
    |x.test q - x.test r| ≤ x.test (q-r) :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (by simpa using x.test_add_le (q-r) r),
    sub_le_iff_le_add.mpr (by rw [← test_neg x (q-r), neg_sub]; simpa using x.test_add_le (r-q) q)⟩

theorem test_le (x' : S.Sky X) : x.test q ≤ x'.test q + 2 * dist x x' :=
  test_le_of fun _ _ _ w hw => (x.phase_le _ _).trans (add_le_add (x'.phase_le_test q w hw) le_rfl)

theorem test_mix (x' : S.Sky X) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (mix s x x').test q ≤ (1-s)*x.test q + s*x'.test q := by
  refine test_le_of fun _ _ _ w hw => (x.phase_mix _ x' hs).trans ?_
  obtain ⟨_,_⟩ := hs
  gcongr <;> apply phase_le_test <;> assumption

theorem lipschitz_test : LipschitzWith 2 (fun x : S.Sky X => x.test q) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_ofNat]
  have := x'.test_le q x
  rw [dist_comm] at this
  constructor <;> linarith [x.test_le q x']

private theorem test_transport (r : Y → ℂ)
    (h : ∀ (P : Type) [Finite P] [Nonempty P] (w : P → ℂ),
      x.phase (modulate q w) = y.phase (modulate r w)) :
    x.test q = y.test r := by
  apply le_antisymm
  · exact test_le_of fun _ _ _ w hw => (h _ w).le.trans (y.phase_le_test r w hw)
  · exact test_le_of fun _ _ _ w hw => (h _ w).symm.le.trans (x.phase_le_test q w hw)

theorem test_perm (e : X ≃ Y) (r : Y → ℂ) :
    (e ◂ₛ x).test r = x.test (fun i => r (e i)) :=
  test_transport _ _ _ _ fun _ _ _ w => x.phase_perm e (modulate r w)

theorem test_ten_fst : (x ⊗ₛ y).test (fun i => q i.1) = x.test q :=
  test_transport _ _ _ _ fun _ _ _ w => x.phase_ten_fst y (modulate q w)

theorem test_ten_snd : (y ⊗ₛ x).test (fun i => q i.2) = x.test q :=
  test_transport _ _ _ _ fun _ _ _ w => x.phase_ten_snd y (modulate q w)

/-- A simultaneous sign can be added for free when already a symmetry
of the gate. Only compare actual diagonal entries, allowing exponent
differences by periods. -/
theorem phase_sign (u : X → G → ℂ) (r : G ≃ G)
    (h : ∀ a b, expU (S.k * u a (r b)) = (expU (S.k * u a b))⁻¹) :
    x.phase u =
      x.phase (fun a (i:G × Fin 2) => u a i.1 * MatU.sign i.2) := by
  let v a (i:G × Fin 2) := u a i.1
  let e := Equiv.prodCongrLeft (fun s : Fin 2 => if s = 0 then Equiv.refl G else r)
  refine (x.phase_fst (H:=Fin 2) u).symm.trans ((x.phase_relabel v e).symm.trans ?_)
  unfold phase
  congr 1
  funext a
  unfold tone
  congr 1
  funext i
  change expU (S.k * u a ((if i.2=0 then Equiv.refl G else r) i.1)) = _
  by_cases hi : i.2 = 0 <;> simp [hi, MatU.sign, expU_neg, h]

theorem phase_le_test_sym (w : G → ℂ) (hw : ∀ b, ‖w b‖ ≤ 1) (r : G ≃ G)
    (hr : ∀ b, w (r b) = -w b) :
    x.phase (fun a b => w b * q a) ≤ x.test q := by
  rw [phase_sign _ _ r (by simp [hr, expU_neg])]
  exact x.phase_le_test q w hw

theorem test_mul_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    x.test (fun i => z * q i) ≤ x.test q := by
  refine test_le_of fun _ _ _ w hw => ?_
  rw [show modulate (fun i => z * q i) w = modulate q (fun b => w b * z) by
     funext; simp [modulate, mul_assoc]]
  apply phase_le_test
  intro b
  simpa using mul_le_mul (hw b) hz (norm_nonneg _) zero_le_one

theorem test_mul {z : ℂ} (hz : ‖z‖ = 1) : x.test (fun i => z * q i) = x.test q := by
  refine le_antisymm (x.test_mul_le q hz.le) ?_
  have hz' : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; simp)
  simpa [hz'] using x.test_mul_le (fun i => z * q i) (z:=z⁻¹) (by simp [hz])

theorem test_nat_mul (n : ℕ) :
    x.test (fun i => n * q i) ≤ n * x.test q := by
  induction n with
  | zero => simp; exact x.test_zero.le
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact (x.test_add_le (fun i => n * q i) q).trans (add_le_add ih le_rfl)

theorem test_scale {n : ℕ} {z : ℂ} (h : ‖z‖ ≤ n) :
    x.test (fun i => z * q i) ≤ n * x.test q := by
  by_cases hn : n = 0
  · simp [hn] at h
    simp [h, hn]; exact x.test_zero.le
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine le_trans ?_ (x.test_nat_mul q n)
  simpa [← mul_assoc, hn'] using x.test_mul_le (fun i => n * q i)
    (z:=z/n) (by simpa [div_le_one (by positivity : (0:ℝ)<n)])

theorem test_scale' (z : ℂ) :
    x.test (fun i => z * q i) ≤ (‖z‖+1) * x.test q :=
  (x.test_scale q (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (norm_nonneg _)).le (x.test_nonneg q))

theorem test_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → X → ℂ) :
    x.test (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, x.test (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact x.test_zero.le
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (x.test_add_le (f i) _).trans (add_le_add le_rfl ih)

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
