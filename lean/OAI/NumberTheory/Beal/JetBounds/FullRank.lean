module

public import OAI.NumberTheory.Beal.JetBounds.Curved

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

/-! ## Reduction -/

variable {I : Sector}
section Reduction

variable {m n : ℕ}

/-- Residue ring reduction. -/
def reduce (h : m ∣ n) : ModO K n →+* ModO K m :=
  ModO.lift (modO m) (by obtain ⟨_, rfl⟩ := h; simp)

@[simp] theorem reduce_modO (h : m ∣ n) (x : 𝓞 K) :
    reduce h (modO n x) = modO m x := ModO.lift_modO ..

theorem surj_reduce (h : m ∣ n) :
    Function.Surjective (reduce (K := K) h) := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact ⟨_, reduce_modO h x⟩

def down (h : m ∣ n) (_ : ι) : ModO K n →+ ModO K m :=
  (reduce h).toAddMonoidHom

@[simp] theorem down_modO (h : m ∣ n) (i : ι) (x : 𝓞 K) :
    down h i (modO n x) = modO m x := reduce_modO h x

theorem surj_down (h : m ∣ n) :
    ∀ᶠ (i : ι) in u, Function.Surjective (down (K := K) h i) :=
  Eventually.of_forall fun _ => surj_reduce h

variable {t : ℝ}

theorem tap_pull_le {A B C : Type} [Finite A] [Finite B] [Finite C]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ht : 0 ≤ t) (f : A →+ B) (g : A →+ C)
    (h : ∀ x : A, g x = 0 → f x = 0) :
    (tap t).pull (fun _ => f) ≤
      ((tap t).pull (fun _ => g) : BProbe L I (fun _ => A)) := by
  refine le_iff.mpr fun W x hx => ?_
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq (x) : f (r (g x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, sub_eq_zero]; exact Function.invFun_eq ⟨_, rfl⟩)
  exact ⟨hx.1, by simpa only [eq] using tap_map hx.2 (fun _ y => f (r y))⟩

variable [NumberField K]

/-- Tapping through multiplication. -/
theorem tap_mul [NeZero m] [NeZero n] (ht : 0 ≤ t) (hd : m ∣ n)
    (c : ℕ) (hc : n = c*m) :
    (tap t).pull (fun _ => .mulLeft (modO n c)) =
      ((tap t).pull (down hd) : BProbe L I (fun _ => ModO K n)) := by
  have hz : (c : 𝓞 K) ≠ 0 := by
    exact_mod_cast (left_ne_zero_of_mul (hc ▸ NeZero.ne n))
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0 := by
    obtain ⟨y, rfl⟩ := modO_surjective x
    rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
      mul_dvd_mul_iff_left hz]
  exact le_antisymm (tap_pull_le ht _ (reduce hd).toAddMonoidHom fun x => (hk x).mpr)
    (tap_pull_le ht (reduce hd).toAddMonoidHom _ fun x => (hk x).mp)

end Reduction

/-! ## Teichmüller term -/

theorem cp_norm_p (p : Nat.Primes) : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

def threshold (p : Nat.Primes) (m : ℕ) : ℝ := Real.log p.val / p.val ^ m

theorem threshold_pos (p : Nat.Primes) (m : ℕ) : 0 < threshold p m :=
  div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) m)

@[simp] theorem threshold_zero (p : Nat.Primes) : threshold p 0 = Real.log p.val := by
  simp [threshold]

theorem threshold_le (p : Nat.Primes) (m : ℕ) : threshold p m ≤ Real.log p.val :=
  div_le_self (log_prime_pos p).le (one_le_pow₀ (prime_gt p).le)

variable [NumberField K] {b : Budget p} {P : Prism p K} {g : Strip b}

namespace Frame

variable (T : Frame L P b) (I)

theorem teich_p_pow (m d : ℕ) (g : Strip b) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) =
      T.F I (g.tilt (d * threshold p m)) := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (prime_gt p).le)
  have hw : P.w s (P.teich m p.val) = threshold p m := by
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]; rfl
  rw [T.star_F I s (P.teich_pow (P.isTeich_teich ..) _) ?_, P.w_pow, hw]
  intro h0
  have := congrArg (P.ev s) h0
  rw [map_zero, map_pow, he] at this
  exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) this

theorem kill_teich_p_pow (m d : ℕ) (hl : g.Low (d * threshold p m)) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) = ⊥ := by
  rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]

variable {m : ℕ}

theorem kill_p_sub_xi (hl : g.Low (threshold p m)) :
    T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  rw [P.xi_def, sub_sub_cancel]
  simpa using T.kill_teich_p_pow I m 1 (by simpa using hl)

theorem star_p (hl : g.Low (threshold p m)) {A : BProbe L I T.X} (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star (P.xi m) A :=
  T.C.star_congr (T.C.kill_down ha (T.kill_p_sub_xi I hl))

/-! ## Nilpotence -/

private theorem dvd_choose {q d n i : ℕ} (hi : i ≤ d) (hd : d ≤ n)
    (h : q^d * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · omega
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_factorial (by omega) hi)).trans h) _

theorem nilp_p (A : BProbe L I T.X) :
    T.C.star ((p.val : P.R)^b.n) A = ⊥ := by
  apply T.C.star_zero_of
  filter_upwards [T.compatible ((p.val ^ b.n : ℕ) : 𝓞 K)] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h

theorem nilp (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  have hl : g.Low (d * threshold p m) := by
    refine fun _ hr => (g.low hr).trans ?_
    rw [threshold, ← mul_div_assoc, le_div_iff₀' (pow_pos (one_pos.trans (prime_gt p)) m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hm) b.pos.le).trans he
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt d i with hi | hi
  · refine T.C.kill_dvd (T.kill_teich_p_pow I m d hl) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  · refine T.C.kill_dvd (T.nilp_p I _) ?_
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hh := Nat.cast_dvd_cast (α := P.R) (dvd_choose hi.le hd hdvd)
    rw [Nat.cast_pow] at hh
    exact dvd_trans (by rw [← pow_add, Nat.sub_add_cancel (hi.le.trans hd)])
      (mul_dvd_mul dvd_rfl hh)

/-! ## Full rank -/

variable {D : Band} {t : ℝ}

theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (i j : ℕ) (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  have hp : T.C.star ((p.val : P.R)^i) (T.F I g) = _ :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have he : (T.F I g).pull T.lit = tap t :=
    T.saturate I _ hd hf (hl.mono (threshold_le ..))
  rw [← hp, ← Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  exact tap_mul hf.1 _ _ (by rw [h, pow_add])

theorem loss_xi_ge (hm : m ≤ b.shifts) (g : Strip b) :
    Module.finrank ℚ K * g.area ≤ T.C.loss (P.xi m) (T.F I g) := by
  have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp I hm g)]
  exact T.C.loss_pow (T.stable_F I g) _ _

theorem cap_star_xi (hm : m ≤ b.shifts) (g : Strip b) :
    (T.C.star (P.xi m) (T.F I g)).cap =
      ((b.n : ℝ)-1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (P.xi m) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [F_sup, Coeff.star_sup]) _ (threshold_pos p m) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
    exact sub_le_sub_left (T.loss_xi_ge I hm g) _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.lit_xi_pow I hd hf hl 1 (b.n-1) (by omega)
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]

theorem loss_xi (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  rw [Coeff.loss, cap_F, T.cap_star_xi I hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.Full (P.xi m) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp I hm g, by rw [T.loss_xi I hm, cap_F]⟩

/-! ## Each branch contributes -/

variable {s : Slot p K}

theorem ghost_le_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g ≤ T.C.ker (P.eta s) (T.F I g) :=
  T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs I g⟩

theorem loss_eta_ge (hs : s.1 ≤ b.shifts) (g : Strip b) :
    g.area ≤ T.C.loss (P.eta s) (T.F I g) := by
  rw [← T.cap_ghost I hs, ← Coeff.cap_ker]
  exact cap_mono (T.ghost_le_ker I hs g)

theorem loss_eta (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.eta s) (T.F I g) = g.area := by
  obtain ⟨m, σ⟩ := s
  have hi : 2*1 ≤ b.n := le_trans (by decide) b.big
  have he : ∑ _ : (K →+* ℂ_[p]), g.area =
      ∑ τ, T.C.loss (P.eta (m,τ)) (T.F I g) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
      ← (T.full I (m := m) hs g).loss_prod_eq_of_dvd hi _ _ (by rw [pow_one, P.xi_eq_prod]),
      ← P.xi_eq_prod, T.loss_xi I hs]
  exact ((Finset.sum_eq_sum_iff_of_le (fun τ _ => T.loss_eta_ge I (s := (m,τ)) hs g)).mp
    he σ (Finset.mem_univ _)).symm

theorem ghost_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g = T.C.ker (P.eta s) (T.F I g) :=
  eq_of_cap_le (T.ghost_le_ker I hs g)
    (by rw [Coeff.cap_ker, T.loss_eta I hs, T.cap_ghost I hs])

end Frame

end OAI.NumberTheory.Beal.Jets
