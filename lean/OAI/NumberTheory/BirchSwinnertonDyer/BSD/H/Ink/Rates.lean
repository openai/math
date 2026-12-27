module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Xi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Nib
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Len


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField
open scoped ENNReal

namespace Ink

open Twist

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

lemma beta_dvd_xi (j : ℤ) (σ : K →+* CPlus p) :
    beta j σ ∣ algebraMap _ _ (xi p j) := by
  rw [beta_dvd, eval_left, ghost_xi]

lemma beta_regular (j : ℤ) (σ : K →+* CPlus p) :
    IsRegular (beta j σ) := by
  have := Module.Free.of_basis (Twist.basis (Ink p) K)
  have h (x y : Twist (Ink p) K) (he : beta j σ * x = beta j σ * y) : x = y := by
    obtain ⟨c,hc⟩ := beta_dvd_xi j σ
    apply IsSMulRegular.of_ne_zero (xi_ne_zero p j)
    beta_reduce
    rw [Twist.smul_eq,Twist.smul_eq,hc,mul_comm _ c,mul_assoc,mul_assoc,he]
  exact ⟨fun x y => h x y, fun x y he => h x y (by rw [mul_comm,mul_comm _ y]; exact he)⟩

lemma beta_die (j : ℤ) (σ : K →+* CPlus p) :
    Die j (eval j σ) (beta j σ) :=
  ⟨fun _ => eval_left .., eval_norm_le j σ, beta_dvd _ _, beta_regular ..⟩

variable (j : ℤ) (σ : K →+* CPlus p)

lemma col_beta_shade (m : ℕ) (b : ℝ) :
    col ⊤ (pair p (beta j σ ^ m) (algebraMap _ _ (shade p b))) =
      m * ENNReal.ofReal b :=
  (beta_die ..).col_shade ..

lemma col_beta_pow (m k : ℕ) :
    col ⊤ (pair p (beta j σ ^ m) ((p : Twist (Ink p) K)^k)) =
      m * ENNReal.ofReal (k * (Real.log p / (p:ℝ)^j)) :=
  (beta_die ..).col_p ..

lemma pow_mem_pair_pow {R : Type*} [CommRing R] [Algebra (Ink p) R] {a b x : R}
    (h : x ∈ pair p a b) (m n : ℕ) : x^(m+n) ∈ pair p (a^m) (b^n) := by
  unfold pair; rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow h _)

lemma shade_mem_beta_pow {m k : ℕ} {b : ℝ}
    (hb : (m+k : ℝ) * (Real.log p / (p:ℝ)^j) ≤ b) :
    algebraMap _ _ (shade p b) ∈ pair p (beta j σ ^ m) ((p : Twist (Ink p) K)^k) := by
  let v := Real.log p / (p:ℝ)^j
  have hv := div_pos (logp_pos p) (pz_pos p j)
  have h : algebraMap _ _ (shade p v) ∈ pair p (beta j σ) (p : Twist (Ink p) K) := by
    rw [(beta_die ..).mem,(beta_die ..).norm_shade,posPart_of_nonneg hv.le,
      mul_div_cancel₀ _ (pz_pos p j).ne',map_natCast,CPlus.norm_p,exp_neg_logp]
  rw [← Nat.cast_add] at hb
  obtain ⟨x,hx⟩ := Ink.shade_dvd _ hb
  rw [hx,shade_nat_mul,map_mul,map_pow,mul_comm]
  exact pair_mul (pow_mem_pair_pow h m k) _

/-- Branch kernel in a Twist module. -/
def tintSub (m : ℕ) (b : ℝ) : Submodule (Ink p) (Twist (Ink p) K) :=
  pair p (beta j σ ^ m) (algebraMap _ _ (shade p b))

lemma col_tintSub (m : ℕ) (b : ℝ) :
    col ⊤ (tintSub j σ m b) = m * ENNReal.ofReal b := col_beta_shade ..

@[simp] lemma thin_tintSub (m : ℕ) (b : ℝ) : Thin (tintSub j σ m b) := by
  rw [Thin,col_tintSub]; exact ENNReal.mul_ne_top (by simp) (by simp)

lemma len_tintSub (m : ℕ) (b : ℝ) :
    len ⊤ (tintSub j σ m b) = m * b⁺ := by
  simp [len,col_tintSub,ENNReal.toReal_ofReal',posPart_def]

variable {j σ} {m k : ℕ} {a b : ℝ} {x : Twist (Ink p) K}

lemma mem_tintSub : x ∈ tintSub j σ m b ↔ Tint j σ m b x := by
  rw [tintSub,mem_pair,tint_iff,base_self]

lemma tintSub_anti (hab : a ≤ b) : tintSub j σ m b ≤ tintSub j σ m a :=
  fun _ hx => mem_tintSub.mpr ((mem_tintSub.mp hx).mono le_rfl hab)

lemma len_tintSub_tintSub :
    len (tintSub j σ m a) (tintSub j σ m b) = m * (b⁺ - a⁺)⁺ := by
  rcases le_total a b with h | h
  · rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono h)),
      mul_sub, ← len_tintSub j σ, ← len_tintSub j σ,
      ← len_top_add (thin_tintSub _ _ _ b) (tintSub_anti h)]
    ring
  · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono h)), mul_zero]
    exact len_zero (tintSub_anti h)

/-- Rectangle kernel in a Twist module. -/
def twPanel (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (k : ℕ) (b : ℝ) :
    Submodule (Ink p) (Twist (Ink p) K) :=
  (panelOn p _ k b).restrictScalars _

lemma twPanel_pair :
    twPanel p K k b = pair p (algebraMap _ _ (shade p b)) ((p : Twist (Ink p) K)^k) := by
  rw [twPanel,pair,panelOn_eq]

lemma mem_twPanel {ι : Type*} (B : Module.Basis ι ℤ (𝓞 K)) :
    x ∈ twPanel p K k b ↔ ∀ i, Font.Depth k b (coeff B i x) :=
  Twist.mem_panel B

lemma twPanel_anti (hab : a ≤ b) : twPanel p K k b ≤ twPanel p K k a :=
  fun _ hx => panelOn_mono _ le_rfl hab hx

section
variable (p K k b)

lemma col_twPanel :
    col ⊤ (twPanel p K k b) = Module.finrank ℚ K * k * ENNReal.ofReal b := by
  let e := (Twist.basis (Ink p) K).equivFun
  have hc : Fintype.card (Ix K) = Module.finrank ℚ K :=
    (Module.finrank_eq_card_basis (RingOfIntegers.basis K)).symm.trans (RingOfIntegers.rank K)
  have h : twPanel p K k b =
      (Submodule.pi Set.univ (fun _ => panel p k b)).comap e.toLinearMap := by
    ext
    rw [mem_twPanel (RingOfIntegers.basis K),Submodule.mem_comap]
    simp only [Submodule.mem_pi,Set.mem_univ,forall_true_left,Ink.mem_panel]
    rfl
  rw [h,col_top_comap_equiv,col_top_pi]
  simp [col_panel,hc,mul_assoc]

@[simp] lemma thin_twPanel : Thin (twPanel p K k b) := by
  rw [Thin,col_twPanel]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)

lemma len_twPanel :
    len ⊤ (twPanel p K k b) = Module.finrank ℚ K * k * b⁺ := by
  simp [len,col_twPanel,ENNReal.toReal_ofReal',posPart_def]

end

lemma len_twPanel_twPanel :
    len (twPanel p K k a) (twPanel p K k b) = Module.finrank ℚ K * k * (b⁺ - a⁺)⁺ := by
  rcases le_total a b with h | h
  · rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono h)),
      mul_sub, ← len_twPanel p, ← len_twPanel p,
      ← len_top_add (thin_twPanel p K k b) (twPanel_anti h)]
    ring
  · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono h)), mul_zero]
    exact len_zero (twPanel_anti h)

namespace Nib

variable {c : Twist (Ink p) K}

lemma twPanel_le (h : Nib j σ m b k c) :
    twPanel p K k b ≤ tintSub j σ m b :=
  fun _ hx => mem_tintSub.mpr (mem_tintIdeal.mp (h.panel_le hx))

lemma sup (h : Nib j σ m b k c) (hab : a ≤ b) :
    twPanel p K k a ⊔ tintSub j σ m b = tintSub j σ m a := by
  refine le_antisymm (sup_le (h.mono hab).twPanel_le (tintSub_anti hab)) ?_
  intro x hx
  obtain ⟨y,hy⟩ := mem_tintSub.mp hx
  exact Submodule.mem_sup.mpr
    ⟨_,shade_smul_mem_panelOn _,_,mem_tintSub.mpr hy.tint,by abel⟩

lemma len_twPanel_tintSub (h : Nib j σ m b k c) (a : ℝ) :
    len (twPanel p K k a) (tintSub j σ m b) = m * (b⁺ - a⁺)⁺ := by
  rcases le_total a b with hab | hba
  · rw [← len_sup_right, h.sup hab, len_tintSub_tintSub]
  · rw [len_zero ((twPanel_anti hba).trans h.twPanel_le),
      posPart_of_nonpos (sub_nonpos.mpr (posPart_mono hba)), mul_zero]

lemma saving (h : Nib j σ m b k c) (a : ℝ) {z : ℝ} (hbz : b ≤ z) :
    len (twPanel p K k a ⊓ tintSub j σ m b) (twPanel p K k z) =
      Module.finrank ℚ K * k * (z⁺ - a⁺)⁺ - m * (b⁺ - a⁺)⁺ := by
  rw [← len_twPanel_twPanel (p := p), ← h.len_twPanel_tintSub,
      eq_sub_iff_add_eq, add_comm,
      len_inf_add _ (thin_tintSub _ _ _ _) (thin_twPanel _ _ _ _),
      inf_eq_right.mpr ((twPanel_anti hbz).trans h.twPanel_le)]

end Nib

section Scalar
variable (j σ m k)

lemma range_pow_sup_tintSub (hb : (m+k : ℝ) * (Real.log p / (p:ℝ)^j) ≤ b) :
    (LinearMap.mulLeft (Ink p) ((p : Twist (Ink p) K)^k)).range ⊔ tintSub j σ m b =
      pair p (beta j σ ^ m) ((p : Twist (Ink p) K)^k) := by
  unfold tintSub
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x,rfl⟩; exact right_mem_pair ⟨x,rfl⟩
    · exact pair_le (left_mem_pair dvd_rfl) (shade_mem_beta_pow _ _ hb)
  · intro x hx
    obtain ⟨y,z,h⟩ := mem_pair.mp hx
    exact Submodule.mem_sup.mpr
      ⟨_,⟨z,rfl⟩,_,left_mem_pair ⟨y,rfl⟩,by rw [LinearMap.mulLeft_apply,← h]; abel⟩

lemma len_comap_pow_tintSub (hb : (m+k : ℝ) * (Real.log p / (p:ℝ)^j) ≤ b) :
    len ⊤ ((tintSub j σ m b).comap (LinearMap.mulLeft (Ink p) ((p : Twist (Ink p) K)^k))) =
      m * b - m * (k * (Real.log p / (p:ℝ)^j)) := by
  have hv := div_pos (logp_pos p) (pz_pos p j)
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have h := len_top_exact (LinearMap.mulLeft (Ink p) ((p : Twist (Ink p) K)^k))
    (thin_tintSub j σ m b)
  rw [range_pow_sup_tintSub _ _ _ _ hb, len_tintSub, posPart_of_nonneg hb0,
    len,col_beta_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h
end Scalar

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
