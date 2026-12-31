module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Fisher
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Tally


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal



open Fisher

variable {n : ℕ} {I : Type*}

lemma dini_tally {s : Fin n → ℝ} (hs : Antitone s) {a : ℝ → Fin (n+1) → ℝ}
    {b : Fin (n+1) → ℝ}
    (h : ∀ i, Dini (fun t => a t i) (b i))
    (h₀ : HasDerivAt (fun t => a t 0) (b 0) 0)
    (h₁ : HasDerivAt (fun t => a t (Fin.last _)) (b (Fin.last _)) 0) :
    Dini (fun t => tally s (a t)) (tally s b) := by
  cases n with
  | zero => simp only [tally_empty]; exact Dini.const _
  | succ n =>
    simp_rw [tally_parts]
    exact (Dini.sum _ fun i _ => (h _).const_mul (tally_gap_nonneg hs i)).add
      (.of_deriv ((h₁.const_mul _).sub (h₀.const_mul _)))

structure Ledger (I : Type*) (n : ℕ) where
  v : I → ℝ
  mass : (I → ℝ) → ℝ
  target : (I → ℝ) → ℝ
  loc : (I → ℝ) → ℝ
  rank : (I → ℝ) → Fin (n+1) → ℝ

namespace Ledger

variable (r : Ledger I n)

structure Equalized : Prop where
  sq : ∀ i, (r.v i)^2 ≤ 1
  cl : Continuous r.loc
  cm : Continuous r.mass
  ct : Continuous r.target
  dl : ∀ x, core x → ∃ a : ℝ, 0 ≤ a ∧ Dir r.loc x r.v a

  -- Equalized fields (target not normalized)
  alt : (∀ x, r.mass x = 0) ∨ ∀ x, 0 < r.mass x
  dm : ∀ x, core x → Dir r.mass x r.v (r.loc x * r.mass x)
  dt : ∀ x, core x → Dir r.target x r.v (r.loc x * r.target x)
  c : ∀ i, Continuous fun x => r.rank x i
  bot : ∀ x, r.rank x 0 = 0
  top : ∀ x, r.rank x (Fin.last _) = r.mass x

/-- The raw trace certificate. Can pick one per point. -/
structure Audit (κ : ℝ) (x : I → ℝ) (b : Fin (n+1) → ℝ) : Prop where
  bot : b 0 = 0
  top : b (Fin.last _) = 0
  nonpos : ∀ i, b i ≤ 0
  dini : core x → ∀ i, Dini (fun t : ℝ => r.rank (x + t • r.v) i)
    (κ * b i + r.loc x * r.rank x i)

def miss (s : Fin n → ℝ) (x : I → ℝ) :=
  (tally s (r.rank x) - r.target x) / r.mass x

variable {r} {s : Fin n → ℝ} {B κ : ℝ}

lemma Equalized.nonneg (h : r.Equalized) (x : I → ℝ) : 0 ≤ r.mass x :=
  h.alt.elim (fun g => (g x).ge) (fun g => (g x).le)

lemma Equalized.cont (h : r.Equalized) (s : Fin n → ℝ) :
    Continuous fun x => tally s (r.rank x) - r.target x :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul ((h.c _).sub (h.c _))).sub h.ct

lemma miss_dini (h : r.Equalized) (hs : Antitone s) {x : I → ℝ} (hx : core x)
    {b} (hb : r.Audit κ x b) :
    Dini (fun t : ℝ => r.miss s (x + t • r.v)) (κ * tally s b / r.mass x) := by
  rcases h.alt with hall|hall
  · simp only [miss, hall, div_zero]
    exact .const _
  have hx0 := (hall x).ne'
  have h0 := dini_tally hs (hb.dini hx)
    (by simp only [h.bot, hb.bot, mul_zero, add_zero]; exact hasDerivAt_const ..)
    (by simpa only [h.top, hb.top, mul_zero, zero_add] using h.dm x hx)
  rw [tally_add, tally_mul, tally_mul] at h0
  have h1 := h0.add (.of_deriv (h.dt x hx).fun_neg)
  simp only [← sub_eq_add_neg] at h1
  simp only [miss, div_eq_inv_mul]
  apply (h1.mul_left ((h.cont s).continuousAt.comp (by fun_prop))
    ((h.dm x hx).fun_inv (hall _).ne') (inv_nonneg.mpr (hall _).le)).mono
  simp only [zero_smul, add_zero]
  apply le_of_eq
  field_simp
  ring

def row [Fintype I] (h : r.Equalized) (hs : Antitone s) (hB : 0 < B) (hk : 0 < κ)
    {b : (I → ℝ) → Fin (n+1) → ℝ} (hb : ∀ x, r.Audit κ x (b x)) : Row I where
  v := r.v
  sq := h.sq
  w x := r.mass x / B
  f := r.miss s
  loc := r.loc
  cost x := -(κ * tally s (b x) / r.mass x)
  cw := h.cm.div_const _
  cf := by
    rcases h.alt with hall|hall
    · unfold miss
      simp [hall, continuous_const]
    exact (h.cont s).div h.cm (fun x => (hall x).ne')
  cl := h.cl
  wn x := div_nonneg (h.nonneg _) hB.le
  cn x _ := neg_nonneg.mpr <| div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hk.le <|
      tally_nonpos hs (hb x).bot (hb x).top (hb x).nonpos) (h.nonneg _)
  df x hx := by simpa only [neg_neg] using miss_dini h hs hx (hb x)
  dw x hx := by
    rw [div_mul_eq_mul_div, mul_comm]
    exact (h.dm x hx).div_const _
  dl := h.dl

end Ledger

/-- Deterministic Markov selection, also for B step.
The "cost" may already include the weight. -/
lemma pay {R : Type*} [Fintype R] {w c : R → ℝ} {s : Finset R} {e b : ℝ}
    (hc : ∀ i, 0 ≤ c i) (he : 0 ≤ e)
    (hs : b ≤ ∑ i ∈ s, w i)
    (h : ∑ i, c i < e * b) :
    ∃ i ∈ s, 0 < w i ∧ c i ≤ e * w i := by
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ s, c i < e * w i := by
    by_contra! h'
    apply h.not_ge
    apply le_trans (mul_le_mul_of_nonneg_left hs he)
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum h').trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun i _ _ => hc i))
  exact ⟨i, hi, pos_of_mul_pos_right ((hc _).trans_lt hlt) he, hlt.le⟩

theorem Ledger.select [Fintype I] [Nonempty I] {R : Type*} [Fintype R]
    (r : R → Ledger I n) {B κ : ℝ} (hB : 0 < B) (hk : 0 < κ) {s : Fin n → ℝ} (hs : Antitone s)
    (hr : ∀ i, (r i).Equalized)
    {b : R → (I → ℝ) → Fin (n+1) → ℝ} (hb : ∀ i x, (r i).Audit κ x (b i x))
    (mass : ∀ x, (∑ i, (r i).mass x / B) = 1)
    {ε e c : ℝ} (he : 0 < ε) (he' : 0 ≤ e) (bound : 18 * √(Fintype.card I) * ε < κ * e * c)
    (energy : ∀ x, ∑ i, (r i).mass x / B * ((r i).miss s x)^2 ≤ ε^2)
    {good : (I → ℝ) → Finset R}
    (pos : ∀ x, c ≤ ∑ i ∈ good x, (r i).mass x / B) :
    ∃ x, ∃ i ∈ good x, 0 < (r i).mass x ∧ -e * (r i).mass x ≤ tally s (b i x) := by
  let f (i : R) := row (hr i) hs hB hk (hb i)
  obtain ⟨x, hx, hx'⟩ := Fisher.select f he (fun x _ => mass x) (fun x _ => energy x)
  obtain ⟨i, hi, hp, h⟩ := pay
    (fun i => mul_nonneg ((f i).wn x) ((f i).cn x hx)) (mul_nonneg hk.le he')
    (pos x) (hx'.trans_lt bound)

  have hp' : 0 < (r i).mass x := by simpa only [zero_mul] using (lt_div_iff₀ hB).mp hp
  refine ⟨x, i, hi, hp', (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h' : -(κ * tally s (b i x) / (r i).mass x) ≤ κ * e :=
    (mul_le_mul_iff_right₀ hp).mp (by rwa [mul_comm _ (κ * e)])
  rw [← neg_div, div_le_iff₀ hp'] at h'
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
