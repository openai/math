module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Spec

/-!
# Collecting fees into finite-place backdrops
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Tuning


def scale (b : Backdrop) (a : ℝ) : Backdrop :=
  (0 : Backdrop).raise b a

def combine (b c : Backdrop) : Backdrop := b.raise c 1

lemma zero_pole : (0 : Backdrop).pole = 0 := by
  change Pole.uniform 0 = _
  simp

lemma scale_pole (b : Backdrop) (a) :
    (scale b a).pole = a • b.pole := by
  rw [scale, Backdrop.pole_raise, zero_pole, zero_add]

lemma combine_pole (b c : Backdrop) :
    (combine b c).pole = b.pole + c.pole := by
  rw [combine, Backdrop.pole_raise, one_smul]

lemma scale_mass (b : Backdrop) (a) :
    (scale b a).mass = a * b.mass := by
  simp [Backdrop.mass, scale_pole]

lemma combine_mass (b c : Backdrop) :
    (combine b c).mass = b.mass + c.mass := by
  simp [Backdrop.mass, combine_pole]

lemma backdrop_nn {b : Backdrop} (h : 0 ≤ b.pole) : 0 ≤ b.mass :=
  Pole.width_nonneg h

lemma scale_size (b : Backdrop) {a : ℝ} (ha : 0 ≤ a) :
    (scale b a).size ≤ (1+a) * b.size := by
  unfold Backdrop.size
  have hh : b.pole.cost ≤ (1+a) * b.pole.cost := by
    nlinarith [mul_nonneg ha b.pole.cost_nonneg]
  have hh' : |a| * b.pole.cost ≤ (1+a) * b.pole.cost :=
    mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg ha]; linarith) b.pole.cost_nonneg
  rw [scale_pole]
  apply Pole.cost_le (b.pole.two_le_cost.trans hh) _
    ((b.pole.boundedBy_cost.smul a).mono (max_le hh' hh))
  rw [Pole.width_smul, abs_mul]
  exact (mul_le_mul_of_nonneg_left b.pole.abs_width_le_cost (abs_nonneg _)).trans hh'

lemma backdrop_pin (b : Backdrop) : b.pole.IsPin := by simp [Backdrop.pole]

def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n + 1)).subtype Nat.Prime

lemma primes_mem {p : Nat.Primes} {n : ℕ} : p ∈ primes n ↔ p.val ≤ n := by
  erw [primes, Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

lemma primes_card (n : ℕ) : (primes n).card ≤ n+1 := by
  erw [primes, Finset.card_subtype]
  exact (Finset.card_filter_le ..).trans (Finset.card_range _).le

abbrev deposit (p : Nat.Primes) := Pole.atBase (.finite p)

lemma deposit_nn (p : Nat.Primes) : 0 ≤ deposit p := Pole.atBase_nonneg _

lemma collect (s : Finset Nat.Primes) (d : Nat.Primes → ℝ) (hd : ∀ p, 0 ≤ d p) :
    ∃ b : Backdrop, 0 ≤ b.pole ∧ b.mass = ∑ p ∈ s, d p ∧
      ∀ p ∈ s, d p • deposit p ≤ b.pole := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp [zero_pole, Backdrop.mass]⟩
  | @insert p s hp ih =>
    obtain ⟨b,hb,bm,pays⟩ := ih
    have hn : 0 ≤ d p • deposit p := smul_nonneg (hd p) (deposit_nn p)
    refine ⟨b.pin p (d p), ?_, ?_, fun q hq => ?_⟩
    · rw [Backdrop.pin_pole]
      exact add_nonneg hb hn
    · rw [Finset.sum_insert hp, ← bm]
      simp [Backdrop.mass, Backdrop.pin_pole, add_comm]
    · rw [Backdrop.pin_pole]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_add_of_nonneg_left hb
      · exact (pays q hq).trans (le_add_of_nonneg_right hn)

lemma smul_val (a : ℝ) (S : Seam) (t : TimeAxis) : (a • S) t = a * S t := rfl

lemma exposed {S : Seam} {a : ℝ} (ha : 0 ≤ a) {t : TimeAxis}
    (ht : 0 < (a • S) t) : 0 < S t :=
  pos_of_mul_pos_right ht ha

lemma transport {S : Seam} {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (span : HasSpan S s) (height : ∀ t, S t ≤ b) (gauss : GaussConstant S)
    (T : Primary) (good : ∀ᶠ p in Filter.cofinite, T.obj.GoodAt p) :
    ∃ u : Backdrop, 0 ≤ u.pole ∧
      ∀ a : ℝ, 0 ≤ a → Pays T (a • S) true (a • u.pole) := by
  classical
  have hf : {p | ¬T.obj.GoodAt p}.Finite := good
  let f (q : Nat.Primes) := b * (s + T.edgeC q * log q.val)
  obtain ⟨u,hu,-,pays⟩ := collect (hf.toFinset ∪ primes ⌈exp s⌉₊) f (fun q => by
    have : 0 ≤ T.edgeC q := (by norm_num : (0:ℝ) ≤ 2).trans (T.two_le_edgeC q)
    have : 0 ≤ log q.val := log_nonneg (by exact_mod_cast q.property.one_le)
    unfold f
    positivity)
  refine ⟨u, hu, fun a ha => ?_⟩
  have span' : HasSpan (a • S) s :=
    fun t t' h h' => span t t' (exposed ha h) (exposed ha h')
  refine ⟨s, a*b, smul_nonneg ha hu, (backdrop_pin u).smul _, hs, mul_nonneg ha hb, span',
    fun t => (mul_le_mul_of_nonneg_left (height t) ha),
    Or.inl (fun t t' h h' => gauss t t' (exposed ha h) (exposed ha h')), fun q => ?_⟩
  by_cases hm : q ∈ hf.toFinset ∪ primes ⌈exp s⌉₊
  · right
    rw [mul_assoc, mul_smul]
    exact smul_le_smul_of_nonneg_left (pays q hm) ha
  · left
    simp [primes_mem] at hm
    exact ⟨hm.1, span'.singleWinding ((le_log_iff_exp_le (by exact_mod_cast q.property.pos)).mpr
      ((Nat.le_ceil _).trans (by exact_mod_cast hm.2.le)))⟩

/-- Sufficient per-duration fee to admit a Mill request through trial tests v. -/
def escrow (D v : ℝ) : ℝ := 1 + D + D * (exp v + 3)^3

lemma escrow_nonneg {D : ℝ} (h : 0 ≤ D) (v) : 0 ≤ escrow D v := by unfold escrow; positivity

lemma escrow_speed {I : Type} (D : ℝ) {u v : I → ℝ} (hv : ExpLin u (fun i => exp (v i))) :
    ExpLin u (fun i => escrow D (v i)) :=
  (ExpLin.const _ _).add ((ExpLin.const _ _).mul ((hv.add (.const _ _)).pow 3))

lemma finance {D d : ℝ} (x v : ℝ) (bg : Backdrop) (hD : 0 ≤ D) (hd : 0 < d)
    (fund : d * escrow D v ≤ bg.mass) :
    ∃ Z N, Columns.Request.Valid ⟨x, Z, 0, d, d, N⟩ D ∧
      ∀ (p : Nat.Primes) (n : ℕ), p.val ≤ v + 2 → n ≤ ⌈exp v⌉₊ →
        p.val ^ n ∣ N ∧ Z + Columns.fee D d p n ≤ bg.atDepth 0 := by
  let k := ⌈exp v⌉₊
  let m := exp v + 3
  have hm : 0 < m := by dsimp [m]; positivity
  have kceil : (k:ℝ) ≤ exp v + 1 := Nat.ceil_lt_add_one (exp_pos _).le |>.le
  let S := primes (k + 1)
  let price := D * d * m * m
  have hn : 0 ≤ price := by unfold price; positivity
  obtain ⟨b,-,bm,pays⟩ := collect S (fun _ => price) (fun _ => hn)
  refine ⟨bg.atDepth 0 - b.pole, ∏ p ∈ S, p.val ^ k, ⟨fun y => ?_, hd.le, hd, ?_, ?_⟩,
    fun p n hp he => ?_⟩
  · simp [Backdrop.atDepth, Backdrop.pole, PlaceOver.lab, y.property, Columns.arch, ratInf, bg.finite, b.finite]
  · dsimp
    exact Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)
  · dsimp
    rw [Pole.width_sub, Backdrop.atDepth_width, ← Backdrop.mass, bm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card:ℝ) ≤ m := calc
      _ ≤ (k:ℝ) + 1 + 1 := by exact_mod_cast primes_card (k+1)
      _ ≤ _ := by dsimp [m]; linarith
    change d * (1 + D + D * m^3) ≤ bg.mass at fund
    unfold price at *
    linarith [mul_le_mul_of_nonneg_right hcard hn]
  · have hp' : p ∈ S := by
      apply primes_mem.mpr
      exact_mod_cast hp.trans (show v + 2 ≤ (k:ℝ)+1 from by
        linarith [add_one_le_exp v, (Nat.le_ceil _ : exp v ≤ (k:ℝ))])
    refine ⟨(pow_dvd_pow _ he).trans (Finset.dvd_prod_of_mem _ hp'), ?_⟩
    have he' : (n:ℝ) ≤ m := (Nat.cast_le.mpr he).trans
      (kceil.trans (by dsimp [m]; linarith))
    have hl : log p.val ≤ m := (log_le_self (by positivity)).trans
      (hp.trans (by dsimp [m]; linarith [add_one_le_exp v]))
    rw [sub_add, sub_le_self_iff, sub_nonneg]
    refine le_trans ?_ (pays _ hp')
    apply smul_le_smul_of_nonneg_right _ (deposit_nn _)
    unfold price
    gcongr

def aPin (b : Backdrop) := b.pin ⟨3, Nat.prime_three⟩
def bPin (b : Backdrop) := b.bump

lemma A_nonneg : 0 ≤ A := Pole.atBase_nonneg _
lemma B_nonneg : 0 ≤ B := Pole.atBase_nonneg _

lemma a_pin (b : Backdrop) (d : ℝ) : (aPin b d).pole = b.pole + d • A :=
  Backdrop.pin_pole ..
lemma b_pin (b : Backdrop) (d : ℝ) : (bPin b d).pole = b.pole + d • B :=
  Backdrop.pin_pole ..

lemma zero_mass : (0 : Backdrop).mass = 0 := by simp [Backdrop.mass, zero_pole]

lemma a_mass (b : Backdrop) (d : ℝ) : (aPin b d).mass = b.mass + d := by
  simp [Backdrop.mass, a_pin, A]
lemma b_mass (b : Backdrop) (d : ℝ) : (bPin b d).mass = b.mass + d := by
  simp [Backdrop.mass, b_pin, B]

variable {I : Type} {u : I → ℝ} {b : I → Backdrop} {c : I → ℝ}

lemma scale_control (x : Backdrop) (hc : ExpLin u c) :
    Controlled u (fun i => (scale x (c i)).pole) := by
  simp only [scale_pole]
  exact (Controlled.const _ _).pole_smul hc

lemma raise_control (hb : Controlled u (fun i => (b i).pole)) (x : Backdrop) (hc : ExpLin u c) :
    Controlled u (fun i => ((b i).raise x (c i)).pole) := by
  simp only [Backdrop.pole_raise]
  exact hb.add ((Controlled.const _ _).pole_smul hc)

lemma b_control (hb : Controlled u (fun i => (b i).pole)) (hc : ExpLin u c) :
    Controlled u (fun i => (bPin (b i) (c i)).pole) := by
  simp only [b_pin]
  exact hb.add ((Controlled.const _ _).pole_smul hc)

end Tuning

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
