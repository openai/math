module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Pick

/-!
# Quantitative choices

Gear contains all fixed data and constants. Send s.P to infinity; all
thresholds below are eventually met. Choose
* base degree l = s.P^110;
* d fixed multiple;
* k / l on scale f = s.P^(-0.4/g), with sufficiently large leading constant;
* coefficient budgets on scale l R with R = s.P^(0.6 - 0.2/g).

Contrast the two thresholds in k/l: (k/l)^g must comfortably exceed
s.P^(-0.4), but (k/l)^(g+1) times log p must be small compared to R.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

open Filter

structure Gear (X : Surface) where
  E : Equations X
  Efee : ℝ
  eqCost : EqCost E Efee
  L : Laws X
  D : ℝ
  lawCost : LawCost L D
  I : Independent X
  c : ℕ
  idx : IndexLemma X c
  B : ℝ
  Bnn : 0 ≤ B
  basis : BasisBound B
  S : ℝ
  Snn : 0 ≤ S
  scale : ScaleBound X S
  proj : Projection X
  projGood : ∀ᶠ q in cofinite, proj.Good q
  C : ℕ
  batch : BatchControl proj C
  m : ℕ
  gap : C < m
  w : ℕ
  step : Steps X m w
  h : ℝ
  harvest (p q : Nat.Primes) (F : Level) (x : Fin m → Above p → X.Pt) (d k H) :
    Tests F x d k H proj q →
    ∃ b : Batch X d, Harvest F x b k (h*H) proj

variable {X : Surface} {r : Knob}

def base (s : Stage r) := s.pow 110

lemma base_pos (s : Stage r) : 0 < base s := s.pow_pos 110
lemma base_one (s : Stage r) : 1 ≤ (base s : ℝ) := by exact_mod_cast base_pos s

lemma base_eq (s : Stage r) : (base s : ℝ) = s.P ^ 110 := by simp [base,s.cast_pow]

def f (X : Surface) (s : Stage r) : ℝ := s.P ^ (-0.4 / (X.g : ℝ))
def R (X : Surface) (s : Stage r) : ℝ := s.P ^ (0.6 - 0.2 / (X.g : ℝ))

lemma f_pos (X : Surface) (s : Stage r) : 0 < f X s := by unfold f; positivity
lemma R_pos (X : Surface) (s : Stage r) : 0 < R X s := by unfold R; positivity

lemma gpos (X : Surface) : (0 : ℝ) < X.g := Nat.cast_pos.mpr X.pos
lemma gone (X : Surface) : (1 : ℝ) ≤ X.g := by exact_mod_cast X.pos

lemma f_pow (X : Surface) (s : Stage r) :
    f X s ^ X.g = s.P ^ (-0.4 : ℝ) := by
  rw [f, ← Real.rpow_mul_natCast s.P_pos.le, div_mul_cancel₀ _ (gpos X).ne']

lemma base_f (X : Surface) (s : Stage r) : 1 ≤ base s * f X s := by
  rw [f, base_eq, ← Real.rpow_natCast, ← Real.rpow_add s.P_pos]
  apply Real.one_le_rpow s.one_lt_P.le
  have h : (-1 : ℝ) ≤ -0.4 / (X.g : ℝ) := (le_div_iff₀ (gpos X)).mpr (by linarith [gone X])
  push_cast
  linarith

lemma compare (r : Knob) (M : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ s in r.life, M * s.P ^ a < s.P ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hab)).comp r.tendsto_P).eventually
    (eventually_gt_atTop M)] with s hs
  rwa [← lt_div_iff₀ (by positivity), ← Real.rpow_sub s.P_pos]

lemma small_f (X : Surface) (r : Knob) (M : ℝ) :
    ∀ᶠ s in r.life, M * f X s < 1 := by
  simpa [f] using compare r M (div_neg_of_neg_of_pos (by norm_num : (-0.4 : ℝ) < 0) (gpos X))

lemma big_R (X : Surface) (r : Knob) (M : ℝ) :
    ∀ᶠ s in r.life, M ≤ R X s := by
  have h : 0 < 0.6 - 0.2 / (X.g : ℝ) := by
    rw [sub_pos, div_lt_iff₀ (gpos X)]
    linarith [gone X]
  exact ((tendsto_rpow_atTop h).comp r.tendsto_P).eventually (eventually_ge_atTop M)

lemma squeeze (X : Surface) (r : Knob) (M : ℝ) :
    ∀ᶠ s in r.life, M * (s.P * (f X s * f X s ^ X.g)) < R X s := by
  have h : 1 + (-0.4 / (X.g : ℝ) + -0.4) < 0.6 - 0.2 / (X.g : ℝ) := by
    have := gpos X
    field_simp
    linarith
  filter_upwards [compare r M h] with s hs
  rw [Real.rpow_add s.P_pos, Real.rpow_one, Real.rpow_add s.P_pos] at hs
  rw [f_pow]
  exact hs

lemma slow (r : Knob) (M : ℝ) (n : ℕ) :
    ∀ᶠ s in r.life, (M * base s)^n < Real.exp s.P := by
  filter_upwards [((Real.tendsto_exp_div_pow_atTop (110 * n)).comp
    r.tendsto_P).eventually (eventually_gt_atTop (M^n))] with s hs
  rwa [mul_pow, base_eq, ← pow_mul, ← lt_div_iff₀ (by positivity)]

def A (X : Surface) (s : Stage r) := base s * R X s
def H (X : Surface) (s : Stage r) := 2 * A X s

lemma A_pos (X : Surface) (s : Stage r) : 0 < A X s :=
  mul_pos (Nat.cast_pos.mpr (base_pos s)) (R_pos X s)

lemma A_le_H (X : Surface) (s : Stage r) : A X s ≤ H X s := by
  unfold H; linarith [A_pos X s]

namespace Gear

variable (G : Gear X)

def M := X.n * (G.E.d + G.L.d)
def d (s : Stage r) := G.M * base s

lemma M_pos : 0 < G.M :=
  Nat.mul_pos X.npos (G.E.pos.trans_le (Nat.le_add_right ..))

lemma base_le_d (s : Stage r) : base s ≤ G.d s :=
  Nat.le_mul_of_pos_left _ G.M_pos

lemma d_pos (s : Stage r) : 0 < G.d s :=
  (base_pos s).trans_le (G.base_le_d s)

lemma d_ge (s : Stage r) :
    X.n * (G.E.d + G.L.d * base s) ≤ G.d s := by
  rw [d, M, mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ (base_pos s)) _)

def N : ℝ := 1 + 2 * G.C * (G.M : ℝ)^X.g
def k (s : Stage r) := ⌈G.N * (base s * f X s)⌉₊

lemma one_N : 1 ≤ G.N := by unfold N; exact le_add_of_nonneg_right (by positivity)

lemma k_pos (s : Stage r) : 0 < G.k s :=
  Nat.ceil_pos.mpr (mul_pos (zero_lt_one.trans_le G.one_N) (zero_lt_one.trans_le (base_f X s)))

lemma k_bound (s : Stage r) :
    (G.k s : ℝ) + 1 ≤ (G.N + 2) * (base s * f X s) := by
  rw [k, add_mul]
  linarith only [base_f X s, Nat.ceil_lt_add_one
    (mul_nonneg (zero_le_one.trans G.one_N) (zero_le_one.trans (base_f X s)))]

lemma rich (s : Stage r) :
    (G.C : ℝ) * (G.d s : ℝ)^X.g * (2 * s.P^(-0.4 : ℝ)) < (G.k s : ℝ)^X.g := by
  have h : 2 * G.C * (G.M : ℝ)^X.g < G.N ^ X.g :=
    calc
      _ < G.N := by unfold N; linarith only
      _ ≤ _ := le_self_pow₀ G.one_N X.pos.ne'
  have h₁ : 0 < G.N := zero_lt_one.trans_le G.one_N
  have h₂ : 0 < base s * f X s := zero_lt_one.trans_le (base_f X s)
  calc
    _ = 2 * G.C * (G.M : ℝ)^X.g * (base s * f X s)^X.g := by
      rw [d, Nat.cast_mul, ← f_pow X s]; ring
    _ < (G.N * (base s * f X s))^X.g := by
      rw [mul_pow G.N]
      exact mul_lt_mul_of_pos_right h (pow_pos h₂ _)
    _ ≤ _ := pow_le_pow_left₀ (mul_pos h₁ h₂).le (Nat.le_ceil _) _

lemma ample (r : Knob) :
    ∀ᶠ s in r.life, (G.m+1) * (G.k s+1) ≤ G.d s := by
  filter_upwards [small_f X r ((G.m+1)*(G.N+2))] with s hs
  apply le_trans _ (G.base_le_d s)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ (G.m+1)*((G.N+2) * (base s * f X s)) := by
      gcongr
      exact G.k_bound s
    _ = ((G.m+1)*(G.N+2)* f X s) * base s := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hs.le

lemma d_small (r : Knob) : ∀ᶠ s in r.life, (G.d s : ℝ) < Real.exp s.P := by
  simpa [d] using slow r G.M 1

lemma index_small (r : Knob) :
    ∀ᶠ s in r.life, (((G.L.d * base s + 2)^G.c : ℕ) : ℝ) < Real.exp s.P := by
  filter_upwards [slow r (G.L.d + 2) G.c] with s hs
  apply lt_of_le_of_lt _ hs
  push_cast
  gcongr
  rw [add_mul]
  linarith [base_one s]

lemma threshold (r : Knob) :
    ∀ᶠ s in r.life, ∀ p : Nat.Primes, Real.log p ≤ 2 * s.P →
      Threshold p (A X s) X.g G.m (base s) (G.k s) := by
  let K : ℝ := 2 * (G.N+2) * (G.m * ((X.g+1 : ℝ)*(G.N+2)^X.g)) * (X.g+1 : ℝ)^X.g
  filter_upwards [squeeze X r K] with s hs
  intro p hp
  let B := (G.N+2)*(base s * f X s)
  have hk : (G.k s : ℝ) ≤ B := (le_add_of_nonneg_right zero_le_one).trans (G.k_bound s)
  have hB := (Nat.cast_nonneg _).trans hk
  have hlo : (0 : ℝ) < base s := Nat.cast_pos.mpr (base_pos s)
  unfold Threshold
  calc
    _ ≤ 2*s.P * B * (G.m * ((X.g+1 : ℝ)*B^X.g)) * (X.g+1 : ℝ)^X.g := by gcongr
    _ = (base s * (K * (s.P * (f X s * f X s ^ X.g)))) * (base s : ℝ)^X.g := by
      simp only [B,K,mul_pow]
      ring
    _ < _ := by unfold A; gcongr

lemma eqs (r : Knob) : ∀ᶠ s in r.life, EqCost G.E (H X s) := by
  filter_upwards [big_R X r G.Efee] with s hs
  exact G.eqCost.mono ((hs.trans (le_mul_of_one_le_left (R_pos X s).le (base_one s))).trans
    (A_le_H X s))

def scaleFee (s : Stage r) (F : Level) :=
  G.S * (load F + (G.L.e * base s : ℕ))

lemma budget (r : Knob) :
    ∀ᶠ s in r.life, ∀ F : Level,
      Real.log (Module.finrank ℚ F) ≤ s.P^110 → F.logRootDisc ≤ s.P^110 →
      G.scaleFee s F +
        (initialFee F G.B (A X s) X.g (base s) + base s * (G.D + X.n)) ≤ H X s := by
  let K := G.S * (3 + G.L.e) +
    (3*G.B + 1 + Real.log 2 + ((X.g:ℝ)+1) + (G.D + X.n))
  filter_upwards [big_R X r K] with s hs
  intro F h₁ h₂
  rw [← base_eq] at h₁ h₂
  have hload : load F ≤ 3 * base s := by
    unfold load
    linarith only [base_one s, h₁, h₂]
  have hlog : Real.log 2 ≤ base s * Real.log 2 :=
    le_mul_of_one_le_left (Real.log_pos (by norm_num)).le (base_one s)
  have hk : base s * K ≤ A X s :=
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  unfold K at hk
  unfold scaleFee initialFee H
  rw [Nat.cast_mul]
  linarith only [hk,hlog,h₁,mul_le_mul_of_nonneg_left hload G.Bnn,
    mul_le_mul_of_nonneg_left hload G.Snn]

lemma lower (r : Knob) :
    ∀ᶠ s in r.life, ∀ p q : Nat.Primes, Real.log p ≤ 2*s.P → Real.log q < s.P →
      ∀ F : Level, Real.log (Module.finrank ℚ F) ≤ s.P^110 →
        F.logRootDisc ≤ s.P^110 →
        (G.d s : ℝ) + Real.log p + Real.log q +
          Real.log (Module.finrank ℚ F) + F.logRootDisc + 1 ≤ H X s := by
  filter_upwards [big_R X r (G.M + 6)] with s hs
  intro p q hp hq F h₁ h₂
  rw [← base_eq] at h₁ h₂
  have hP : s.P ≤ base s := (le_self_pow₀ s.one_lt_P.le (by decide : 110 ≠ 0)).trans_eq
    (base_eq s).symm
  have hk : base s * (G.M + 6 : ℝ) ≤ A X s :=
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  rw [d, Nat.cast_mul]
  linarith only [base_one s,hP,hk,hp,hq,h₁,h₂,A_le_H X s]

def H' (s : Stage r) := max 1 G.h * H X s

lemma HH' (s : Stage r) : G.h * H X s ≤ G.H' s :=
  mul_le_mul_of_nonneg_right (le_max_right ..) ((A_pos X s).le.trans (A_le_H X s))

lemma dH' (r : Knob) : ∀ᶠ s in r.life, (G.d s : ℝ) ≤ G.H' s := by
  filter_upwards [big_R X r G.M] with s hs
  rw [d, Nat.cast_mul, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) ?_
  exact (A_le_H X s).trans (le_mul_of_one_le_left ((A_pos X s).le.trans (A_le_H X s))
    (le_max_left ..))

lemma height (r : Knob) :
    ∀ᶠ s in r.life, (G.m.factorial : ℝ)^2 * (2 * (G.C * G.H' s)) ≤
      G.d s * s.P^(0.6 - 0.1 / (X.g : ℝ)) := by
  let K := (G.m.factorial : ℝ)^2 * (2 * (G.C * (max 1 G.h * 2)))
  have h : 0.6 - 0.2 / (X.g : ℝ) < 0.6 - 0.1 / (X.g : ℝ) := by
    have := gpos X
    gcongr; norm_num
  filter_upwards [compare r K h] with s hs
  calc
    _ = base s * (K * R X s) := by unfold K H' H A; ring
    _ ≤ base s * s.P^(0.6 - 0.1 / (X.g : ℝ)) :=
      mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg _)
    _ ≤ _ := by
      gcongr
      exact G.base_le_d s

end Gear
end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
