module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Room
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

namespace Interpolation


open Set Real
universe u

variable {a B : ℝ} {m : ℝ → ℕ} {E : Set ℝ} {J : Type u}

/-- Nonnegative signal supported in the target. -/
public structure Kept (B : ℝ) (E : Set ℝ) (P : J → ℝ → ℝ) : Prop where
  decay : HasDecay B P
  nonneg : 0 ≤ P
  zero (j) (x) : x ∉ E → P j x = 0

public lemma Kept.series {ι : Type*} {p : ι → J → ℝ → ℝ}
    (h : ∀ i, Kept B E (p i)) (hs : DecaySeries B p) :
    Kept B E (∑' i, p i) := by
  refine ⟨hs.decay,fun j x => ?_,fun j x hx => ?_⟩
  · rw [hs.eval]
    exact tsum_nonneg (fun i => (h i).nonneg j x)
  · rw [hs.eval, show (fun i => p i j x) = (fun _ => 0) from
      funext fun i => (h i).zero j x hx, tsum_zero]

/-- One step, with bounds `R` and `D` for retained and discarded parts. -/
public structure Step (a B : ℝ) (E : Set ℝ) (m : ℝ → ℕ) (k : ℕ) (R D : ℕ → ℝ)
    (f P g : J → ℝ → ℝ) : Prop where
  kept : Kept B E P
  decay : HasDecay a g
  nonneg : 0 ≤ g
  keep (j : ℕ) : decayNorm B j P ≤ R j * decayNorm a (j+k) f
  discard (j : ℕ) : decayNorm a j g ≤ D j * decayNorm a (j-1) f
  jets : JetMatch m (P+g) f
  label {i j} : f i = f j → P i = P j ∧ g i = g j

namespace Step

/-! ## Cutting a single packet -/

variable {p : J → ℝ → ℝ} {b : ℝ}

def mask (L : ℝ) := trPlateau (-(L/2)) (-(L/4)) (L/4) (L/2)

def cut (p : J → ℝ → ℝ) (L : ℝ) (j : J) (x : ℝ) := mask L x * p j x

lemma mask_decay (L : ℝ) : HasDecay 0 (fun _ : J => mask L) := (decay_trPlateau ..).1

lemma cut_decay (hp : HasDecay b p) (L : ℝ) : HasDecay b (cut p L) := by
  simpa only [zero_add] using! (mask_decay L).smul hp

lemma cut_bound (hp : HasDecay b p) {L : ℝ} (hL : 4 ≤ L) (j : ℕ) :
    decayNorm b j (cut p L) ≤ 2 ^ j * plateauCost j 1 1 * decayNorm b j p := by
  have := (mask_decay L).norm_smul hp j
  rw [zero_add] at this
  refine this.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (decayNorm_nonneg ..))
  refine ((decay_trPlateau ..).2 j).trans_eq ?_
  have h : |(L/4)⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ ((show 1 ≤ L/4 by linarith).trans (le_abs_self _))
  rw [show -(L/4) - -(L/2) = L/4 by ring, show L/2 - L/4 = L/4 by ring]
  simp only [plateauCost, stepCost, max_eq_left h, abs_one, max_self]

def left (p : J → ℝ → ℝ) (u L : ℝ) :=
  shift u (cut p L)

def right (p : J → ℝ → ℝ) (u L : ℝ) :=
  shift u (p - cut p L)

lemma split (p : J → ℝ → ℝ) (u L : ℝ) :
    shift u p = left p u L + right p u L := by
  ext
  simp [left,right,shift]

lemma left_kept (hb : B ≤ b) (hp : HasDecay b p) (h : 0 ≤ p)
    {u L : ℝ} (hr : Icc (u-L/2) (u+L/2) ⊆ E) :
    Kept B E (left p u L) := by
  refine ⟨(cut_decay (hp.mono hb) _).shift u,
    fun j x => mul_nonneg (trPlateau.nonneg ..) (h j (x-u)),fun j x hx => ?_⟩
  have he : mask L (x-u) = 0 := by
    by_contra ne
    obtain ⟨h₁,h₂⟩ := trPlateau.support_subset ne
    exact hx (hr ⟨by linarith, by linarith⟩)
  simp [left,shift,cut,he]

lemma right_decay (ha : a ≤ b) (hp : HasDecay b p) (u L : ℝ) :
    HasDecay a (right p u L) :=
  ((hp.sub (cut_decay hp _)).mono ha).shift u

lemma right_nonneg (h : 0 ≤ p) (u L : ℝ) : 0 ≤ right p u L :=
  fun j x => sub_nonneg.mpr (mul_le_of_le_one_left (h j (x-u)) (trPlateau.le_one ..))

lemma left_bound (hB : 0 < B) (hb : B ≤ b) (hp : HasDecay b p) (u : ℝ) {L : ℝ}
    (hL : 4 ≤ L) (j : ℕ) :
    decayNorm B j (left p u L) ≤
      exp (B*|u|) * (cutCost j * decayNorm b j p) := by
  refine (((cut_decay hp L).mono hb).norm_shift u j).trans ?_
  rw [abs_of_pos hB]
  refine mul_le_mul_of_nonneg_left (((cut_decay hp _).norm_mono hb j).trans ?_) (exp_pos _).le
  exact (cut_bound hp hL j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (decayNorm_nonneg ..))

lemma right_bound (ha : 0 < a) (hab : a ≤ b) (hp : HasDecay b p) (u : ℝ) {L : ℝ}
    (hL : 4 ≤ L) (j : ℕ) :
    decayNorm a j (right p u L) ≤
      exp (a*|u| + (a-b)*(L/4)) * (cutCost j * decayNorm b j p) := by
  refine (((hp.sub (cut_decay hp L)).mono hab).norm_shift u j).trans ?_
  rw [abs_of_pos ha, exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine ((hp.sub (cut_decay hp _)).norm_weight (exp_nonneg ((a-b)*(L/4))) ?_ j).trans ?_
  · intro i x hx
    apply exp_le_exp.mpr
    refine mul_le_mul_of_nonpos_left ?_ (sub_nonpos.mpr hab)
    by_contra! he
    have : mask L x = 1 := trPlateau.one (by linarith) (by linarith) (abs_le.mp he.le)
    exact hx (by simp [cut,this])
  · refine mul_le_mul_of_nonneg_left ((hp.norm_sub (cut_decay hp _) j).trans ?_) (exp_nonneg _)
    rw [cutCost, add_mul, one_mul]
    exact add_le_add le_rfl (cut_bound hp hL j)

/-! ## Parameter choices and exponent comparisons -/

def length (M : ℕ) (A : ℝ) (n : ℤ) := A + (M+5 : ℝ)*log (W n)

variable {C A : ℝ} {M : ℕ} {n : ℤ}

lemma length_ok (M : ℕ) (hA : 1 ≤ A) (n : ℤ) : 4 ≤ length M A n := by
  have hl : (3:ℝ)/5 ≤ log (W n) := by
    have hp : (0:ℝ) < 5/4 := by norm_num
    refine le_trans ?_ (Real.log_le_log (pow_pos hp 3) ?_)
    · rw [Real.log_pow]
      linarith [one_sub_inv_le_log_of_pos hp]
    · unfold W; linarith [abs_nonneg (n:ℝ)]
  unfold length
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (log_W_pos n).le]

structure Choice (a B C b : ℝ) (M k : ℕ) : Prop where
  ha : 0 < a
  hB : a ≤ B
  hb : B ≤ b
  tail : 2*a*C + (a-b)/4 ≤ -1
  loss : M + 2 + (a+B)*C*(M+5) ≤ (k : ℝ)

variable {k : ℕ}

lemma Choice.left (c : Choice a B C b M k) {u : ℝ} (hu : |u| ≤ C * length M A n)
    (j : ℕ) (h : ℝ) :
    B*|u| + (h + a*|u| + ((M:ℝ)+j-((j+k : ℕ) : ℝ))*log (W n)) ≤
      (h + (a+B)*C*A) - 2*log (W n) := by
  push_cast
  unfold length at hu
  linarith only [mul_le_mul_of_nonneg_left hu
    (add_nonneg c.ha.le (c.ha.le.trans c.hB)),
    mul_le_mul_of_nonneg_right c.loss (log_W_pos n).le]

lemma Choice.right (c : Choice a B C b M k) (hA : 1 ≤ A)
    {u : ℝ} (hu : |u| ≤ C * length M A n) (j : ℕ) (h : ℝ) :
    (a*|u| + (a-b)*(length M A n / 4)) +
        (h + a*|u| + ((M:ℝ)+j-((j-1 : ℕ) : ℝ))*log (W n)) ≤
      (h - A) - 2*log (W n) := by
  have hj : (j : ℝ) ≤ ((j-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show j ≤ (j-1)+1 by omega)
  have ht := mul_le_mul_of_nonneg_right c.tail
    ((show (0:ℝ) ≤ 4 by norm_num).trans (length_ok M hA n))
  unfold length at hu ht ⊢
  linarith only [ht, mul_le_mul_of_nonneg_left hu c.ha.le,
    mul_le_mul_of_nonneg_right hj (log_W_pos n).le, log_W_pos n]

/-! ## Summing the costs -/

def sumCost (l : ℕ → ℕ) (K : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑' n : ℤ, 1 / W n ^ 2) * (cutCost j * K j (l j))

variable {K : ℕ → ℕ → ℝ}

lemma sumCost_pos (hK : ∀ i j, 0 < K i j) (l : ℕ → ℕ) (j : ℕ) :
    0 < sumCost l K j :=
  mul_pos (summable_W.tsum_pos (fun _ => by positivity) 0 (by positivity))
    (mul_pos (cutCost_pos _) (hK ..))

lemma pay {n : ℤ} {K c N r s t : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (h : r + s ≤ t - 2*log (W n)) :
    exp r * (c * (K * exp s * N)) ≤
      (1 / W n ^ 2) * ((c*K) * exp t * N) := by
  calc
    _ = c*K * exp (r+s) * N := by rw [exp_add]; ring
    _ ≤ c*K * exp (t - 2*log (W n)) * N := by gcongr
    _ = _ := by rw [exp_sub,two_mul,exp_add,exp_log (W_pos _)]; generalize W (n : ℝ) = w; ring

variable {f : J → ℝ → ℝ} {u : ℤ → ℝ} {h : ℝ}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {q P : ℤ → J → ℝ → F}

def Bound (a b : ℝ) (M : ℕ) (K : ℕ → ℕ → ℝ) (h : ℝ)
    (f : J → ℝ → ℝ) (u : ℤ → ℝ) (q : ℤ → J → ℝ → F) : Prop :=
  ∀ (n : ℤ) (k l : ℕ), decayNorm b k (q n) ≤
      K k l * exp (h + a*|u n| + ((M:ℝ)+k-l)*log (W n)) * decayNorm a l f

lemma series (l : ℕ → ℕ) (t : ℝ) {r : ℤ → ℝ}
    (hp : Bound a b M K h f u q) (hK : ∀ i j, 0 < K i j)
    (hB : 0 ≤ B) (hP : ∀ n, HasDecay B (P n))
    (hc : ∀ n j, decayNorm B j (P n) ≤ exp (r n) * (cutCost j * decayNorm b j (q n)))
    (ht : ∀ (n : ℤ) (j : ℕ),
      r n + (h + a*|u n| + ((M:ℝ)+j-(l j : ℝ))*log (W n)) ≤ t - 2*log (W n)) :
    DecaySeries B P ∧
    ∀ j, decayNorm B j (∑' n, P n) ≤ sumCost l K j * exp t * decayNorm a (l j) f := by
  have hbound (j : ℕ) (n : ℤ) :
      decayNorm B j (P n) ≤
        (1 / W n ^ 2) * ((cutCost j * K j (l j)) * exp t * decayNorm a (l j) f) :=
    (hc n j).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hp n j (l j)) (cutCost_pos j).le) (exp_pos _).le).trans
      (pay (cutCost_pos j).le (hK ..).le (decayNorm_nonneg ..) (ht n j)))
  have hs : DecaySeries B P := ⟨hB,hP,fun j =>
    (summable_W.mul_right _).of_nonneg_of_le (fun _ => decayNorm_nonneg ..) (hbound j)⟩
  refine ⟨hs,fun j => (hs.norm j).trans (((hs.summable_norm j).tsum_le_tsum
    (hbound j) (summable_W.mul_right _)).trans_eq ?_)⟩
  rw [tsum_mul_right]
  unfold sumCost
  simp only [mul_assoc]

lemma full (choice : Choice a B C b M k) (hK : ∀ i j, 0 < K i j)
    (hu : ∀ n, |u n| ≤ C * length M A n)
    (hp : Bound a b M K h f u q) (hq : ∀ n, HasDecay b (q n)) :
    DecaySeries B (fun n => shift (u n) (q n)) := by
  have hB := choice.ha.trans_le choice.hB
  refine (series (· + k) _ hp hK hB.le (fun n => ((hq n).mono choice.hb).shift (u n))
    ?_ (fun n j => choice.left (hu n) j h)).1
  intro n j
  refine (((hq n).mono choice.hb).norm_shift (u n) j).trans ?_
  rw [abs_of_pos hB]
  refine mul_le_mul_of_nonneg_left (((hq n).norm_mono choice.hb j).trans ?_) (exp_pos _).le
  exact le_mul_of_one_le_left (decayNorm_nonneg ..) (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (plateauCost_nonneg ..)))

lemma make (choice : Choice a B C b M k) (hK : ∀ i j, 0 < K i j)
    (hA : 1 ≤ A) (he : Room E 0 C)
    (hpack : ∀ u, ∃ (v : _ → _) (p : _ → _), ∀ (f : J → ℝ → ℝ), HasDecay a f →
        GoodPackets a b M K h m f u (v f) (p f)) :
    ∃ (P g : _ → _), ∀ (f : J → ℝ → ℝ), HasDecay a f → Step a B E m k
      (fun j => sumCost (· + k) K j * exp (h + (a+B)*C*A))
      (fun j => sumCost (· - 1) K j * exp (h - A)) f (P f) (g f) := by
  have hB := choice.ha.trans_le choice.hB
  have hab := choice.hB.trans choice.hb
  let L := length M A
  have hL (n) : 4 ≤ L n := length_ok M hA n
  choose u hu hu' using fun n => he (L n) (le_trans (by norm_num) (hL n))
  simp only [sub_zero] at hu
  obtain ⟨v,p,hvp⟩ := hpack u
  let X f n := left (p f n) (u n) (L n)
  let Y f n := right (p f n) (u n) (L n)
  refine ⟨fun f => ∑' n, X f n, fun f => ∑' n, Y f n, fun f hf => ?_⟩
  have hp := hvp f hf
  have bv : Bound a b M K h f u (v f) := fun n j l => (max_le_iff.mp (hp.bound n j l)).1
  have bp : Bound a b M K h f u (p f) := fun n j l => (max_le_iff.mp (hp.bound n j l)).2
  have hjet := hp.jets hB (full choice hK hu bv hp.decayV) (full choice hK hu bp hp.decay)
  have hx (n) : Kept B E (X f n) :=
    left_kept choice.hb (hp.decay n) (hp.nonneg n) (hu' n)
  have hy (n) : HasDecay a (Y f n) := right_decay hab (hp.decay n) _ _
  obtain ⟨hsx,hcx⟩ := series (· + k) _ bp hK hB.le (fun n => (hx n).decay)
    (fun n j => left_bound hB choice.hb (hp.decay n) (u n) (hL n) j)
    (fun n j => choice.left (hu n) j h)
  obtain ⟨hsy,hcy⟩ := series (· - 1) _ bp hK choice.ha.le hy
    (fun n j => right_bound choice.ha hab (hp.decay n) (u n) (hL n) j)
    (fun n j => choice.right hA (hu n) j h)
  refine ⟨Kept.series hx hsx, hsy.decay, ?_, hcx, hcy, ?_, ?_⟩
  · intro j t
    simp only [hsy.eval]
    exact tsum_nonneg fun n => right_nonneg (hp.nonneg n) (u n) (L n) j t
  · have heq (n) : shift (u n) (p f n) = X f n + Y f n := split _ _ _
    simpa only [heq, hsx.summable.tsum_add hsy.summable] using hjet
  · intro i j hij
    constructor
    · funext t
      simp only [hsx.eval]
      unfold X left shift cut
      simp only [hp.label hij]
    · funext t
      simp only [hsy.eval]
      unfold Y right shift
      simp only [Pi.sub_apply, cut, hp.label hij]

/-- One step of the construction, uniform in all the node data as indicated by
the quantifier order. -/
public theorem one_step {D : ℝ} (ha : 0 < a) (hB : a ≤ B) (hC : 0 < C) (hD : 0 < D) :
    ∃ (k : ℕ) (H : ℝ) (R S : ℕ → ℝ), 0 < H ∧ (∀ j, 0 < R j) ∧ (∀ j, 0 < S j) ∧
      ∀ {m : ℝ → ℕ} {δ : ℝ}, (∀ y, m (-y) = m y) → LogSparse m D → ZeroGap m δ →
      ∀ {A : ℝ}, 1 ≤ A → ∀ {E : Set ℝ}, Room E 0 C →
      ∀ (J : Type u), ∃ (P g : _ → _), ∀ (f : J → ℝ → ℝ), HasDecay a f →
        Step a B E m k
          (fun j => R j * exp (H/δ + (a+B)*C*A))
          (fun j => S j * exp (H/δ - A)) f (P f) (g f) := by
  let b := B + 4 + 8*a*C
  have hb : B ≤ b := by unfold b; nlinarith
  obtain ⟨M,K,H,hK,hH,h⟩ := exists_packets.{u} ha (hB.trans hb) hD
  let k := ⌈M + 2 + (a+B)*C*(M+5)⌉₊
  have hc : Choice a B C b M k := ⟨ha,hB,hb,by unfold b; linarith, Nat.le_ceil _⟩
  exact ⟨k,H,_,_,hH,sumCost_pos hK (· + k),sumCost_pos hK (· - 1),
    fun hs hm hg _ hA _ he _ => make hc hK hA he (h hs hm hg)⟩

/-- Fix the auxiliary length parameter to contract the zeroth norm. The
resulting discard coefficients no longer depend on `δ` at all. -/
public theorem contracting {D : ℝ} (ha : 0 < a) (hB : a ≤ B) (hC : 0 < C) (hD : 0 < D) :
    ∃ (k : ℕ) (T : ℝ) (R S : ℕ → ℝ),
      0 < T ∧ (∀ j, 0 < R j) ∧ (∀ j, 0 < S j) ∧ S 0 ≤ 1/2 ∧
      ∀ {m : ℝ → ℕ} {δ : ℝ}, (∀ y, m (-y) = m y) → LogSparse m D → ZeroGap m δ →
      ∀ {E : Set ℝ}, Room E 0 C →
      ∀ (J : Type u), ∃ (P g : _ → _), ∀ (f : J → ℝ → ℝ), HasDecay a f →
        Step a B E m k (fun j => R j * exp (T/δ)) S f (P f) (g f) := by
  obtain ⟨k,H,R,S,hH,hR,hS,h⟩ := one_step.{u} ha hB hC hD
  let A := 1 + 2*S 0
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (by norm_num) (hS _).le)
  have hB' := ha.trans_le hB
  refine ⟨k,(1+(a+B)*C)*H, (fun j => R j * exp ((a+B)*C*A)), (fun j => S j * exp (-A)),
    by positivity, fun j => mul_pos (hR j) (exp_pos _), fun j => mul_pos (hS j) (exp_pos _),
    ?_, ?_⟩
  · dsimp only
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have := add_one_le_exp A
    unfold A at *
    linarith
  intro m δ hs hm hg E he J
  have hA' : 1 ≤ A + H/δ := hA.trans (le_add_of_nonneg_right (div_pos hH hg.pos).le)
  have hr (j) : R j * exp (H/δ + (a+B)*C*(A+H/δ)) =
      R j * exp ((a+B)*C*A) * exp ((1+(a+B)*C)*H/δ) := by
    rw [mul_assoc (R j), ← exp_add]
    congr 2
    ring
  simpa only [hr, show H/δ - (A+H/δ) = -A by ring] using h hs hm hg hA' he J

end Step
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
