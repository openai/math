module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Lock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Thin

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Support lock by site tolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial Edge

variable {μ : Type} {n : ℕ} {f g q : Poly μ}

/-- Multiplicity with the release's value of one at infinite multiplicity. -/
def mult (q f : Poly μ) : ℝ := ((emultiplicity q f).untopD 1 : ℕ)

lemma mult_eq (h : FiniteMultiplicity q f) : mult q f = multiplicity q f := by
  rw [mult, h.emultiplicity_eq_multiplicity]
  rfl

lemma mult_nonneg (q f : Poly μ) : 0 ≤ mult q f := Nat.cast_nonneg _

lemma mult_mul (hq : Prime q) (hf : f ≠ 0) (hg : g ≠ 0) :
    mult q (f*g) = mult q f + mult q g := by
  rw [mult_eq (.of_prime_left hq hf), mult_eq (.of_prime_left hq hg),
    mult_eq (.of_prime_left hq (mul_ne_zero hf hg)),
    multiplicity_mul hq (.of_prime_left hq (mul_ne_zero hf hg)), Nat.cast_add]

lemma mult_dvd (hq : Prime q) (hf : f ≠ 0) (k : ℕ) :
    q ^ k ∣ f ↔ (k : ℝ) ≤ mult q f := by
  rw [mult_eq (.of_prime_left hq hf), Nat.cast_le]
  exact (FiniteMultiplicity.of_prime_left hq hf).pow_dvd_iff_le_multiplicity

lemma prime_X (i : μ) : Prime (X i : Poly μ) := by
  simpa [bar] using bar_prime i 0

lemma mult_X_le (i : μ) {e : μ →₀ ℕ} (he : e ∈ f.support) : mult (X i) f ≤ e i := by
  have hf : f ≠ 0 := by rintro rfl; simp at he
  rw [mult_eq (.of_prime_left (prime_X i) hf)]
  exact Nat.cast_le.mpr ((X_pow_dvd i _).mp (pow_dvd_of_le_multiplicity le_rfl) e he)

lemma jetAt_mult (i : μ) (x : K) (s : ℝ) (hf : f ≠ 0) :
    jetAt n i x s f ↔ (⌊(n.factorial : ℝ)*s⌋₊ : ℝ) ≤ mult (bar i x) f :=
  mult_dvd (bar_prime ..) hf _

lemma jetAt_of (i : μ) (x : K) (s : ℝ)
    (h : f ≠ 0 → n.factorial*s ≤ mult (bar i x) f) :
    jetAt n i x s f := by
  rcases eq_or_ne f 0 with rfl|hf
  · exact dvd_zero _
  rw [jetAt_mult i x s hf]
  simpa [mult] using Nat.floor_mono (h hf)

variable {t : Tw μ}

lemma rope_mult (hq : Prime q) (hn : GoodIndex n t) :
    mult q (rope n t) = n.factorial * bill (mult q) t :=
  rope_value (mult q) (fun hf hg => mult_mul hq hf hg) hn

lemma bill_neg (v : Poly μ → ℝ) (t : Tw μ) : bill (fun f => -v f) t = -bill v t := by
  induction t using Multiset.induction_on with
  | empty => simp [bill_zero]
  | cons g t ih => rw [bill_cons,bill_cons,ih,mul_neg]; ring

def upper (a : μ → ℝ) (i : μ) : Toll μ where
  dial := .site i none
  credit p := a i - hi p i
  price := (LinearMap.proj i).comp (LinearMap.snd _ _ _)
  charge f := width f i
  mono := fun _ _ h => h.2 i
  shift _ _ _ := (sub_sub ..).symm
  bound _ := le_rfl

def lower (i : μ) : Toll μ where
  dial := .site i (some 0)
  credit p := lo p i
  price := 0
  charge f := -mult (X i) f
  mono := fun _ _ _ => le_rfl
  shift _ _ _ := by simp [lo,fee]
  bound _ := neg_nonpos.mpr (mult_nonneg ..)

lemma lower_level (i : μ) (p : Base μ) (t : Tw μ) :
    (lower i).level p t = lo p i + bill (mult (X i)) t := by simp [Toll.level,lower,bill_neg]

lemma gap_floor {s t : ℝ} (h : s < t) :
    ∀ᶠ n : ℕ in atTop, n.factorial * s ≤ (⌊(n.factorial:ℝ)*t⌋₊ : ℝ) := by
  filter_upwards [fac_grows.eventually (eventually_ge_atTop (1 / (t-s)))] with n hn
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hn, Nat.lt_floor_add_one ((n.factorial:ℝ)*t)]

variable [Finite μ] {u : Ultrafilter ℕ} {m : Pin} {a : μ → ℝ}

lemma upper_sound (hu : (u : Filter ℕ) ≤ atTop) (i : μ) : (upper a i).Sound u m a := by
  intro p t hf
  filter_upwards [to_deck hu hf,paid hu p t] with F hd hp
  refine le_inf hd (le_close_iff.mpr fun s hs => ?_)
  change _ ≤ rect u 0 (shorten a i s)
  rw [cost_eq] at hp
  refine hp.trans (book_rect.trans (rect_mono ?_ ?_))
  · intro j
    simpa [lo,fee] using hf.lo j
  · intro j
    change hi p j + rise t j ≤ _
    rcases eq_or_ne j i with rfl|hne
    · rw [shorten_here]
      change s < a j - hi p j - rise t j at hs
      linarith only [hs]
    · rw [shorten_other hne]
      exact hf.hi j

lemma lower_sound (hu : (u : Filter ℕ) ≤ atTop) (i : μ) : (lower i).Sound u m a := by
  intro p t hf
  filter_upwards [to_deck hu hf] with F hd
  refine le_inf hd (le_close_iff.mpr fun s hs => ?_)
  rw [lower_level] at hs
  change _ ≤ jet u i 0 s
  rintro _ ⟨z,hz,rfl⟩
  change twist u t * z ∈ _
  induction z using Germ.inductionOn with | _ f =>
  rw [twist,← Germ.coe_mul]
  refine mem_jet.mpr ?_
  filter_upwards [(eventually_goodIndex t).filter_mono hu,
    mem_rect.mp (book_rect hz)] with n hn hr
  rw [Pi.mul_apply]
  apply jetAt_of
  intro h
  have hf := right_ne_zero_of_mul h
  rw [show bar i 0 = X i by simp [bar], mult_mul (prime_X _) (rope_ne _ _) hf,
    rope_mult (prime_X _) hn]
  have h' := (mult_dvd (prime_X i) hf _).mp (rect_lip hr i)
  refine (mul_le_mul_of_nonneg_left hs.le (fac_pos n).le).trans ?_
  rw [mul_add,add_comm]
  exact add_le_add le_rfl ((Nat.le_ceil _).trans h')

namespace Case

variable (C : Case μ)

lemma hi_check (i : μ) :
    C.Checks fun n f => f ≠ 0 →
      width f i < n.factorial * (hi C.p i + rise C.t i + C.l.r) := by
  let s := (upper C.a i).level C.p C.t - C.l.r
  have hs : s < (upper C.a i).level C.p C.t := sub_lt_self _ C.l.rpos
  apply C.checks_trial ⟨upper C.a i, upper_sound C.hu i⟩
  intro F f hf
  have hr : (↑f : Raw μ C.u) ∈ rect C.u 0 (shorten C.a i s) :=
    close_le (sprig C.u C.a i none) hs hf.2
  filter_upwards [mem_rect.mp hr] with n hn hne
  have h : shorten C.a i s i = hi C.p i + rise C.t i + C.l.r := by
    rw [shorten_here]
    change C.a i - (C.a i - hi C.p i - rise C.t i - C.l.r) = _
    ring
  rw [← h]
  exact hn.degree hne i

lemma lo_check (i : μ) :
    C.Checks fun n f => f ≠ 0 →
      n.factorial * (lo C.p i + bill (mult (X i)) C.t - C.l.r) ≤ mult (X i) f := by
  let s := (lower i).level C.p C.t - C.l.r / 2
  have hs : s < (lower i).level C.p C.t := sub_lt_self _ (half_pos C.l.rpos)
  apply C.checks_trial ⟨lower i, lower_sound C.hu i⟩
  intro F f hf
  have hj : (↑f : Raw μ C.u) ∈ jet C.u i 0 s :=
    close_le (sprig C.u C.a i (some 0)) hs hf.2
  have hs' : lo C.p i + bill (mult (X i)) C.t - C.l.r < s := by
    rw [← lower_level]; exact sub_lt_sub_left (half_lt_self C.l.rpos) _
  filter_upwards [mem_jet.mp hj,(gap_floor hs').filter_mono C.hu] with n hn h hne
  have h' := (jetAt_mult _ _ _ hne).mp hn
  rw [show bar i 0 = X i by simp [bar]] at h'
  exact h.trans h'

lemma box_lock : C.BoxLock := by
  refine (((checks_all C.hi_check).and (checks_all C.lo_check)).and
    (C.checks_eventually (eventually_goodIndex C.twistSmall))).mono ?_
  rintro n f ⟨⟨hh,hl⟩,hn⟩ g rfl e he i
  have hg := support_nonempty.mp ⟨e,he⟩
  specialize hh i (mul_ne_zero (rope_ne _ _) hg)
  specialize hl i (mul_ne_zero (rope_ne _ _) hg)
  have hm : C.M n ≠ 0 := rope_ne _ _
  rw [width_mul hm hg,M,rope_width hn,rise,twistSmall,bill_ease] at hh
  rw [mult_mul (prime_X i) hm hg,M,rope_mult (prime_X i) hn,twistSmall,bill_ease] at hl
  constructor
  · rw [show lo C.q i = lo C.p i - C.l.r by simp [lo,q,widen]; ring]
    refine le_trans ?_ (mult_X_le i he)
    have h : 0 ≤ (n.factorial:ℝ) * C.l.r * bill (mult (X i)) C.t :=
      mul_nonneg (mul_nonneg (fac_pos n).le C.l.rpos.le) (bill_nonneg (mult_nonneg _) _)
    linarith only [hl,h]
  · apply (le_width he i).trans_lt
    change _ < ↑n.factorial * (hi C.p i + C.l.r * rise C.t i + C.l.r)
    simp only [rise] at hh ⊢
    linarith only [hh]

end Case

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
