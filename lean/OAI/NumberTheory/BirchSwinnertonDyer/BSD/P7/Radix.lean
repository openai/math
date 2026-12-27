module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Places


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField

open Arch

/-- The bundled coefficient field and digit modulus. -/
structure Radix where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  [places : Places E]
  π : 𝓞 E
  ne : π ≠ 0
  pp : IsPrimePow (Ideal.absNorm (Ideal.span {π}))

namespace Radix

attribute [instance] field nf places

variable (p : Radix)

/-- Digit alphabet size. -/
def q : ℕ := Ideal.absNorm (Ideal.span {p.π})

lemma q_primePow : IsPrimePow p.q := p.pp

lemma one_lt_q : 1 < p.q := p.q_primePow.one_lt

instance : NeZero p.q := ⟨(lt_trans Nat.zero_lt_one p.one_lt_q).ne'⟩

/-- Implementation of a finite word ring. -/
structure Model (s : ℕ) where
  W : Type
  [ring : CommRing W]
  [fintype : Fintype W]
  card : Nat.card W = p.q ^ s
  res : 𝓞 p.E →+* W
  onto : Function.Surjective res
  ker (x) : res x = 0 ↔ p.π ^ s ∣ x

instance (s : ℕ) : Nonempty (p.Model s) := by
  let I := Ideal.span {p.π ^ s}
  have c : Nat.card (𝓞 p.E ⧸ I) = p.q ^ s := by
    calc
      _ = Ideal.absNorm I := (Ideal.absNorm_apply _).symm
      _ = _ := by rw [show I = _ from (Ideal.span_singleton_pow p.π s).symm, map_pow, q]
  have := Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero _ (NeZero.ne p.q))
  exact ⟨{
    W := 𝓞 p.E ⧸ I
    fintype := Fintype.ofFinite _
    card := c
    res := Ideal.Quotient.mk I
    onto := Ideal.Quotient.mk_surjective
    ker := fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  }⟩

def model (s : ℕ) : p.Model s := Classical.ofNonempty

/-- The word ring. -/
abbrev W (s : ℕ) := (p.model s).W

attribute [instance] Model.ring Model.fintype

lemma card (s : ℕ) : Nat.card (p.W s) = p.q ^ s := (p.model s).card

instance : Subsingleton (p.W 0) := by
  rw [← Finite.card_le_one_iff_subsingleton, card, pow_zero]

/-- Form a word by reducing an integer. -/
def wd (s : ℕ) : 𝓞 p.E →+* p.W s := (p.model s).res

lemma wd_surj (s : ℕ) : Function.Surjective (p.wd s) := (p.model s).onto

lemma wd_eq_zero {s : ℕ} {x : 𝓞 p.E} :
    p.wd s x = 0 ↔ p.π ^ s ∣ x := (p.model s).ker _

/-- Base in the word ring. -/
def t (s : ℕ) := p.wd s p.π

lemma t_pow (s : ℕ) : p.t s ^ s = 0 := by
  rw [t, ← map_pow, wd_eq_zero]

variable {s L : ℕ}

/-- Reduction of words. -/
def red (h : s ≤ L) : p.W L →+* p.W s :=
  (p.wd L).liftOfRightInverse _ (p.wd_surj L).hasRightInverse.choose_spec ⟨p.wd s, by
    intro a ha
    exact RingHom.mem_ker.mpr (p.wd_eq_zero.mpr
      ((pow_dvd_pow _ h).trans (p.wd_eq_zero.mp (RingHom.mem_ker.mp ha))))⟩

@[simp] lemma red_wd (h : s ≤ L) (x : 𝓞 p.E) :
    p.red h (p.wd L x) = p.wd s x := by
  rw [red, RingHom.liftOfRightInverse_comp_apply]

@[simp] lemma red_t (h : s ≤ L) : p.red h (p.t L) = p.t s := by
  rw [t, red_wd, t]

lemma red_surj (h : s ≤ L) : Function.Surjective (p.red h) := by
  rintro x
  obtain ⟨a,rfl⟩ := p.wd_surj s x
  exact ⟨_, p.red_wd h a⟩

lemma red_red {m : ℕ} (h : s ≤ L) (h' : m ≤ s) (x : p.W L) :
    p.red h' (p.red h x) = p.red (h'.trans h) x := by
  obtain ⟨a,rfl⟩ := p.wd_surj L x
  simp

lemma red_eq_zero (h : s ≤ L) {x : p.W L} :
    p.red h x = 0 ↔ (p.t L)^s ∣ x := by
  constructor
  · obtain ⟨a,rfl⟩ := p.wd_surj L x
    rw [red_wd, wd_eq_zero, t, ← map_pow]
    exact map_dvd _
  · rintro ⟨a,rfl⟩
    rw [map_mul, map_pow, red_t, t_pow, zero_mul]

lemma red_eq (h : s ≤ L) {x y : p.W L} :
    p.red h x = p.red h y ↔ (p.t L)^s ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, red_eq_zero]

/-- A generator of digit order `s`. -/
structure Gen (s : ℕ) where
  val : 𝓞 p.E
  assoc : Associated val (p.π ^ s)

def standard (s : ℕ) : p.Gen s := ⟨p.π^s, Associated.refl _⟩

namespace Gen

variable {p} (g : p.Gen s) {b : ℕ}

lemma ne : g.val ≠ 0 := by
  exact g.assoc.ne_zero_iff.mpr (pow_ne_zero _ p.ne)

def arch := embed g.val

lemma arch_ne (j : InfinitePlace p.E) : g.arch j ≠ 0 := embed_ne g.ne j

lemma wd_val : p.wd s g.val = 0 := by
  exact p.wd_eq_zero.mpr g.assoc.symm.dvd

def mul (h : p.Gen b) : p.Gen (s + b) :=
  ⟨g.val * h.val, by rw [pow_add]; exact g.assoc.mul_mul h.assoc⟩

lemma cut_add_mul (x y : 𝓞 p.E) :
    cut (embed (x + g.val * y) / g.arch) = cut (embed x / g.arch) + y := by
  rw [← cut_add, map_add, map_mul]
  congr 1
  funext j
  simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, add_div]
  rw [mul_comm (embed g.val j), ← arch, mul_div_cancel_right₀ _ (g.arch_ne j)]

/-- Representative of the word lying in a dilated rounding box. -/
def rep (x : p.W s) : 𝓞 p.E :=
  let a := (p.wd_surj s x).choose
  a - g.val * cut (embed a / g.arch)

@[simp] lemma wd_rep (x : p.W s) : p.wd s (g.rep x) = x := by
  rw [rep, map_sub, (p.wd_surj s x).choose_spec, map_mul, wd_val, zero_mul, sub_zero]

lemma cut_rep (x : p.W s) :
    cut (embed (g.rep x) / g.arch) = 0 := by
  simp only [rep, sub_eq_add_neg, ← mul_neg, cut_add_mul, add_neg_cancel]

lemma norm_rep (x : p.W s) :
    ‖embed (g.rep x) / g.arch‖ ≤ apron p.E := by
  simpa only [cut_rep, map_zero, zero_sub, norm_neg] using cut_le p.E (embed (g.rep x) / g.arch)

/-- The high word, for use when s + b ≤ L. -/
def high (b : ℕ) (x : p.W L) : p.W b :=
  p.wd b (cut (embed (p.wd_surj L x).choose / g.arch))

lemma high_wd (h : s + b ≤ L) (a : 𝓞 p.E) :
    g.high b (p.wd L a) = p.wd b (cut (embed a / g.arch)) := by
  rw [high]
  have hc := (p.wd_surj L (p.wd L a)).choose_spec
  generalize (p.wd_surj L (p.wd L a)).choose = x at *
  rw [← sub_eq_zero, ← map_sub, wd_eq_zero] at hc
  obtain ⟨u, hu⟩ : g.val * p.π ^ b ∣ x-a :=
    (mul_dvd_mul_right g.assoc.dvd _).trans (by rw [← pow_add]; exact (pow_dvd_pow _ h).trans hc)
  rw [sub_eq_iff_eq_add'.mp hu, mul_assoc, cut_add_mul, map_add,
    p.wd_eq_zero.mpr (dvd_mul_right _ _), add_zero]

lemma high_add_mul (h : s + b ≤ L) (x y : p.W L) :
    g.high b (x + p.wd L g.val * y) =
      g.high b x + p.red (by omega) y := by
  obtain ⟨x,rfl⟩ := p.wd_surj L x
  obtain ⟨y,rfl⟩ := p.wd_surj L y
  rw [← map_mul, ← map_add, high_wd _ h, cut_add_mul, map_add, high_wd _ h, red_wd]

lemma high_add_small (h : s + b ≤ L) (x : p.W L) (a : 𝓞 p.E) :
    ∃ c : 𝓞 p.E,
      g.high b (x + p.wd L a) = g.high b x + p.wd b c ∧
      ‖embed c - embed a / g.arch‖ ≤ 2 * apron p.E := by
  obtain ⟨x,rfl⟩ := p.wd_surj L x
  rw [← map_add, high_wd _ h, high_wd _ h, map_add]
  have e (u v : Arch p.E) : (u+v)/g.arch = u/g.arch + v/g.arch := by
    simp only [div_eq_mul_inv, add_mul]
  rw [e]
  generalize embed x / g.arch = u, embed a / g.arch = v
  refine ⟨cut (u+v) - cut u, by rw [map_sub, add_sub_cancel], ?_⟩
  rw [map_sub]
  have h' (a b : Arch p.E) : a-b-v = (a-(u+v))-(b-u) := by abel
  rw [h', two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (cut_le p.E (u+v)) (cut_le p.E u))

private lemma both_join (h : s + b ≤ L) (x : p.W s) (y : p.W L) :
    let z := p.wd L (g.rep x) + p.wd L g.val * y
    (p.red (by omega) z, g.high b z) = (x, p.red (by omega) y) := by
  dsimp only
  rw [map_add, map_mul, red_wd, wd_rep, red_wd, wd_val, zero_mul, add_zero,
    high_add_mul _ h, high_wd _ h, cut_rep, map_zero, zero_add]

/-- Split into low and high words. -/
def split (h : s + b = L) : p.W L ≃ p.W s × p.W b :=
  Equiv.ofBijective (fun x => (p.red (by omega) x, g.high b x)) (by
    rw [Nat.bijective_iff_surjective_and_card, Nat.card_prod, card, card, card, ← pow_add, h]
    refine ⟨?_,rfl⟩
    rintro ⟨x,y⟩
    obtain ⟨y,rfl⟩ := p.red_surj (by omega : b ≤ L) y
    exact ⟨_, g.both_join h.le x y⟩)

lemma split_apply (h : s + b = L) (x : p.W L) :
    g.split h x = (p.red (by omega) x, g.high b x) := rfl

lemma split_join (h : s + b = L) (x : p.W s) (y : p.W L) :
    g.split h (p.wd L (g.rep x) + p.wd L g.val * y) =
      (x, p.red (by omega) y) := by
  exact g.both_join h.le x y

lemma split_high (h : s + b ≤ L) {x y : p.W L}
    (hr : (p.t L)^s ∣ x-y) :
    g.high b x = g.high b y ↔ (p.t L)^(s+b) ∣ x-y := by
  have aux (z : p.W L) :
      g.high b (p.red h z) = g.high b z := by
    obtain ⟨z,rfl⟩ := p.wd_surj L z
    rw [red_wd, high_wd _ le_rfl, high_wd _ h]
  rw [← red_eq _ h, ← (g.split (L := s+b) (b := b) rfl).injective.eq_iff,
    split_apply, split_apply, Prod.mk.injEq, red_red, red_red, red_eq, aux, aux,
    and_iff_right hr]

lemma split_unread (h : s + b = L) (x : p.W L) :
    g.split h (x - p.wd L (g.rep (p.red (by omega) x))) = (0, g.high b x) := by
  obtain ⟨y,hy⟩ := p.red_surj (by omega : b ≤ L) (g.high b x)
  have hx : x - p.wd L (g.rep (p.red (by omega) x)) = p.wd L g.val * y := by
    rw [sub_eq_iff_eq_add', ← (g.split h).injective.eq_iff,
      split_join, hy, split_apply]
  rw [hx, split_apply, map_mul, red_wd, wd_val, zero_mul,
    ← zero_add (p.wd L g.val * y), ← map_zero (p.wd L),
    high_add_mul _ h.le, high_wd _ h.le, hy]
  simp [div_eq_mul_inv]

/-! ## Digit encodings -/

end Gen

def label : p.W 1 ≃ Fin p.q := Classical.choice (Finite.card_eq.mp (by rw [card, pow_one, Nat.card_fin]))

/-- A canonical digit numbering lowest first. -/
def digit (x : p.W L) (j : ℕ) : Fin p.q :=
  p.label ((p.standard j).high 1 x)

private lemma eq_if_steps {x y : p.W L} (i : ℕ) (hi : i ≤ L)
    (start : (p.t L)^i ∣ x-y)
    (step : ∀ j, i ≤ j → j < L → (p.t L)^j ∣ x-y → (p.t L)^(j+1) ∣ x-y) :
    x = y := by
  have loop (j) (l : i ≤ j) (r : j ≤ L) : (p.t L)^j ∣ x-y := by
    induction j, l using Nat.le_induction with
    | base => exact start
    | succ j l ih => exact step j l r (ih (by omega))
  simpa only [t_pow, zero_dvd_iff, sub_eq_zero] using loop L hi le_rfl

lemma digit_iff {x y : p.W L} {j : ℕ} (hj : j < L)
    (h : (p.t L)^j ∣ x-y) :
    p.digit x j = p.digit y j ↔ (p.t L)^(j+1) ∣ x-y := by
  rw [digit, digit, p.label.injective.eq_iff]
  exact (p.standard j).split_high hj h

lemma eq_of_digit {x y : p.W L} (h : ∀ j < L, p.digit x j = p.digit y j) : x = y := by
  exact p.eq_if_steps 0 (Nat.zero_le _) (by simp)
    (fun j _ l r => (p.digit_iff l r).mp (h j l))

namespace Gen

variable {p} (g : p.Gen s)

/-- Digit numbering agreeing with a chosen split: high digits are insensitive
to the low representative. -/
def digit (x : p.W L) (j : ℕ) : Fin p.q :=
  if h : s ≤ L ∧ s ≤ j then p.digit (x - p.wd L (g.rep (p.red h.1 x))) j
  else p.digit x j

lemma digit_iff {x y : p.W L} {j : ℕ} (hj : j < L)
    (h : (p.t L)^j ∣ x-y) :
    g.digit x j = g.digit y j ↔ (p.t L)^(j+1) ∣ x-y := by
  rw [digit, digit]
  split
  · rename_i a
    rw [(p.red_eq a.1).mpr ((pow_dvd_pow _ a.2).trans h), p.digit_iff hj,
      sub_sub_sub_cancel_right]
    rwa [sub_sub_sub_cancel_right]
  · exact p.digit_iff hj h

lemma high_eq_iff {x y : p.W L} :
    g.high (L-s) x = g.high (L-s) y ↔
      ∀ j, s ≤ j → j < L → g.digit x j = g.digit y j := by
  by_cases h : s ≤ L
  · let U (x : p.W L) := x - p.wd L (g.rep (p.red h x))
    have e : s + (L-s) = L := by omega
    have ux : U x = U y ↔ g.high (L-s) x = g.high (L-s) y := by
      rw [← (g.split e).injective.eq_iff, split_unread, split_unread]
      simp
    have ud (z : p.W L) (j) (hj : s ≤ j) :
        g.digit z j = p.digit (U z) j := _root_.dite_eq_left ⟨h,hj⟩
    rw [← ux]
    constructor
    · intro e j hj _
      rw [ud x j hj, ud y j hj, e]
    intro hd
    refine p.eq_if_steps s h ?_ (fun j hj r b => (p.digit_iff r b).mp ?_)
    · rw [← p.red_eq h]
      simp [U]
    · rw [← ud x j hj, ← ud y j hj]
      exact hd j hj r
  · rw [show L - s = 0 by omega]
    exact iff_of_true (Subsingleton.elim _ _) (fun _ _ _ => by omega)

lemma eq_of_digit {x y : p.W L} (h : ∀ j < L, g.digit x j = g.digit y j) : x = y := by
  exact p.eq_if_steps 0 (Nat.zero_le _) (by simp)
    (fun j _ l r => (g.digit_iff l r).mp (h j l))

end Gen
end Radix
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
