module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations

/-!
# Rate bounds via tensor generation

A rate is expressed by an oracle declaring tensors cheap at various
budgets. The infimal price need not be attained by the oracle.
A key feature is that the order used to attain additive rates allows us
to witness finite comparisons using catalysts.

This file contains also the restriction preorder for a fixed valuation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

variable {P Q K J : Type} [Field K] {a b c d : Box P}

namespace LogVal
variable {l : LogVal K} {t u v w : Ten P K}

lemma finite_total_le {r : WithBot ℝ} (s : Finset J) (f : J → K)
    (h : ∀ i ∈ s, l (f i) ≤ r) :
    l (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (l.map_add_le_max ..).trans (max_le (h i (by simp))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma finsum_total_le [Finite J] {r : WithBot ℝ} (f : J → K)
    (h : ∀ i, l (f i) ≤ r) : l (∑ᶠ i, f i) ≤ r := by
  let := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype]
  exact finite_total_le _ _ (fun i _ => h i)

/-- All entries of the kernel are integral. -/
def Allows (l : LogVal K) (k : Ker a b K) : Prop :=
  ∀ i j, l (k.val i j) ≤ 0

variable {k : Ker a b K}

lemma Allows.act_le (hk : l.Allows k) {x : a.I → K} {r : WithBot ℝ}
    (hx : ∀ i, l (x i) ≤ r) (j) : l (k.act x j) ≤ r := by
  rw [Ker.act_apply]
  apply finsum_total_le
  intro i
  rw [l.map_mul]
  simpa only [add_zero] using add_le_add (hx i) (hk i j)

lemma Allows.trans (hk : l.Allows k) {k' : Ker b c K} (hk' : l.Allows k') :
    l.Allows (k.trans k') := fun i j => hk'.act_le (hk i) j

lemma Allows.prod (hk : l.Allows k) {k' : Ker c d K} (hk' : l.Allows k') :
    l.Allows (k.prod k') := by
  intro i j
  rw [Ker.prod_val,l.map_mul]
  simpa only [add_zero] using add_le_add (hk i.1 j.1) (hk' i.2 j.2)

lemma Allows.transpose (hk : l.Allows k) :
    l.Allows k.transpose := fun i j => hk j i

lemma allows_delta (l : LogVal K) (f : a.I → b.I)
    (hf : a.fmt.Morph b.fmt f) : l.Allows (Ker.delta K f hf) := by
  classical
  intro i j; simp only [Ker.delta_val]
  split <;> simp

lemma allows_id (l : LogVal K) (a : Box P) : l.Allows (Ker.id a K) :=
  l.allows_delta _ _

lemma allows_zero (l : LogVal K) (a b : Box P) : l.Allows (0 : Ker a b K) :=
  fun _ _ => by simp

def Restr (l : LogVal K) (t u : Ten P K) : Prop :=
  ∃ k : Ker u.toBox t.toBox K, l.Allows k ∧ k.act u.val = t.val

lemma Allows.restrict (hk : l.Allows k) (x : a.I → K) :
    l.Restr (b.tensor (k.act x)) (a.tensor x) := ⟨k,hk,rfl⟩

@[refl]
lemma Restr.refl (l : LogVal K) (t : Ten P K) : l.Restr t t :=
  ⟨_, l.allows_id _, Ker.act_id _⟩

lemma Restr.trans (h : l.Restr t u) (g : l.Restr u v) :
    l.Restr t v := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨k',hk',he'⟩ := g
  exact ⟨k'.trans k,hk'.trans hk, by rw [Ker.act_trans,he',he]⟩

lemma Restr.mul (h : l.Restr t u) (g : l.Restr v w) :
    l.Restr (t*v) (u*w) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨k',hk',he'⟩ := g
  refine ⟨k.prod k',hk.prod hk',funext fun j => ?_⟩
  rw [Ker.prod_act_val,he,he']
  rfl

lemma restrict_iso (l : LogVal K) (e : t.Iso u) : l.Restr t u :=
  ⟨_, (l.allows_delta _ _).transpose, e.act⟩

lemma Restr.pow (h : l.Restr t u) (n : ℕ) : l.Restr (t^n) (u^n) := by
  induction n with
  | zero =>
    exact l.restrict_iso ((Ten.Iso.powZero t).trans (Ten.Iso.powZero u).symm)
  | succ n ih =>
    exact (l.restrict_iso (.powSucc ..)).trans ((ih.mul h).trans
      (l.restrict_iso (Ten.Iso.powSucc u n).symm))

lemma restrict_entry (l : LogVal K) (t : Ten P K) (i) :
    l.Restr (Ten.scalar (t.val i)) t := by
  let f : (Box.unit P).I → t.I := fun _ => i
  have hf : (Box.unit P).fmt.Morph t.fmt f :=
    fun _ _ _ _ => t.fmt.refl _ _
  exact ⟨_, (l.allows_delta f hf).transpose, funext (Ker.transpose_delta_act f hf _)⟩

lemma restrict_of_not_nz (l : LogVal K) (ht : ¬ t.NZ) (u) :
    l.Restr t u :=
  ⟨_, l.allows_zero _ _, by rw [Ker.zero_act]; exact (not_not.mp ht).symm⟩

end LogVal

lemma TF.restrict {t u : Ten P K} (F : TF P K) (h : F.logVal.Restr t u) :
    F t ≤ F u := by
  obtain ⟨k,hk,he⟩ := h
  simpa only [he] using F.act_le k hk u.val

namespace Envelope

open Ten.Iso in
def interchange (a b c d : Ten P K) :
    (a*b*(c*d)).Iso (a*c*(b*d)) :=
  let h := ((mulAssoc b c d).symm.trans ((mulComm b c).mul (.refl d))).trans (mulAssoc ..)
  ((mulAssoc ..).trans (mul (.refl a) h)).trans (mulAssoc ..).symm

/-- Rates with a fixed sum allowance. -/
@[ext]
structure Rate (l : LogVal K) (C : Finset P → ℝ) where
  cheap : Ten P K → ℝ → Prop
  finite (t) : ∃ r, cheap t r
  mono {t r s} : cheap t r → r ≤ s → cheap t s
  scalar (x r) : cheap (Ten.scalar x) r ↔ l x ≤ (r : WithBot ℝ)
  restrict {t u r} : cheap u r → l.Restr t u → cheap t r
  mul {t u r s} : cheap t r → cheap u s → cheap (t*u) (r+s)
  add {t b} {x y : b.I → K} {r} (s : Finset P) : Box.On b s →
    cheap (t*b.tensor x) r → cheap (t*b.tensor y) r →
    cheap (t*b.tensor (x+y)) (r + C s)

namespace Rate

variable {l : LogVal K} {C : Finset P → ℝ} (R : Rate l C)
variable {t u v w : Ten P K} {r s : ℝ}

lemma iso (e : t.Iso u) : R.cheap t r ↔ R.cheap u r :=
  ⟨fun h => R.restrict h (l.restrict_iso e.symm),
    fun h => R.restrict h (l.restrict_iso e)⟩

lemma assoc : R.cheap (t*u*v) r ↔ R.cheap (t*(u*v)) r :=
  R.iso (.mulAssoc ..)

lemma commute : R.cheap (t*u) r ↔ R.cheap (u*t) r :=
  R.iso (.mulComm ..)

lemma one_mul : R.cheap (1*t) r ↔ R.cheap t r := R.iso (.oneMul ..)

lemma mul_one : R.cheap (t*1) r ↔ R.cheap t r := R.iso (.mulOne ..)

lemma one_iff : R.cheap 1 r ↔ 0 ≤ r := by
  simpa using! R.scalar 1 r

lemma one : R.cheap 1 0 := R.one_iff.mpr le_rfl

lemma pow (h : R.cheap t r) (n : ℕ) : R.cheap (t^n) (n*r) := by
  induction n with
  | zero => simpa using (R.iso (.powZero t)).mpr R.one
  | succ n ih =>
    rw [R.iso (.powSucc ..)]
    simpa [add_mul] using R.mul ih h

lemma forced_zero (ht : ¬ t.NZ) (r) : R.cheap t r :=
  R.restrict ((R.scalar 0 r).mpr (by simp)) (l.restrict_of_not_nz ht _)

/-- Root-stable -/
def Root : Prop :=
  ∀ ⦃t r⦄ (n : ℕ), 0 < n → R.cheap (t^n) (n*r) → R.cheap t r

def price (t : Ten P K) : WithBot ℝ := ⨅ r : {r | R.cheap t r}, (r.val : WithBot ℝ)

lemma price_le (h : R.cheap t r) : R.price t ≤ (r : WithBot ℝ) :=
  ciInf_le' _ (⟨r,h⟩ : {r | R.cheap t r})

lemma le_price {x : WithBot ℝ} (h : ∀ r, R.cheap t r → x ≤ (r : WithBot ℝ)) :
    x ≤ R.price t := by
  have : Nonempty {r | R.cheap t r} := by
    obtain ⟨r,h⟩ := R.finite t; exact ⟨r,h⟩
  exact le_ciInf fun r => h _ r.property

lemma cheap_of_price_lt (h : R.price t < (r : WithBot ℝ)) :
    R.cheap t r := by
  by_contra hn
  apply h.not_ge; apply R.le_price
  exact fun _ hx => WithBot.coe_le_coe.mpr
    (le_of_not_ge fun he => hn (R.mono hx he))

lemma le_wb {x y : WithBot ℝ}
    (h : ∀ r : ℝ, y < (r : WithBot ℝ) → x ≤ (r : WithBot ℝ)) : x ≤ y := by
  by_contra! he
  obtain ⟨b,h₁,h₂⟩ := exists_between he
  induction b
  · exact h₁.not_ge bot_le
  · exact h₂.not_ge (h _ h₁)

lemma price_le_iff : R.price t ≤ (r : WithBot ℝ) ↔ ∀ ε > 0, R.cheap t (r+ε) := by
  refine ⟨fun h ε hε => R.cheap_of_price_lt
    (h.trans_lt (WithBot.coe_lt_coe.mpr (by linarith))), fun h =>
    le_wb fun x hx => ?_⟩
  simpa using R.price_le (h (x-r) (sub_pos.mpr (WithBot.coe_lt_coe.mp hx)))

lemma price_ne_bot : R.price t ≠ ⊥ ↔ t.NZ := by
  constructor
  · intro h
    by_contra ht
    apply h; apply bot_unique
    exact le_wb fun r _ => R.price_le (R.forced_zero ht r)
  · intro ht
    obtain ⟨i,hi⟩ := (Ten.nz_iff _).mp ht
    have he : l (t.val i) ≤ R.price t := R.le_price fun _ h =>
      (R.scalar ..).mp (R.restrict h (l.restrict_entry t i))
    exact (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (by simpa)) he).ne'

lemma exists_price (ht : t.NZ) : ∃ r : ℝ, R.price t = (r : WithBot ℝ) := by
  have := R.price_ne_bot.mpr ht
  generalize R.price t = x at *
  induction x
  · contradiction
  · exact ⟨_,rfl⟩

lemma price_scalar (x : K) : R.price (Ten.scalar x) = l x :=
  le_antisymm (le_wb fun _ h => R.price_le ((R.scalar ..).mpr h.le))
    (R.le_price fun _ h => (R.scalar ..).mp h)

lemma price_restrict (h : l.Restr t u) : R.price t ≤ R.price u :=
  R.le_price fun _ hu => R.price_le (R.restrict hu h)

lemma price_add (s : Finset P) (hb : b.On s) (x y : b.I → K) :
    R.price (b.tensor (x+y)) ≤
      max (R.price (b.tensor x)) (R.price (b.tensor y)) + C s := by
  apply le_wb; intro r hr
  have h : max (R.price (b.tensor x)) (R.price (b.tensor y)) <
      ((r-C s : ℝ) : WithBot ℝ) := by
    generalize max (R.price (b.tensor x)) (R.price (b.tensor y)) = q at *
    induction q
    · simp
    · exact WithBot.coe_lt_coe.mpr (lt_sub_iff_add_lt.mpr (WithBot.coe_lt_coe.mp hr))
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h
  simpa using R.price_le (R.one_mul.mp (R.add s hb
    (R.one_mul.mpr (R.cheap_of_price_lt hx)) (R.one_mul.mpr (R.cheap_of_price_lt hy))))

/-- Sharp factors add in all products, including attainment by the raw oracle. -/
def Sharp (t : Ten P K) (r : ℝ) : Prop :=
  R.cheap t r ∧ ∀ u y, R.cheap (t*u) y → R.cheap u (y-r)

lemma sharp_one : R.Sharp 1 0 :=
  ⟨R.one,fun _ _ h => by simpa using R.one_mul.mp h⟩

namespace Sharp

variable {R}

lemma price (h : R.Sharp t r) : R.price t = (r : WithBot ℝ) := by
  apply le_antisymm (R.price_le h.1)
  apply R.le_price; intro x hx
  exact WithBot.coe_le_coe.mpr (sub_nonneg.mp
    (R.one_iff.mp (h.2 _ _ (R.mul_one.mpr hx))))

lemma nz (h : R.Sharp t r) : t.NZ :=
  R.price_ne_bot.mp (by rw [h.price]; simp)

lemma mul (h : R.Sharp t r) (g : R.Sharp u s) :
    R.Sharp (t*u) (r+s) := by
  refine ⟨R.mul h.1 g.1,fun _ _ hz => ?_⟩
  simpa [sub_sub] using g.2 _ _ (h.2 _ _ (R.assoc.mp hz))

lemma iso (h : R.Sharp t r) (e : t.Iso u) : R.Sharp u r :=
  ⟨(R.iso e).mp h.1,fun x _ hz => h.2 _ _ ((R.iso (e.mul (.refl x))).mpr hz)⟩

lemma pow (h : R.Sharp t r) (n : ℕ) : R.Sharp (t^n) (n*r) := by
  induction n with
  | zero =>
    simpa using R.sharp_one.iso (Ten.Iso.powZero t).symm
  | succ n ih =>
    simpa [add_mul] using (ih.mul h).iso (Ten.Iso.powSucc t n).symm

end Sharp

def Complete : Prop := ∀ t : Ten P K, t.NZ → ∃ r, R.Sharp t r

lemma price_eq_bot_iff : R.price t = ⊥ ↔ ¬ t.NZ := by
  rw [← R.price_ne_bot, not_not]

/-- Complete rates are realized by tensor functionals. -/
def tf (h : R.Complete) : TF P K where
  toFun := R.price
  logVal := l
  ne_bot_iff _ := R.price_ne_bot
  scalar := R.price_scalar
  mul t u := by
    by_cases ht : t.NZ
    · by_cases hu : u.NZ
      · obtain ⟨_,h₁⟩ := h t ht
        obtain ⟨_,h₂⟩ := h u hu
        rw [h₁.price,h₂.price,(h₁.mul h₂).price]
        rfl
      · rw [R.price_eq_bot_iff.mpr hu]; simp [price_eq_bot_iff,hu]
    · rw [R.price_eq_bot_iff.mpr ht]; simp [price_eq_bot_iff,ht]
  act_le _ hk _ :=
    R.price_restrict ((LogVal.Allows.restrict hk) _)
  add_bound s := ⟨C s,fun _ => R.price_add s⟩

/-- A TF minorant with finite tests witnessed by catalysts. -/
structure Exposed (F : TF P K) : Prop where
  logVal : F.logVal = l
  le (t : Ten P K) : F t ≤ R.price t
  catalyst (s : Finset (Ten P K)) {ε : ℝ} : 0 < ε →
    ∃ a : Ten P K, a.NZ ∧
      ∀ x ∈ s, R.price (a*x) ≤ F a + F x + (ε : WithBot ℝ)

end Rate
end Envelope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
