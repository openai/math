module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Logic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

universe u

namespace BSD.Probe.Stone.Privacy

variable {P : Probe.{u}} {B : P.Stone} (S q : B.Privacy)
variable {U V : P.C} {A C' D : Type*}

theorem read_silent (a : V ⟶ U) (ha : P.k.silent a) (x : B.L U A) :
    q.read (B.pull a x) := by
  obtain ⟨_, h, a, _, rfl⟩ := P.k.silent_factors ha
  rw [B.pull_comp]
  exact (q.read_quiet h _).pull a

theorem read_local (x : B.L U A) (h : Loc (fun a => q.read (B.pull a x))) :
    q.read x := by
  refine read_iff_bits.mpr fun f => q.bit_close _ (fun _ a _ he => ?_)
  obtain ⟨W, b, hb, hl⟩ := (h.res a).small he
  exact ⟨W, b, hl, read_iff_bits.mp hb f⟩

def price (x : B.L U A) : ℝ≥0∞ := cost (fun a => q.read (B.pull a x))

def amount (p : ∀ ⦃U⦄, B.L U A → Prop) : ℝ≥0∞ :=
  ⨆ t : (Σ U, {x : B.L U A // p x}), q.price t.2.1

def info (A : Type*) : ℝ≥0∞ := q.amount (A := A) (fun _ x => S.read x)

structure Width (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bool : S.info q Bool = ENNReal.ofReal (r * Real.log 2)

theorem price_le (a : V ⟶ U) {x : B.L U A} (ha : q.read (B.pull a x)) :
    q.price x ≤ P.loss a := cost_le a ha

theorem read.price_eq_zero {q : B.Privacy} {x : B.L U A} (hx : q.read x) :
    q.price x = 0 := nonpos_iff_eq_zero.mp (by
  simpa using q.price_le (𝟙 U) (hx.pull _))

theorem price_map_le (f : A → C') (x : B.L U A) :
    q.price (x.map f) ≤ q.price x := cost_mono fun _ h => h.map f

theorem price_map {f : A → C'} (hf : Function.Injective f) (x : B.L U A) :
    q.price (x.map f) = q.price x :=
  le_antisymm (q.price_map_le f x) (cost_mono fun _ h => (read_map_iff hf).mp h)

/-- Impose an auxiliary condition, then readability. -/
theorem price_bind (x : B.L U A) (p : ∀ {V}, (V ⟶ U) → Prop) {r : ℝ≥0∞}
    (h : ∀ {V} (a : V ⟶ U), p a → q.price (B.pull a x) ≤ r) :
    q.price x ≤ cost p + r :=
  cost_bind _ fun a ha => by simpa only [price, pull_comp] using h a ha

theorem price_le_local (x : B.L U A) {r : ℝ≥0∞}
    (h : Loc (fun a => q.price (B.pull a x) ≤ r)) : q.price x ≤ r := by
  simpa only [h.cost_zero, zero_add] using q.price_bind x _ (fun _ (ha : _ ≤ r) => ha)

variable {p : ∀ ⦃U⦄, B.L U A → Prop}

theorem price_le_amount {x : B.L U A} (hx : p x) : q.price x ≤ q.amount p :=
  le_iSup (fun t : (Σ U, {x : B.L U A // p x}) => q.price t.2.1) ⟨_, x, hx⟩

theorem amount_le {r : ℝ≥0∞}
    (h : ∀ ⦃U⦄ (x : B.L U A), p x → q.price x ≤ r) : q.amount p ≤ r :=
  iSup_le fun t => h t.2.1 t.2.2

theorem amount_pair
    (p : ∀ ⦃U⦄, B.L U A → Prop)
    (r : ∀ ⦃U⦄, B.L U C' → Prop)
    (nep : ∃ (U : P.C) (x : B.L U A), p x)
    (ner : ∃ (U : P.C) (y : B.L U C'), r y)
    (hp : ∀ ⦃U V⦄ (a : V ⟶ U) ⦃x⦄, p x → p (B.pull a x))
    (hr : ∀ ⦃U V⦄ (a : V ⟶ U) ⦃y⦄, r y → r (B.pull a y)) :
    q.amount (A := A × C') (fun _ z => p (z.map Prod.fst) ∧ r (z.map Prod.snd)) =
      q.amount p + q.amount r := by
  apply le_antisymm
  · refine q.amount_le ?_
    intro U z hz
    apply le_trans _ (add_le_add (q.price_le_amount (p := p) hz.1) le_rfl)
    refine q.price_bind z (fun a => q.read (B.pull a (z.map Prod.fst))) ?_
    intro V a ha
    apply le_trans _ (q.price_le_amount (p := r) (hr a hz.2))
    exact cost_mono fun b hb => (ha.pull b).pair hb
  · have : Nonempty (Σ U, {x : B.L U A // p x}) := by
      obtain ⟨_, _, h⟩ := nep; exact ⟨_, _, h⟩
    have : Nonempty (Σ U, {x : B.L U C' // r x}) := by
      obtain ⟨_, _, h⟩ := ner; exact ⟨_, _, h⟩
    apply ENNReal.iSup_add_iSup_le
    rintro ⟨U, x, hx⟩ ⟨V, y, hy⟩
    let z : B.L (P.k.prod U V) (A × C') :=
      B.pair (B.pull P.k.fst x) (B.pull P.k.snd y)
    apply le_trans (b := q.price z) _ (q.price_le_amount ⟨hp _ hx, hr _ hy⟩)
    refine le_cost ?_
    intro W a ha
    let f := a ≫ P.k.fst
    let g := a ≫ P.k.snd
    have e : P.k.pair f g = a := P.k.prod_ext (P.k.pair_fst ..) (P.k.pair_snd ..)
    have hf : q.read (B.pull f x) := by
      unfold f; rw [pull_comp]
      exact ha.map Prod.fst
    have hg : q.read (B.pull g y) := by
      unfold g; rw [pull_comp]
      exact ha.map Prod.snd
    rw [← e, P.loss_pair]
    exact add_le_add (q.price_le f hf) (q.price_le _ (by rw [pull_comp]; exact hg.pull _))

theorem price_le_info {x : B.L U A} (hx : S.read x) :
    q.price x ≤ S.info q A := q.price_le_amount hx

theorem info_le {r : ℝ≥0∞}
    (h : ∀ ⦃U⦄ (x : B.L U A), S.read x → q.price x ≤ r) : S.info q A ≤ r :=
  q.amount_le h

theorem info_mono {S T : B.Privacy} (q : B.Privacy) (h : S ≤ T) (A : Type*) :
    S.info q A ≤ T.info q A :=
  S.info_le q fun _ _ hx => T.price_le_info q (hx.mono h)

theorem info_emb (f : A ↪ C') : S.info q A ≤ S.info q C' :=
  S.info_le q fun _ x hx =>
    (q.price_map f.injective x).symm.le.trans (S.price_le_info q (hx.map f))

theorem info_card_le [Finite A] [Finite C'] (h : Nat.card A ≤ Nat.card C') :
    S.info q A ≤ S.info q C' := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite C'
  simp only [Nat.card_eq_fintype_card] at h
  exact S.info_emb q (Function.Embedding.nonempty_of_card_le h).some

theorem info_card [Finite A] [Finite C'] (h : Nat.card A = Nat.card C') :
    S.info q A = S.info q C' :=
  le_antisymm (S.info_card_le q h.le) (S.info_card_le q h.ge)

@[simp]
theorem info_subsingleton (A : Type*) [Subsingleton A] : S.info q A = 0 :=
  nonpos_iff_eq_zero.mp (S.info_le q fun _ _ _ =>
    (read.price_eq_zero (fun _ _ _ => Subsingleton.elim _ _)).le)

theorem info_prod (A C' : Type*) [Nonempty A] [Nonempty C'] :
    S.info q (A × C') = S.info q A + S.info q C' := by
  have h := q.amount_pair (A := A) (C' := C')
    (fun _ x => S.read x) (fun _ y => S.read y)
    ⟨P.k.term, _, S.read_const (Classical.ofNonempty)⟩
    ⟨P.k.term, _, S.read_const (Classical.ofNonempty)⟩
    (fun _ _ _ _ hx => hx.pull _) (fun _ _ _ _ hy => hy.pull _)
  refine Eq.trans ?_ h
  apply le_antisymm
  · exact S.info_le q fun _ _ hx => q.price_le_amount ⟨hx.map _, hx.map _⟩
  · exact q.amount_le fun _ _ hx => S.price_le_info q (hx.1.pair hx.2)

theorem info_pow (A : Type*) [Finite A] [Nonempty A] (n : ℕ) :
    S.info q (Fin n → A) = (n : ℝ≥0∞) * S.info q A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S.info_card q (C' := (Fin n → A) × A) (by simp [Nat.card_fun, pow_succ]),
      S.info_prod q, ih, Nat.cast_succ, add_mul, one_mul]

variable {S q}

private theorem squeeze_pow (a b c : ℝ)
    (h : ∀ n : ℕ, ∃ d : ℝ, d ≤ n * a ∧ n * a ≤ d + c ∧ d ≤ n * b ∧ n * b ≤ d + c) :
    a = b := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (c / |a - b|)
  have hn' := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp hn
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, mul_sub] at hn'
  obtain ⟨d, ha, ha', hb, hb'⟩ := h n
  exact hn'.not_ge (abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (ha'.trans (add_le_add hb le_rfl)),
     sub_le_iff_le_add'.mpr (hb'.trans (add_le_add ha le_rfl))⟩)

theorem Width.info_eq {r : ℝ} (h : S.Width q r) (A : Type*) [Finite A] [Nonempty A] :
    S.info q A = ENNReal.ofReal (r * Real.log (Nat.card A)) := by
  have hj (n : ℕ) : ∃ j : ℕ,
      2 ^ j ≤ Nat.card A ^ n ∧ Nat.card A ^ n < 2 ^ (j+1) :=
    exists_nat_pow_near (one_le_pow₀ Nat.card_pos) (by decide)
  have up (n j : ℕ) (hc : Nat.card A ^ n ≤ 2 ^ j) :
      (n : ℝ≥0∞) * S.info q A ≤ (j : ℝ≥0∞) * ENNReal.ofReal (r * Real.log 2) := by
    rw [← h.bool, ← S.info_pow q, ← S.info_pow q]
    exact S.info_card_le q (by simpa [Nat.card_fun, Nat.card_eq_fintype_card])
  have hne : S.info q A ≠ ⊤ := by
    obtain ⟨j, _, hj⟩ := hj 1
    have hb := up 1 _ hj.le
    rw [Nat.cast_one, one_mul] at hb
    exact (hb.trans_lt (ENNReal.mul_ne_top (by simp) (by simp)).lt_top).ne
  suffices e : (S.info q A).toReal = r * Real.log (Nat.card A) by
    rw [← e, ENNReal.ofReal_toReal hne]
  apply squeeze_pow _ _ (r * Real.log 2)
  intro n
  obtain ⟨j, hjl, hju⟩ := hj n
  have lo : (j : ℝ≥0∞) * ENNReal.ofReal (r * Real.log 2) ≤ n * S.info q A := by
    rw [← h.bool, ← S.info_pow q, ← S.info_pow q]
    exact S.info_card_le q (by simpa [Nat.card_fun, Nat.card_eq_fintype_card])
  have hr : 0 ≤ r * Real.log 2 := mul_nonneg h.nonneg (Real.log_nonneg (by norm_num))
  refine ⟨j * (r * Real.log 2), ?_, ?_, ?_, ?_⟩
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hr] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hne) lo
  · have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (up n _ hju.le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hr, Nat.cast_succ, add_mul, one_mul] at hb
    exact hb
  · rw [mul_left_comm _ r, mul_left_comm (n : ℝ) r]
    apply mul_le_mul_of_nonneg_left _ h.nonneg
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hjl)
  · rw [← add_one_mul, ← Nat.cast_succ, mul_left_comm _ r, mul_left_comm _ r (Real.log 2)]
    apply mul_le_mul_of_nonneg_left _ h.nonneg
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _) (by exact_mod_cast hju.le)

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
