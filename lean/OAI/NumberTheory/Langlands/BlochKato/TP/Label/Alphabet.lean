module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Change of alphabet

For a sensor A and noise Q, the `toll` of an alphabet α is the cost of
forcing an A-label to be a Q-label. toll is monotone for cardinality
and additive in products, so proportional to the log of cardinality.
For group alphabets, this computes the length of the corresponding sensor
part. For the binary alphabet, it can be calculated by measuring a
single idempotent.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Label

variable (E : Point) {R : Type} [CommRing R] [Module E.R R] [Stage E R]

section
omit [Module E.R R] [Stage E R]

/-- Labels through a subring. -/
def words (A : Subring R) (α : Type) : Set (Label R α) := {x | Meas A x}

private theorem nonempty (A : Subring R) (α : Type) [Nonempty α] : (words A α).Nonempty :=
  ⟨_,meas_const A (Classical.ofNonempty : α)⟩

private theorem pair_iff {A : Subring R} {α β : Type} (x : Label R α) (y : Label R β) :
    Meas A (map₂ Prod.mk x y) ↔ Meas A x ∧ Meas A y :=
  ⟨fun h => ⟨h.map Prod.fst,h.map Prod.snd⟩, fun h => h.1.pair h.2⟩
end

theorem words_stable {A : Subring R} (ha : E.Stable (A : Set R)) (α : Type) :
    letI := action E R α
    E.Stable (words A α) :=
  fun m _ hx => Meas.act E hx ha m

/-- Cost of imposing quiet on sensor labels. -/
def toll (Q A : Subring R) (α : Type) : ℝ≥0∞ :=
  letI := action E R α
  E.h (words A α) (words Q α)

theorem toll_le {Q A : Subring R} {α : Type} {c : ℝ≥0∞} :
    toll E Q A α ≤ c ↔
      ∀ x : Label R α, Meas A x → E.cost {m | Meas Q (act E m x)} ≤ c :=
  letI := action E R α
  E.h_le (A := words A α) (B := words Q α)

theorem toll_prod (Q : Subring R) {A : Subring R} (ha : E.Stable (A : Set R))
    (α β : Type) [Nonempty α] [Nonempty β] :
    toll E Q A (α × β) = toll E Q A α + toll E Q A β := by
  let := action E R α
  let := action E R β
  let := action E R (α × β)
  let f (z : Label R α × Label R β) := map₂ Prod.mk z.1 z.2
  have hi : f '' (words A α ×ˢ words A β) = words A (α × β) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (pair_iff ..).mpr hz
    · intro hx
      exact ⟨(x.map Prod.fst, x.map Prod.snd), (pair_iff ..).mp hx, rfl⟩
  have hp : f ⁻¹' words Q (α × β) = words Q α ×ˢ words Q β :=
    Set.ext fun _ => pair_iff ..
  have he : E.Equivar f := fun _ _ => rfl
  rw [toll, ← hi, ← he.h_preimage, hp]
  exact (words_stable E ha α).h_prod (words_stable E ha β) (nonempty ..) (nonempty ..) _ _

variable (Q A : Subring R)

theorem toll_mono {α β : Type} [Nonempty α] {f : α → β} (hf : Function.Injective f) :
    toll E Q A α ≤ toll E Q A β := by
  refine (toll_le E).mpr fun x hx => ?_
  simpa only [act_map,meas_map_iff hf] using
    (toll_le (Q := Q) E).mp le_rfl _ (hx.map f)

theorem toll_card {α β : Type} [Finite α] [Finite β] [Nonempty α] (h : Nat.card α ≤ Nat.card β) :
    toll E Q A α ≤ toll E Q A β := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact toll_mono E Q A f.injective

theorem toll_unit : toll E Q A Unit = 0 := by
  refine bot_unique ((toll_le E).mpr fun x _ => ?_)
  have hm (y : Label R Unit) : Meas Q y := by
    have : y = const R () := LocallyConstant.ext fun _ => rfl
    exact this.symm ▸ meas_const Q ()
  simp [hm,E.valid.univ]

theorem toll_group [Color.Safe E Q] (G : Type) [AddCommGroup G] :
    toll E Q A G = E.h (Color.part Q A G) ({0} : Set (Color Q G)) := by
  let := action E R G
  have hp : Color.of Q ⁻¹' {0} = words Q G := Set.ext fun _ => Color.of_eq_zero
  rw [toll, ← hp, (Color.equivar_of E).h_preimage]
  have hi : Color.of Q '' words A G = Color.part Q A G :=
    Set.ext fun _ => Color.mem_part.symm
  rw [hi]

section
omit [Module E.R R] [Stage E R]

theorem bool_cell_false (x : Label R Bool) : cell x false = 1 - cell x true := by
  classical
  apply germ_ext
  intro p
  rw [germ_cell, map_sub, map_one, germ_cell]
  cases (x p) <;> simp

theorem bool_meas (x : Label R Bool) : Meas Q x ↔ cell x true ∈ Q := by
  refine ⟨fun h => h true, fun h => ?_⟩
  rintro (_|_)
  · rw [bool_cell_false]
    exact Q.sub_mem Q.one_mem h
  · exact h

theorem exists_bool {e : R} (he : IsIdempotentElem e) :
    ∃ x : Label R Bool, cell x true = e := by
  let f : Bool → R | false => 1-e | true => e
  obtain ⟨x,hx⟩ := exists_cell_eq f (s := {false,true}) (by simp [f]) (by
    rintro (_|_) (_|_) h <;> try contradiction
    · change (1-e) * e = 0
      rw [sub_mul, one_mul, he.eq, sub_self]
    · change e * (1-e) = 0
      rw [mul_sub, mul_one, he.eq, sub_self])
  exact ⟨x,hx true⟩

end

theorem toll_bool :
    toll E Q A Bool = E.h {e | e ∈ A ∧ IsIdempotentElem e} (Q : Set R) := by
  let := action E R Bool
  let f (x : Label R Bool) := cell x true
  have hi : f '' words A Bool = {e | e ∈ A ∧ IsIdempotentElem e} := by
    ext e
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx true, cell_idem x true⟩
    · rintro ⟨ha,he⟩
      obtain ⟨x,rfl⟩ := exists_bool he
      exact ⟨x,(bool_meas ..).mpr ha,rfl⟩
  have hp : f ⁻¹' (Q : Set R) = words Q Bool := Set.ext fun _ => (bool_meas ..).symm
  have he : E.Equivar f := fun _ _ => cell_act ..
  rw [toll, ← hp, he.h_preimage, hi]

variable {A} (ha : E.Stable (A : Set R))
include ha

private theorem pow_aux (α : Type) [Finite α] [Nonempty α] (n : ℕ) :
    ∃ (P : Type), Finite P ∧ Nonempty P ∧ Nat.card P = Nat.card α ^ n ∧
      toll E Q A P = n * toll E Q A α := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, inferInstance, by rw [Nat.card_unique,pow_zero],
      by rw [toll_unit,Nat.cast_zero,zero_mul]⟩
  | succ n ih =>
    obtain ⟨P,_,_,hc,ht⟩ := ih
    exact ⟨P × α, inferInstance, inferInstance, by rw [Nat.card_prod,hc,pow_succ],
      by rw [toll_prod E Q ha,ht,Nat.cast_succ,add_mul,one_mul]⟩

omit ha in
/-- Change-of-alphabet ratio, relative to one bit. -/
def factor (α : Type) : ℝ := Real.log (Nat.card α) / Real.log 2

omit ha in
theorem factor_nonneg (α : Type) [Finite α] [Nonempty α] : 0 ≤ factor α :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := α))))
    (Real.log_pos (by norm_num)).le

omit ha in
theorem factor_bool : factor Bool = 1 := by
  simp only [factor, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  exact div_self (Real.log_pos (by norm_num)).ne'

private theorem power_le {α β : Type} [Finite α] [Finite β] [Nonempty α] [Nonempty β]
    {n m : ℕ} (h : n * factor α ≤ m * factor β) :
    n * toll E Q A α ≤ m * toll E Q A β := by
  obtain ⟨P,_,_,hp,ht⟩ := pow_aux E Q ha α n
  obtain ⟨L,_,_,hl,hu⟩ := pow_aux E Q ha β m
  rw [← ht, ← hu]
  apply toll_card
  refine Nat.cast_le (α := ℝ) |>.mp ?_
  rw [← Real.log_le_log_iff (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos),
      hp,hl,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  apply (div_le_div_iff_of_pos_right (Real.log_pos (show (1:ℝ) < 2 by norm_num))).mp
  rw [mul_div_assoc, mul_div_assoc]
  exact h

omit ha in
private theorem squeeze {a b r : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h₁ : ∀ n m : ℕ, n * r ≤ m → n * a ≤ m * b)
    (h₂ : ∀ n m : ℕ, (m : ℝ) ≤ n * r → m * b ≤ n * a) : a = r*b := by
  by_contra hne
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n,hn⟩ := exists_nat_gt (b / |a - r*b|)
  rw [div_lt_iff₀ hd] at hn
  apply hn.not_ge
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_le]
  let m := ⌊n * r⌋₊
  have hl : (m:ℝ) ≤ n * r := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)
  have hu : n * r ≤ m + 1 := (Nat.lt_floor_add_one _).le
  constructor
  · linarith only [h₂ n m hl, mul_le_mul_of_nonneg_right hu hb]
  · have := h₁ n (m+1) (by rwa [Nat.cast_add,Nat.cast_one])
    rw [Nat.cast_add,Nat.cast_one] at this
    linarith only [this,mul_le_mul_of_nonneg_right hl hb]

theorem toll_finite (hb : toll E Q A Bool ≠ ⊤) (α : Type) [Finite α] [Nonempty α] :
    toll E Q A α ≠ ⊤ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (factor α)
  have := power_le E Q ha (α := α) (β := Bool) (n := 1) (m := m)
    (by simpa [factor_bool] using hm.le)
  rw [Nat.cast_one,one_mul] at this
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hb) this

theorem toll_toReal (hb : toll E Q A Bool ≠ ⊤) (α : Type) [Finite α] [Nonempty α] :
    (toll E Q A α).toReal = factor α * (toll E Q A Bool).toReal := by
  apply squeeze (factor_nonneg _) ENNReal.toReal_nonneg
  · intro n m h
    have := power_le E Q ha (α := α) (β := Bool) (n := n) (m := m)
      (by rwa [factor_bool,mul_one])
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hb) this
  · intro n m h
    have := power_le E Q ha (α := Bool) (β := α) (n := m) (m := n)
      (by rwa [factor_bool,mul_one])
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (toll_finite E Q ha hb α)) this

theorem toll_eq (hb : toll E Q A Bool ≠ ⊤) (α : Type) [Finite α] [Nonempty α] :
    toll E Q A α = ENNReal.ofReal (factor α) * toll E Q A Bool := by
  rw [← ENNReal.ofReal_toReal (toll_finite E Q ha hb α), toll_toReal E Q ha hb α,
      ENNReal.ofReal_mul (factor_nonneg _), ENNReal.ofReal_toReal hb]

end OAI.NumberTheory.Langlands.BlochKato.TP.Label
