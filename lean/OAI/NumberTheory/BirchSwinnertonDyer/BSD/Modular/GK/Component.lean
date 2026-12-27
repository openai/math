module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Counting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Kum
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.NormalizedTrace

/-!
# Kummer independence and the component count

We combine the row count with elementary Kummer algebra to bound
the number of classes from which rows can be constructed. We will
need finitely many evaluations into a field (here the Laurent field
via q-expansion) that are jointly injective on the source ring, the
latter a finite product of fields in the application. The component
for one such evaluation means simply its image field.

It's important that the count bounds the *number* of Kummer
classes, not only their dimension. Two basic effects are that
different classes in the component lead to independent roots,
and a class is trivial if trivial in each component.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Auto GF Geo Common Real Filter
open scoped LaurentSeries MatrixGroups

/-! ### Independence of radicals -/

section

variable {p : Nat.Primes} {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]

open Polynomial


private lemma radical_trace [Algebra.IsIntegral k L]
    {x : Kum p k} {a : k} (ha : x.Rep a) (hx : x ≠ 0)
    {t : L} (ht : t ^ p.val = algebraMap k L a) :
    Algebra.normalizedTrace k L t = 0 := by
  have h := X_pow_sub_C_irreducible_of_prime p.prop
    (fun b hb => hx (ha.zero_iff.mpr ⟨b, hb⟩))
  have e : X ^ p.val - C a = minpoly k t :=
    minpoly.eq_of_irreducible_of_monic h (by simp [ht]) (monic_X_pow_sub_C _ p.prop.ne_zero)
  rw [Algebra.normalizedTrace_minpoly, ← e, nextCoeff, natDegree_X_pow_sub_C]
  have := p.prop.two_le
  simp [coeff_X_pow, coeff_C, show p.val ≠ 0 by omega,
    show p.val-1 ≠ p.val by omega, show p.val-1 ≠ 0 by omega]

private lemma trace_one [Algebra.IsIntegral k L] :
    Algebra.normalizedTrace k L 1 = 1 := by
  rw [← map_one (algebraMap k L), Algebra.normalizedTrace_algebraMap_apply_eq_self]

variable {ι : Type*} [Fintype ι]

private lemma independence_aux [Algebra.IsIntegral k L] {x : ι → Kum p k}
    (hx : Function.Injective x) (a : ι → k) (ha : ∀ i, (x i).Rep (a i))
    (t : ι → L) (ht : ∀ i, (t i)^p.val = algebraMap k L (a i))
    (c : ι → k) (hc : ∑ i, c i • t i = 0) (i : ι) : c i = 0 := by
  have tn : t i ≠ 0 := by
    intro he
    exact (ha i).ne ((injective_iff_map_eq_zero _).mp (algebraMap k L).injective _
      (by rw [← ht, he, zero_pow p.prop.ne_zero]))
  have zero : Algebra.normalizedTrace k L ((∑ j, c j • t j) * (t i)⁻¹) = 0 := by
    rw [hc, zero_mul, map_zero]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul] at zero
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), mul_inv_cancel₀ tn,
    trace_one, smul_eq_mul, mul_one] at zero
  · exact zero
  · intro j _ h
    rw [← div_eq_mul_inv, radical_trace ((ha j).sub (ha i)) (sub_ne_zero.mpr (hx.ne h))
         (by rw [div_pow, ht, ht, map_div₀]), smul_zero]

/-- Distinct classes, independent radicals over the field of definition. -/
lemma independence {x : ι → Kum p k}
    (hx : Function.Injective x) (a : ι → k) (ha : ∀ i, (x i).Rep (a i))
    (t : ι → L) (ht : ∀ i, (t i)^p.val = algebraMap k L (a i))
    (c : ι → k) (hc : ∑ i, c i • t i = 0) (i : ι) : c i = 0 := by
  have mem (j) : t j ∈ algebraicClosure k L :=
    mem_algebraicClosure_iff.mpr
      ⟨_, (monic_X_pow_sub_C (a j) p.prop.ne_zero).ne_zero, by simp [ht]⟩
  refine independence_aux hx a ha (fun j => (⟨t j, mem j⟩ : algebraicClosure k L))
    (fun j => Subtype.ext (ht j)) c ?_ i
  apply (algebraicClosure k L).val.injective
  rw [map_sum, map_zero]
  exact hc

end

variable {A : Type} [CommRing A] {p : Nat.Primes}

/-! ### Fields of values -/

private def rangeField (f : A →+* ℂ⸨X⸩) (reg : ∀ x : A, ∃ y, x*y*x = x) :
    Subfield ℂ⸨X⸩ where
  toSubring := f.range
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := reg x
    by_cases h : f x = 0
    · exact ⟨0, by simp [h]⟩
    have h1 : f x * f y = 1 := mul_right_cancel₀ h (by rw [← map_mul, ← map_mul, hy, one_mul])
    exact ⟨y, (inv_eq_of_mul_eq_one_right h1).symm⟩

private def project (f : A →+* ℂ⸨X⸩) (reg : ∀ x : A, ∃ y, x*y*x = x) :
    A →+* rangeField f reg :=
  f.codRestrict _ (fun x => ⟨x, rfl⟩)

variable {T : Type}

private lemma splice [Finite T] (f : T → A →+* ℂ⸨X⸩)
    (reg : ∀ x : A, ∃ y, x*y*x = x)
    (inj : ∀ x y, (∀ t, f t x = f t y) → x = y)
    (x y : Kum p A)
    (h : ∀ t, Kum.map (project (f t) reg) x = Kum.map (project (f t) reg) y) :
    x = y := by
  classical
  obtain ⟨a, ha⟩ := (x-y).rep_exists
  have loc (t : T) : ∃ b, f t b ^ p.val = f t a := by
    have hz := (ha.map (project (f t) reg)).zero_iff.mp (by rw [map_sub, h, sub_self])
    obtain ⟨b, hb⟩ := hz
    obtain ⟨c, hc⟩ := b.property
    exact ⟨c, by rw [hc]; exact congrArg Subtype.val hb⟩
  have solve (s : Finset T) : ∃ b, ∀ t ∈ s, f t b ^ p.val = f t a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert t s _ ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := loc t
      let e := b^p.val-a
      obtain ⟨w, hw⟩ := reg e
      refine ⟨b + (c-b)*(e*w), fun i hi => ?_⟩
      have eq : f i e = f i b ^ p.val - f i a := by simp [e]
      rw [map_add, map_mul, map_sub]
      by_cases h : f i e = 0
      · rw [map_mul, h, zero_mul, mul_zero, add_zero]
        exact sub_eq_zero.mp (eq.symm.trans h)
      rcases Finset.mem_insert.mp hi with rfl|hi
      · have he : f i (e*w) = 1 := mul_right_cancel₀ h (by rw [← map_mul, hw, one_mul])
        rw [he, mul_one, add_sub_cancel, hc]
      · exact (h (by rw [eq, hb i hi, sub_self])).elim
  let := Fintype.ofFinite T
  obtain ⟨b, hb⟩ := solve Finset.univ
  rw [← sub_eq_zero, ha.zero_iff]
  exact ⟨b, inj _ _ (fun t => by rw [map_pow, hb t (Finset.mem_univ t)])⟩

/-! ### Rows -/

variable {S : Scope} {M N : ℕ} [NeZero M]

def basisRow (M : ℕ) [NeZero M] {k : ℕ} (b : Fin k) :=
  (dilate M deltaQ) ^ (2*k-b.val) * (dilate M e4q) ^ (3*b.val)

def jSeries (M : ℕ) [NeZero M] := dilate M (F.qexp 1 F.j)

lemma good_j (M : ℕ) [NeZero M] : Good (jSeries M) (-(M:ℤ)) := by
  simpa [jSeries] using F.good_j.dilate M

lemma good_basisRow (M : ℕ) [NeZero M] {k : ℕ} (b : Fin k) :
    Good (basisRow M b) (((2*k-b.val : ℕ):ℤ) * M) := by
  simpa only [basisRow, mul_one, mul_zero, add_zero] using
    ((good_delta.dilate M).pow (2*k-b.val)).mul ((good_e4.dilate M).pow (3*b.val))

private lemma basisRow_formula {k : ℕ} (b : Fin k) :
    basisRow M b = jSeries M ^ b.val * (dilate M deltaQ) ^ (2*k) := by
  have eq : F.j.mer.HasQ 1 (e4q ^ 3 / deltaQ) := by
    rw [F.mer_j]; exact (q_e4.pow _).div q_delta
  have d := (good_delta.dilate M).ne
  rw [basisRow, jSeries, F.qexp_eq eq, map_div₀, map_pow,
      div_pow, pow_mul, pow_sub₀ _ d (by omega)]
  ring

private lemma j_free (M : ℕ) [NeZero M] (k : ℕ) :
    Free (fun b : Fin k => jSeries M ^ b.val) := by
  intro c h b
  induction b using (wellFounded_gt (α:=Fin k)).induction with
  | h b ih =>
    have d := congrArg (fun t : ℂ⸨X⸩ => t.coeff ((b.val:ℤ) * -M)) h
    simp only [← zsmul_eq_mul, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      HahnSeries.coeff_zero] at d
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
        ((good_j M).pow b.val).coeff] at d
    · simpa using d
    · intro b' _ ne
      rcases ne.lt_or_gt with lt|gt
      · rw [((good_j M).pow b'.val).zero, smul_zero]
        exact mul_lt_mul_of_neg_right (by exact_mod_cast Fin.mk_lt_mk.mp lt)
          (neg_neg_of_pos (by exact_mod_cast NeZero.pos M))
      · rw [ih b' gt, zero_smul]

private lemma row_independence {ι : Type} [Fintype ι] (K : Subfield ℂ⸨X⸩)
    (hj : jSeries M ∈ K) (x : ι → Kum p K) (hx : Function.Injective x)
    (t : ι → ℂ⸨X⸩) (ht : ∀ i, ∃ a, (x i).Rep a ∧ t i ^ p.val = (a:ℂ⸨X⸩))
    (k : ℕ) :
    Free (fun w : ι × Fin k => t w.1 * basisRow M w.2) := by
  rintro c h ⟨i, b⟩
  choose a ha ht using ht
  let j : K := ⟨_, hj⟩
  let g (i : ι) : K := ∑ b, c (i, b) * j ^ b.val
  have gval (i : ι) :
      K.subtype (g i) = ∑ b, c (i, b) * (jSeries M) ^ b.val := by
    simp only [g, map_sum, map_mul, map_intCast, map_pow]
    rfl
  have rel : ∑ i, g i • t i = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero (2*k) (good_delta.dilate M).ne)
    rw [zero_mul, ← h, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change K.subtype (g i) * _ * _ = _
    rw [gval, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [basisRow_formula]
    ring
  have : CharZero ℂ⸨X⸩ := charZero_of_injective_ringHom (algebraMap ℂ ℂ⸨X⸩).injective
  have zero := independence hx a ha t ht g rel i
  apply j_free M k (fun b => c (i, b)) _ b
  rw [← gval, zero, map_zero]

/-- A radical giving sufficiently small rows. Archimedean bounds may
depend arbitrarily on the radical and on the level, since the high-weight
rows can absorb this. -/
structure Root (S : Scope) (p : Nat.Primes) (M N : ℕ) [NeZero M]
    (t : ℂ⸨X⸩) : Prop where
  fixed : ∀ σ ∈ S.grp, coeffMap σ t = t
  seen (σ : CA) : ∃ B, Seen M N 0 (coeffMap σ t) (exp B)
  small : ∀ᶠ k in atTop, ∀ b : Fin k, Small S p N (t * basisRow M b)

private def rowsBound (S : Scope) (p : Nat.Primes) (M N : ℕ) [NeZero M] :=
  ∀ {t : ℂ⸨X⸩}, Root S p M N t → ∀ᶠ k in atTop, ∀ (b : Fin k) (σ : CA),
    Seen M N (24*k) (coeffMap σ (t * basisRow M b)) (exp (10*k*scale N))

private lemma rows_bound (S : Scope) (p : Nat.Primes) (M : ℕ) [NeZero M] :
    ∀ᶠ N in atTop, rowsBound S p M N := by
  filter_upwards [seen_e4 M, seen_delta M, scale_real.eventually
    (eventually_ge_atTop 1)] with N e d hn
  intro t ht
  have ev : ∀ᶠ k : ℕ in atTop, ∀ i : S.Index,
      Seen M N 0 (coeffMap i.out t) (exp k) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨B, h⟩ := ht.seen i.out
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).mono
      fun k hk => h.mono (exp_le_exp.mpr hk)
  filter_upwards [ev] with k hk b σ
  rw [map_mul, (good_basisRow M b).fixed]
  obtain ⟨i, τ, hτ, rfl⟩ := S.mod σ
  have eq : coeffMap (i.out*τ) t = coeffMap i.out (coeffMap τ t) := by
    ext; simp [coeffMap_coeff]
  rw [eq, ht.fixed τ hτ, show 24*k = 0 + (12*(2*k-b.val) + 4*(3*b.val)) by omega]
  refine ((hk i).mul ((d.pow _).mul (e.pow _))).mono ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  have bp : (b.val:ℝ) ≤ k := by exact_mod_cast b.isLt.le
  rw [Nat.cast_sub (by omega : b.val ≤ 2*k)]
  push_cast
  change (1:ℝ) ≤ scale N at hn
  nlinarith

/-- Component count. The "for large N" depends only on S, p, M.
No restriction on the number of components or on the ring itself
beyond the regularity and joint evaluation hypotheses. -/
lemma component_bound (S : Scope) (p : Nat.Primes) (M : ℕ) [NeZero M] :
    ∀ᶠ N in atTop,
    ∀ (A : Type) [CommRing A] (Y : Type) [Finite Y] (x : Y → Kum p A)
        (T : Type) [Finite T] (f : T → A →+* ℂ⸨X⸩),
      Function.Injective x →
      (∀ a : A, ∃ b, a*b*a = a) →
      (∀ a b, (∀ t, f t a = f t b) → a = b) →
      (∀ t, ∃ a, f t a = jSeries M) →
      (∀ y t, ∃ a, (x y).Rep a ∧ ∃ h, h^p.val = f t a ∧ Root S p M N h) →
      Nat.card Y ≤ scale N ^ (7 * Nat.card T) := by
  filter_upwards [rank_bound S p M (NeZero.pos M), rows_bound S p M] with N rank rows
  intro A _ Y _ x T _ f hx reg inj j roots
  let proj (t : T) := project (f t) reg
  let tag (t : T) (y : Y) := Kum.map (proj t) (x y)
  have bound (t : T) : Nat.card (Set.range (tag t)) ≤ scale N ^ 7 := by
    let R := Set.range (tag t)
    have aux (i : R) :
        ∃ h, Root S p M N h ∧ ∃ a, i.val.Rep a ∧ h^p.val = (a:ℂ⸨X⸩) := by
      obtain ⟨y, hy⟩ := i.property
      obtain ⟨a, ha, h, e, r⟩ := roots y t
      rw [← hy]
      exact ⟨h, r, _, ha.map (proj t), e⟩
    choose h r e using aux
    let := Fintype.ofFinite R
    refine rank R (Eventually.frequently ?_)
    filter_upwards [eventually_all.mpr (fun i => (r i).small),
      eventually_all.mpr (fun i => rows (r i))] with k ks kv
    exact ⟨_, row_independence (rangeField _ _) (j t) Subtype.val Subtype.val_injective
      h e k, fun w => ks _ _, fun w => kv _ _⟩
  have embed : Function.Injective (fun y t => (⟨tag t y, y, rfl⟩ : Set.range (tag t))) :=
    fun y z h => hx (splice f reg inj _ _ fun t => congrArg Subtype.val (congrFun h t))
  refine (Nat.card_le_card_of_injective _ embed).trans ?_
  let := Fintype.ofFinite T
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun t _ => bound t)

/-- Rows clear any poles for large weights. -/
lemma row_nonneg (M : ℕ) [NeZero M] (t : ℂ⸨X⸩) :
    ∀ᶠ k in atTop, ∀ b : Fin k, 0 ≤ (t * basisRow M b).orderTop := by
  by_cases z : t = 0
  · simp [z]
  filter_upwards [eventually_ge_atTop t.order.natAbs] with k hk b
  rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero z,
    (good_basisRow M b).orderTop, ← WithTop.coe_add, WithTop.coe_nonneg]
  have le : (k : ℤ) ≤ ((2*k - b.val : ℕ):ℤ)*M :=
    (show (k:ℤ) ≤ ↑(2*k-b.val : ℕ) by omega).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast NeZero.pos M))
  omega

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
