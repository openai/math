module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Packets
public import OAI.NumberTheory.HeckeWeil.Prism.MaskAPI
public import OAI.NumberTheory.HeckeWeil.Prism.Mask.Basic

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T

variable {R : Type}
variable (v : Studio R)

open Bell MvPolynomial

/-- Tap endpoint. -/
def pair (x : Setting) (i : Bool) : Pair Site := ⟨v.posn x i, v.strike i⟩

/-- Envelope of taps. -/
def chart (x : Setting) := (v.pair x false).pl ⊔ (v.pair x true).pl

/-- Root at hub. -/
def base (J t : ℝ) : Pair Site := ⟨hub J, -t⟩

/-- Tape price formula. -/
def amount (x : Setting) (J t : ℝ) := Nat.card R * excess (v.chart x) (base J t).pl

/-- Root intercept high enough. -/
def ready (t : ℝ) := ∀ i, v.strike i < -t

variable (x : Setting)

/-- Two-tap bank. -/
def cache : Bank Site :=
  (Bank.nil.cons (.tap (v.pair x false))).cons (.tap (v.pair x true))

lemma cache_good : (v.cache x).Good := by
  rw [cache, Bank.good_cons, Bank.good_cons]
  exact ⟨Mask.good_tap _, Mask.good_tap _, fun i => Fin.elim0 i⟩

lemma cache_low {t} (h : v.ready t) : (v.cache x).Below (-t) := by
  rw [cache, Bank.below_cons, Bank.below_cons]; exact ⟨h true, h false, fun i => Fin.elim0 i⟩

lemma cache_excess (f) : excess ((v.cache x).raise f) f = excess (v.chart x) f := by
  rw [cache, Bank.raise_cons, Bank.raise_cons, Bank.raise_nil, sup_assoc,
    Mask.profile_tap, Mask.profile_tap]
  simp [chart, excess, posPart, ← max_sub_sub_right, max_comm]

variable [Fintype R]

variable (K : Type) [Field K]

/-- All variable taps. -/
@[reducible] def rack : Feat (MvPolynomial R K) :=
  Feature.prod fun i => Feature.prod fun z => tapFeat (X z) (v.pair x i)

lemma rack_coeff (n : Notes R) (d : R → ℕ) :
    ((v.rack x K).val n).coeff (Finsupp.equivFunOnFinite.symm d) =
      if row n = d then 1 else 0 := by
  classical
  have e : (v.rack x K).val n =
      monomial (Finsupp.equivFunOnFinite.symm (row n)) 1 := by
    change ∏ i, ∏ z : R, (X z : MvPolynomial R K) ^ n i z = _
    rw [Finset.prod_comm, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [row, pow_add]
  rw [e, coeff_monomial]
  simp

variable {K} {T : Tariff K} [Quiet T] [SaleAPI] [MaskAPI] (P : Price Site T)

lemma rack_bell : bell P (v.rack x K) = ∏ z : R, (v.cache x).packet P (X z) := by
  rw [cache]
  simp_rw [Bank.packet_cons, Bank.packet_nil, MaskRules.packet_tap, one_mul]
  simp_rw [rack, bell_prod]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm]; rfl

omit [MaskAPI] in
lemma tape_bell (J t : ℝ) :
    bell P (v.tape K x J t) =
    via (roots K K (fun _ : R => base J t)) (bell P (v.rack x K)) := by
  rw [via_bell]
  refine eq_match id (fun n : Notes R => (row n, n)) ⟨?_, fun n _ => ⟨n, rfl⟩, ?_, ?_, ?_⟩
  · intro a n m
    change ((a = hub J → row n = row m) ∧ (∀ i, a = v.posn x i → n i = m i)) ↔
      ((∀ z, a = hub J → row n z = row m z) ∧ (∀ i z, a = v.posn x i → n i z = m i z))
    simp only [funext_iff]
    exact and_congr forall_comm (forall_congr' fun _ => forall_comm)
  · rintro ⟨(d : R → ℕ), (n : Notes R)⟩ h
    change ((v.rack x K).val n).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 at h
    rw [rack_coeff] at h
    split at h
    · subst d; exact ⟨n, rfl⟩
    · contradiction
  · intro n
    change (1 : K) = ((v.rack x K).val n).coeff (Finsupp.equivFunOnFinite.symm (row n))
    rw [rack_coeff, ite_eq_left rfl]
  · intro n _
    change load n * t + v.charge n = ∑ z, row n z * (- -t) + ∑ i, ∑ z, n i z * v.strike i
    rw [← deg_row]
    simp [deg, charge, Finset.sum_mul]

lemma tape_price (J) {t} (ht : v.ready t) :
    sale P (v.tape K x J t) = (v.amount x J t : ℝ) := by
  rw [← price_bell, tape_bell, rack_bell,
    MaskRules.via_roots _ (fun _ => v.cache_good x) (fun _ => v.cache_low x ht), price_cash]
  simp [cache_excess, amount, Nat.card_eq_fintype_card]

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
