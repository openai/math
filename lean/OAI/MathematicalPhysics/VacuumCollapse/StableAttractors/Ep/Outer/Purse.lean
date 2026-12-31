module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Purse sizes

For budgeting, especially in Outer.Slice. Principal budgets allow
subpower factors relative to a given cost. It is convenient to use
*initial-segment* budgets so that we can also say "moderate",
"negligible", "within a moderate loss from x", etc. We have:

* multiplication (including on nonprincipal budgets);
* estimates uniformized over internal sets;
* some principles for smallness and rescaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance
open Set

/-- A proper nonempty initial segment for subpower domination. -/
structure Purse where
  covers : ℋ ℝ → Prop
  nil : covers 0
  down {x y : ℋ ℝ} : covers y → K.g.Dom x y → covers x
  proper : ∃ a : ℋ ℝ, ¬ covers a

/-- Principal budget. -/
def bid (x : ℋ ℝ) : Purse where
  covers y := K.g.Dom y x
  nil := .zero
  down h d := d.trans h
  proper := ⟨K.val * (|x| + 1), by dominance⟩

namespace Purse

variable {p q r : Purse} {a b c : ℋ ℝ}

instance : PartialOrder Purse where
  le p q := ∀ ⦃a : ℋ ℝ⦄, p.covers a → q.covers a
  le_refl _ _ := id
  le_trans _ _ _ h g _ ha := g (h ha)
  le_antisymm := by
    rintro ⟨p, _, _, _⟩ ⟨q, _, _, _⟩ h1 h2
    have : p = q := funext fun _ => propext ⟨fun hx => h1 hx, fun hx => h2 hx⟩
    subst q
    rfl

lemma bid_self : (bid a).covers a := Gauge.Dom.refl (G := K.g)

lemma bid_le : bid a ≤ p ↔ p.covers a :=
  ⟨fun h => h bid_self, fun h _ => p.down h⟩

namespace covers

lemma grow (ha : p.covers a) (h : p ≤ q) : q.covers a := h ha

lemma zero : p.covers 0 := p.nil

lemma trans (hb : p.covers b) (h : K.g.Dom a b) : p.covers a :=
  p.down hb h

lemma smaller (hb : p.covers b) (h : Ev (|a| ≤ |b|)) : p.covers a :=
  hb.trans (.of_le h)

lemma congr (ha : p.covers a) (h : Ev (a = b)) : p.covers b :=
  ha.trans (.congr .refl h)

lemma abs (ha : p.covers a) : p.covers |a| := ha.trans (.abs_left .refl)

lemma of_abs (ha : p.covers |a|) : p.covers a := ha.trans .self_norm

lemma const_mul (ha : p.covers a) (C : ℝ) : p.covers (C*a) :=
  ha.trans (.const_mul .refl C)

lemma less (hb : p.covers b) (h : Ev (0 ≤ a ∧ a ≤ b)) : p.covers a :=
  hb.smaller <| h.mono fun h => by
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_abs_self _)

lemma cost {C : ℝ} (hb : p.covers b) (h : Ev (0 ≤ a ∧ a ≤ C*b)) : p.covers a :=
  (hb.const_mul C).less h

lemma add (ha : p.covers a) (hb : p.covers b) : p.covers (a+b) := by
  rcases Gauge.Dom.total (G := K.g) a b with h | h
  · exact hb.trans (h.add .refl)
  · exact ha.trans (.add .refl h)

lemma sum {ι : Type} (s : Finset ι) {f : ℋ (ι → ℝ)}
    (h : ∀ i ∈ s, p.covers (f i)) : p.covers (∑ i ∈ s, f i) := by
  simpa only [Finset.sum_apply] using
    Finset.sum_induction (fun i c => @f c i)
      (fun x => p.covers (fun [c : Cur] => x c)) (fun _ _ => add) zero h

lemma not_dom (ha : p.covers a) (hb : ¬ p.covers b) : ¬ K.g.Dom b a :=
  fun h => hb (ha.trans h)

end covers

lemma ne_of_not_covers (h : ¬ p.covers a) : Ev (a ≠ 0) :=
  Ev.not_iff.mpr fun e => h (p.nil.congr (e.mono Eq.symm))

/-! ## A bill for a whole family -/

/-- A single upper bound for an internal family, covered by any
budget that covers each member.

Take the supremum. Indeed if it were not covered, half its value
would not be covered either and would still be an upper bound. -/
lemma tally {I : Type} [Nonempty I] (S : ℋ (Set I)) (f : ℋ (I → ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ S) → p.covers (f i)) :
    ∃ r : ℋ ℝ, Ev (0 ≤ r ∧ ∀ i ∈ S, f i ≤ r) ∧
      ∀ q : Purse, (∀ i : ℋ I, Ev (i ∈ S) → q.covers (f i)) → q.covers r := by
  let V : ℋ (Set ℝ) := insert 0 (f '' S)
  have upper {q : Purse} {a : ℋ ℝ} (ha : ¬ q.covers a)
      (h : ∀ i : ℋ I, Ev (i ∈ S) → q.covers (f i)) :
      Ev (|a|/2 ∈ upperBounds V) := by
    have g : Ev (∀ i ∈ S, f i ≤ |a|/2) := by
      refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
      dominance only [(h i hi).not_dom ha]
    evt [g]
    rintro _ (rfl | ⟨i, hi, rfl⟩)
    · positivity
    · exact g _ hi
  obtain ⟨_, ha⟩ := p.proper
  let r : ℋ ℝ := sSup V
  have lub : Ev (IsLUB V r) := (upper ha h).mono fun g =>
    isLUB_csSup ⟨_, .inl rfl⟩ ⟨_, g⟩
  have n : Ev (0 ≤ r) := lub.mono fun g => g.1 (.inl rfl)
  refine ⟨r, n.and (lub.mono fun g _ hi => g.1 (.inr ⟨_, hi, rfl⟩)), fun q h => ?_⟩
  by_contra hn
  apply Ev.const_iff.mp
  evt [lub, n, ne_of_not_covers hn, upper hn h] with lub n ne g
  rw [abs_of_nonneg n] at g
  exact (half_lt_self (lt_of_le_of_ne n ne.symm)).not_ge (lub.2 g)

/-! ## Products -/

instance : One Purse where one := bid 1

lemma covers.one : (1 : Purse).covers 1 := bid_self

/-- Budget obtained by multiplying any two covered amounts
(and closing downwards). -/
def prod (p q : Purse) : Purse where
  covers x := ∃ a b : ℋ ℝ, p.covers a ∧ q.covers b ∧ K.g.Dom x (a*b)
  nil := ⟨_, _, p.nil, q.nil, .zero⟩
  down := fun ⟨_, _, ha, hb, h⟩ g => ⟨_, _, ha, hb, g.trans h⟩
  proper := by
    obtain ⟨x, hx⟩ := p.proper
    obtain ⟨y, hy⟩ := q.proper
    refine ⟨x*y, ?_⟩
    rintro ⟨_, _, ha, hb, h⟩
    dominance only [ha.not_dom hx, hb.not_dom hy, h]

instance : Mul Purse where mul := prod

lemma covers.mul (ha : p.covers a) (hb : q.covers b) : (p*q).covers (a*b) :=
  ⟨_, _, ha, hb, .refl⟩

lemma mul_le (h : ∀ {a b : ℋ ℝ}, p.covers a → q.covers b → r.covers (a*b)) :
    p*q ≤ r :=
  fun {_} ⟨_, _, ha, hb, g⟩ => (h ha hb).trans g

lemma bid_mul : bid a * bid b = bid (a*b) :=
  le_antisymm (mul_le fun ha hb => (Gauge.Dom.mul ha hb : K.g.Dom _ _))
    (bid_le.mpr (bid_self.mul bid_self))

lemma one_mul_aux (p : Purse) : (1 : Purse) * p = p :=
  le_antisymm
    (mul_le fun ha hb =>
      hb.trans ((Gauge.Dom.mul (G := K.g) ha .refl).congr_right (Ev.all (one_mul _))))
    (fun {_} ha => (covers.one.mul ha).congr (Ev.all (one_mul _)))

lemma comm_aux (p q : Purse) : p*q = q*p := by
  have h (p q : Purse) : p*q ≤ q*p :=
    mul_le fun ha hb => (hb.mul ha).congr (Ev.all (mul_comm ..))
  exact le_antisymm (h ..) (h ..)

instance : CommMonoid Purse where
  mul_comm := comm_aux
  one_mul := one_mul_aux
  mul_one p := (comm_aux p 1).trans (one_mul_aux _)
  mul_assoc p q r := by
    apply le_antisymm
    · apply mul_le
      rintro _ _ ⟨_, _, ha, hb, d⟩ hc
      exact (ha.mul (hb.mul hc)).trans ((d.mul .refl).congr_right (Ev.all (mul_assoc ..)))
    · apply mul_le
      rintro _ _ ha ⟨_, _, hb, hc, d⟩
      exact ((ha.mul hb).mul hc).trans ((Gauge.Dom.refl.mul d).congr_right
        (Ev.all (mul_assoc ..).symm))

instance : IsOrderedMonoid Purse where
  mul_le_mul_left _ _ h _ := mul_le fun ha hb => (h ha).mul hb

lemma covers.mul_le {x : ℋ ℝ} (h : (p * bid a).covers x) (hc : ¬ p.covers c) :
    Ev (|x| ≤ |c| * |a|) := by
  obtain ⟨_, v, hu, hv, hd⟩ := h
  change K.g.Dom v a at hv
  dominance only [hu.not_dom hc, hv, hd]

lemma bid_mono (h : K.g.Dom a b) : bid a ≤ bid b := bid_le.mpr h

lemma bid_congr (h : Ev (a = b)) : bid a = bid b :=
  le_antisymm (bid_mono (.congr_right .refl h)) (bid_mono (.congr .refl h))

lemma bid_cancel (ha : Ev (a ≠ 0)) : bid a⁻¹ * bid a = 1 :=
  bid_mul.trans (bid_congr (ha.mono fun h => inv_mul_cancel₀ h))

end Purse

/-! ## Budgeting by powers -/

def moderate : Purse where
  covers := K.Modt
  nil := ⟨0, .zero⟩
  down := fun ⟨_, h⟩ d => ⟨_, .of_dom (d.trans h.dom)⟩
  proper := by
    refine ⟨K.val ^ K.val, ?_⟩
    rintro ⟨b, h⟩
    apply Ev.const_iff.mp
    obtain ⟨c, hc⟩ := exists_gt b
    obtain ⟨d, hd⟩ := exists_gt c
    evt [h _ hc, K.large d] with h hd'
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos K.pos _).le] at h
    exact (Real.rpow_lt_rpow_of_exponent_lt K.one_lt (hd.trans_le hd')).not_ge h

def negligible : Purse where
  covers := K.Negl
  nil := .zero
  down h d := fun b => .of_dom (d.trans (h b).dom)
  proper := ⟨1, (K.const_mag one_ne_zero).lo.not_negl⟩

/-- Size x up to a moderate factor. -/
def soft (x : ℋ ℝ) : Purse := moderate * bid x

namespace Purse

variable {p q : Purse} {a b : ℋ ℝ}

lemma bid_le_moderate (ha : K.Modt a) : bid a ≤ moderate := bid_le.mpr ha

lemma one_le_moderate : 1 ≤ moderate := bid_le_moderate (K.const_bd 1).modt

lemma negligible_not_one : ¬ negligible.covers 1 := (K.const_mag one_ne_zero).lo.not_negl

lemma negligible_lt_one : negligible < 1 := by
  refine lt_of_le_not_ge (fun {x} hx => ?_) (fun g => negligible_not_one (g covers.one))
  exact (hx 0).dom.congr_right (Ev.all (Real.rpow_zero _))

lemma negligible_le : negligible ≤ moderate := negligible_lt_one.le.trans one_le_moderate

@[simp] lemma moderate_mul : moderate * moderate = moderate :=
  le_antisymm (mul_le fun ha hb => Scale.Modt.mul ha hb) <|
    (one_mul moderate).ge.trans (mul_le_mul_left one_le_moderate moderate)

@[simp] lemma negligible_mul : negligible * moderate = negligible :=
  le_antisymm (mul_le fun ha hb => Scale.Negl.mul_modt ha hb) <|
    (mul_one negligible).ge.trans (mul_le_mul_right one_le_moderate negligible)

@[simp] lemma moderate_negligible : moderate * negligible = negligible :=
  (mul_comm ..).trans negligible_mul

@[simp] lemma soft_mul : soft a * soft b = soft (a*b) := by
  rw [soft, soft, mul_mul_mul_comm, moderate_mul, bid_mul]
  rfl

@[simp] lemma moderate_soft : moderate * soft a = soft a := by
  rw [soft, ← mul_assoc, moderate_mul]

@[simp] lemma soft_moderate : soft a * moderate = soft a :=
  (mul_comm ..).trans moderate_soft

@[simp] lemma soft_one : soft 1 = moderate := mul_one _

lemma bid_soft : bid a ≤ soft a := le_mul_of_one_le_left' one_le_moderate

lemma soft_negligible (h : K.Negl a) : soft a ≤ negligible :=
  (mul_le_mul_right ((bid_le (p := negligible)).mpr h) moderate).trans moderate_negligible.le

lemma soft_gain (ha : K.Negl a) : soft (a*b) ≤ negligible * bid b := by
  rw [soft, ← bid_mul, ← mul_assoc]
  exact mul_le_mul_left (soft_negligible ha) _

/-- Smallness gives vanishing. -/
lemma vanish (h : (negligible * bid a).covers a) : Ev (a = 0) := by
  by_contra hn
  have e := bid_cancel (Ev.not_iff.mpr hn)
  have g := mul_le_mul_right (bid_le.mpr h) (bid a⁻¹)
  rw [e, mul_left_comm, e, mul_one] at g
  exact negligible_lt_one.not_ge g

/-- Gap: if `p` absorbs moderate factors, rescaling it by the
inverse of an uncovered size puts it inside `negligible`. -/
lemma gap (hp : moderate*p = p) (ha : ¬ p.covers a) : bid a⁻¹ * p ≤ negligible := by
  apply mul_le
  intro x y hx hy c
  have hm : moderate.covers (K.val ^ (-c)) := (K.pow_mag _).bd.modt
  have hn := ((hm.mul hy).grow hp.le).not_dom ha
  change K.g.Dom x a⁻¹ at hx
  dominance only [hn, hx]

/-- Radius small enough to send p into negligible. -/
lemma tiny_radius (p : Purse) :
    ∃ r : ℋ ℝ, Ev (r ∈ Ioc 0 1) ∧ bid r * p ≤ negligible := by
  obtain ⟨b, hb⟩ := (moderate*p).proper
  have h : ¬ (moderate*p).covers (|b|+1) :=
    fun g => hb (g.trans (by dominance))
  refine ⟨(|b|+1)⁻¹, Ev.all ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩, ?_⟩
  calc
    _ ≤ _ := mul_le_mul_right (le_mul_of_one_le_left' one_le_moderate) _
    _ ≤ _ := gap (by rw [← mul_assoc, moderate_mul]) h

/-- Negligible radius big enough that even its square covers b. -/
lemma root_radius (hb : K.Negl b) :
    ∃ a : ℋ ℝ, K.Negl a ∧ Ev (0 ≤ a) ∧ bid b ≤ bid (a*a) :=
  ⟨√|b|, by dominance only [hb], Ev.all (Real.sqrt_nonneg _), bid_mono (by dominance)⟩

/-! ## Paying vector sizes -/

section
variable {E : Type} [NormedAddCommGroup E]

/-- Value estimate against a budget. -/
def Pays (p : Purse) (x : ℋ E) := p.covers ‖x‖

namespace Pays
variable {x y : ℋ E}

lemma norm (h : p.Pays x) : p.covers ‖x‖ := h
lemma grow (h : p.Pays x) (g : p ≤ q) : q.Pays x := g h
lemma trans (h : p.covers a) (g : K.g.Dom x a) : p.Pays x := h.trans g.norm
lemma congr (h : p.Pays x) (e : Ev (x = y)) : p.Pays y :=
  trans h (.congr .self_norm e)

lemma bid_iff : (bid a).Pays x ↔ K.g.Dom x a := ⟨fun h => .of_norm h, fun h => h.norm⟩
lemma modt : moderate.Pays x ↔ K.Modt x :=
  ⟨fun ⟨_, h⟩ => ⟨_, .of_dom (.of_norm h.dom)⟩, fun h => h.norm⟩
lemma negl : negligible.Pays x ↔ K.Negl x :=
  ⟨fun h b => .of_dom (.of_norm (h b).dom), fun h => h.norm⟩

lemma const (z : E) : (1 : Purse).Pays z := bid_iff.mpr (.const z)
lemma zero : p.Pays (0 : ℋ E) := trans .zero .zero

end Pays
end

lemma real_pays : p.Pays a ↔ p.covers a :=
  ⟨fun h => covers.of_abs h, fun h => h.abs⟩

end Purse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
