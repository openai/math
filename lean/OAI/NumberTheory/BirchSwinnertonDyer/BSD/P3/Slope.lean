module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Module.Field

import Mathlib.Tactic.Module


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

/-- Positive closed interval of possible slopes. Ordered by inclusion. -/
@[ext]
structure Slope where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  le : lo ≤ hi

namespace Slope

variable (J : Slope) {K : Slope} {a : ℝ}

instance : Membership ℝ Slope where
  mem J a := J.lo ≤ a ∧ a ≤ J.hi

lemma mem_iff : a ∈ J ↔ J.lo ≤ a ∧ a ≤ J.hi := Iff.rfl

lemma hi_pos : 0 < J.hi := J.pos.trans_le J.le

lemma pos_of_mem (ha : a ∈ J) : 0 < a := J.pos.trans_le ha.1

@[simp] lemma lo_mem : J.lo ∈ J := ⟨le_rfl, J.le⟩

@[simp] lemma hi_mem : J.hi ∈ J := ⟨J.le, le_rfl⟩

/-- Length `hi - lo`. -/
def length : ℝ := J.hi - J.lo

lemma length_nonneg : 0 ≤ J.length := sub_nonneg.mpr J.le

instance : PartialOrder Slope where
  le J K := K.lo ≤ J.lo ∧ J.hi ≤ K.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Slope.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

lemma le_iff : J ≤ K ↔ K.lo ≤ J.lo ∧ J.hi ≤ K.hi := Iff.rfl

lemma mem_of_le (h : J ≤ K) (ha : a ∈ J) : a ∈ K :=
  ⟨(J.le_iff.mp h).1.trans ha.1, ha.2.trans h.2⟩

instance : One Slope := ⟨⟨1, 1, one_pos, le_rfl⟩⟩

@[simp] lemma one_lo : (1 : Slope).lo = 1 := rfl
@[simp] lemma one_hi : (1 : Slope).hi = 1 := rfl
@[simp] lemma one_length : (1 : Slope).length = 0 := sub_self _

@[simp] lemma mem_one : a ∈ (1 : Slope) ↔ a = 1 := ⟨fun h => le_antisymm h.2 h.1,
  fun h => h.symm ▸ show (1 : ℝ) ∈ (1 : Slope) from (1 : Slope).lo_mem⟩

instance : Mul Slope where
  mul J K :=
    ⟨J.lo * K.lo, J.hi * K.hi, mul_pos J.pos K.pos,
      mul_le_mul J.le K.le K.pos.le J.hi_pos.le⟩

@[simp] lemma mul_lo (K) : (J*K).lo = J.lo * K.lo := rfl
@[simp] lemma mul_hi (K) : (J*K).hi = J.hi * K.hi := rfl

instance : CommMonoid Slope where
  mul_assoc _ _ _ := by ext <;> simp only [mul_lo, mul_hi, mul_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp [mul_comm]

lemma mul_mem {b : ℝ} (ha : a ∈ J) (hb : b ∈ K) : a*b ∈ J*K :=
  ⟨mul_le_mul ha.1 hb.1 K.pos.le (J.pos_of_mem ha).le,
    mul_le_mul ha.2 hb.2 (K.pos_of_mem hb).le J.hi_pos.le⟩

instance : Inv Slope where
  inv J := ⟨J.hi⁻¹, J.lo⁻¹, inv_pos.mpr J.hi_pos, (inv_le_inv₀ J.hi_pos J.pos).mpr J.le⟩

@[simp] lemma inv_lo : J⁻¹.lo = J.hi⁻¹ := rfl
@[simp] lemma inv_hi : J⁻¹.hi = J.lo⁻¹ := rfl
instance : InvolutiveInv Slope where
  inv_inv _ := by ext <;> simp

lemma inv_mem (ha : a ∈ J) : a⁻¹ ∈ J⁻¹ :=
  ⟨(inv_le_inv₀ J.hi_pos (J.pos_of_mem ha)).mpr ha.2,
    (inv_le_inv₀ (J.pos_of_mem ha) J.pos).mpr ha.1⟩

section Match

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Module ℝ W]

/-- The matching condition on twists. Inputs `x,y` are **absolute** twists,
with `s,t` the baselines on the source and target. P4 usually takes `s=t`;
P3 uses `t-s` equal to the shift. -/
def Match (s t x y : W) : Prop := ∀ a ∈ J, t + a • (x - s) ≤ y

variable {J} {s t x y : W}

@[simp] lemma match_one : (1 : Slope).Match s t x y ↔ t + (x - s) ≤ y := by
  simp [Match]

@[simp] lemma match_base (J : Slope) (s t : W) : J.Match s t s t := by
  simp [Match]

lemma Match.mono {J} (h : K.Match s t x y) (hJ : J ≤ K) : J.Match s t x y :=
  fun a ha => h a (J.mem_of_le hJ ha)

variable [IsOrderedAddMonoid W]

lemma match_iff_sub : J.Match s t x y ↔ ∀ a ∈ J, a • (x - s) ≤ y - t := by
  simp only [Match, le_sub_iff_add_le']

lemma Match.sub_le (h : J.Match s t x y) (ha : a ∈ J) : a • (x - s) ≤ y - t :=
  match_iff_sub.mp h a ha

lemma Match.add {s' t' x' y' : W} (h : J.Match s t x y) (h' : J.Match s' t' x' y') :
    J.Match (s+s') (t+t') (x+x') (y+y') := by
  rw [match_iff_sub]
  intro a ha
  rw [add_sub_add_comm, add_sub_add_comm y, smul_add]
  exact add_le_add (h.sub_le ha) (h'.sub_le ha)

lemma Match.add_inc (h : J.Match s t x y) {p q : W} (hp : ∀ a ∈ J, a • p ≤ q) :
    J.Match s t (x+p) (y+q) := by
  simpa using h.add (show J.Match 0 0 p q from by simpa [Match] using hp)

lemma Match.sub_inc (h : J.Match s t x y) {p q : W} (hp : ∀ a ∈ J, q ≤ a • p) :
    J.Match s t (x-p) (y-q) := by
  simp only [sub_eq_add_neg]
  exact h.add_inc (by simpa only [smul_neg, neg_le_neg_iff] using hp)

variable [IsOrderedModule ℝ W]

lemma Match.weaken (h : J.Match s t x y) {x' y' : W}
    (hx : x' ≤ x) (hy : y ≤ y') : J.Match s t x' y' := by
  rw [match_iff_sub]
  intro a ha
  exact le_trans (smul_le_smul_of_nonneg_left (sub_le_sub_right hx _) (J.pos_of_mem ha).le)
    ((h.sub_le ha).trans (sub_le_sub_right hy _))

lemma Match.raise (h : J.Match s t x y) {p : W} (hp : 0 ≤ p) :
    J.Match s t (x+p) (y+J.hi • p) :=
  h.add_inc (fun _ ha => smul_le_smul_of_nonneg_right ha.2 hp)

lemma Match.lower (h : J.Match s t x y) {p q : W}
    (hp : 0 ≤ p) (hq : q ≤ J.lo • p) :
    J.Match s t (x-p) (y-q) :=
  h.sub_inc (fun _ ha => hq.trans (smul_le_smul_of_nonneg_right ha.1 hp))

lemma Match.reflect (h : J.Match s t x y) :
    J⁻¹.Match (-t) (-s) (-y) (-x) := by
  rw [match_iff_sub]
  intro a ha
  have hai := J⁻¹.inv_mem ha
  rw [inv_inv] at hai
  have hap := J⁻¹.pos_of_mem ha
  have H := smul_le_smul_of_nonneg_left (h.sub_le hai) hap.le
  rw [smul_smul, mul_inv_cancel₀ hap.ne', one_smul] at H
  rw [neg_sub_neg, neg_sub_neg, ← neg_sub y, ← neg_sub x, smul_neg, neg_le_neg_iff]
  exact H

lemma match_reflect_iff :
    J⁻¹.Match (-t) (-s) (-y) (-x) ↔ J.Match s t x y :=
  ⟨fun h => by simpa only [inv_inv, neg_neg] using h.reflect, Match.reflect⟩

/-- Test only endpoints. -/
lemma match_iff_endpoints :
    J.Match s t x y ↔ t + J.lo • (x - s) ≤ y ∧ t + J.hi • (x - s) ≤ y := by
  refine ⟨fun h => ⟨h _ J.lo_mem, h _ J.hi_mem⟩, ?_⟩
  rintro ⟨ha, hb⟩ a ⟨ha₁, ha₂⟩
  rcases ha₁.eq_or_lt with e | h
  · exact e ▸ ha
  rw [← smul_le_smul_iff_of_pos_left (sub_pos.mpr (lt_of_lt_of_le h ha₂))]
  calc
    _ = (J.hi - a) • (t + J.lo • (x - s)) + (a - J.lo) • (t + J.hi • (x - s)) := by
      module
    _ ≤ (J.hi - a) • y + (a - J.lo) • y :=
      add_le_add (smul_le_smul_of_nonneg_left ha (sub_nonneg.mpr ha₂))
        (smul_le_smul_of_nonneg_left hb (sub_nonneg.mpr ha₁))
    _ = _ := by rw [← add_smul, sub_add_sub_cancel]


lemma Match.comp {u z : W} (h : J.Match s t x y) (h' : K.Match t u y z) :
    (K * J).Match s u x z := by
  have H {a b : ℝ} (ha : a ∈ J) (hb : b ∈ K) : u + (b*a) • (x-s) ≤ z := by
    rw [← le_sub_iff_add_le', ← smul_smul]
    exact (smul_le_smul_of_nonneg_left (h.sub_le ha) (K.pos_of_mem hb).le).trans (h'.sub_le hb)
  exact match_iff_endpoints.mpr ⟨H J.lo_mem K.lo_mem, H J.hi_mem K.hi_mem⟩

end Match

section Sup

variable {W : Type*} [AddCommGroup W] [SemilatticeSup W] [Module ℝ W]
    [IsOrderedAddMonoid W] [IsOrderedModule ℝ W]
    {s t x y : W}

/-- Least target twist, when available. -/
def target (s t x : W) : W :=
  (t + J.lo • (x - s)) ⊔ (t + J.hi • (x - s))

lemma match_iff_target_le : J.Match s t x y ↔ J.target s t x ≤ y := by
  rw [target, sup_le_iff, match_iff_endpoints]

lemma match_target (s t x : W) : J.Match s t x (J.target s t x) :=
  J.match_iff_target_le.mpr le_rfl

lemma target_mono (s t : W) : Monotone (J.target s t) := fun _ _ h =>
  J.match_iff_target_le.mp ((J.match_target s t _).weaken h le_rfl)

lemma match_via_target {u z : W} (h : (K * J).Match s u x z) (t : W) :
    K.Match t u (J.target s t x) z := by
  rw [match_iff_sub]
  intro b hb
  rw [← le_inv_smul_iff_of_pos (K.pos_of_mem hb), sub_le_iff_le_add',
    ← J.match_iff_target_le, match_iff_sub]
  intro a ha
  rw [add_sub_cancel_left, le_inv_smul_iff_of_pos (K.pos_of_mem hb), smul_smul]
  exact h.sub_le (K.mul_mem hb ha)

end Sup

end Slope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
