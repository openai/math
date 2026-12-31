module

public import OAI.NumberTheory.Langlands.EN.IsHN
public import OAI.NumberTheory.Langlands.Concave.ConcaveEReal
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.EShift
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Minimization of sublinear costs

Existence of HN state and relation with Moreau regularization. The
Moreau prox is itself given by HN after adding a generic reference
and scaling. Invariance under such tilted minimization implies that
metric projection does not increase cost.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.GoodCost

variable {X : Type} [MetricSpace X] [Zero X] {f : X → EReal}

/-- Negated cost as a Concave. -/
noncomputable def concave (h : GoodCost f) : Concave X :=
  .ofEReal (fun x => -f x)
    (fun x => by simpa using h.ne_bot x)
    ⟨0, by simp [h.zero]⟩
    (by
      intro x b hb
      have e (a : EReal) : -a < b ↔ -b < a := by rw [← EReal.neg_lt_neg_iff, neg_neg]
      exact (h.lsc x _ ((e _).mp hb)).mono fun _ => (e _).mpr)
    (by
      intro _ a ha _ b hb t ht ht'
      rw [EReal.le_neg, ← EReal.coe_neg] at ha hb ⊢
      rw [neg_add, ← mul_neg, ← mul_neg]
      exact h.convex ha hb ht ht')

lemma mem_concave_dom (h : GoodCost f) {x : X} : x ∈ h.concave.dom ↔ f x ≠ ⊤ := by
  change -f x ≠ ⊥ ↔ _
  simp

lemma eq_concave (h : GoodCost f) {x : X} (hx : x ∈ h.concave.dom) :
    f x = ↑(-h.concave x : ℝ) := by
  have ht : -f x ≠ ⊤ := by simpa using h.ne_bot x
  change f x = ↑(-(-f x).toReal : ℝ)
  rw [EReal.coe_neg, EReal.coe_toReal ht hx, neg_neg]

variable [CAT0Cone X] [CompleteSpace X] {t : ℝ}

lemma prox_remainder (h : GoodCost f) (ht : 0 < t) (x y : X) :
    obj (fun z => ↑t * f z - ↑(pairing z x)) (h.concave.prox t x) +
      ↑(dist y (h.concave.prox t x) ^ 2 / 2 : ℝ) ≤
    obj (fun z => ↑t * f z - ↑(pairing z x)) y := by
  simp only [obj]
  by_cases hy : f y = ⊤
  · rw [hy, EReal.coe_mul_top_of_pos ht]
    simp
  have hy' := h.mem_concave_dom.mpr hy
  rw [h.eq_concave (h.concave.prox_mem ht _), h.eq_concave hy']
  simp only [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have g := h.concave.gap' ht x hy'
  unfold pairing
  rw [dist_comm y, dist_comm y x, dist_comm (h.concave.prox ..) x]
  linear_combination g/2

lemma isHN_prox_zero (h : GoodCost f) : IsHN f (h.concave.prox 1 0) :=
  IsHN.of_remainder h fun y => by simpa using h.prox_remainder zero_lt_one 0 y

lemma isHN (h : GoodCost f) : IsHN f (hn f) := by
  rw [h.isHN_prox_zero.hn_eq]
  exact h.isHN_prox_zero

lemma hn_unique (h : GoodCost f) {x : X} (hx : ∀ y, obj f x ≤ obj f y) : x = hn f :=
  h.isHN.unique (hx _)

lemma hn_mul (h : GoodCost f) (ht : 0 ≤ t) :
    hn (fun x => ↑t * f x) = dilate t (hn f) :=
  (h.isHN.mul ht (h.dilate_eq _ ht)).hn_eq

lemma isHN_tilt (h : GoodCost f) (ht : 0 < t) (x : X) :
    IsHN (fun z => ↑t * f z - ↑(pairing z x))
      (dilate t (hn (fun z => f z - ↑(pairing z (dilate t⁻¹ x))))) := by
  have hg := h.sub_pairing (dilate t⁻¹ x)
  convert hg.isHN.mul ht.le (hg.hom _ ht) using 1
  funext z
  rw [coe_mul_sub_coe, pairing_dilate_right _ _ (inv_nonneg.mpr ht.le),
    mul_inv_cancel_left₀ ht.ne']

lemma prox_eq (h : GoodCost f) (ht : 0 < t) (x : X) :
    h.concave.prox t x = dilate t (hn (fun z => f z - ↑(pairing z (dilate t⁻¹ x)))) :=
  (h.isHN_tilt ht x).unique (le_trans
    (le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2))))
    (h.prox_remainder ht x _))

lemma isHN_prox (h : GoodCost f) (ht : 0 < t) (x : X) :
    IsHN (fun z => ↑t * f z - ↑(pairing z x)) (h.concave.prox t x) := by
  rw [h.prox_eq ht]
  exact h.isHN_tilt ht x

lemma M_eq (h : GoodCost f) (ht : 0 < t) (x : X) :
    h.concave.M t x = (dist (h.concave.prox t x) 0 ^ 2 - dist x 0 ^ 2) / (2*t) := by
  have he := (h.isHN_prox ht x).value
  rw [h.eq_concave (h.concave.prox_mem ht _), ← EReal.coe_mul, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff, pairing, dist_comm _ x] at he
  rw [h.concave.M_eq ht]
  field_simp
  linear_combination -2*he

lemma le_of_proj_invariant (h : GoodCost f) {s : Set X} {x p : X}
    (hp : IsGeoProj s x p) (hi : ∀ t, 0 < t → h.concave.prox t p ∈ s) :
    f p ≤ f x := by
  by_cases hx : f x = ⊤
  · rw [hx]; exact le_top
  have hx' := h.mem_concave_dom.mpr hx
  obtain ⟨hp',hle⟩ := Concave.le_of_proj_invariant hp hi hx'
  rw [h.eq_concave hx', h.eq_concave hp', EReal.coe_le_coe_iff]
  exact neg_le_neg hle

lemma le_proj_of_hn (h : GoodCost f) {s : Set X} {x p : X}
    (hp : IsGeoProj s x p)
    (hs : ∀ y ∈ s, ∀ t : ℝ, 0 < t → dilate t y ∈ s)
    (hi : ∀ y ∈ s, hn (fun z => f z - ↑(pairing z y)) ∈ s) :
    f p ≤ f x := by
  apply h.le_of_proj_invariant hp
  intro t ht
  rw [h.prox_eq ht]
  exact hs _ (hi _ (hs p hp.1 _ (inv_pos.mpr ht))) _ ht

lemma norm_hn_le {g : X → EReal} (h : GoodCost f) (k : GoodCost g)
    (hle : ∀ x, f x ≤ g x) :
    dist (hn g) 0 ≤ dist (hn f) 0 := by
  apply le_of_sq_le_sq _ dist_nonneg
  have a : obj f (hn f) ≤ obj g (hn g) :=
    (h.isHN.min (hn g)).trans (add_le_add_left (hle _) _)
  rw [h.isHN.obj_value, k.isHN.obj_value, EReal.coe_le_coe_iff] at a
  linear_combination 2*a

lemma le_of_tilt {g : X → EReal} (h : GoodCost f) (k : GoodCost g)
    (hle : ∀ x, dist (hn (fun z => g z - ↑(pairing z x))) 0 ≤
      dist (hn (fun z => f z - ↑(pairing z x))) 0)
    (x : X) : f x ≤ g x := by
  by_cases hx : g x = ⊤
  · rw [hx]; exact le_top
  have hx' := k.mem_concave_dom.mpr hx
  have hm (t : ℝ) (ht : 0 < t) : k.concave x ≤ h.concave.M t x := by
    apply (k.concave.le_M_self ht hx').trans
    rw [k.M_eq ht, h.M_eq ht]
    gcongr
    rw [k.prox_eq ht, h.prox_eq ht, dist_dilate_zero _ ht.le, dist_dilate_zero _ ht.le]
    exact mul_le_mul_of_nonneg_left (hle _) ht.le
  obtain ⟨hx'',hl⟩ := h.concave.recover hm
  rw [k.eq_concave hx', h.eq_concave hx'', EReal.coe_le_coe_iff]
  exact neg_le_neg hl

end OAI.NumberTheory.Langlands.EN.GoodCost
