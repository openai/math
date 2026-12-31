module

public import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
public import OAI.NumberTheory.Langlands.Concave.Moreau
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Proximal calculus for degree families
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Family
open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K} {f : Family G} {T : Test G} {t : ℝ}

theorem Law.M_nonpos (h : f.Law) (ht : 0 < t) (x : State G A) : (f A).M t x ≤ 0 :=
  Concave.M_le _ fun _ hu => (sub_le_self _ (by positivity)).trans (h.nonpos hu)

theorem Law.M_zero (h : f.Law) (ht : 0 < t) (A) : (f A).M t 0 = 0 :=
  (h.M_nonpos ht _).antisymm <| (h.zero A).ge.trans ((f A).le_M_self ht (h.zero_mem A))

theorem Law.prox_zero (h : f.Law) (ht : 0 < t) (A) : (f A).prox t 0 = 0 :=
  Concave.prox_eq _ ht _ (h.zero_mem A) (by simp [h.zero, h.M_zero ht])

namespace Admits

variable (h : f.Admits T) (hT : T.Law)
include h hT

theorem dist_prox (ht : 0 < t) (z w : T.Refs A) (x y : State G A) :
    dist ((f.aug T z).prox t x) ((f.aug T w).prox t y) ≤ dist x y + t * T.error z w :=
  Concave.dist_prox_change (f.aug T z) (f.aug T w) ht (hT.error_nonneg ..) rfl
    (fun _ _ _ _ => le_of_abs_le (h.aug_lip hT ..)) _ _

variable (hf : f.Law)
include hf

theorem dist_prox_zero (ht : 0 < t) (z : T.Refs A) (x : State G A) :
    dist ((f.aug T z).prox t x) 0 ≤ dist x 0 + t * T.error z 0 := by
  simpa only [h.aug_nil hT, hf.prox_zero ht] using h.dist_prox hT ht z 0 x 0

theorem M_sub (ht : 0 < t) (z w : T.Refs A) (x : State G A) :
    (f.aug T z).M t x - (f.aug T w).M t x ≤
    T.error z w * (dist x 0 + t * T.error z 0) := by
  rw [(f.aug T z).M_eq ht]
  refine (sub_le_sub_left
    ((f.aug T w).le_M ht x ((f.aug T z).prox_mem ht x)) _).trans ?_
  rw [sub_sub_sub_cancel_right, h.aug_apply hT, h.aug_apply hT, add_sub_add_left_eq_sub]
  exact (le_of_abs_le (hT.lip_refs _ _ _)).trans
    (mul_le_mul_of_nonneg_left (h.dist_prox_zero hT hf ht z x) (hT.error_nonneg ..))

theorem M_push (ht : 0 < t) (e : Gate A B) (z : T.Refs A) (x : State G A) :
    (f.aug T (T.push e z)).M t (push e x) = (f.aug T z).M t x := by
  apply le_antisymm
  · refine Concave.M_le _ fun v hv => ?_
    obtain ⟨v, rfl⟩ := push_surjective e v
    have hv' := (hf.push_mem e v).mp hv
    rw [h.aug_push hT hf e z hv', dist_push]
    exact (f.aug T z).le_M ht x hv'
  · refine Concave.M_le _ fun v hv => ?_
    rw [← h.aug_push hT hf e z hv, ← dist_push e]
    exact (f.aug T _).le_M ht _ (hf.map_push _ hv).1

theorem prox_push (ht : 0 < t) (e : Gate A B) (z : T.Refs A) (x : State G A) :
    (f.aug T (T.push e z)).prox t (push e x) = push e ((f.aug T z).prox t x) := by
  have hv := (f.aug T z).prox_mem ht x
  refine Concave.prox_eq _ ht _ (hf.map_push _ hv).1 ?_
  rw [h.M_push hT hf ht, dist_push, h.aug_push hT hf _ _ hv, (f.aug T z).M_eq ht]

end Admits

namespace Works

variable (h : f.Works T)
include h

theorem aug_apply (z : T.Refs A) (x : State G A) :
    f.aug T z x = f A x + T.value z x :=
  h.admits.aug_apply h.testLaw z x

theorem aug_nil (A) : f.aug T (0 : T.Refs A) = f A :=
  h.admits.aug_nil h.testLaw A

theorem aug_lip (z w : T.Refs A) (x y : State G A) :
    |(f.aug T z x - f.aug T w x) - (f.aug T z y - f.aug T w y)| ≤ T.error z w * dist x y :=
  h.admits.aug_lip h.testLaw z w x y

theorem aug_zero (z : T.Refs A) : f.aug T z 0 = 0 :=
  h.admits.aug_zero h.testLaw h.law z

theorem aug_push (e : Gate A B) (z : T.Refs A) {x} (hx : x ∈ (f A).dom) :
    f.aug T (T.push e z) (push e x) = f.aug T z x :=
  h.admits.aug_push h.testLaw h.law e z hx

theorem aug_dilate (z : T.Refs A) {x r} (hx : x ∈ (f A).dom) (hr : 0 ≤ r) :
    f.aug T z (dilate r x) = r * f.aug T z x :=
  h.admits.aug_dilate h.testLaw h.law z hx hr

theorem aug_le (z : T.Refs A) {x} (hx : x ∈ (f A).dom) :
    f.aug T z x ≤ T.error z 0 * dist x 0 :=
  h.admits.aug_le h.testLaw h.law z hx

theorem dist_prox (ht : 0 < t) (z w : T.Refs A) (x y : State G A) :
    dist ((f.aug T z).prox t x) ((f.aug T w).prox t y) ≤ dist x y + t * T.error z w :=
  h.admits.dist_prox h.testLaw ht z w x y

theorem dist_prox_zero (ht : 0 < t) (z : T.Refs A) (x : State G A) :
    dist ((f.aug T z).prox t x) 0 ≤ dist x 0 + t * T.error z 0 :=
  h.admits.dist_prox_zero h.testLaw h.law ht z x

theorem M_sub (ht : 0 < t) (z w : T.Refs A) (x : State G A) :
    (f.aug T z).M t x - (f.aug T w).M t x ≤
    T.error z w * (dist x 0 + t * T.error z 0) :=
  h.admits.M_sub h.testLaw h.law ht z w x

theorem M_push (ht : 0 < t) (e : Gate A B) (z : T.Refs A) (x : State G A) :
    (f.aug T (T.push e z)).M t (push e x) = (f.aug T z).M t x :=
  h.admits.M_push h.testLaw h.law ht e z x

theorem prox_push (ht : 0 < t) (e : Gate A B) (z : T.Refs A) (x : State G A) :
    (f.aug T (T.push e z)).prox t (push e x) = push e ((f.aug T z).prox t x) :=
  h.admits.prox_push h.testLaw h.law ht e z x

theorem aug_tens (z : T.Refs A) (w : T.Refs B) {x y}
    (hx : x ∈ (f A).dom) (hy : y ∈ (f B).dom) :
    f.aug T (T.tens z w) (x ⊗ₑ y) = f.aug T z x + f.aug T w y := by
  simp only [h.aug_apply, h.adds.value hx hy, Test.Adds.value_tens h.testAdds]
  exact add_add_add_comm ..

theorem aug_split (z : T.Refs A) (w : T.Refs B) {x} (hx : x ∈ (f (A.prod B)).dom) :
    (split x).1 ∈ (f A).dom ∧ (split x).2 ∈ (f B).dom ∧
      f.aug T (T.tens z w) x ≤ f.aug T z (split x).1 + f.aug T w (split x).2 := by
  obtain ⟨hm, hv⟩ := h.projects z w x hx
  obtain ⟨ha, hb⟩ := (h.adds.dom ..).mp hm
  exact ⟨ha, hb, hv.trans (h.aug_tens z w ha hb).le⟩

theorem M_split (ht : 0 < t) (z : T.Refs A) (w : T.Refs B) (x) :
    (f.aug T (T.tens z w)).M t x ≤
      (f.aug T z).M t (split x).1 + (f.aug T w).M t (split x).2 := by
  refine Concave.M_le _ fun y hy => ?_
  obtain ⟨ha, hb, hv⟩ := h.aug_split z w hy
  have hd : dist (splitProj x) (splitProj y)^2 / (2*t) ≤ dist x y ^ 2 / (2*t) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ dist_nonneg (dist_splitProj_le ..) _) (by positivity)
  refine (sub_le_sub hv hd).trans ?_
  unfold splitProj
  rw [dist_tens_sq, add_div, add_sub_add_comm]
  exact add_le_add ((f.aug T z).le_M ht _ ha) ((f.aug T w).le_M ht _ hb)

theorem M_tens (ht : 0 < t) (z : T.Refs A) (w : T.Refs B) (x y) :
    (f.aug T (T.tens z w)).M t (x ⊗ₑ y) =
      (f.aug T z).M t x + (f.aug T w).M t y := by
  apply le_antisymm
  · simpa only [split_tens] using h.M_split ht z w (x ⊗ₑ y)
  · rw [(f.aug T z).M_eq ht, (f.aug T w).M_eq ht]
    have ha := (f.aug T z).prox_mem ht x
    have hb := (f.aug T w).prox_mem ht y
    rw [← add_sub_add_comm, ← h.aug_tens z w ha hb, ← add_div, ← dist_tens_sq]
    exact Concave.le_M _ ht _ ((h.adds.dom ..).mpr ⟨ha, hb⟩)

theorem prox_tens (ht : 0 < t) (z : T.Refs A) (w : T.Refs B) (x y) :
    (f.aug T (T.tens z w)).prox t (x ⊗ₑ y) =
      (f.aug T z).prox t x ⊗ₑ (f.aug T w).prox t y := by
  have ha := (f.aug T z).prox_mem ht x
  have hb := (f.aug T w).prox_mem ht y
  refine Concave.prox_eq _ ht _ ((h.adds.dom ..).mpr ⟨ha, hb⟩) ?_
  rw [h.M_tens ht, h.aug_tens z w ha hb, dist_tens_sq, add_div, add_sub_add_comm,
    (f.aug T z).M_eq ht, (f.aug T w).M_eq ht]

theorem M_pad (ht : 0 < t) (z : T.Refs A) (B) (x) :
    (f.aug T (T.tens z (0 : T.Refs B))).M t (x ⊗ₑ 0) = (f.aug T z).M t x := by
  rw [h.M_tens ht, h.aug_nil, h.law.M_zero ht, add_zero]

theorem prox_pad (ht : 0 < t) (z : T.Refs A) (B) (x) :
    (f.aug T (T.tens z (0 : T.Refs B))).prox t (x ⊗ₑ 0) =
      (f.aug T z).prox t x ⊗ₑ 0 := by
  rw [h.prox_tens ht, h.aug_nil, h.law.prox_zero ht]

end Works
end OAI.NumberTheory.Langlands.BlochKato.Family
