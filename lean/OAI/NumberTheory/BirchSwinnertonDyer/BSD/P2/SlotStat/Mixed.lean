module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Linearity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Mixed differences on a unary band
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open Finset Twist
open scoped Classical

variable {I P S : Type*} [Finite I]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
  [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
variable {s t : Finset I} {D E E' : Twist I P S} {i j : I}
variable {f g : Twist I P S → ℝ}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

def mixedStep (x : I → P) (i : I) (f : T → ℝ) (D : T) : ℝ :=
  f D - f (D - unary i (x i))

instance mixedStep_leftCommutative (x : I → P) :
    LeftCommutative (mixedStep (S := S) x) := by
  constructor
  intro i j f
  ext D
  unfold mixedStep
  rw [sub_right_comm D]
  abel

/-- Mixed *backward* difference in one (possibly signed)
unary increment per axis. -/
def mixed (s : Finset I) (x : I → P) (f : T → ℝ) : T → ℝ :=
  s.val.foldr (mixedStep x) f

variable {x y : I → P}

@[simp] theorem mixed_empty {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {f : Twist I P S → ℝ} {x : I → P} : mixed ∅ x f = f := rfl

theorem mixed_insert {I P S : Type*} [Finite I]
    [AddCommGroup P] [PartialOrder P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [Mass S ℝ] [SeamFlip S]
    {s : Finset I} {D : Twist I P S} {i : I} {f : Twist I P S → ℝ} {x : I → P}
    (hi : i ∉ s) :
    mixed (insert i s) x f D = mixed s x f D - mixed s x f (D - unary i (x i)) := by
  rw [mixed, insert_val_of_notMem hi, Multiset.foldr_cons]
  rfl

theorem mixed_erase (hi : i ∈ s) :
    mixed s x f D = mixed (s.erase i) x f D - mixed (s.erase i) x f (D - unary i (x i)) :=
  (congrArg (fun z => mixed z x f D) (insert_erase hi)).symm.trans
    (mixed_insert (notMem_erase i s))

theorem mixed_congr (h : ∀ i ∈ s, x i = y i) : mixed s x f = mixed s y f := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    ext
    rw [mixed_insert hi,mixed_insert hi,ih h.2,h.1]

theorem mixed_congr_band (h : ∀ E, Band s D E → f E = g E) :
    mixed s x f D = mixed s x g D := by
  induction s using Finset.induction_on generalizing D with
  | empty => exact h _ .refl
  | @insert i s hi ih =>
    have aux {E : T} (hE : Band (insert i s) D E) :
        mixed s x f E = mixed s x g E :=
      ih (fun _ he => h _ (hE.trans (he.mono (subset_insert ..))))
    rw [mixed_insert hi,mixed_insert hi,aux .refl,
      aux (Band.refl.sub (mem_insert_self ..) _)]

theorem mixed_sub :
    mixed s x (fun z => f z - g z) D = mixed s x f D - mixed s x g D := by
  induction s using Finset.induction_on generalizing D with
  | empty => rfl
  | @insert i s hi ih =>
    rw [mixed_insert hi,mixed_insert hi,mixed_insert hi,ih,ih]
    abel

theorem mixed_sum {α : Type*} (u : Finset α) (f : α → T → ℝ) :
    mixed s x (fun z => ∑ i ∈ u, f i z) D = ∑ i ∈ u, mixed s x (f i) D := by
  induction s using Finset.induction_on generalizing D with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [mixed_insert hi,ih,sum_sub_distrib]

theorem mixed_volume (c : ℝ) :
    mixed s x (fun E => c * volume t E) D =
      if s ⊆ t then c * (∏ i ∈ s, mass (x i)) * volume (t \ s) D else 0 := by
  induction s using Finset.induction_on generalizing D with
  | empty => simp
  | @insert i s hi ih =>
    rw [mixed_insert hi,ih,ih]
    simp only [insert_subset_iff]
    by_cases h : s ⊆ t
    · rw [_root_.ite_eq_left h, _root_.ite_eq_left h]
      by_cases hi' : i ∈ t
      · have him : i ∈ t \ s := mem_sdiff.mpr ⟨hi',hi⟩
        rw [_root_.ite_eq_left ⟨hi',h⟩,volume_erase him,volume_sub_in him,prod_insert hi,
          show t \ insert i s = (t \ s).erase i by ext; simp; grind]
        ring
      · rw [_root_.ite_eq_right (fun ht => hi' ht.1), volume_sub (by simp [hi']), sub_self]
    · simp [h]

/-- If the function vanishes whenever even one axis is back at
reference, recover it throughout the band from the mixed difference. -/
theorem eq_mixed (h : ∀ E', Band s D E' → ∀ i ∈ s, E'.pole i = D.pole i → f E' = 0)
    (he : Band s D E) :
    f E = mixed s (fun i => E.pole i - D.pole i) f E := by
  let x (i) := E.pole i - D.pole i
  suffices ∀ t ⊆ s, ∀ E', Band s D E' →
      (∀ i ∈ t, E'.pole i = E.pole i) → mixed t x f E' = f E' from
    (this _ Subset.rfl _ he (fun _ _ => rfl)).symm
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ _ _ _ => rfl
  | @insert i t hi ih =>
    intro ht E' he' hh
    obtain ⟨hi',ht⟩ := insert_subset_iff.mp ht
    rw [forall_mem_insert] at hh
    obtain ⟨hx,hh⟩ := hh
    have h' := he'.sub hi' (x i)
    rw [mixed_insert hi, ih ht _ he' hh, ih ht _ h' ?_,
      h _ h' i hi' (by simp [x,hx]), sub_zero]
    intro j hj
    simp [ne_of_mem_of_not_mem hj hi,hh j hj]

/-- Vanishing on a band for effective unary increments implies
vanishing for all unary increments. -/
theorem mixed_zero [IsOrderedAddMonoid P] [IsDirectedOrder P]
    (h : ∀ y : I → P, (∀ i ∈ s, 0 ≤ y i) → ∀ E, Band s D E → mixed s y f E = 0) :
    mixed s x f D = 0 := by
  suffices ∀ t ⊆ s, ∀ y : I → P, (∀ i ∈ s, i ∉ t → 0 ≤ y i) →
      ∀ E, Band s D E → mixed s y f E = 0 from
    this s Subset.rfl _ (fun _ hi hn => (hn hi).elim) _ .refl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ y hy => h y (by simpa using hy)
  | @insert i t _ ih =>
    intro ht y hy E he
    obtain ⟨hi,ht⟩ := insert_subset_iff.mp ht
    let F := mixed (s.erase i) y f
    have aux (a : P) (ha : 0 ≤ a) (Z : T) (hz : Band s D Z) :
        F Z = F (Z - unary i a) := by
      have hv : ∀ j ∈ s, j ∉ t → 0 ≤ Function.update y i a j := by
        intro j hj hj'
        rcases eq_or_ne j i with rfl | ne
        · simpa
        · rw [Function.update_of_ne ne]
          exact hy _ hj (by simp [ne,hj'])
      have hr := ih ht _ hv _ hz
      rw [mixed_erase hi, Function.update_self, mixed_congr
        (fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)] at hr
      exact sub_eq_zero.mp hr
    obtain ⟨a,ha,hay⟩ := exists_ge_ge 0 (y i)
    rw [mixed_erase hi]
    change F E - F (E - unary i (y i)) = 0
    rw [aux a ha E he, aux (a-y i) (sub_nonneg.mpr hay) _ (he.sub hi (y i)),
      unary_sub, sub_sub, add_sub_cancel, sub_self]


/-! ### Star corrections -/

lemma Flexible.volume_sub (h : Flexible f) (s : Finset I) (c : ℝ) :
    Flexible (fun E => c * volume s E - f E) := by
  intro E i a b w
  obtain ⟨x,hx,h⟩ := h E i a b w
  refine ⟨x,hx,?_⟩
  rw [sub_sub_sub_comm, h, sub_sub_sub_comm _ (f _)]
  by_cases hi : i ∈ s
  · simp only [volume_add_in hi, map_add]
    ring
  · simp only [volume_add hi]

/-- Algebraic part of the width-polynomial argument: an error satisfying
signs on the zero-width loci and with vanishing full mixed difference
decomposes into terms each omitting one factor. The axes here are just
the leaves. -/
lemma correction_terms (hm : ∀ w, ∃ x : P, mass x = w)
    (hf : Flexible f)
    (hs : ∀ E, Band s D E → ∀ i ∈ s, E.width i = 0 →
      0 ≤ f E * volume (s.erase i) E)
    (hz : ∀ x E, Band s D E → mixed s x f E = 0) :
    ∃ a : I → ℝ, (∀ i ∈ s, 0 ≤ a i) ∧
      ∀ E, Band s D E → f E = ∑ i ∈ s, a i * volume (s.erase i) E := by
  obtain ⟨Y,hy,hy0⟩ := Band.exists_widths hm D s (fun _ => 0)
  choose! a ha he using fun i (hi : i ∈ s) =>
    linearity hm hf (D := Y) (s := s.erase i) (fun _ hb =>
      hs _ (hy.trans (hb.mono (erase_subset ..))) i hi
        ((hb.width (notMem_erase _ _)).trans (hy0 i hi)))
  refine ⟨a,ha,fun E hE => sub_eq_zero.mp ?_⟩
  let g := fun E => f E - ∑ i ∈ s, a i * volume (s.erase i) E
  have ref (X) (hb : Band s Y X) (i) (hi : i ∈ s) (hx : X.pole i = Y.pole i) :
      g X = 0 := by
    unfold g
    rw [he i hi _ (hb.erase hx),sum_eq_single_of_mem _ hi,sub_self]
    intro j _ ne
    rw [volume_erase (mem_erase.mpr ⟨Ne.symm ne,hi⟩), hb.width_of_pole hx, hy0 i hi,
      zero_mul,mul_zero]
  change g E = 0
  rw [eq_mixed ref (hy.symm.trans hE)]
  unfold g
  rw [mixed_sub,hz _ _ hE,mixed_sum, sum_eq_zero,sub_self]
  intro i hi
  rw [mixed_volume,_root_.ite_eq_right (fun h => notMem_erase _ _ (h hi))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
