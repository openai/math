module

public import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TautoSet
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Submodularity bound on a finite grid

A dimension-free estimate: if each coordinate partition has low
submodularity defect, then every binary partition does. We induct by
restricting and contracting along one atom of one coordinate partition.
Then we descend syntactic budgets to costs on the grid.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Budget
open Set

variable {I J : Type*}

@[expose] public def fiber (i : I) (j : J) : Set (I → J) := {g | g i = j}

namespace Partition
public structure Normal {Ω : Type*} (f : Set Ω → ℝ) : Prop where
  empty : f ∅ = 0
  submod (s t) : f (s ∪ t) + f (s ∩ t) ≤ f s + f t

section
variable {Ω : Type*} {f : Set Ω → ℝ}

def cond (f : Set Ω → ℝ) (b : Set Ω) (s : Set Ω) : ℝ :=
  f (b ∪ s) - f b

theorem Normal.cond_ok (hf : Normal f) (b) : Normal (cond f b) where
  empty := by simp [cond]
  submod s t := by
    have h := hf.submod (b ∪ s) (b ∪ t)
    rw [show (b ∪ s) ∪ (b ∪ t) = b ∪ (s ∪ t) by tauto_set,
        ← union_inter_distrib_left] at h
    unfold cond
    linear_combination h

def res (f : Set Ω → ℝ) (b : Set Ω) (s : Set Ω) : ℝ :=
  f (b ∩ s)

theorem Normal.res_ok (hf : Normal f) (b) : Normal (res f b) where
  empty := by simp [res, hf.empty]
  submod s t := by
    have h := hf.submod (b ∩ s) (b ∩ t)
    rw [show (b ∩ s) ∩ (b ∩ t) = b ∩ (s ∩ t) by tauto_set,
        ← inter_union_distrib_left] at h
    exact h

def Supp (f : Set Ω → ℝ) (U : Set Ω) : Prop :=
  ∀ s t, U ∩ s = U ∩ t → f s = f t

theorem Supp.res_ok {U} (h : Supp f U) (b) : Supp (res f b) (U ∩ b) :=
  fun _ _ e => h _ _ (by rw [← inter_assoc, ← inter_assoc]; exact e)

theorem Supp.cond_ok {U} (h : Supp f U) (b) : Supp (cond f b) (U ∩ bᶜ) := by
  intro s t e
  unfold cond
  rw [h (b ∪ s) (b ∪ t) (by tauto_set)]

def err (f : Set Ω → ℝ) (b s : Set Ω) : ℝ :=
  f s - (res f b s + cond f b s)

theorem err_top (b) : err f b univ = 0 := by simp [err, res, cond]

theorem err_nonneg (hf : Normal f) (b s) : 0 ≤ err f b s := by
  unfold err res cond
  linear_combination hf.submod b s

theorem err_le (hf : Normal f) (b s) : err f b s ≤ err f b bᶜ := by
  have h := hf.submod (b ∩ s) (bᶜ ∩ s)
  have h' := hf.submod (b ∪ s) bᶜ
  rw [show (b ∩ s) ∪ (bᶜ ∩ s) = s by tauto_set,
      show (b ∩ s) ∩ (bᶜ ∩ s) = b ∩ bᶜ by tauto_set] at h
  rw [show (b ∪ s) ∪ bᶜ = b ∪ bᶜ by tauto_set,
      show (b ∪ s) ∩ bᶜ = bᶜ ∩ s by tauto_set] at h'
  unfold err res cond
  linear_combination h + h'

end

variable [Fintype I] [Fintype J]

/-- The grid submodularity estimate. -/
def Good (f : Set (I → J) → ℝ) : Prop :=
  ∀ s, f s + f sᶜ ≤
    f univ + 2 * ∑ i, ((∑ j, f (fiber i j)) - f univ)

variable {f g : Set (I → J) → ℝ}

theorem Good.add (hf : Good f) (hg : Good g) : Good (fun s => f s + g s) := by
  intro s
  simp_rw [Finset.sum_add_distrib, add_sub_add_comm _ _ (f univ), Finset.sum_add_distrib]
  linear_combination hf s + hg s

theorem err_good (hf : Normal f) (i : I) (j : J) : Good (err f (fiber i j)ᶜ) := by
  intro s
  simp only [err_top, zero_add, sub_zero]
  rw [two_mul]
  let r := err f (fiber i j)ᶜ
  have h (x) : r x ≤ ∑ i, ∑ j, r (fiber i j) :=
    calc
      r x ≤ r (fiber i j) := by simpa using err_le hf (fiber i j)ᶜ x
      _ ≤ ∑ j, r (fiber i j) := Finset.single_le_sum (f := fun j => r (fiber i j))
        (fun _ _ => err_nonneg hf _ _) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => err_nonneg hf _ _) (Finset.mem_univ i)
  exact add_le_add (h _) (h _)

theorem singleton_good (hf : Normal f) (x : I → J) (hs : Supp f {x}) : Good f := by
  classical
  intro s
  have yes {s} (hx : x ∈ s) : f s = f univ := hs _ _ (by simp [hx])
  have no {s} (hx : x ∉ s) : f s = 0 := (hs _ ∅ (by simp [hx])).trans hf.empty
  have hat (i) : ∑ j, f (fiber i j) = f univ := by
    rw [Finset.sum_eq_single (x i)]
    · exact yes rfl
    · intro j _ hj
      exact no (Ne.symm hj)
    · simp
  simp_rw [hat, sub_self, Finset.sum_const_zero, mul_zero, add_zero]
  by_cases hx : x ∈ s
  · rw [yes hx, no (notMem_compl_iff.mpr hx), add_zero]
  · rw [no hx, yes (mem_compl hx), zero_add]

theorem good_induction (hf : Normal f) (U) (hs : Supp f U) : Good f := by
  classical
  have hw : WellFounded ((· < ·) : Set (I → J) → _ → _) := wellFounded_lt
  induction U using hw.induction generalizing f with
  | h U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have hz (s) : f s = 0 := (hs _ ∅ (by simp)).trans hf.empty
      simp [Good, hz]
    by_cases h : U ⊆ {x}
    · rw [h.antisymm (singleton_subset_iff.mpr hx)] at hs
      exact singleton_good hf x hs
    obtain ⟨y, hy, hy'⟩ := not_subset.mp h
    have ne : y ≠ x := hy'
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! hh
      exact ne (funext hh)
    let b := (fiber i (x i))ᶜ
    have hxb : x ∉ b := notMem_compl_iff.mpr rfl
    have hyb : y ∈ b := hi
    have hlt : U ∩ b < U := ⟨inter_subset_left, fun h => hxb (h hx).2⟩
    have hlt' : U ∩ bᶜ < U := ⟨inter_subset_left, fun h => (h hy).2 hyb⟩
    have hr := ih _ hlt (hf.res_ok b) (hs.res_ok b)
    have hc := ih _ hlt' (hf.cond_ok b) (hs.cond_ok b)
    have he : Good (err f b) := err_good hf i (x i)
    simpa only [err, sub_add_cancel] using he.add (hr.add hc)

public theorem grid (hf : Normal f) (s : Set (I → J)) :
    f s + f sᶜ ≤ f univ + 2 * ∑ i, ((∑ j, f (fiber i j)) - f univ) :=
  good_induction hf univ (by simp [Supp]) s

end Partition

@[expose] public def Term.event : Term I J → Set (I → J) :=
  Term.eval ∅ univ fiber

namespace Term

theorem exists_singleton [Fintype I] (x : I → J) : ∃ t : Term I J, t.event = {x} := by
  classical
  have h (s : Finset I) : ∃ t : Term I J, t.event = {y | ∀ i ∈ s, y i = x i} := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.top, show univ = _ by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨.inf (.atom i (x i)) t, ?_⟩
      change fiber i (x i) ∩ t.event = _
      rw [ht]
      ext
      simp [fiber]
  obtain ⟨t, ht⟩ := h Finset.univ
  refine ⟨t, ht.trans ?_⟩
  ext
  simp [funext_iff]

public theorem exists_event [Fintype I] [Fintype J] (s : Set (I → J)) :
    ∃ t : Term I J, t.event = s := by
  classical
  have h : s.Finite := s.toFinite
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨.bot, rfl⟩
  | @insert x s _ _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := exists_singleton x
    exact ⟨.sup u t, show u.event ∪ t.event = _ by rw [hu, ht, singleton_union]⟩

end Term

namespace Law
variable {b : Term I J → ℝ}

def push (b : Term I J → ℝ) (s : Set (I → J)) : ℝ :=
  sInf {x | ∃ t : Term I J, t.event = s ∧ b t = x}

theorem push_le (hn : ∀ t, 0 ≤ b t) (t : Term I J) : push b t.event ≤ b t := by
  refine csInf_le ?_ ⟨t, rfl, rfl⟩
  exact ⟨0, by rintro _ ⟨u, _, rfl⟩; exact hn _⟩

theorem le_push [Fintype I] [Fintype J] {s x}
    (h : ∀ t : Term I J, t.event = s → x ≤ b t) : x ≤ push b s := by
  obtain ⟨t, rfl⟩ := Term.exists_event s
  refine le_csInf ⟨_, t, rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

variable [Fintype J] (hb : Law b) (hn : ∀ t, 0 ≤ b t)
include hb hn

theorem push_normal [Fintype I] : Partition.Normal (push b) where
  empty := le_antisymm ((push_le hn .bot).trans hb.bot.le) (le_push fun _ _ => hn _)
  submod s t := by
    rw [← sub_le_iff_le_add]
    apply le_push
    rintro u rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply le_push
    rintro v rfl
    rw [sub_le_iff_le_add']
    exact (add_le_add (push_le hn (u.sup v)) (push_le hn (u.inf v))).trans (hb.submod u v)

theorem push_sum (i : I) (l : List J) (t : Term I J) (ht : t.event = univ) :
    (l.map (fun j => push b (fiber i j) - b (.atom i j))).sum +
      b (l.foldl (fun u j => u.sup (.atom i j)) t) ≤ b t := by
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, add_assoc]
    have e1 : (t.sup (.atom i j)).event = univ := by
      change t.event ∪ fiber i j = _
      rw [ht, univ_union]
    have e2 : (t.inf (.atom i j)).event = fiber i j := by
      change t.event ∩ fiber i j = _
      rw [ht, univ_inter]
    refine (add_le_add le_rfl (ih _ e1)).trans ?_
    have h := push_le hn (t.inf (.atom i j))
    rw [e2] at h
    linear_combination h + hb.submod t (.atom i j)

variable [Fintype I]

theorem push_defect (i : I) :
    (∑ j, push b (fiber i j)) - push b univ ≤ defect b i := by
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  apply le_push
  intro t ht
  have h := push_sum hb hn i Finset.univ.toList t ht
  change _ + b (t.cover i) ≤ _ at h
  rw [hb.cover, Finset.sum_map_toList, Finset.sum_sub_distrib] at h
  unfold defect
  linear_combination h

/-- Final budget inequality, for a quantity bounded above by the syntactic
cost of every term representing the event. -/
public theorem grid {s : Set (I → J)} {x : ℝ}
    (h : ∀ t : Term I J, t.event = s → x ≤ b t) :
    x ≤ b .top + 2 * ∑ i, defect b i := calc
  x ≤ push b s := le_push h
  _ ≤ push b s + push b sᶜ := le_add_of_nonneg_right (le_push fun _ _ => hn _)
  _ ≤ _ := (Partition.grid (push_normal hb hn) s).trans <|
    add_le_add (push_le hn .top) <|
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => push_defect hb hn i) zero_le_two

end Law
end OAI.NumberTheory.BSD.RADCOM.C04.Budget
