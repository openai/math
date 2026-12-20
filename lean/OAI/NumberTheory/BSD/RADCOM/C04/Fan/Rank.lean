module
import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Family
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lengths in a fan

Any monotone valuation on the interval; infinitely many packet labels.
Axioms force codimension proportional to packet depth, by complementary
partitions and additivity.

* `IsFan.rank`, `IsFan.rank_clip` and `IsFan.rank_packetMeet`
* `IsFan.rank_sup`, `IsFan.gap`: formulas against stable cuts.
* `IsFanFam.rank_packetRect`: multiplies codimension by depth fractions.
* `IsStrictOn.fan`: criterion to prove the complement axiom.
* `IsFan.stable_of_gap`: criterion for stability from singleton packet
  inequalities.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

/-- Additivity and nonnegativity on an interval imply linearity. -/
theorem linear_of_add_on {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hn : ∀ x ∈ Icc 0 a, 0 ≤ f x)
    (h : ∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → x + y ≤ a → f (x + y) = f x + f y)
    {x} (hx : x ∈ Icc 0 a) : f x = f a * (x / a) := by
  let g t := f t - f a * (t / a)
  have ga : g a = 0 := by dsimp [g]; rw [div_self ha.ne', mul_one, sub_self]
  have hadd {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x + y ≤ a) :
      g (x + y) = g x + g y := by dsimp [g]; rw [h hx hy hle]; ring

  have hc {x} (hx : x ∈ Icc 0 a) : a - x ∈ Icc 0 a :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hp {x} (hx : x ∈ Icc 0 a) : g (a - x) + g x = 0 := by
    rw [← hadd (hc hx).1 hx.1 (sub_add_cancel ..).le, sub_add_cancel, ga]
  have bd : BddBelow (g '' Icc 0 a) := by
    use -f a
    rintro _ ⟨t,ht,rfl⟩
    exact (zero_sub _).ge.trans (sub_le_sub (hn t ht)
      (mul_le_of_le_one_right (hn a ⟨ha.le,le_rfl⟩) ((div_le_one ha).mpr ht.2)))
  let b := sInf (g '' Icc 0 a)
  have lb {t} (ht : t ∈ Icc 0 a) : b ≤ g t :=
    csInf_le bd (mem_image_of_mem _ ht)
  have half : b / 2 ≤ b := by
    refine le_csInf ⟨_,mem_image_of_mem g hx⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total (t+t) a with hle | hle
    · have ht' : t + t ∈ Icc 0 a := ⟨add_nonneg ht.1 ht.1, hle⟩
      linarith only [lb ht', hadd ht.1 ht.1 hle]
    · have ht' : t - (a - t) ∈ Icc 0 a :=
        ⟨sub_nonneg.mpr (sub_le_iff_le_add.mpr hle), (sub_le_self _ (hc ht).1).trans ht.2⟩
      have he := hadd ht'.1 (hc ht).1 ((sub_add_cancel ..).le.trans ht.2)
      rw [sub_add_cancel] at he
      linarith only [he, hp ht, lb ht']
  apply sub_eq_zero.mp
  change g x = 0
  linarith only [half, lb hx, lb (hc hx), hp hx]

variable {L M : Type*} [Lattice L] [Lattice M]
  {lo hi x y z u v : L} {Λ Λ' Λ'' ι κ : Type*}
  {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {s t : Finset Λ} {d e : Λ → ℝ}
  {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L}
  {r : L → ℝ}

theorem IsComplOn.val (h : IsComplOn lo hi x y) (hr : IsValOn lo hi r) :
    r lo + r hi = r x + r y := by
  rw [← h.inf, ← h.sup]
  exact hr.val h.left h.right

namespace IsFan

section
variable [Infinite Λ] (h : IsFan lo hi a P) (hr : IsValOn lo hi r)
include h hr

/-- Short packet meets have the length of a singleton of same total depth:
compare them via a common complement. -/
theorem rank_packetMeet_short (hd : ∀ i ∈ s, 0 ≤ d i) (htot : s.sum d ≤ a) (i) :
    r (packetMeet hi P s d) = r (P i (s.sum d)) := by
  classical
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (insert i s)
  simp only [Finset.mem_insert, not_or] at hj
  have p := h.pair_one hj.2 (sub_nonneg.mpr htot) hd (sub_add_cancel ..)
  have q := h.pair_two hj.1 (sub_nonneg.mpr htot) (Finset.sum_nonneg hd) (sub_add_cancel ..)
  exact add_left_cancel (((h.compl p).val hr).symm.trans ((h.compl q).val hr))

theorem rank (i) (hb : b ∈ Icc 0 a) :
    r hi - r (P i b) = (r hi - r lo) * (b / a) := by
  rw [← h.full i]
  refine linear_of_add_on h.pos (fun t => r hi - r (P i t))
    (fun t _ => sub_nonneg.mpr (hr.mono (h.mem i t) hr.right (h.le_hi ..))) ?_ hb
  intro x y hx hy hle
  classical
  obtain ⟨j,hji⟩ := exists_ne i
  have hnot : i ∉ ({j} : Finset Λ) := by simpa using hji.symm
  let d k := if k = i then x else y
  have di : d i = x := ite_eq_left rfl
  have ds : ({j} : Finset Λ).sum d = y :=
    (Finset.sum_singleton ..).trans (ite_eq_right hji)
  have dt : ({i,j} : Finset Λ).sum d = x + y :=
    (Finset.sum_insert hnot).trans (congrArg₂ (· + ·) di ds)
  have hd (k) : 0 ≤ d k := by dsimp [d]; split <;> assumption
  have hr₁ := h.rank_packetMeet_short hr (fun k _ => hd k)
    (ds.le.trans ((le_add_of_nonneg_left hx).trans hle)) i
  have hr₂ := h.rank_packetMeet_short hr (fun k _ => hd k) (dt.le.trans hle) i
  rw [ds] at hr₁
  rw [packetMeet_insert, di, dt] at hr₂
  have hs := h.sup_packetMeet hnot hx (fun k _ => hd k) (by rwa [ds])
  have hv := hr.val (h.mem i x) (h.packetMeet_mem {j} d)
  rw [hs, hr₂, hr₁] at hv
  linarith only [hv]

theorem rank_clip (i b) :
    r hi - r (P i b) = (r hi - r lo) * (min (max b 0) a / a) := by
  rw [← h.clip i b]
  exact h.rank hr i ⟨le_min (le_max_right ..) h.pos.le, min_le_right ..⟩

theorem rank_packetMeet (s d) :
    r hi - r (packetMeet hi P s d) =
      (r hi - r lo) * (min (∑ i ∈ s, max (d i) 0) a / a) := by
  obtain ⟨e,he,hs,heq⟩ := h.exists_short s d
  have hle := hs.le.trans (min_le_right ..)
  obtain ⟨i⟩ := (inferInstance : Nonempty Λ)
  rw [heq, ← hs, h.rank_packetMeet_short hr he hle i]
  exact h.rank hr i ⟨Finset.sum_nonneg he, hle⟩

variable (hu : FanStable lo hi a P u)
include hu

theorem gap (i b) :
    rankGap r u (P i b) = (r u - r lo) * (min (max b 0) a / a) :=
  (h.lower hu).rank_clip (hr.below hu.mem) i b

theorem gap_packetMeet (s d) :
    rankGap r u (packetMeet hi P s d) =
      (r u - r lo) * (min (∑ i ∈ s, max (d i) 0) a / a) := by
  rw [rankGap, ← packetMeet_lower hu.mem.2]
  exact (h.lower hu).rank_packetMeet (hr.below hu.mem) s d

theorem rank_sup (i b) :
    r hi - r (u ⊔ P i b) = (r hi - r u) * (min (max b 0) a / a) := by
  rw [← sub_sub_sub_cancel_right (r hi) (r u) (r lo), sub_mul,
    ← h.rank_clip hr i b, ← h.gap hr hu i b, hr.gap_eq_sup hu.mem (h.mem i b),
    sub_sub_sub_cancel_right]

theorem rank_sup_packetMeet (s d) :
    r hi - r (u ⊔ packetMeet hi P s d) =
      (r hi - r u) * (min (∑ i ∈ s, max (d i) 0) a / a) := by
  rw [← sub_sub_sub_cancel_right (r hi) (r u) (r lo), sub_mul,
    ← h.rank_packetMeet hr s d, ← h.gap_packetMeet hr hu s d,
    hr.gap_eq_sup hu.mem (h.packetMeet_mem ..), sub_sub_sub_cancel_right]

end
end IsFan

namespace IsFanFam

variable [Infinite Λ] (h : IsFanFam lo hi C w F) (hr : IsValOn lo hi r)
  {S : Finset ι}
include h hr

theorem rank_packetRect (hu : FamStable lo hi C w F u) (hs : ↑S ⊆ C) (g f) :
    r hi - r (packetRect u F S g f) =
      (r hi - r u) * ∏ i ∈ S, (min (max (f i) 0) (w i) / w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hne ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    have hv := h.packetRect_stable hs.1 (hu.stable hs.1) hs.2 hne g f
    rw [packetRect_insert, Finset.prod_insert hne, sup_comm,
      (h.fan hs.1).rank_sup hr hv, ih hs.2, mul_right_comm, mul_assoc]

theorem gap_packetRect (hu : FamStable lo hi C w F u)
    (hv : FamStable lo hi C w F v) (hs : ↑S ⊆ C) (g f) :
    rankGap r v (packetRect u F S g f) =
      rankGap r v u * ∏ i ∈ S, (min (max (f i) 0) (w i) / w i) := by
  rw [hr.gap_eq_sup hv.mem (h.packetRect_mem hu.mem hs g f),
    ← packetRect_sup, hr.gap_eq_sup hv.mem hu.mem,
    ← sub_sub_sub_cancel_left (r u) (r (v ⊔ u)) (r hi),
    sub_mul, ← h.rank_packetRect hr hu hs g f,
    ← h.rank_packetRect hr (hv.sup hu) hs g f, sub_sub_sub_cancel_left]

end IsFanFam

/-- Fan criterion: single-packet lower bounds, plus vanishing of
full-depth packet meets. -/
theorem IsStrictOn.fan (hr : IsStrictOn lo hi r) (ha : 0 < a)
    (mem : ∀ i t, P i t ∈ Icc lo hi)
    (anti : ∀ i, Antitone (P i))
    (bd : ∀ i, ∀ t ∈ Icc 0 a, r hi - r (P i t) ≤ (r hi - r lo) * (t / a))
    (vanish : ∀ (s : Finset Λ) d, (∀ i ∈ s, 0 ≤ d i) → s.sum d = a →
      packetMeet hi P s d ≤ lo) :
    IsFan lo hi a P := by
  classical
  have m (s d) : packetMeet hi P s d ∈ Icc lo hi :=
    fmeet_mem_Icc hr.right fun _ _ => mem ..
  have aux (s : Finset Λ) (d : Λ → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) (hs : s.sum d ≤ a) :
      r hi - r (packetMeet hi P s d) ≤ (r hi - r lo) * (s.sum d / a) := by
    rw [← rankGap_of_ge _ (packetMeet_le_hi ..)]
    refine (hr.gap_fmeet_right hr.right hr.right (fun _ _ => mem ..)).trans ?_
    rw [rankGap_self, zero_add, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [rankGap_of_ge _ (mem i _).2]
    rw [← div_eq_mul_inv]
    exact bd i _ ⟨hd i hi, (Finset.single_le_sum hd hi).trans hs⟩
  refine ⟨hr.le,ha,mem,anti,?_,?_,?_⟩
  · intro i
    have h := bd i 0 ⟨le_rfl,ha.le⟩
    rw [zero_div, mul_zero] at h
    exact hr.eq_of_le (mem i _) hr.right (mem i _).2 (sub_nonpos.mp h)
  · intro i
    have h := vanish {i} (fun _ => a) (fun _ _ => ha.le) (Finset.sum_singleton ..)
    rw [packetMeet, fmeet_singleton, inf_eq_left.mpr (mem i _).2] at h
    exact h.antisymm (mem i _).1
  · intro x y hp
    obtain ⟨s,t,d,hdj,hs,ht,htot,rfl,rfl⟩ := fanPair_iff.mp hp
    have hv := vanish (s ∪ t) d (fun i hi => (Finset.mem_union.mp hi).elim (hs i) (ht i))
      ((Finset.sum_union hdj).trans htot)
    rw [packetMeet_union] at hv
    have he := hv.antisymm (le_inf (m s d).1 (m t d).1)
    refine ⟨he,hr.eq_of_le (sup_mem_Icc (m s d) (m t d)) hr.right
      (sup_le (m s d).2 (m t d).2) ?_⟩
    have hr' := hr.val (m s d) (m t d)
    rw [he] at hr'
    have hb := add_le_add
      (aux s d hs ((le_add_of_nonneg_right (Finset.sum_nonneg ht)).trans htot.le))
      (aux t d ht ((le_add_of_nonneg_left (Finset.sum_nonneg hs)).trans htot.le))
    rw [← mul_add, ← add_div, htot, div_self ha.ne', mul_one] at hb
    linarith only [hr', hb]

namespace IsFan

variable (h : IsFan lo hi a P)
include h

theorem stable_of_lower (hu : u ∈ Icc lo hi)
    (hf : IsFan lo u a (fun g t => u ⊓ P g t)) :
    FanStable lo hi a P u :=
  ⟨hu, fun hp => (h.compl hp).splits hu
    (hf.compl ((fanPair_lower_iff hu.2).mpr ⟨_,_,hp,rfl,rfl⟩)).sup.ge⟩

theorem stable_of_gap (hr : IsStrictOn lo hi r) (hu : u ∈ Icc lo hi)
    (bd : ∀ i, ∀ t ∈ Icc 0 a, rankGap r u (P i t) ≤ (r u - r lo) * (t / a)) :
    FanStable lo hi a P u := by
  apply h.stable_of_lower hu
  refine (hr.below hu).fan h.pos
    (fun _ _ => ⟨le_inf hu.1 (h.lo_le ..),inf_le_left⟩)
    (fun i _ _ hle => inf_le_inf le_rfl (h.anti i hle)) bd ?_
  intro s d hd hs
  rw [packetMeet_lower hu.2, h.packetMeet_eq_lo hd hs]
  exact inf_le_right

-- Also available: the same criterion with the equivalent upper
-- bound for the sum with a packet, i.e. lower bound on its codimension.

theorem stable_of_sup [Infinite Λ] (hr : IsStrictOn lo hi r) (hu : u ∈ Icc lo hi)
    (bd : ∀ i, ∀ t ∈ Icc 0 a, (r hi - r u) * (t / a) ≤ r hi - r (u ⊔ P i t)) :
    FanStable lo hi a P u := by
  apply h.stable_of_gap hr hu
  intro i t ht
  rw [hr.gap_eq_sup hu (h.mem i t)]
  linarith only [h.rank hr.toIsValOn i ht, bd i t ht]

theorem stable_of_inf (hr : IsStrictOn lo hi r) (hu : u ∈ Icc lo hi)
    (bd : ∀ i, ∀ t ∈ Icc 0 a,
      (r u - r lo) * (1 - t / a) ≤ r (u ⊓ P i t) - r lo) :
    FanStable lo hi a P u := by
  apply h.stable_of_gap hr hu
  intro i t ht
  rw [rankGap]
  linarith only [bd i t ht]

end IsFan
end OAI.NumberTheory.BSD.RADCOM
