module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Voice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
public import OAI.NumberTheory.Langlands.Finset.Direct

/-! The generic image of one voice. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable {t} {U : t.Voice} {u v w ρ : ℝ}

abbrev note (U : t.Voice) (I : Box L) : t.Screen := fun w => (t.emitG I w).push (U I w)

lemma debit_slot (t : Cable B L) {I} (h : t.mass I ≤ w) : Debit (t.S I w) :=
  Debit.of_mono ((t.S I w).integral_map _ (t.emit I w)) (t.inject I h)
    (t.neutral ((t.mass_pos I).le.trans h)).nonpos

lemma Steady.note_head (f : Steady U) (I) (h : 0 ≤ u) (k : u ≤ v) :
    (t.head u v).push (note U I v) = note U I u := by
  rw [←Mor.seq_push,t.high I h k,Mor.seq_push,f.lft_eq I h k]

lemma Steady.note_tail (f : Steady U) (I) (h : 0 ≤ u) (k : u ≤ v) :
    (t.tail u v).push (note U I v) = note U I u := by
  rw [←Mor.seq_push,t.low I h k,Mor.seq_push,f.rgt_eq I h k]

namespace Smooth
variable (f : Smooth U ρ)
include f

lemma nn (I : Box L) : 0 ≤ ρ := by
  apply nonneg_of_mul_nonneg_right _ (t.mass_pos I)
  rw [←f.size I le_rfl]
  exact le_trans (Sb.rk_bot _).symm.le (rk_mono bot_le)

lemma wide {I} (h : t.mass I ≤ w) : rk (note U I w) = t.mass I * ρ := by
  rw [note, kept (t.inject I h), f.size I ((t.mass_pos I).le.trans h)]

lemma subnote {I K} (k : K ≤ I) (h : 0 ≤ w) : note U K w ≤ note U I w := by
  unfold note
  rw [←t.law.res_emit k h,Mor.seq_push]
  exact Mor.push_mono _ (f.sub k h)

end Smooth

variable {ι : Type*}

structure Festival (s : Finset ι) (k : ι → Box L) : Prop where
  apart : (s : Set ι).PairwiseDisjoint (fun i => (k i).band.region)

namespace Festival

open Langlands

variable {s : Finset ι} {k : ι → Box L} (h : Festival s k)

lemma wide (b : ∑ i ∈ s, t.mass (k i) ≤ w) {i} (hi : i ∈ s) :
    t.mass (k i) ≤ w :=
  (Finset.single_le_sum (f:=fun j => t.mass (k j)) (fun _ _ => (t.mass_pos _).le) hi).trans b

include h

lemma unique : Set.InjOn k (s : Set ι) := by
  intro i hi j hj e
  by_contra n
  have d : Disjoint (k i).band.region (k j).band.region := h.apart hi hj n
  rw [e] at d
  exact Set.disjoint_left.mp d (k j).band.hi_mem (k j).band.hi_mem

lemma apart_song (b : ∑ i ∈ s, t.mass (k i) ≤ w) :
    s.SupIndep (fun i => t.song (k i) w) := by
  classical
  have a : ((s.image k : Finset _) : Set (Box L)).PairwiseDisjoint (·.band.region) := by
    rw [Finset.coe_image]
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ n
    exact h.apart hi hj (ne_of_apply_ne _ n)
  have m : ∑ I ∈ s.image k, t.mass I ≤ w := by rwa [Finset.sum_image h.unique]
  have e := t.law.together a m
  rw [Finset.sup_image,Finset.sum_image h.unique, Finset.mul_sum] at e
  apply Finset.supIndep_of_sum_le_rk_sup (Sb.rk_bot _)
  exact le_trans (Finset.sum_le_sum fun _ j => (t.song_size _ (wide b j)).le) e.ge

lemma chorus (b : ∑ i ∈ s, t.mass (k i) ≤ w) (U : ∀ i, (t.S (k i) w).Cut) :
    rk (s.sup fun i => (t.emitG (k i) w).push (U i)) = ∑ i ∈ s, rk (U i) := by
  have h' : s.SupIndep (fun i => (t.emitG (k i) w).push (U i)) :=
    (h.apart_song b).mono fun _ _ => by unfold song; rw [←Mor.push_top]; exact Mor.push_mono _ le_top
  rw [h'.rk_sup (Sb.rk_bot _)]
  exact Finset.sum_congr rfl (fun _ j => kept (t.inject _ (wide b j)) _)


end Festival

abbrev Cleave (I : Box L) (s : Finset (FBand L)) :=
  FBand.Partition s I.band.lo I.band.hi

lemma cleave_festival {I : Box L} {s} (h : Cleave I s) :
    Festival s I.withBand := ⟨h.disjoint⟩

lemma cleave_sum (t : Cable B L) {I} {s} (h : Cleave I s) :
    ∑ k ∈ s, t.mass (I.withBand k) = t.mass I := by
  simp only [Reed.mass,Box.mass,Box.withBand_band,Box.withBand_age,←Finset.sum_div,
    ←Finset.mul_sum,h.sum_len]
  rfl

lemma cleave_sub {I : Box L} {s} (h : Cleave I s) {k} (j : k ∈ s) :
    I.withBand k ≤ I := ⟨h.bound j,le_rfl⟩

lemma Smooth.chop (f : Smooth U ρ) {I} {s} (h : Cleave I s) (b : t.mass I ≤ w) :
    s.sup (fun k => note U (I.withBand k) w) = note U I w := by
  have p := (t.mass_pos I).le.trans b
  apply eq_of_le_of_rk_ge (Finset.sup_le fun k j => f.subnote (cleave_sub h j) p)
  rw [f.wide b]
  exact le_of_eq (by
    refine Eq.trans ?_ ((cleave_festival h).chorus ((t.cleave_sum h).trans_le b)
      (fun k => U (I.withBand k) w)).symm
    simp only [f.size _ p, ←Finset.sum_mul, t.cleave_sum h])

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
