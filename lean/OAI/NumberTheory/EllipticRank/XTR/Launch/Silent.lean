module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Stock

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

namespace Stock

open Classical in
@[internal] def queue (j : ℕˢ) : HFinset Dot :=
  ★[f:=(inferInstance : HFinite Dot)](
    letI := f
    (Set.finite_univ.subset (Set.subset_univ {w | w.1.val < j})).toFinset)

@[simp] theorem queue_zero : queue 0 = ∅ := by standardize; simp

theorem append (j : Block) :
    ∃ p, Rect (queue (hval j)) (queue (hval j+1))
      (himage p (ink full)) ∅ := by
  unfold Rect
  let k := first
  let p : HPerm Dot := ★(Equiv.prodCongr (Equiv.swap k j) (Equiv.refl _))
  refine ⟨p,?_⟩
  standardize; rintro ⟨i,x⟩
  simp
  by_cases e : i = j
  · simp [e]
  · left
    refine ⟨by omega,fun h => e ?_⟩
    exact (Equiv.swap _ j).injective (h.symm.trans (Equiv.swap_apply_right ..).symm)

theorem card_bound (s : HFinset Dot) :
    (HFinset.card s : ℝˢ) ≤ repeats * (2 * (N : ℝˢ)) := by
  standardize; simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ s)

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

local instance : G.Small Block := Scale.small_hFin (by trop)

variable (Z : (room T pos).Ray) (fixed : ∀ p, Z.pull p = Z) (m : Z.Mild (nGoal G))
include fixed m

theorem silent_step (i : Block) :
    Z.pair (z.X full) ≤ₐ[rich G] Z.pair (z.pool (queue (hval i+1))) -
      Z.pair (z.pool (queue (hval i))) := by
  obtain ⟨p,r⟩ := append i
  have a := (z.skew r).near
  rw [z.none, Ray.plus_zero] at a
  have h : Z.Mild (rich G) := by rtrop
  obtain ⟨g,b⟩ := z.perm p (ink full)
  have c := b.pair_r h
  have d := Z.pull_pair g (z.pool (himage p (ink full)))
  rw [fixed] at d; rw [d] at c
  unfold X
  trop only [a.pair_r h,c,Z.super (z.pool (queue (hval i))) (z.pool (himage p (ink full)))]

theorem silent : Z.pair (z.X full) ≤ₐ[ruby G] 0 := by
  have h : G.res (hcard Block) * Z.pair (z.X full)
      ≤ₐ[rich G] Z.pair (z.pool (queue repeats)) - Z.pair (z.pool (queue 0)) := by
    rw [← Scale.sum_const, ← (show Legal (fun j => Z.pair (z.pool (queue j))) by legal).sum_step]
    have sm : G.res (hcard Block) ≼ₐ[rich G] 1 := by rtrop
    focus_sum; exact z.silent_step Z fixed m
  rw [queue_zero,z.none,Ray.pair_zero,sub_zero,hcard_hFin] at h
  xrtrop only [h,Z.cs (z.pool (queue repeats)),z.rise (queue repeats),card_bound (queue repeats),m]
