module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Full anchoring by guards

If on some collection of axes, at least as many as there are cuts,
we have a unilateral guard on the slot, then we can make arbitrary
gains there, and spectator cuts (any pin on an axis outside the
collection) are nonzerodivisors.

Used to get injectivity on the modified slot for window pins of spectators.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P2

variable {C : Type*} [Category* C]

section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [HasZeroMorphisms C]
variable {F : T ⥤ C} {p q : Cut T}

/-- Killing one of two Cartesian cuts inverts the other. -/
theorem CartSq.iso_of_killed_left (h : CartSq F p q) (hp : QSlot.Killed F p)
    (x) : IsIso (QSlot.inc F q x) := by
  have e : x - q + p.val + q.val = x + p.val := by
    rw [add_right_comm,sub_add_cancel]
  have hk : IsPullback (F.map (stepR (x-q) p)) (QSlot.inc F q x)
      (F.map (homOfLE ((le_add_of_nonneg_right q.property).trans e.le)))
      (F.map (stepR x p)) :=
    h.at' rfl (sub_add_cancel ..) e _ _ _ _
  rw [hp.eq_zero (stepR _ p) le_rfl, hp.eq_zero (stepR x p) le_rfl] at hk
  refine ⟨hk.lift 0 (𝟙 _) (by simp), ?_, ?_⟩
  · apply hk.hom_ext <;> simp
  · simp

end

section

variable {I P S : Type*} {W : Type}
variable [Abelian C]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
variable [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite I] [LinearOrder I]
variable {r : RayData I W (Twist I P S)}
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable {X : Sh I (Twist I P S) C} {ps : List (Cut (Twist I P S))}
variable [PoleSite P]

omit [Apart S] [Nulls S] [Mass S W] in
lemma Chinese.guard_move (h : Chinese (RΓ X)) (hx : r.IsSheaf X)
    (hp : QSlot.Regular X ps)
    {i : I} {p : Cut P} (hg : QSlot.Killed (QSlot X ps) (unaryCut i p))
    {d : W} (hd : 0 ≤ d) :
    Move Twist.rectangleHom (RΓ X) ps (unitVec i d) := by
  obtain ⟨q,hq,ha,rfl⟩ := PoleSite.fresh p.property hd
  exact Move.mark (p := ⟨q,hq⟩) ((hx.iso_qslot_iff hp).mp fun x =>
    (hp.crt hx (h i ha)).1.iso_of_killed_left hg x)

theorem Chinese.reg_of_guards (h : Chinese (RΓ X))
    (hx : r.IsSheaf X) (he : EventualInertia Twist.rectangleHom (RΓ X))
    (hp : QSlot.Regular X ps)
    (A : Set I) (ha : ps.length ≤ A.ncard)
    (hg : ∀ i ∈ A, ∃ p, QSlot.Killed (QSlot X ps) (unaryCut i p))
    {j : I} (hj : j ∉ A) (q : Cut P) :
    QSlot.Reg (QSlot X ps) (unaryCut j q) := by
  let qs := unaryCut j q :: ps
  have he' (d) := he.lower_of_gain qs (insert j A) (by
    intro b
    choose c h0 hb using fun i => exists_ge_ge 0 (b i)
    classical
    have hf := (insert j A).toFinite
    refine ⟨∑ i ∈ hf.toFinset, unitVec i (c i), Move.sum ?_, ?_⟩
    · intro i hi
      rcases hf.mem_toFinset.mp hi with rfl | hi
      · exact h.mark_move List.mem_cons_self (h0 _)
      obtain ⟨_,hg⟩ := hg i hi
      exact (h.guard_move hx hp hg (h0 i)).subperm List.subperm_cons_self
    · intro i hi; rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (hf.mem_toFinset.mpr hi)]
      · simpa using hb i
      · exact fun k _ h => unitVec_ne h.symm _) d
  refine hx.reg_qslot hp (fun d => ?_)
  rw [CochainComplex.isGE_iff]
  intro n hn
  apply (CochainComplex.isGE_iff _ _).mp (he' d)
  rw [Set.ncard_insert_of_notMem hj]
  simp only [qs,List.length_cons]
  omega

end
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
