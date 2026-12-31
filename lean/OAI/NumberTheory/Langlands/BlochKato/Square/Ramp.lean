module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SingleLift
public import OAI.NumberTheory.Langlands.BlochKato.Square.Axis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor

/-!
# Representative for a unary constraint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable (A : Slots G ι S)

def Often (P Q : Post G ι) (a : Cut S) : Prop :=
  {j | ¬ Fills A P Q a j}.Countable

structure Ramp (i : Bool) (D : A.Divisor) (P Q : Post G ι) (a : Cut S) : Prop
    extends Epic A P Q a where
  width : Q.w = P.w - Pi.single i D.deg
  often : Often A P Q a
  ker : a.ker = P.axis i D
  tri (f) : a.image (P.triAge A f) = Q.triAge A f
  passive (E : A.Divisor) : a.image (P.axis (!i) E) = Q.axis (!i) E
  main (E : A.Divisor) : a.rev.image (Q.axis i E) = P.axis i (D + E)

variable {A} {i : Bool} {D : A.Divisor} {P Q : Post G ι}

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι] [DivisorTheory]
variable (h : A.Scene)
include h

private theorem Solo.ramp {a} (u : Solo A i P Q a) (ha : D.Rep (P.get i) (Q.get i) a) :
    Ramp A i D P Q (singleLift A i P Q a) where
  toEpic := u.epic
  width := by
    funext l
    rcases show l = i ∨ l = (!i) by cases l <;> cases i <;> simp with e|e <;> subst l
    · simpa [Post.w] using ha.width
    · simp [Post.w,u.same]
  often := (ha.good.countable h).mono (fun _ hj k => hj (u.fills k))
  ker := by rw [u.ker,ha.ker]; rfl
  tri := u.triAge
  passive E := u.image_passive E (E.has _) (E.supports _)
  main E := by
    let := h.divisorAlgebra
    have s := (Slots.DivisorAlgebra.isSum D E).apply ha
    unfold Post.axis Post.cyl singleLift Slots.auxBox
    rw [s,u.same,← Ivl.wk_rev]
    exact u.act.horiz.hom.rel.rev.image_wk (E.has _) (A.bare_obj _) u.act.dr' u.act.dp'
      u.act.da'.revK (E.apart (u.act.mob.apart_obj u.act.dr.symm).symm)
    exact A.bare_obj _

theorem exists_ramp (hp : D.deg < P.w i) : ∃ Q a, Ramp A i D P Q a := by
  obtain ⟨X,m,_,_⟩ := Post.exists_mp G (Classical.ofNonempty : ι) D.nonneg
  let Q := P.cut (Pi.single i X)
  have same : Q.get (!i) = P.get (!i) := by simp [Q]
  have hw : (Q.get i).width = (P.get i).width - D.deg := by
    rw [show Q.get i = (P.get i).cut X by simp [Q], Chart.width_cut,m]
  have dp : Apart (P.get (!i)) (P.get i) := Chart.apart_iff.mpr (P.wire_ne i).symm
  have dq : Apart (P.get (!i)) (Q.get i) := by
    rw [← same]; exact Chart.apart_iff.mpr (Q.wire_ne i).symm
  obtain ⟨a,ha,da⟩ := D.fresh_rep_to h dp dq hw (by rw [hw]; exact sub_pos.mpr hp)
  exact ⟨Q,_,Solo.ramp h ⟨h.toSeams,same,ha.good,da⟩ ha⟩


omit h [DivisorTheory] in
section
variable {I J : Ivl S} {a X Y : Cut S} (ha : a.Epic I J)

include ha

theorem residual (hx : I.Has X) :
    I.hi.gap (X ⊔ a.ker) = J.hi.gap (a.image X) := by
  rw [← ha.hom.gap_image I.has_hi hx,ha.image_hi]

theorem preimage_sup (hx : J.Has X) (hy : J.Has Y) :
    a.rev.image (X ⊔ Y) = a.rev.image X ⊔ a.rev.image Y := by
  let hx' := ha.rel.rev.has_image X
  let hy' := ha.rel.rev.has_image Y
  have t := ha.hom.rev_image_image (hx'.sup hy')
  rw [ha.hom.image_sup hx',ha.image_rev_image hx,ha.image_rev_image hy] at t
  have k : a.ker ≤ a.rev.image Y :=
    calc a.ker = a.rev.image J.lo := by rw [ha.rel.rev.image_lo,Cut.mulVal_rev]
         _ ≤ _ := Cut.image_mono le_rfl hy.1
  rw [t,sup_assoc,sup_eq_left.mpr k]

end

omit h [DivisorTheory] in
theorem vol_eq_zero {w : Width} {i} (hw : w i ≤ 0) : vol w = 0 := by
  unfold vol
  cases i <;> rw [max_eq_right hw] <;> simp

theorem axis_residual (P : Post G ι) (i : Bool) (D : A.Divisor) :
    (P.box A).hi.gap (P.axis i D) = vol (P.w - Pi.single i D.deg) := by
  rcases lt_or_ge D.deg (P.w i) with hw|hw
  · obtain ⟨R,a,r⟩ := exists_ramp h hw
    rw [← r.ker, ← r.width, ← R.rk_box h.toSeams,
      ← r.hom.size_image_eq_gap (Ivl.has_hi _),r.toEpic.epic.image_hi,Ivl.size_hi]
  · rw [P.axis_full i hw,Cut.gap_self,vol_eq_zero (i := i)]
    simpa

end OAI.NumberTheory.Langlands.BlochKato.Square
