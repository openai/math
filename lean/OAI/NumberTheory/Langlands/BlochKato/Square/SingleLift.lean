module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
import OAI.NumberTheory.Langlands.CutMetric
import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Lift a single-axis map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable (A : Slots G ι S) (i : Bool) (P Q : Post G ι)

structure Solo (a : Cut S) : Prop where
  seams : A.Seams
  same : Q.get (!i) = P.get (!i)
  good : A.Good (P.get i) (Q.get i) a
  apart : Apart (P.get (!i)) a

abbrev singleLift (a : Cut S) :=
  A.auxBox (P.get (!i)) (P.get i) (Q.get i) a

namespace Solo

variable {A i P Q} {a} (u : Solo A i P Q a)
include u

theorem act : A.Act (P.get (!i)) (P.get i) (Q.get i) a where
  gen := u.seams.toGenerated
  horiz := u.good.horizontal
  dp := Chart.apart_iff.mpr (P.wire_ne i).symm
  dr := by rw [← u.same]; exact Chart.apart_iff.mpr (Q.wire_ne i).symm
  da := u.apart

local notation "w" => singleLift A i P Q a

theorem hom : (w).Hom (P.box A) (Q.box A) := by
  rw [P.box_eq A i,Q.box_eq A i,u.same]
  exact u.act.hom

theorem ker : (w).ker = P.cyl A i a.ker := u.act.ker

theorem image {x} (hx : (A.obj (P.get i)).Has x) (dx : Apart (P.get (!i)) x) :
    (w).image (P.cyl A i x) = Q.cyl A i (a.image x) := by
  unfold Post.cyl; rw [u.same]
  exact u.act.horiz.hom.rel.image_wk hx (A.bare_obj _) u.act.dp' u.act.dr' u.act.da'
    (u.act.mob.apart_obj dx.symm).symm

theorem image_passive (f : Chart G ι → Cut S)
    (hf : (A.obj (P.get (!i))).Has (f (P.get (!i))))
    (sf : Supports {(P.get (!i)).wire} (f (P.get (!i)))) :
    (w).image (P.cyl A (!i) (f (P.get (!i)))) = Q.cyl A (!i) (f (Q.get (!i))) := by
  have d {y : Ivl S} : Apart (P.get (!i)) y →
      Apart (A.obj (P.get (!i)),f (P.get (!i))) y :=
    fun dy => ((u.act.mob.apart_obj dy.symm).prod
      ((apart_singleton.mpr (Chart.apart_right.mp dy.symm)).of_support
        (Local.singleton _) sf)).symm
  have p := d (u.act.mob.apart_obj u.act.dp)
  have q := d (u.act.mob.apart_obj u.act.dr)
  have da := u.apart.symm
  have da' := ((u.act.mob.apart_obj da).prod
    ((apart_singleton.mpr (Chart.apart_right.mp da)).of_support
      (Local.singleton _) sf)).symm
  have e := u.act.horiz.hom.image_rect (Ivl.has_hi _) hf (A.bare_obj _) p q da' p.hiK
  rw [(u.good.epic u.seams.mds).image_hi,Ivl.rect_hi_left,Ivl.rect_hi_left] at e
  unfold Post.cyl
  rw [Bool.not_not,u.same]
  exact e

theorem image_slot (X) :
    (w).image (P.slot A i X) = Q.cyl A i (a.image (A.slot (P.get i) X)) :=
  u.image (u.seams.mds.has_slot ..) (u.act.mob.apart_slot u.act.dp X)

theorem image_slot' (X) : (w).image (P.slot A (!i) X) = Q.slot A (!i) X :=
  u.image_passive (fun r => A.slot r X) (u.seams.mds.has_slot ..)
    (u.act.mob.supports_slot _ _)

theorem epic : Epic A P Q w where
  hom := u.hom
  slot l X := by
    rcases show l = i ∨ l = (!i) by cases l <;> cases i <;> simp with hl|hl <;> subst l
    · rw [u.image_slot X]
      exact Q.cyl_mono A i (u.act.horiz.slot_le X)
    · exact (u.image_slot' X).le
  ran := by
    rw [← u.hom.rel.image_hi, ← P.cyl_hi A i,u.image (Ivl.has_hi _)
      (u.act.mob.apart_obj u.act.dp).hiK,(u.good.epic u.seams.mds).image_hi,Q.cyl_hi]

theorem fills {j} (hj : A.OntoAt (P.get i) (Q.get i) a j) : Fills A P Q w j := by
  intro l f
  rcases show l = i ∨ l = (!i) by cases l <;> cases i <;> simp with hl|hl <;> subst l
  · rw [u.image_slot,hj f]; rfl
  · exact u.image_slot' _

theorem tri (f) : (w).image (P.tri A f) = Q.tri A f := by
  have t (g) : (w).image (A.tri (P.get i) (P.get (!i)) g) =
      A.tri (Q.get i) (Q.get (!i)) g := by
    rw [u.same]
    exact u.act.tri_eq u.good g
  cases i
  · rw [Post.tri,Post.tri,← A.tri_dual,← A.tri_dual Q.h Q.v]
    exact t _
  · exact t _

open _root_.Filter

theorem triAge (f) : (w).image (P.triAge A f) = Q.triAge A f := by
  refine tendsto_nhds_unique ?_ (Q.tendsto_trunc A f)
  have t := (Cut.continuous_image.tendsto (w,P.triAge A f)).comp
    (tendsto_const_nhds.prodMk_nhds (P.tendsto_trunc A f))
  exact t.congr fun _ => u.tri _

end Solo

variable {A P Q}
variable [A.DetectionLaws] [Infinite ι]
variable (h : A.Scene)
include h

theorem twin_single (hs : Q.get (!i) = P.get (!i)) (hw : P.w = Q.w) :
    ∃ a, Twin A P Q a := by
  have dp : Apart (P.get (!i)) (P.get i) := Chart.apart_iff.mpr (P.wire_ne i).symm
  have dq : Apart (P.get (!i)) (Q.get i) := by
    rw [← hs]
    exact Chart.apart_iff.mpr (Q.wire_ne i).symm
  obtain ⟨a,ha,da⟩ := h.fresh_iso dp dq (congrFun hw i)
  have u : Solo A i P Q a := ⟨h.toSeams,hs,ha.good,da⟩
  exact ⟨_,u.epic.twin h.toSeams hw⟩


theorem twin_apart (d : Apart P Q) (hw : P.w = Q.w) : ∃ a, Twin A P Q a := by
  let R := Post.pair P.h Q.v (Post.apart_ne d false true)
  have e : P.w = R.w := by
    funext j
    cases j
    · rfl
    · exact congrFun hw true
  obtain ⟨a,ha⟩ := twin_single true h (by rfl) e
  obtain ⟨b,hb⟩ := twin_single false h (by rfl) (e.symm.trans hw)
  exact ⟨_,ha.seq hb⟩

theorem twin_exists [T2Space G] (hw : P.w = Q.w) : ∃ a, Twin A P Q a := by
  obtain ⟨_,e,d⟩ := Post.exists_apart G ι P.w (P.supported.prod Q.supported)
  obtain ⟨_,ha⟩ := twin_apart h d.fst.symm e.symm
  obtain ⟨_,hb⟩ := twin_apart h d.snd (e.trans hw)
  exact ⟨_,ha.seq hb⟩

end OAI.NumberTheory.Langlands.BlochKato.Square
