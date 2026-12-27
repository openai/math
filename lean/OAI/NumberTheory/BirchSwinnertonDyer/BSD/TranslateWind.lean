module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Avatar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorNominal

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros


@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate


open Epoch

variable {X : Stage} {I : Type}

structure Passage (A B : Spot X) where
  a : ℝ
  adm : A.Admissible B a
  live : B.Live

variable {A B : Spot X}
variable (e : Passage A B) (b : Bgt I) (i : Bool)

namespace Stage
variable (X)

abbrev seat : (X.specWX b.u).Tray := ⟨(X.specTray b.u i).w,[]⟩

lemma seat_solid : (X.seat b i).Solid :=
  (X.specWX b.u).station.slotNil (X.specValid b.u i)

end Stage

namespace Spot
variable (A B)

lemma ribs_solid {w} (hw : (X.W b).Valid w) :
    WX.Tray.Solid (W := X.W b) ⟨w,A.ribs b⟩ :=
  by rw [← A.ribs_eq b false]; exact (A.lay b false).spokes hw

abbrev pairRib : (X.W b).Tray :=
  ⟨(A.atTag i).score b,B.ribs b⟩

abbrev starRib : (X.starZone.wx b.u).Tray :=
  ⟨(A.roster b i).w, (B.roster b i).ps⟩

private lemma together {epi : Epoch} {s} {hs : epi.Zone s} {b : Bgt I} {k}
    (D E : epi.Roster hs b k) :
    WX.Tray.Solid (W := hs.wx b.u) ⟨D.w,E.ps⟩ :=
  E.lay.spokes D.blank.valid

lemma starRibSolid : (A.starRib B b i).Solid :=
  together (A.roster b i) (B.roster b i)

/-- Guest seated, but with no marker. -/
@[instance_reducible] def seated : WX.Limb.QWeft (X.limb b) (X.spectator b) (.clear _)
    (A.starRib B b i) (X.seat b i) (A.pairRib B b i) :=
  ⟨(A.atTag i).weft b,
    (A.starRibSolid B b i).blank,
    (X.seat_solid b i).blank,
    B.ribs_blank ((A.atTag i).valid _), by
      intro p
      change p ∈ B.ribs b ↔ _ ∨ p ∈ []
      rw [B.ribs_image b i, or_iff_left List.not_mem_nil]
      rfl
  ⟩

abbrev turnstile := (B.lay b i).gate (A.pose b)
abbrev booth := (A.turnstile B b i).cuts (X.W b).dial
abbrev toll := (A.lay b i).charge (B.lay b i)
abbrev changeOp (j : I) :
    WOp ((A.atTag i).solo b j) ((B.atTag i).solo b j) :=
  (A.pose b).go (B.pose b) (A.roster b i).band (B.roster b i).band j
abbrev laneOp (j : I) :
    WOp ((A.atTag i).score b j) ((B.atTag i).score b j) :=
  (A.changeOp B b i j).left _

lemma goMatch :
    (X.inl b).GoMatch (A.roster b i).lay (B.roster b i).lay
      (A.lay b i) (B.lay b i) :=
  .step (X.inl b) _ _

end Spot

namespace Passage

abbrev move : (A.roster b i).Move (B.roster b i) :=
  ⟨e.a,fun _ => e.adm⟩

variable [Nonempty I]

include e
omit [Nonempty I] in
lemma works :
    (X.W b).station.Works (A.turnstile B b i) (A.toll B b i) (A.laneOp B b i) :=
  ((A.lay b i).go_works _ (e.move b i).switch).left ((X.inr b).valid (X.specValid b.u i))

lemma booth_sub : A.booth B b i ⊆ B.ribs b := by
  rw [← B.ribs_eq b i]
  exact (A.lay b i).gate_cuts_sub _ _ ((e.move b i).switch Classical.ofNonempty).star

lemma has :
    (X.W b).station.Has (B.ribs b) (A.toll B b i) (A.laneOp B b i) :=
  (e.works b i).has.res (B.ribs_solid b ((A.atTag i).valid b))
    (B.ribs_solid b ((B.atTag i).valid b)) ((X.W b).station.restr (e.booth_sub b i))


abbrev soloOp (A B : Spot X) (b : Bgt I) (i : Bool) :=
  (A.roster b i).pose.go (B.roster b i).pose (A.roster b i).band (B.roster b i).band


private lemma match_ribs :
    ((A.atTag i).weft b).Matches ((B.atTag i).weft b)
      (B.roster b i).ps (B.ribs b) (soloOp A B b i) (A.laneOp B b i) := by
  have : Nonempty (X.starZone.wx b.u).α := ‹Nonempty I›
  refine (WX.Limb.Weft.Matches.of_works _ _
    ((A.roster b i).lay.go_works _ (e.move b i).switch)
    (e.works b i)
    (A.goMatch B b i).key ?_).restrict
    ((X.starZone.wx b.u).station.restr ((A.roster b i).lay.gate_cuts_sub _ _
      ((e.move b i).switch Classical.ofNonempty).star))
    ((X.W b).station.restr (e.booth_sub b i))
  intro j p ℓ _
  have eq : A.changeOp B b i j = (soloOp A B b i j).reaxis (X.limb b).e :=
    WOp.box_injective ((A.goMatch B b i).box j).symm

  erw [Spot.laneOp, WOp.mat_left, eq, WOp.mat_reaxis]
  ext m n
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,mul_comm]
  rfl


end Passage


namespace Spot
open WX.Paint

variable (A B)

abbrev rudder : Sat (origin (X.W b) (A.atTag i |>.score b) (B.ribs b))
    (origin (X.W b) (B.atTag i |>.score b) (B.ribs b)) (A.toll B b i) :=
  (X.W b).station.eval _ _ (A.laneOp B b i)

abbrev wage (d t d' t' : Rise b.u) :=
  (A.roster b i).gain (B.roster b i) d t Finset.univ d' t' Finset.univ

abbrev scale (d t d' t' : Rise b.u) :=
  (X.inl b).tm.lin (A.wage B b i d t d' t')

lemma scaleTop (d t d' t' : Rise b.u) :
    A.scale B b i d t d' t' =
    (B.lay b i).top ((B.roster b i).cap d' t' Finset.univ) -
      (A.lay b i).top ((A.roster b i).cap d t Finset.univ) := by
  rw [scale,wage,Roster.gain, ← TMap.sub_apply]
  exact congrArg₂ (·-·)
    ((B.roster b i).lay.top_step ((B.roster b i).cap d' t' _) (X.inl b))
    ((A.roster b i).lay.top_step ((A.roster b i).cap d t _) (X.inl b))

lemma scale_fee (d t d' t' : Rise b.u) :
    Mer.Fee (X.W b).punct (A.scale B b i d t d' t') := by
  apply WX.step_fee
  rw [wage,Roster.gain,Roster.hat_eq,Roster.hat_eq,add_sub_add_left_eq_sub]
  exact (WX.fee_pole ..).sub (WX.fee_pole ..)

end Spot

namespace Passage
open WX.Paint

variable [Nonempty I]
include e

variable {b i}
variable {d t d' t' : Rise b.u}

lemma credit (h : (A.roster b i).Funded (B.roster b i) d t d' t') :
    Sat.Credit (origin (X.W b) (B.atTag i |>.score b) (B.ribs b))
      (A.scale B b i d t d' t' - A.toll B b i) := by
  have : Nonempty (X.W b).α := ‹Nonempty I›
  rw [Spot.scaleTop, ← B.ribs_eq b i]
  exact (A.lay b i).credit_switch (B.lay b i) ((B.atTag i).valid b) (e.move b i).switch (h _)

end Passage

/-! ## Extending the move crown stroke -/

end P6.Translate

namespace P4.WX.Limb.QWeft

open WX.Paint

variable {C : Context} {W : WX C}

abbrev Desk (W : WX C) {v w} {ps qs rs} {z}
    (h : QSlot.Restr (W.trunk v) ps rs) (l : qs ⊆ rs)
    (f : Sat (origin W v qs) (origin W w qs) z) :
    Sat (origin W v ps) (origin W w rs) z :=
  (f.descend (QSlot.killed_of_subset _ l) (QSlot.killed_of_subset _ l)).prepend
    (QSlot.res _ _ _ h)

variable {L R : W.Limb} {x x' : L.wx.Tray} {y : R.wx.Tray}
variable {v w : W.α → Wrd W.I}
variable {ps qs rs : List (Cut W.T)}
variable (r : QWeft L R (.clear _) ⟨x.w,x'.ps⟩ ⟨y.w,[]⟩ ⟨v,qs⟩)
variable (s : QWeft L R (.clear _) x' ⟨y.w,[]⟩ ⟨w,qs⟩)
variable (r' : QWeft L R (.clear _) x y ⟨v,ps⟩)
variable (s' : QWeft L R (.clear _) x' y ⟨w,rs⟩)

set_option maxHeartbeats 65000 in
lemma wander
    (α : r.toWeft = r'.toWeft) (β : s.toWeft = s'.toWeft)
    (h : QSlot.Restr (W.trunk v) ps rs) (l : qs ⊆ rs)
    {z z'} {f : Sat (origin _ x.w x'.ps) x'.slot z}
    {g : Sat (origin W v qs) (origin W w qs) z'}
    (q : r.stack.Rel s.stack f (Sat.id _) g) (k : x.slot ⟶ origin _ x.w x'.ps)
    (hk : x.π ≫ k = QSlot.π _ _) :
    r'.stack.Rel s'.stack (f.prepend k) (Sat.id _) (Desk W h l g) := by
  have t : s.stack.NatRel s'.stack (𝟙 _)
      (QSlot.res _ _ _ (QSlot.killed_of_subset _ (List.nil_subset _)))
      (QSlot.res _ _ _ (QSlot.killed_of_subset _ l)) := by
    have u := s.natRel_res s' β
      (QSlot.killed_of_subset _ (List.Subset.refl _))
      (QSlot.killed_of_subset _ (List.nil_subset _))
      (QSlot.killed_of_subset _ l)
    rw [QSlot.res_self] at u
    exact u
  have u := (q.prepend r.natRel_π).append t
  apply r'.rel_of_π
  rw [← α]
  convert u using 1
  · refine Sat.ext fun _ _ _ => ?_
    rw [Sat.append_app, NatTrans.id_app, Category.comp_id, Sat.prepend_app, Sat.prepend_app,
      ←Category.assoc, ←NatTrans.comp_app, Sat.prepend_app]
    erw [hk]
  · refine Sat.ext fun _ _ _ => ?_
    erw [Sat.append_app, Sat.prepend_app, Sat.prepend_app, Sat.id_app, Sat.id_app,
      Category.assoc, NatTrans.naturality, QSlot.π_res_app_assoc]
  · refine Sat.ext fun _ _ _ => ?_
    erw [Sat.append_app, Sat.prepend_app, Sat.π_prepend_descend, Sat.prepend_app, Category.assoc]

/-- Early passage on the solo leg. Predicate to decouple the fees and
slots inside advancement from defeq of the windows. -/
def Ferry {x x' : W.Tray} (op : ∀ j, WOp (x.w j) (x'.w j)) (a : W.T) {d}
    (f : Sat x.slot x'.slot d) : Prop :=
  W.station.Has x'.ps a op ∧
  Sat.Credit x'.slot (d-a) ∧
  ∃ k : x.slot ⟶ origin W x.w x'.ps, x.π ≫ k = QSlot.π _ _ ∧
    f = ((W.realize x'.ps a op).advance d).prepend k

def Bears {v w} (op : ∀ j, WOp (v j) (w j)) (qs : List (Cut W.T)) (a : W.T) {ps rs d}
    (g : Sat (origin W v ps) (origin W w rs) d) : Prop :=
  W.station.Has qs a op ∧
  Sat.Credit (origin W w qs) (d-a) ∧
  ∃ h l, g = Desk W h l ((W.realize qs a op).advance d)

lemma ferry
    (α : r.toWeft = r'.toWeft) (β : s.toWeft = s'.toWeft)
    {z z' a b} {p q}
    {f : Sat x.slot x'.slot z} {g : Sat (origin W v ps) (origin W w rs) z'}
    (hf : Ferry p a f) (hg : Bears q qs b g)
    (hy : Tray.Solid (W := R.wx) ⟨y.w,[]⟩)
    (m : r.toWeft.Matches s.toWeft x'.ps qs p q)
    (hab : b ≤ L.step.tm.lin a) (hz : z' ≤ L.step.tm.lin z) :
    r'.stack.Rel s'.stack f (Sat.id _) g := by
  obtain ⟨A,B,k,i,rfl⟩ := hf
  obtain ⟨F,G,h,l,rfl⟩ := hg
  refine wander r s r' s' α β h l ?_ k i
  refine rel_advance_first r s (rel r s m A F hy hab) B G ?_
  rw [P2.Stack.fee_iff,map_zero,add_zero]
  exact hz

end P4.WX.Limb.QWeft

namespace P6.Epoch.Roster.Move
open WX.Paint WX.Limb.QWeft

variable {X : Epoch} {s} {hs : X.Zone s} {I : Type} {b : Bgt I} {k}
variable {D E : X.Roster hs b k} (M : D.Move E)

lemma ferry [Nonempty I] {d t d' t'} (h : D.Funded E d t d' t') :
    Ferry (x := D.tray) (x' := E.tray) (D.pose.go E.pose D.band E.band)
      (D.charge E) (M.top d t d' t') := by
  have c := M.credit (h Finset.univ)
  have : Nonempty (hs.wx b.u).α := ‹Nonempty I›
  exact ⟨D.lay.go_has E.lay M.switch, c, D.lay.first E.lay (fun j => (M.switch j).star),
    QSlot.π_res .., c.advance_prepend (D.lay.goSlot E.lay) _⟩

end P6.Epoch.Roster.Move

namespace P6.Translate

open Epoch WX.Limb.QWeft

variable {X : Stage} {I : Type} {A B : Spot X}
variable (e : Passage A B) (b : Bgt I) (i : Bool)

/-! ## Put on the spectator slate -/

namespace Passage
open WX.Paint

include e

lemma ribs_restr {w} (hw : (X.W b).Valid w) :
    QSlot.Restr ((X.W b).trunk w) (A.ribs b) (B.ribs b) := by
  rw [← A.ribs_eq b false, ← B.ribs_eq b false]
  exact (A.lay b false).spokes_restr (B.lay b false)
    (fun j => ((e.move b false).switch j).star) hw

lemma cuts_restr {w} (hw : (X.W b).Valid w) :
    QSlot.Restr ((X.W b).trunk w) (A.cuts b) (B.cuts b) := by
  rw [A.cuts_eq]
  intro c hc
  rcases List.mem_cons.mp hc with rfl|h
  · exact QSlot.killed _ (B.marked_mem b)
  · exact (e.ribs_restr b hw).trans (QSlot.killed_of_subset _ (B.ribs_sub b)) _ h


variable {b i}

abbrev desk {z}
    (f : Sat (origin (X.W b) ((A.atTag i).score b) (B.ribs b))
      (origin (X.W b) ((B.atTag i).score b) (B.ribs b)) z) :
    Sat (origin (X.W b) ((A.atTag i).score b) (A.cuts b))
      (origin (X.W b) ((B.atTag i).score b) (B.cuts b)) z :=
  (f.descend (QSlot.killed_of_subset _ (B.ribs_sub b))
    (QSlot.killed_of_subset _ (B.ribs_sub b))).prepend
    (QSlot.res _ _ _ (e.cuts_restr b ((A.atTag i).valid b)))


variable (b i)

abbrev swirl := e.desk (A.rudder B b i)

abbrev paid (d t d' t' : Rise b.u) :=
  e.desk ((A.rudder B b i).advance (A.scale B b i d t d' t'))

variable {b i} {d t d' t' : Rise b.u} [Nonempty I]

lemma paid_rel (h : (A.roster b i).Funded (B.roster b i) d t d' t') :
    ((A.atTag i).stitch b).stack.Rel ((B.atTag i).stitch b).stack
      ((e.move b i).top d t d' t') (Sat.id _) (e.paid b i d t d' t') := by
  exact @ferry X.C (X.W b) (X.limb b) (X.spectator b)
    (A.roster b i).tray (B.roster b i).tray (X.specTray b.u i)
    ((A.atTag i).score b) ((B.atTag i).score b) (A.cuts b) (B.ribs b) (B.cuts b)
    (A.seated B b i) (B.seated B b i)
    ((A.atTag i).stitch b) ((B.atTag i).stitch b) rfl rfl
    (A.wage B b i d t d' t') (A.scale B b i d t d' t')
    ((A.roster b i).charge (B.roster b i)) (A.toll B b i)
    (soloOp A B b i) (A.laneOp B b i)
    ((e.move b i).top d t d' t') (e.paid b i d t d' t')
    ((e.move b i).ferry h)
    ⟨e.has b i, e.credit h, e.cuts_restr b ((A.atTag i).valid b), B.ribs_sub b, rfl⟩
    (X.seat_solid b i) (e.match_ribs b i)
    (A.goMatch B b i).charge.ge le_rfl

lemma paid_eq (h : (A.roster b i).Funded (B.roster b i) d t d' t') :
    Mer.ofSat (X.W b).punct (e.paid b i d t d' t') =
      Mer.ofSat _ (e.swirl b i) := by
  unfold paid swirl desk
  rw [Mer.ofSat_prepend, Mer.ofSat_prepend,
    ← Mer.descend_ofSat, ← Mer.descend_ofSat,
    Mer.ofSat_advance _ (e.credit h)
      ((A.scale_fee B b i d t d' t').sub (WX.fee_pole ..))]

end Passage
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
