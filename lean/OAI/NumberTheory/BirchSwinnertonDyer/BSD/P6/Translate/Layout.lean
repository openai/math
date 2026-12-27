module

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Scenario
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MerShift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Grove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate


set_option maxHeartbeats 30000
open Epoch Time

namespace Stage

variable (X : Stage) {I : Type}

abbrev axes := ↥X.t

abbrev left : ↥X.s ↪ X.axes := incZone X.split.sub_left
abbrev right : ↥({X.y} : Finset ℝ) ↪ X.axes := incZone X.split.sub_right
abbrev center : X.axes := X.right X.yy

lemma left_ne_center (x) : X.left x ≠ X.center :=
  ne_of_apply_ne (fun a : X.axes => (a : ℝ))
    (fun h => Finset.disjoint_left.mp X.split.disjoint x.property (Finset.mem_singleton.mpr h))

variable (b : Bgt I)

abbrev W := X.zone.wx b.u

abbrev limb := X.split.limbL X.zone b.u

abbrev spectator := X.split.limbR X.zone b.u

abbrev inl : (X.starZone.wx b.u).Step (X.W b) := (X.limb b).step

abbrev inr : (X.specWX b.u).Step (X.W b) := (X.spectator b).step

abbrev beacon := X.C.tateMarker (X.W b).b.u

abbrev mark : Cut (X.W b).T := (X.beacon b).atCut X.center

end Stage

namespace Spot

variable {X : Stage} (A : Spot X)
variable {I J : Type} (b : Bgt I) (i : Bool)

abbrev roster : (X.epoch i).Roster X.starZone b (fun _ => none) :=
  Roster.fixed _ _ (Bgt.orb_const ..) A.q A.star

abbrev root : ↥X.s := (A.roster .spark false).rx

abbrev pivot : X.axes := X.left A.root

lemma ne_center : A.pivot ≠ X.center := X.left_ne_center _

abbrev pose : (X.W b).Pose := (A.roster b false).pose.map X.left

lemma pose_root : (A.pose b).root = A.pivot := rfl

lemma lay : (A.pose b).Lays (A.roster b i).band :=
  (A.roster b i).lay.step (X.inl b)

-- Keep these list-shaped arguments opaque for checker performance.
opaque fridge {T : Type*} (x : T) : {y : T // x = y} := ⟨x,rfl⟩

def ribs : List (Cut (X.W b).T) := (fridge (A.lay b false).box.ps).val

def cuts := (fridge (X.mark b :: A.ribs b)).val

lemma ribs_eq : (A.lay b i).box.ps = A.ribs b :=
  (fridge (A.lay b false).box.ps).2

lemma cuts_eq : A.cuts b = X.mark b :: A.ribs b :=
  (fridge _).2.symm

lemma marked_mem : X.mark b ∈ A.cuts b := by rw [cuts_eq]; exact List.mem_cons_self

lemma ribs_sub : A.ribs b ⊆ A.cuts b := by
  rw [cuts_eq]; exact fun _ => List.mem_cons_of_mem _

lemma ribs_image : A.ribs b = (A.roster b i).ps.map (X.inl b).tm.cut :=
  by rw [← A.ribs_eq b i]
     exact congrArg (fun x => x.toTray.ps) ((A.roster b i).lay.box_step (X.inl b))

lemma edge_mem {a} (ha : a ∈ (A.pose b).nodes) :
    (A.lay b false).cut a ∈ A.ribs b :=
  by rw [← A.ribs_eq b false]; exact (A.lay b false).cut_mem ha

lemma center_free : X.center ∉ (A.pose b).nodes := by
  rw [pose,NodePose.nodes_map]
  exact fun h => let ⟨_,_,e⟩ := List.mem_map.mp h; X.left_ne_center _ e

lemma ribs_rooted : (X.W b).Rooted false (A.ribs b) (A.pose b).nodes :=
  by rw [← A.ribs_eq b false]; exact (A.lay b false).rooted _

lemma cuts_rooted : (X.W b).Rooted false (A.cuts b) (X.center :: (A.pose b).nodes) :=
  by rw [cuts_eq]; exact P2.Rooted.cons_mark (A.ribs_rooted b) (.pin _) (A.center_free b)

lemma cuts_pin_forest (j : X.axes) (n : j ≠ X.center) (p : Cut (X.W b).P) :
    (X.W b).Forest false (LegTwist.pinCut j p :: A.cuts b) := by
  rw [cuts_eq, ← A.ribs_eq b false]
  have f := (A.lay b false).mark_rooted (b := false) (.pin (i := j) p)
  have e : X.center ∉ j :: (A.pose b).nodes.map (Equiv.swap j (A.pose b).root) := by
    intro h
    obtain h|h := List.mem_cons.mp h
    · exact n h.symm
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have g := Equiv.swap_apply_of_ne_of_ne n.symm A.ne_center.symm
    exact A.center_free b ((Equiv.swap j A.pivot).injective (eq.trans g.symm) ▸ hx)
  exact (P2.Rooted.cons_mark f (.pin _) e).forest.perm (List.Perm.swap ..)

variable {b}

lemma cuts_blank {w} (h : (X.W b).Valid w) :
    WX.Tray.Blank (W := X.W b) ⟨w,A.cuts b⟩ :=
  ((X.W b).loose_ord _).blankG h (A.cuts_rooted _).forest

lemma ribs_blank {w} (h : (X.W b).Valid w) :
    WX.Tray.Blank (W := X.W b) ⟨w,A.ribs b⟩ :=
  ((X.W b).loose_ord _).blankG h (A.ribs_rooted _).forest

lemma ray_short (a) : Seam.Short (X.W b).b.u ((A.lay b false).seam a) :=
  (A.lay b false).short _

def ray {a} (ha : a ∈ (A.pose b).nodes) : Crossing (X.W b) :=
  ⟨a,A.pivot,(A.pose b).ne_root ha,
    (A.lay b false).seam a,(A.lay b false).seam_nonneg _,A.ray_short _⟩

lemma ray_mem {a} (ha : a ∈ (A.pose b).nodes) : (A.ray ha).cut ∈ A.ribs b :=
  A.edge_mem b ha

/-- Lookout with one more seam center→pivot. -/
structure Peep (A : Spot X) (b : Bgt I) where
  s : Cut (X.W b).S
  short : Seam.Short (X.W b).b.u s.val

namespace Peep
variable {A : Spot X} (p : A.Peep b)

def reach : Crossing (X.W b) :=
  ⟨X.center,A.pivot,A.ne_center.symm,p.s.val,p.s.2,p.short⟩

abbrev edge := p.reach.cut

abbrev stack := p.edge :: A.cuts b

abbrev watch (A : Spot X) (b : Bgt I) := A.pivot :: X.center :: (A.pose b).nodes

lemma rooted :
    (X.W b).Rooted false p.stack (watch A b) := by
  rw [stack,cuts_eq, ← A.ribs_eq b false]
  let r (j : X.axes) := if j = X.center then 0 else if j = A.pivot then 1 else 2
  refine ⟨r, .cons (.edge X.center (by simp [r,A.ne_center]) ?_) ?_
    (.cons (.mark (.pin _)) (A.center_free _) ⟨(A.pose b).nodup_nodes, ?_⟩)⟩
  · unfold edge; rw [← p.reach.rev_cut]
    exact .seam _ (Ctrl.Capped.of_edge p.reach.rev.short)
  · simp only [List.mem_cons, A.ne_center, false_or]
    exact (A.pose b).root_notMem_nodes
  · change List.Forall₂ _ _ ((A.pose b).nodes.map (A.lay b false).cut)
    rw [List.forall₂_map_right_iff,List.forall₂_same]
    intro a ha
    have n : a ≠ X.center := by rintro rfl; exact A.center_free b ha
    have m : a ≠ A.pivot := (A.pose b).ne_root ha
    exact .edge A.pivot (by simp [r,n,m,A.ne_center]) ((A.lay b false).cut_edges _).1

lemma blank {w} (h : (X.W b).Valid w) :
    WX.Tray.Blank (W := X.W b) ⟨w,p.stack⟩ :=
  ((X.W b).loose_ord _).blankG h p.rooted.forest

lemma marked {w} (h : (X.W b).Valid w) {j : X.axes} (k : j ∈ watch A b) :
    Marked ((X.zone.ink b.u).slot w p.stack) j := by
  have m : Marked ((X.zone.ink b.u).slot w p.stack) X.center :=
    ⟨_, QSlot.killed _ (List.mem_cons_of_mem _ (A.marked_mem b))⟩
  have r := Phase.lit_tray (p.blank h)
  have n := (r.marked_iff p.reach (QSlot.killed _ List.mem_cons_self)).mp m
  rcases List.mem_cons.mp k with rfl|k
  · exact n
  rcases List.mem_cons.mp k with rfl|k
  · exact m
  exact (r.marked_iff (A.ray k) (QSlot.killed _
    (List.mem_cons_of_mem _ (A.ribs_sub b (A.ray_mem k))))).mpr n
end Peep
end Spot

/-! ## All pins regular in ink -/

private lemma cartReg {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Preadditive C]
    {F : T ⥤ C} {p q : Cut T} (h : CartSq F p q) (k : QSlot.Killed F p) :
    QSlot.Reg F q := by
  intro x
  have i : x - q.val + q = x := sub_add_cancel ..
  have j : x - q.val ≤ x := sub_le_self _ q.2
  refine ⟨fun f g e => ?_⟩
  refine (h _).hom_ext ?_ ?_
  · rw [k.eq_zero _ le_rfl,comp_zero,comp_zero]
  · let a := homOfLE j
    have e : f ≫ F.map a = g ≫ F.map a := e
    rw [show stepR _ q = a ≫ homOfLE i.ge from rfl]
    simpa only [Category.assoc, ← F.map_comp] using congrArg (· ≫ F.map (homOfLE i.ge)) e

private local instance {I C D : Type*} [Category I] [Category* C] [Category* D] [HasFiniteLimits C]
    (F : C ⥤ D) [PreservesFiniteLimits F] :
    PreservesFiniteLimits ((Functor.whiskeringRight I C D).obj F) := by
  constructor
  intro J _ _
  infer_instance

namespace Stage
variable (X : Stage) {I : Type} {b : Bgt I}
variable {w : I → Wrd X.axes} {ps : List (Cut (X.W b).T)}

lemma inkRegular (h : WX.Tray.Blank (W := X.W b) ⟨w,ps⟩)
    (k : ∀ j, Marked ((X.zone.ink b.u).slot w ps) j ∨
      ∀ c, (X.W b).Forest false (LegTwist.pinCut j c :: ps)) :
    Mer.Regular (X.W b).punct ((X.zone.ink b.u).slot w ps) := by
  intro p hp
  change (X.W b).Pins _ _ at hp
  induction hp with
  | zero => exact QSlot.reg_zero _
  | add _ _ s t => exact s.add t
  | @poleCut j _ c =>
    rcases k j with ⟨a,ha⟩|f
    · have g := (X.zone.ink b.u).da w ps
      apply cartReg _ ha
      apply CartSq.of_iso _ g.iso
      apply CartSq.map
      exact (h.regular.crt h.ambient.toIsSheaf
        (((X.W b).frameG _ h.valid).sliced.cr (p := ⟨a.pole,a.pole_nonneg⟩)
          (q := (X.W b).batch c) j (by
          rintro i (_|z)
          · exact .inl (a.anchor _ _)
          · exact .inr (Pole.uniform_inr ..)))).1
    · apply ((X.zone.ink b.u).da w ps).reg
      exact (((X.W b).loose_ord _).regular h.valid (f ((X.W b).batch c))).head

lemma softRegular (P : Rail b.u) (h : Mer.Regular (X.W b).punct ((X.zone.ink b.u).slot w ps)) :
    Mer.Regular (X.W b).punct ((P.paint X.zone).slot w ps) :=
  fun _ hp => ((P.soft_further X.zone).da w ps).reg (h hp)

end Stage

namespace Spot
variable {X : Stage} (A : Spot X)
variable {I : Type} {b : Bgt I} (P : Rail b.u)
variable {w : I → Wrd X.axes}

lemma regular (hw : (X.W b).Valid w) :
    Mer.Regular (X.W b).punct ((P.paint X.zone).slot w (A.cuts b)) := by
  apply X.softRegular P
  refine X.inkRegular (A.cuts_blank hw) (fun j => ?_)
  by_cases n : j = X.center
  · subst j
    exact .inl ⟨_,QSlot.killed _ (A.marked_mem b)⟩
  · exact .inr (A.cuts_pin_forest b _ n)

lemma Peep.regular {A : Spot X} (p : A.Peep b) (hw : (X.W b).Valid w) :
    Mer.Regular (X.W b).punct ((P.paint X.zone).slot w p.stack) := by
  apply X.softRegular P
  refine X.inkRegular (p.blank hw) (fun j => ?_)
  by_cases k : j ∈ watch A b
  · exact .inl (p.marked hw k)
  · exact .inr (fun _ => (P2.Rooted.cons_mark p.rooted (.pin _) k).forest)

end Spot
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
