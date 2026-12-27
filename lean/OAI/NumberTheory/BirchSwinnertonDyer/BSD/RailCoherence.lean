module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransDay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Displayed

/-!
# Associativity and reindexing coherence on rails

Flatness/cube witnesses comparing the integral, ink and painted coefficient pairings.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

open P6
variable {C : Context} {s t w a b z : Finset ℝ}
  {u : I → ℝ} {v : J → ℝ} {r : J → I}

namespace P4.Context.Zone

abbrev zoneTensor (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    BiAdd ((hz.mono d.sub_left).wx u).vp ((hz.mono d.sub_right).wx u).vp (hz.wx u).vp :=
  (d.apart hz u).tensor

abbrev zonePull (hs : C.Zone s) (hr : Lin v (u ∘ r)) :=
  (hs.step r hr).pullG (.clear _)

section Assoc
variable (hz : C.Zone z) (d : SplitZone s t a) (e : SplitZone t w b)
  (f : SplitZone a w z) (g : SplitZone s b z) (u : I → ℝ)

abbrev zoneAssoc :
    ((hz.mono f.sub_left).zoneTensor d u).Assoc
      ((hz.mono g.sub_right).zoneTensor e u)
      (hz.zoneTensor f u) (hz.zoneTensor g u) :=
  VP.assoc _ _ _ _

lemma zoneAssoc_pointed : (hz.zoneAssoc d e f g u).Pointed :=
  VP.vec_assoc ..


abbrev exactAssoc :
    ((hz.mono f.sub_left).exactTensor d u).Assoc
      ((hz.mono g.sub_right).exactTensor e u)
      (hz.exactTensor f u) (hz.exactTensor g u) :=
  Kronecker.biAssoc ..

lemma exactAssoc_pointed : (hz.exactAssoc d e f g u).Pointed :=
  Kronecker.vec_assoc ..

lemma ink_coherent :
    ((hz.mono f.sub_left).inkPair d u).cmp.Coherent
      ((hz.mono g.sub_right).inkPair e u).cmp (hz.inkPair f u).cmp (hz.inkPair g u).cmp
      (hz.zoneAssoc d e f g u) (hz.exactAssoc d e f g u) :=
  .of_pointed (inkPair_pointed ..) (inkPair_pointed ..) (inkPair_pointed ..) (inkPair_pointed ..)
    (zoneAssoc_pointed ..) (exactAssoc_pointed ..)

end Assoc


section Reindex
variable (hz : C.Zone z) (d : SplitZone s t z) (hr : Lin v (u ∘ r))

abbrev zoneReCmp :
    (hz.zoneTensor d u).Compare (hz.zoneTensor d v)
      ((hz.mono d.sub_left).zonePull hr) ((hz.mono d.sub_right).zonePull hr) (hz.zonePull hr) where
  app _ _ := Iso.refl _
  naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

lemma zoneReCmp_pointed : (hz.zoneReCmp d hr).Pointed :=
  Vec.ap_id _

abbrev exactReCmp :
    (hz.exactTensor d u).Compare (hz.exactTensor d v)
      (C.exactPull s hr) (C.exactPull t hr) (C.exactPull z hr) :=
  Kronecker.biReindex ..

lemma exactReCmp_pointed : (hz.exactReCmp d hr).Pointed :=
  Vec.ap_id _

lemma ink_flat :
    (hz.zoneReCmp d hr).Flat (hz.exactReCmp d hr)
      (hz.inkPair d u).cmp (hz.inkPair d v).cmp
      ((hz.mono d.sub_left).inkAlong hr).iso
      ((hz.mono d.sub_right).inkAlong hr).iso
      (hz.inkAlong hr).iso :=
  .of_pointed (zoneReCmp_pointed ..) (exactReCmp_pointed ..)
    (inkPair_pointed ..) (inkPair_pointed ..)
    (inkAlong_pointed ..) (inkAlong_pointed ..) (inkAlong_pointed ..)

end Reindex
end P4.Context.Zone


namespace P6.Rail
open P4.Context.Zone

section Assoc
variable (P : Rail u) (hz : C.Zone z) (d : SplitZone s t a) (e : SplitZone t w b)
  (f : SplitZone a w z) (g : SplitZone s b z)

abbrev assoc :
    (P.tensor (hz.mono f.sub_left) d).Assoc
      (P.tensor (hz.mono g.sub_right) e) (P.tensor hz f) (P.tensor hz g) :=
  Kronecker.biAssoc ..

lemma assoc_pointed : (P.assoc hz d e f g).Pointed :=
  Kronecker.vec_assoc ..


lemma coherent :
    (P.pair (hz.mono f.sub_left) d).cmp.Coherent
      (P.pair (hz.mono g.sub_right) e).cmp (P.pair hz f).cmp (P.pair hz g).cmp
      (hz.zoneAssoc d e f g u) (P.assoc hz d e f g) :=
  .of_pointed (pair_pointed ..) (pair_pointed ..) (pair_pointed ..) (pair_pointed ..)
    (zoneAssoc_pointed ..) (assoc_pointed ..)

lemma soft_coherent :
    (P.softCmp (hz.mono f.sub_left) d).Coherent
      (P.softCmp (hz.mono g.sub_right) e) (P.softCmp hz f) (P.softCmp hz g)
      (hz.exactAssoc d e f g u) (P.assoc hz d e f g) :=
  .of_pointed (softCmp_pointed ..) (softCmp_pointed ..) (softCmp_pointed ..) (softCmp_pointed ..)
    (exactAssoc_pointed ..) (assoc_pointed ..)

end Assoc


namespace Pass
variable {P : Rail u} {Q : Rail v}
  (h : P.Pass Q r) (hz : C.Zone z) (d : SplitZone s t z)

abbrev reCmp :
    (P.tensor hz d).Compare (Q.tensor hz d)
      (h.pull C s) (h.pull C t) (h.pull C z) :=
  Kronecker.biReindex ..

lemma reCmp_pointed : (h.reCmp hz d).Pointed :=
  (Vec.ap_id _).trans (Kronecker.vec_reindex (P.kron hz d) (Q.kron hz d)
    (h.re C s) (h.re C t) (h.re C z) _ _).symm


lemma flat :
    (hz.zoneReCmp d h.param).Flat (h.reCmp hz d)
      (P.pair hz d).cmp (Q.pair hz d).cmp
      (h.along (hz.mono d.sub_left)).iso (h.along (hz.mono d.sub_right)).iso (h.along hz).iso :=
  .of_pointed (zoneReCmp_pointed ..) (reCmp_pointed ..)
    (pair_pointed ..) (pair_pointed ..)
    (along_pointed ..) (along_pointed ..) (along_pointed ..)

lemma soft_flat :
    (hz.exactReCmp d h.param).Flat (h.reCmp hz d)
      (P.softCmp hz d) (Q.softCmp hz d)
      (h.softIso C s) (h.softIso C t) (h.softIso C z) :=
  .of_pointed (exactReCmp_pointed ..) (reCmp_pointed ..)
    (softCmp_pointed ..) (softCmp_pointed ..)
    (softIso_pointed ..) (softIso_pointed ..) (softIso_pointed ..)

end Pass
end P6.Rail

end BSD

namespace BSD.P2.Stack

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {I' : Type*} [Finite I'] [LinearOrder I']
  {T' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
variable {J' : Type*} [Finite J'] [LinearOrder J']
  {U' : Type*} [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {K' : Type*} [Finite K'] [LinearOrder K']
  {V' : Type*} [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']

variable {τ : TMap₂ T U V} {σ : TMap₂ T' U' V'}
variable {α : TMap T T'} {β : TMap U U'} {γ : TMap V V'}
variable {x : T} {y : U} {z : V} {x' : T'} {y' : U'} {z' : V'}
variable {P Q R : Type*} [Category* P] [Abelian P]
  [Category* Q] [Abelian Q]
  [Category* R] [Abelian R]
variable {P' Q' R' : Type*} [Category* P'] [Abelian P']
  [Category* Q'] [Abelian Q']
  [Category* R'] [Abelian R']

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
variable {sq : μ.Compare ν i j k}
variable {X : Sh I T P}
variable {Y : Sh J U Q}
variable {Z : Sh K V R}
variable {X' : Sh I' T' P'}
variable {Y' : Sh J' U' Q'}
variable {Z' : Sh K' V' R'}

variable {S : Stack μ τ X Y Z} {S' : Stack ν σ X' Y' Z'}
variable {p : Txn i α X X'} {q : Txn j β Y Y'}
  {w : Txn k γ Z Z'}


variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsDirectedOrder B]
  {s : RayData J B U}
variable {H : Type} [AddCommGroup H] [PartialOrder H]
  {t : RayData K' H V'}

set_option backward.isDefEq.respectTransparency false in
lemma transAt_of_high
    (rr : ∀ y', (α.trans (σ.right y')).Rays r t)
    (rl : ∀ x', (β.trans (σ.left x')).Rays s t)
    (hz : t.IsWeak Z')
    (h : ∀ᶠ x in r.high, ∀ᶠ y in s.high, S.TransAt S' p q w sq x y)
    (tw : γ (τ x y) ≤ σ (α x) (β y)) :
    S.TransAt S' p q w sq x y := by
  refine ⟨tw, ?_⟩
  refine (rr (β y)).high_ext hz (x := x) ?_
  filter_upwards [h] with x₁ hx
  intro a
  refine (rl (α x₁)).high_ext hz (x := y) ?_
  filter_upwards [hx] with y₁ hy
  intro b
  dsimp only [TMap.trans_apply, TMap₂.left_apply, TMap₂.right_apply]
  simp only [Category.assoc, ← (Γ Z').map_comp, homOfLE_comp]

  rw [← S'.naturality (α.monotone a) (β.monotone b), ν.comp_map_assoc,
    ← p.naturality a, ← q.naturality b, ← ν.comp_map_assoc, hy.comm,
    sq.naturality_assoc, ← k.map_comp_assoc, S.naturality, k.map_comp_assoc,
    w.into_pre, w.into_post]

end BSD.P2.Stack

namespace BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 P6 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log WX

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {r : J → I}
variable {C : Context} {s t z : Finset ℝ} {hz : C.Zone z} {d : SplitZone s t z}

namespace P6

/-- Shorthand. -/
abbrev SplitZone.Stitch (d : SplitZone s t z) (hz : C.Zone z) (u : I → ℝ)
    (x : ((hz.mono d.sub_left).wx u).Tray)
    (y : ((hz.mono d.sub_right).wx u).Tray)
    (c : (hz.wx u).Tray) :=
  Limb.QWeft (d.limbL hz u) (d.limbR hz u) (.clear _) x y c

variable {x : ((hz.mono d.sub_left).wx u).Tray}
  {y : ((hz.mono d.sub_right).wx u).Tray} {c : (hz.wx u).Tray}
  {x' : ((hz.mono d.sub_left).wx v).Tray}
  {y' : ((hz.mono d.sub_right).wx v).Tray} {c' : (hz.wx v).Tray}

/-- Two instances of QWeft related by a step of the zone windows. -/
structure StepStitch (hr : Lin v (u ∘ r)) (w : d.Stitch hz u x y c)
    (w' : d.Stitch hz v x' y' c') : Prop where
  left : ((hz.mono d.sub_left).step r hr).MatchTray x x'
  right : ((hz.mono d.sub_right).step r hr).MatchTray y y'
  total : (hz.step r hr).MatchTray c c'
  pair (j a b a' b') : HEq a a' → HEq b b' →
    HEq (w.pair (r j) (a,b)) (w'.pair j (a',b'))


lemma SplitZone.step_tm (d : SplitZone s t z) (hz : C.Zone z) (hr : Lin v (u ∘ r)) (p q) :
    (hz.step r hr).tm (d.tm hz u p q) =
      d.tm hz v (((hz.mono d.sub_left).step r hr).tm p)
        (((hz.mono d.sub_right).step r hr).tm q) :=
  (hz.link r hr d.sub_left).joinMap (hz.link r hr d.sub_right) p q

namespace StepStitch
variable {hr : Lin v (u ∘ r)} {w : d.Stitch hz u x y c} {w' : d.Stitch hz v x' y' c'}

set_option maxHeartbeats 60000 in
lemma integral (m : StepStitch hr w w') (i j) :
    w.stack.TransAt w'.stack
      (((hz.mono d.sub_left).step r hr).slotTxnG w.left_blank w'.left_blank m.left)
      (((hz.mono d.sub_right).step r hr).slotTxnG w.right_blank w'.right_blank m.right)
      ((hz.step r hr).slotTxnG w.final_blank w'.final_blank m.total)
      (hz.zoneReCmp d hr).day i j := by
  refine Stack.transAt_of_high
    (fun _ => ((hz.mono d.sub_left).step r hr).rays.trans (Limb.raysRight (d.limbL hz v) (d.limbR hz v) _))
    (fun _ => ((hz.mono d.sub_right).step r hr).rays.trans (Limb.raysLeft (d.limbL hz v) (d.limbR hz v) _))
    w'.final_blank.pm.toIsWeak ?_ (d.step_tm hz hr i j).le
  filter_upwards [w.left_blank.pm.repr_high] with i hi
  filter_upwards [w.right_blank.pm.repr_high] with j hj
  exact Stack.transAt_pt (hz.zoneReCmp_pointed d hr).day ((Obj.spanned_iff _).mpr hi) ((Obj.spanned_iff _).mpr hj)
    (fun _ _ => (Limb.QWeft.pt_step (hz.link r hr d.sub_left) (hz.link r hr d.sub_right)
      w w' m.left m.right m.total m.pair _ _).le)

lemma ink (m : StepStitch hr w w') (i j) :
    ((hz.inkPair d u).stack w).TransAt ((hz.inkPair d v).stack w')
      (((hz.mono d.sub_left).inkAlong hr).txn w.left_blank w'.left_blank m.left)
      (((hz.mono d.sub_right).inkAlong hr).txn w.right_blank w'.right_blank m.right)
      ((hz.inkAlong hr).txn w.final_blank w'.final_blank m.total)
      (hz.exactReCmp d hr).day i j := by
  refine Stack.transAt_of_high
    (fun _ => ((hz.mono d.sub_left).step r hr).rays.trans (Limb.raysRight (d.limbL hz v) (d.limbR hz v) _))
    (fun _ => ((hz.mono d.sub_right).step r hr).rays.trans (Limb.raysLeft (d.limbL hz v) (d.limbR hz v) _))
    ((hz.ink v).trayPM w'.final_blank).toIsWeak ?_ (d.step_tm hz hr i j).le
  filter_upwards [w.left_blank.pm.repr_high] with i hi
  filter_upwards [w.right_blank.pm.repr_high] with j hj
  exact (m.integral i j).rebase_day
    ((hz.inkPair d u).square w) ((hz.inkPair d v).square w')
    (((hz.mono d.sub_left).inkAlong hr).square _ _ m.left) (((hz.mono d.sub_right).inkAlong hr).square _ _ m.right)
    ((hz.inkAlong hr).square _ _ m.total) (hz.ink_flat d hr) hi hj

lemma paint {P : Rail u} {Q : Rail v} (h : P.Pass Q r)
    (m : StepStitch h.param w w') (i j) :
    ((P.pair hz d).stack w).TransAt ((Q.pair hz d).stack w')
      ((h.along (hz.mono d.sub_left)).txn w.left_blank w'.left_blank m.left)
      ((h.along (hz.mono d.sub_right)).txn w.right_blank w'.right_blank m.right)
      ((h.along hz).txn w.final_blank w'.final_blank m.total)
      (h.reCmp hz d).day i j := by
  refine Stack.transAt_of_high
    (fun _ => ((hz.mono d.sub_left).step r h.param).rays.trans (Limb.raysRight (d.limbL hz v) (d.limbR hz v) _))
    (fun _ => ((hz.mono d.sub_right).step r h.param).rays.trans (Limb.raysLeft (d.limbL hz v) (d.limbR hz v) _))
    ((Q.paint hz).trayPM w'.final_blank).toIsWeak ?_ (d.step_tm hz h.param i j).le
  filter_upwards [w.left_blank.pm.repr_high] with i hi
  filter_upwards [w.right_blank.pm.repr_high] with j hj
  exact (m.integral i j).rebase_day
    ((P.pair hz d).square w) ((Q.pair hz d).square w')
    ((h.along (hz.mono d.sub_left)).square _ _ m.left) ((h.along (hz.mono d.sub_right)).square _ _ m.right)
    ((h.along hz).square _ _ m.total) (h.flat hz d) hi hj

end StepStitch
end P6
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
