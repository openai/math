module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Jump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Passing a paid jump through a comparison

Auxiliary results for removing spectators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Ward
variable {V : Store} {a b c d : Obj V.O}
  {m : Ward V a} {n : Ward V b} {r : Ward V c} {s : Ward V d}
  {i : a ≅ c} {j : b ≅ d} {f : a ⟶ b} {g : c ⟶ d}

lemma paid_there (p : m.PIso r i) (q : n.PIso s j) (h : m.Paid n f)
    (sq : f ≫ j.hom = i.hom ≫ g) :
    r.Paid s g := by
  rw [← Iso.inv_hom_id_assoc i g,← sq]
  exact p.inv.comp (h.comp q.hom)

lemma psm_here (p : m.PIso r i) (q : n.PIso s j) (h : r.PSM s g)
    (sq : f ≫ j.hom = i.hom ≫ g) :
    m.PSM n f :=
  ((p.psm.comp h).congr sq.symm).of_comp' q.psm

end Ward

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
open Twist

variable {c' : α → ℝ}

namespace Stretch
variable (s : Stretch C A D e a a)
variable (u : Bill C P a A x c) (v : Bill C P a A x c')
variable (m : Bill C P a D (e x) c) (n : Bill C P a D (e x) c')
variable (p : Cut (Ctrl a.loose.u Pole))
local notation "U" => [unaryCut x p]
local notation "M" => [unaryCut (e x) p]

private lemma arrange : (s.outing u m).τ.Arranges U M := by
  have h : (s.outing u m).τ.cut (unaryCut x p) = unaryCut (e x) p :=
    Subtype.ext (extend_unary ..)
  intro d
  simp [h]

private lemma pm : IsPMat (blankRays a I) u.X := (C.model.scan u.valid).pm

private lemma reg : QSlot.Regular u.X U :=
  QSlot.regular_singleton.mpr ((pm u).toIsSheaf.reg (u.frameX.single (.unary ..)).ge)

private lemma paid_reg : QSlot.Regular u.dress.Y U :=
  Outing.pin_regular (.unary ..) (exists_accurate.choose_spec u)

private lemma goes :
    ∃ q, (s.outing u m).txn.NatRel q (QSlot.π u.X U) (QSlot.π m.X M) ∧
      (u.dress.slot U).Coat s.lane.path (m.dress.slot M) q := by
  have r := (s.outing u m).rays
  have b := s.arrange u m p
  obtain ⟨y,h⟩ := (s.outing u m).txn.descends r (pm u).toIsWeak (pm m).toIsWeak
    (pm u).conc_high (reg u p) (reg m p) b
  exact ⟨y,h,(s.coat u m exists_accurate.choose_spec exists_accurate.choose_spec).slot
    r u.pmat m.pmat (paid_reg u p) (paid_reg m p) b h⟩

section
variable {T V : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q : Type 1} [Category.{1} P] [Abelian P] [Category.{1} Q] [Abelian Q]

private lemma cut_sq {X Y : Sh I T P} {Z W : Sh K V Q} {F : P ⥤ Q} {τ : TMap T V}
    {q : Txn F τ X Z} {r : Txn F τ Y W} {ps qs}
    {q' : Txn F τ (QSlot X ps) (QSlot Z qs)} {r' : Txn F τ (QSlot Y ps) (QSlot W qs)}
    (h : q.NatRel q' (QSlot.π _ ps) (QSlot.π _ qs))
    (g : r.NatRel r' (QSlot.π _ ps) (QSlot.π _ qs))
    {f : X ⟶ Y} {k : Z ⟶ W} (j : q.NatRel r f k)
    (d : T) (hd : IsSplitEpi ((Γmap (QSlot.π X ps)).app d)) :
    F.map ((Γmap (QSlot.map ps f)).app d) ≫ (r'.app d).hom =
      (q'.app d).hom ≫ (Γmap (QSlot.map qs k)).app (τ d) := by
  rw [← cancel_epi (F.map ((Γmap (QSlot.π X ps)).app d)),
    h.comm_assoc,← Functor.map_comp_assoc, ← NatTrans.comp_app, ← Γmap_comp, QSlot.π_map,
    Γmap_comp,NatTrans.comp_app,Functor.map_comp_assoc,g.comm,j.comm_assoc]
  simp only [← NatTrans.comp_app,← Γmap_comp,QSlot.π_map]

end

lemma pin (le : c ≤ c') :
    ∃ q r,
      (u.dress.slot U).Coat (τ := s.loose.τ) s.lane.path (m.dress.slot M) q ∧
      (v.dress.slot U).Coat (τ := s.loose.τ) s.lane.path (n.dress.slot M) r ∧
      q.NatRel r (QSlot.map U (u.jump v)) (QSlot.map M (m.jump n)) := by
  obtain ⟨q,h,a⟩ := s.goes u m p
  obtain ⟨r,g,b⟩ := s.goes v n p
  have j := s.jump u m v n le
  refine ⟨q,r,a,b,Txn.natRel_high (s.outing u m).rays ((pm n).toIsWeak.qslot _) ?_⟩
  refine ((pm u).splitEpi_high (reg u p)).mono fun d hd => ?_
  exact cut_sq h g j d hd

section
omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]

private abbrev back (hs : ∀ i, (A i).s = (D i).s) (cash : Bool) :=
  stretch C.R (B := D) (B' := A) (b := a) id (c := a) .rfl (fun i => (hs i).ge) cash

section
open Ward
variable {W V : Store}
variable {x y : Obj W.O} {u : Ward W x} {v : Ward W y} {f : x ⟶ y}

private lemma transport {O O' : W.O ⥤ V.O} [O.Additive] [O'.Additive]
    {S S' : W.S ⥤ V.S} {T T' : W.T ⥤ V.T}
    [S.Additive] [S'.Additive] [T.Additive] [T'.Additive]
    (e : O = O') (s : S = S') (t : T = T')
    {m : Ward V ((Obj.change O).obj x)} {n : Ward V ((Obj.change O).obj y)}
    {m' : Ward V ((Obj.change O').obj x)} {n' : Ward V ((Obj.change O').obj y)}
    (a : u.Routed m S T) (b : v.Routed n S T)
    (a' : u.Routed m' S' T') (b' : v.Routed n' S' T')
    (h : m.PSM n ((Obj.change O).map f)) : m'.PSM n' ((Obj.change O').map f) := by
  subst O' S' T'
  rwa [a.unique a',b.unique b'] at h

private def Plain (p : Aisle W V) :=
  ∀ {x} (m : Ward W x), m.Routed (m.hike p) p.S p.T

private lemma trip {L Z : Store}
    (a : Aisle W L) (b : Aisle L Z) (c : Aisle Z V) (d : Aisle W V)
    (ha : Plain a) (hb : Plain b) (hc : Plain c) (hd : Plain d)
    (o : a.O ⋙ b.O ⋙ c.O = d.O) (s : a.S ⋙ b.S ⋙ c.S = d.S)
    (t : a.T ⋙ b.T ⋙ c.T = d.T)
    (h : ((u.hike a).hike b).PSM ((v.hike a).hike b)
      ((Obj.change b.O).map ((Obj.change a.O).map f))) :
    (u.hike d).PSM (v.hike d) ((Obj.change d.O).map f) :=
  transport o s t ((ha u).trans ((hb _).trans (hc _))) ((ha v).trans ((hb _).trans (hc _)))
    (hd u) (hd v) (h.hike c)

end

private lemma opt (cash : Bool) {x y}
    (m : Ward (booth C.R a A) x) (n : Ward (booth C.R a A) y) (g : x ⟶ y) :
    (m.opt cash).PSM (n.opt cash) g ↔
    (m.hike (rebate C.R a A cash)).PSM (n.hike (rebate C.R a A cash))
      ((@Obj.change _ _ _ _ _ _ _ (rebate C.R a A cash).oAdd).map g) := Iff.rfl

-- Reflect optional PSM: stretch back using equality of support.
lemma reflect (hs : ∀ i, (A i).s = (D i).s) {y z}
    {m : Ward (booth C.R a A) y} {n : Ward (booth C.R a A) z} {g : y ⟶ z} (cash : Bool)
    (h : ((m.hike s.lane.path).opt cash).PSM ((n.hike s.lane.path).opt cash)
      ((@Obj.change _ _ _ _ _ _ _ s.lane.path.oAdd).map g)) :
    (m.opt cash).PSM (n.opt cash) g := by
  exact (opt cash m n g).mpr (trip (f := g) s.lane.path (rebate C.R a D cash) (back hs cash) (rebate C.R a A cash)
    (fun _ => s.lane.routed _) (fun _ => Ward.routed_strict _)
    (fun _ => Ward.routed_strict _) (fun _ => Ward.routed_strict _)
    rfl rfl rfl ((opt _ _ _ _).mp h))

end

end Stretch

lemma find_guest (ok : ∀ i, C.model.Allows (B i))
    (s : OTb a.loose J) (w : s.WideWith 0) :
    ∃ g : Guest C a B, g.ease.d = s := by
  let d := s.reindex id a.loose_lin
  have v : C.model.Valid a B (fun _ => 1) := .one _ ok
  have m : v.margin = 0 := v.ctrl.tab_short _ (fun _ => rfl)
  have b : d.WideWith 0 := w.reindex id a.loose_lin
  have h := (C.model.frame v).toInertia.inZero (m.symm ▸ b)
  obtain ⟨Y,⟨i⟩⟩ := (C.model.scan v).pm.repr h
  exact ⟨⟨ok,d,Y,⟨i.symm⟩,h,b⟩,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
