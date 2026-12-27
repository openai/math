module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local

/-!
# The scalar price

Use an original model at the given budget as the sharp one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory Limits Functor Filter
open P2 SharedCat P4 Log

section
variable {W V : Store} {I : Type} [Finite I] [LinearOrder I]
  {T A : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  {r : RayData I A T}
  {X : Sh I T (Obj W.O)} {Z : Sh I T (Obj V.O)}

private lemma apply_primer (p : Aisle W V) (u : Dress W X)
    (σ : Txn (Obj.change p.O) (TMap.id T) X Z)
    (hz : r.IsSheaf Z) (hy : r.IsSheaf ((Sh.push (Obj.change p.S)).obj u.Y)) :
    ∃ v : Dress V Z, v.Y = (Sh.push (Obj.change p.S)).obj u.Y ∧ u.Coat p v σ := by
  let Y := (Sh.push (Obj.change p.S)).obj u.Y
  let ν := Txn.push (Obj.change p.S) u.Y
  let j : (Γ u.Y ⋙ Obj.change p.S) ⋙ Obj.change V.relax ≅
      (Γ X ⋙ Obj.change p.O) ⋙ Obj.change V.rinse :=
    NatIso.ofComponents (fun d => ((u.ward d).hike p).iso)
      (fun f => (Ward.match_iff ..).mp ((u.match_rise f).hike p))
  let e : Γ Y ⋙ Obj.change V.relax ≅ Γ Z ⋙ Obj.change V.rinse :=
    isoWhiskerRight ν.iso.symm _ ≪≫ j ≪≫ isoWhiskerRight σ.iso _
  obtain ⟨link, h⟩ := Dress.mkHigh hz hy (eventually_true ..)
    (fun d _ => e.app d) (fun _ _ _ _ f => e.hom.naturality f)
  refine ⟨⟨Y, link⟩, rfl, ν, fun d => (Ward.match_iff ..).mpr ?_⟩
  erw [h d trivial]
  change (Obj.change V.relax).map (ν.app d).hom ≫ (Obj.change V.relax).map (ν.app d).inv ≫
    ((u.ward d).hike p).iso.hom ≫ (Obj.change V.rinse).map (σ.app d).hom = _
  simp
end

variable {α I : Type} [Finite I] [LinearOrder I]

section
variable {a c : α → ℝ} {W V : Store}

local notation "T(" x ")" => Twist I (Ctrl x Pole) (Ctrl x Seam)
local notation "r(" x ")" => Atlas.rays I (Ctrl x Seam) (atlas (Ctrl x Pole))

private lemma primer
    (hac : a = c) (h : Bound.Lin c (a ∘ id))
    {X : Sh I T(a) (Obj W.O)} (u : Dress W X) (hx : IsPMat r(a) u.Y)
    {m : I → Ctrl a ℝ} (hm : IsFrame m m FrameRule (RΓ u.Y))
    (p : Aisle W V) {Z : Sh I T(c) (Obj V.O)} (hz : IsPMat r(c) Z)
    (σ : Txn (Obj.change p.O) (Twist.reindexMap id h) X Z) :
    ∃ v : Dress V Z,
      IsPMat r(c) v.Y ∧
      IsFrame (fun i => Ctrl.reindex id h (m i)) (fun i => Ctrl.reindex id h (m i))
        FrameRule (RΓ v.Y) ∧
      u.Coat p v σ := by
  subst c
  revert σ
  have i : Twist.reindexMap id h = TMap.id T(a) :=
    TMap.ext fun d => Twist.ext_eval fun _ => d.eval_reindex ..
  rw [i]; intro σ
  obtain ⟨v, hv, hσ⟩ := apply_primer p u σ hz.toIsSheaf (hx.change p.S).toIsSheaf
  refine ⟨v, ?_, ?_, hσ⟩
  · rw [hv]
    exact hx.change p.S
  · rw [hv]
    exact hm.push (Obj.change p.S)

-- Conversely, infer an actual coat from prices for a chosen ink, and thus
-- regularity on the sharp side. So the slots of any ink are priced.
private lemma coated
    (hac : a = c) (h : Bound.Lin c (a ∘ id))
    {X : Sh I T(a) (Obj W.O)} (u : Dress W X) (hx : IsPMat r(a) u.Y)
    (p : Aisle W V) {Z : Sh I T(c) (Obj V.O)} (v : Dress V Z) (hv : IsPMat r(c) v.Y)
    (σ : Txn (Obj.change p.O) (Twist.reindexMap id h) X Z)
    (hh : ∀ d, ((u.ward d).hike p).PIso (v.ward (Twist.reindexMap id h d)) (σ.app d)) :
    u.Coat p v σ ∧
      ∀ ps, QSlot.Regular u.Y ps → QSlot.Regular v.Y (ps.map (Twist.reindexMap id h).cut) := by
  subst c
  revert σ
  have i : Twist.reindexMap id h = TMap.id T(a) :=
    TMap.ext fun d => Twist.ext_eval fun _ => d.eval_reindex ..
  rw [i]; intro σ hh
  have hc : u.Coat p v σ :=
    Dress.coat_high (by rw [← i]; exact Twist.reindexMap_rays id h) hx hv
      (hv.conc_high.mono fun d hd => ⟨hd, hh d⟩)
  refine ⟨hc, fun ps hp => ?_⟩
  obtain ⟨σ', _⟩ := hc
  change QSlot.Regular v.Y (ps.map id)
  rw [List.map_id]
  exact (hp.push (Obj.change p.S)).of_iso ((hx.change p.S).toIsSheaf.liftIso hv.toIsSheaf
    ((Sh.Γpush _ _).symm ≪≫ σ'.iso))

end

end BSD.P5.Windfall
end

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} [Finite I] [LinearOrder I]
variable {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}

variable {v : α → Wrd I} (C) (hv : C.model.Valid b B v)

theorem exists_inks : ∃ z, Inks C hv z := by
  obtain ⟨z, hz, hf, he⟩ := primer b.loose_u.symm b.linLe_loose.lin
    (tautDress _ (C.model.X b B v)) (C.model.isPMat hv) (C.model.frame hv)
    (entrance C.R b B) (C.model.isPMat (hv.reindex id b.linLe_loose))
    (C.model.reindex hv id b.linLe_loose)
  exact ⟨z, hz, hf, fun d =>
    (he.app d).replace ((Ward.same_lobby _ _).hike _) (Ward.same_refl _)⟩

def ink : Dress (booth C.R b B) (C.model.X b.loose B v) :=
  (exists_inks C hv).choose

theorem ink_inks : Inks C hv (ink C hv) :=
  (exists_inks C hv).choose_spec

theorem ink_pmat : IsPMat (blankRays b I) (ink C hv).Y := (ink_inks C hv).pmat

theorem ink_frame : IsFrame
    (hv.reindex id b.linLe_loose).margin (hv.reindex id b.linLe_loose).margin
    FrameRule (RΓ (ink C hv).Y) :=
  (ink_inks C hv).frame

theorem ink_premium (d : OTb b I) :
    (premium C.R b B ((Γ (C.model.X b B v)).obj d)).PIso
      ((ink C hv).ward (d.reindex id b.linLe_loose.lin))
      ((C.model.reindex hv id b.linLe_loose).app d) :=
  (ink_inks C hv).priced d

local notation "τ" => Twist.reindexMap (u := Budget.u b) id (Budget.LinLe.lin (Budget.linLe_loose b))

theorem ink_slot
    {ps qs} (cuts : qs = List.map (τ).cut ps)
    (hp : QSlot.Regular (C.model.X b B v) ps)
    (desc : (C.model.reindex hv id b.linLe_loose).Descends ps qs) (d) :
    (premium C.R b B ((Γ (QSlot (C.model.X b B v) ps)).obj d)).PIso
      (((ink C hv).slot qs).ward (τ d)) (((C.model.reindex hv id b.linLe_loose).qslot desc).app d) := by
  obtain ⟨hc, hr⟩ := coated b.loose_u.symm b.linLe_loose.lin
    (tautDress _ (C.model.X b B v)) (C.model.isPMat hv)
    (entrance C.R b B) _ (ink_pmat C hv) (C.model.reindex hv id b.linLe_loose)
    (fun d => (ink_premium C hv d).replace
      ((Ward.same_lobby _ _).hike (entrance C.R b B)) (Ward.same_refl _))
  have hs := hc.slot (Twist.reindexMap_rays id _) (C.model.isPMat hv) (ink_pmat C hv) hp (cuts ▸ hr ps hp)
    (fun _ => by rw [cuts]) ((C.model.reindex hv id b.linLe_loose).natRel_π desc)
  exact (hs.app d).replace ((Ward.same_lobby _ _).hike _) (Ward.same_refl _)

namespace Draft
variable {C} (u : Draft C P b B x c)

abbrev ink : Dress (booth C.R b B) u.blank :=
  Windfall.ink C u.paperValid

theorem ink_pmat : IsPMat (blankRays b I) u.ink.Y :=
  Windfall.ink_pmat C u.paperValid

theorem ink_frame : IsFrame 0 0 FrameRule (RΓ u.ink.Y) :=
  u.blankMargin ▸ Windfall.ink_frame C u.paperValid

theorem ink_premium (d : OTb b I) :
    (premium C.R b B ((Γ u.paper).obj d)).PIso
      (u.ink.ward (d.reindex id b.linLe_loose.lin)) (u.paperTxn.app d) :=
  Windfall.ink_premium C u.paperValid d

abbrev roll (s : Cut (Ctrl b.loose.u ℝ)) :
    Dress (booth C.R b B) (u.Roll s) :=
  u.ink.slot [iarch x s]

abbrev sheet (d : OTb b.loose I) (s : Cut (Ctrl b.loose.u ℝ)) :
    Ward (booth C.R b B) (u.Sheet d s) :=
  (u.roll s).ward d

end Draft
end BSD.P5.Windfall

end
end OAI.NumberTheory.BirchSwinnertonDyer
