module

public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.Reduced
import Mathlib.RingTheory.LocalProperties.Reduced

/-! # Restricting roofs out of spaces -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD
open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k}

namespace Pixel

variable {G : GD X} (z : Pixel (discrete Y))

/-- Map into a pixel as a discrete space. Chosen to commute strictly
upon composing with the inclusion. -/
def discreteLift (r : Reduced X) {f : X ⟶ Y} (a : Map G (discrete Y) f)
    (h : ∀ p, ptMap f p ∈ z.set) :
    Map G (discrete z.space) (z.lift r h) where
  arr := (Y.red z.set).lift a.arr fun x => by
    rw [show a.arr.app x = _ from a.src x]
    exact ((z.lift r h).app _).property
  src x := Subtype.ext (a.src x)
  tgt x := Subtype.ext (a.tgt x)
  comp x y e := Subtype.ext (a.comp x y e)

end Pixel

lemma zar_pixel {G : GD X} {H : GD Y} (u : Pixel G) (v : Pixel H) [IsScheme v.space]
    {f : X ⟶ Y} {g : u.space ⟶ v.space}
    (e : u.set = ptMap f ⁻¹' v.set)
    (d : g ≫ v.inc = u.inc ≫ f) (h : ZarSurj f) : ZarSurj g := by
  intro A y
  refine (zar_factors_chart y).bind ?_
  rintro B φ ⟨C,z,c,ψ,t⟩ p
  have := c.isReduced v.reduced
  obtain ⟨s,hs,l⟩ := h (v.inc.app z) (primeMap ψ p)
  obtain ⟨x,b⟩ := l (toAway s) (isUnit_toAway s)
  have : IsReduced (AwayAlg s) := inferInstanceAs (IsReduced (Localization.Away s))
  have m : (X.red u.set).mem x := (mem_red_iff _).mpr (by
    intro q; rw [e, Set.mem_preimage,ptMap_point,b, point_map, ← ptMap_point]
    exact v.mem _)
  let x' : u.space _ := ⟨x,m⟩
  have w : g.app x' = v.space.map (toAway s) z := by
    apply app_injective v.inc
    rw [← comp_app,d,v.inc.naturality]
    exact b
  refine ⟨ψ s,hs,?_⟩
  intro D a ha
  obtain ⟨c,r⟩ := exists_liftAway s (ψ ≫ a) ha
  exact ⟨_, by rw [g.naturality c x',w,← Space.map_comp,r,Space.map_comp,t,← Space.map_comp]⟩

namespace Roof

open Langlands

variable {H : GD Y} (r : Roof (discrete X) H) (z : Pixel H)

abbrev above := z.pull r.map

lemma agrees_base (p q : r.U.Pt) (e : ptMap r.src p = ptMap r.src q) :
    p ∈ (r.above z).set ↔ q ∈ (r.above z).set := by
  obtain ⟨t,rfl,rfl⟩ := (pb.isPullback ..).exists_pt p q e
  cases t with
  | point A x a =>
    let y : r.gd.arr A := ⟨_,_,_,⟨rfl,x.2⟩⟩
    exact (r.above z).stable (point y a)

lemma below_set :
    ptMap r.src ⁻¹' r.preimage z.set = (r.above z).set := by
  ext p
  exact ⟨fun ⟨q,m,e⟩ => (r.agrees_base z q p e).mp m,fun m => ⟨p,m,rfl⟩⟩

def below : Pixel (discrete X) where
  set := r.preimage z.set
  closed := r.cover.joint.isClosed _ (by rintro _ ; rw [r.below_set]; exact (r.above z).closed)
  stable _ := Iff.rfl

def under : (r.above z).space ⟶ (r.below z).space :=
  (r.below z).lift (r.above z).reduced (f := (r.above z).inc ≫ r.src)
    (fun p => by rw [ptMap_comp]; exact ⟨_, (r.above z).mem _, rfl⟩)

lemma under_surj (s : IsScheme (r.below z).space) (h : ZarSurj r.src) :
    ZarSurj (r.under z) :=
  zar_pixel _ _ (r.below_set z).symm rfl h

def refocus :
    Map ((discrete _).restrict (r.under z)) r.gd (r.above z).inc :=
  (((discrete _).restrictMap _).trans (fromDiscrete _ (r.below z).inc)).lift _ rfl

def restrict (h : FpqcSurj (r.under z)) :
    Roof (discrete (r.below z).space) z.gd :=
  ⟨_,_,_,h,z.liftMap (r.above z).reduced ((r.refocus z).trans r.map)
    (fun p => by rw [ptMap_comp]; exact (r.above z).mem _)⟩

end Roof
end OAI.NumberTheory.Langlands.AG.GD
