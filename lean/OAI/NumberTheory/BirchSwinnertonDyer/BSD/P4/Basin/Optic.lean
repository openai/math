module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Coastline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.LiveBeamer

/-!
# Rim optics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

lemma rim_head (p : Site) : Headland B.rim p.cfg.Ok where
  le := B.rim_le p
  low {a b} h e :=
    (B.rim_iff a).mpr (fun _ m => (B.rim_iff b).mp e (h.1 m))

structure Optic (p : Site) where
  live {Y : Primary} (y : p.Admits Y) : LiveBeamer (B.raw J y) (B.rim_head p) (B.rimX J y)
  coeff {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) (s : B.Rim) (I : Slab) :
    (live y).see s I ≫ IP.const.map ((B.rawMap J y z f).app (markStep (B.play p s) I)) =
      (B.rimXMap J y z f).app s ≫ (live z).see s I

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
