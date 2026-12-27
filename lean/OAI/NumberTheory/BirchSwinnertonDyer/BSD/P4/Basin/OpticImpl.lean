module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Optic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RecWave

/-!
# The rim optic from meromorphic readings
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

include y in
lemma rim_in {s t : B.Rim} (h : s ≤ t) :
    (B.back.crossWater Y (B.rim_here s) (B.rim_here t) h).In p.S :=
  ((B.coast y).map (homOfLE h)).mem

include y z in
lemma rim_in_coeff (s : B.Rim) (f : Y ⟶ Z) :
    ((B.back.ribbon_valid (B.rim_here s)).coeff f).carry.In p.S :=
  ((B.coastCoeff y z f).app s).mem

def liveOptic : LiveBeamer (B.raw J y) (B.rim_head p) (B.rimX J y) where
  step s hs I := (B.ash J).map_isZero
    (B.back.perform_out y (i := markStep s I) (hs ∘ (B.rim_iff s).mpr))
  cell s hs A h := (B.ash J).map_isZero
    (B.back.perform_out y (i := .eye (.cell A)) (fun e => hs
      ((B.rim_iff s).mpr (by rw [h]; exact e))))
  see s := B.back.wave (Air.lee J) p.S Y (B.rim_here s)
  turn {s t _ _} h := B.back.wave_turn (Air.lee J) p.S Y (B.rim_here s) (B.rim_here t)
    h (B.rim_in y h.le)
  thick {s t} st _ _ ab f g := by
    have he := B.back.wave_thick (Air.lee J) p.S Y (B.rim_here s) (B.rim_here t)
      st (B.rim_in y st) ab (f.weaken y.height_le) (g.weaken y.height_le)
    have hcomp : (B.ashRaw J y).sight.showCell (s := B.play p s) f ≫
        (B.ashRaw J y).sight.act ab =
        (B.ash J).map (B.back.showCell Y (f.weaken y.height_le) ≫ B.back.act Y ab) :=
      ((B.ash J).map_comp _ _).symm
    rewrite [hcomp]
    exact he
  sparse s := B.back.wave_sparse (Air.lee J) p.S Y (B.rim_here s)

def opticImpl (p : Site) : B.Optic J p where
  live := B.liveOptic J
  coeff y z f s I := B.back.wave_send (Air.lee J) p.S (B.rim_here s)
    f (B.rim_in_coeff y z s f) I

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
