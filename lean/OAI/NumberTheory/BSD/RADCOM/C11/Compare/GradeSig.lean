module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Compare
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainAPI

/-!
# Graded comparison
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR
universe u

class CompareGrade : Prop where
  theorem_all
    {L : Type u} [RankLat L] {d h : Deg L ℝ} {vis : Set L} {β c : ℝ} {k : FChain L}
    (q : d.Compare h vis β c)
    (hb : 0 < β)
    (hd : d.EBase) (hh : h.EBase)
    (rd : d.ChainReg k) (rh : h.ChainReg k)
    (hv : ∀ x, d.Reg x → x ∈ vis)
    (he : ∀ x, d.Reg x → d.deg x = h.deg x) :
      (d.grade k).Compare (h.grade k) (k.grOn vis) β c ∧
      c + 2 * β * (h.grade k).energy ≤ 2 * (d.grade k).energy ∧
      ∀ s : k.ι → ℝ,
        ((d.grade k).charge (k.center s) 1).Compare
          ((h.grade k).charge (k.center s) 1) (k.grOn vis) β
          (c + (1-β) * ∑ i, (2 * s i * (d.deg (k.hi i) - d.deg (k.lo i))
            + s i ^ 2 * k.mass i))

namespace Compare

variable [CompareGrade.{u}] {L : Type u} [RankLat L]
    {d h : Deg L ℝ} {vis : Set L} {β c : ℝ} {k : FChain L}
    (q : d.Compare h vis β c)
    (hb : 0 < β)
    (hd : d.EBase) (hh : h.EBase)
    (rd : d.ChainReg k) (rh : h.ChainReg k)
    (hv : ∀ x, d.Reg x → x ∈ vis)
    (he : ∀ x, d.Reg x → d.deg x = h.deg x)
include q hb hd hh rd rh hv he

lemma grade : (d.grade k).Compare (h.grade k) (k.grOn vis) β c :=
  (CompareGrade.theorem_all q hb hd hh rd rh hv he).1

lemma grade_energy_le : c + 2 * β * (h.grade k).energy ≤ 2 * (d.grade k).energy :=
  (CompareGrade.theorem_all q hb hd hh rd rh hv he).2.1

lemma grade_charge (s : k.ι → ℝ) :
    ((d.grade k).charge (k.center s) 1).Compare
      ((h.grade k).charge (k.center s) 1) (k.grOn vis) β
      (c + (1-β) * ∑ i, (2 * s i * (d.deg (k.hi i) - d.deg (k.lo i))
        + s i ^ 2 * k.mass i)) :=
  (CompareGrade.theorem_all q hb hd hh rd rh hv he).2.2 s

end Compare
end OAI.NumberTheory.BSD.RADCOM.Deg
