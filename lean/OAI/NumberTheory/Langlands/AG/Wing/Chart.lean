module

public import OAI.NumberTheory.Langlands.AG.Wing.Stem.Petals
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic

/-! # Ratio chart via the total space of the tautological line -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}
open Space

namespace Taut

abbrev M (X : Space k) (ι : Type) := (ProjSpace.O1 X ι).dual.sheaf

variable (X : Space k) (ι : Type)

def blow : (M X ι).total ⟶ AffSpace X ι where
  app u := (u.1.base, fun i => happL u.2 ((ProjSpace.coord X i).eval u.1))
  naturality φ u := Prod.ext rfl (funext fun i =>
    calc
      happ ((M X ι).map φ rfl u.2) ((ProjSpace.coord X i).eval _) =
        happ ((M X ι).map φ rfl u.2) ((ProjSpace.O1 X ι).sheaf.map φ rfl
          ((ProjSpace.coord X i).eval u.1)) :=
            congrArg _ ((ProjSpace.coord X i).naturality φ rfl).symm
      _ = _ := happ_map φ rfl u.2 _)

end Taut

namespace Stem

open Langlands

variable (u : Stem X ι)

/-- Map to the total space for any chart candidate. -/
def tautMap (g : X ⟶ Y) : u.S ⟶ (Taut.M Y ι).total :=
  totalLift (u.ιS ≫ Grass.pullback g (free Y ι) 1) u.stamp.sec

lemma tautMap_sec (g : X ⟶ Y) :
    (Taut.M Y ι).taut.pull (u.tautMap g) = u.stamp.sec := rfl

lemma tautMap_isPullback (g : X ⟶ Y) :
    IsPullback (u.tautMap g) u.s (Taut.blow Y ι) (AffSpace.lift g u.x) := by
  apply isPullback_of_app
  · apply Space.hom_ext
    exact fun _ p => Prod.ext rfl (funext fun i =>
      congrArg (fun t => Sec.eval t p) (u.fac i))
  · intro A p q hp h
    exact Subtype.ext <| (Grass.isPullback g (free Y ι) 1).app_ext (congrArg Sigma.fst hp) h
  · rintro A ⟨⟨y,pt⟩,d⟩ x h
    obtain rfl : y = g.app x := congrArg Prod.fst h
    let p : ProjSpace X ι A := ⟨x,pt⟩
    let q := (Grass.q (free X ι) 1).appL p
    let c := freeLift u.x
    have e : (happL d).comp q = c.appL x := (freeBasis ι x).ext fun i =>
      (congrFun (congrArg Prod.snd h) i).trans (freeLift_app u.x x i).symm
    have hp : (Rose.locus c).mem p := by
      apply (Rose.mem ..).mpr
      rw [← Grass.ker_q, ← e]
      exact LinearMap.ker_le_ker_comp _ _
    let r : u.S A := ⟨p,hp⟩

    refine ⟨r, ?_,rfl⟩
    suffices h' : u.stamp.e.appL r = happL d from congrArg (Sigma.mk _) h'
    apply LinearMap.ext
    intro v
    obtain ⟨m,rfl⟩ := Grass.surjective_q_app p v
    trans c.app x m
    · exact congrArg (fun f => QC.Hom.app f r m) (Rose.route c).fac
    · have := LinearMap.congr_fun e.symm m
      exact this

end Stem
end OAI.NumberTheory.Langlands.AG.Wing
