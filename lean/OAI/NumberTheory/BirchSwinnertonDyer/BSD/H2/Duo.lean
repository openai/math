module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Realm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Inds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade

/-!
# The two bodies: entropy and ambient

A realm gives, for each label, a body. There is also a body given by
the ambient metric spaces, without the entropy-emitter interpretation.
The lift `Realm.twin` is ultimately between these two. It uses `HasDyadic`
at the label in question.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open _root_.CategoryTheory CategoryTheory MonoidalCategory

open H.Restrict SharedCat

variable {P : Places} {G : Rig} {σ : Scale}

namespace HSystem

variable (T : HSystem P G) (A : G)

theorem ambient_ar : IsAR P.weight (T.solar A) T.h := T.isAR _

/-- Ambient metric spaces as arithmetic body on their indicators. -/
abbrev ambient : Body (Inds (T.gen.pt A)) P.weight where
  C := T.gen.pt A
  L v := (T.loc v).pt A
  R v := T.solar A v
  h := T.h
  ar := T.ambient_ar _
  χ := Inds.val
  χ_ind x := x.isInd
  χ_le := .rfl
  χ_onto h := ⟨⟨_,h⟩, rfl⟩
  χ_vol _ := rfl


end HSystem

namespace Realm

variable {B : Anchored P G σ} {Q : Bouquet B}
variable {L : Type*} [Category* L] [Preadditive L] {F : L ⥤ Lab σ}
variable (r : Realm Q F)

/-- The two-body relation required by the restriction theorem. -/
def twin (X : L) (d : HasDyadic (Q.set none (F.obj X).label)) :
    Twin (r.body X) (B.ambient (B.F.obj (F.obj X).label)) where
  lift := (r.gen X).view
  lift_zero := (r.gen X).view_zero
  dist_lift := (r.gen X).view_dist
  loc v x y := by
    change dist (B.R v _) (B.R v _) = _
    rw [← loc_R, ← loc_R, Portal.view_dist]
  height x := (r.height ..).le
  prox s _ _ hx hy := (r.mini X s hx hy).symm
  mass := B.gen.mass_eq _
  dyadic k := by
    obtain ⟨e⟩ := d k
    let p := r.gen X
    refine ⟨fun f => e.map (fun i => p.view (f i)), fun x => e.diagonal (p.view_mem x),
      fun f => e.gaussian (fun _ => p.view_mem _), fun f g => ?_⟩
    refine (e.dist_sq (fun i => p.view_mem (f i)) (fun i => p.view_mem (g i))).trans ?_
    exact Finset.expect_congr rfl fun i _ => congrArg (· ^ 2) (p.view_dist ..)

end Realm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
