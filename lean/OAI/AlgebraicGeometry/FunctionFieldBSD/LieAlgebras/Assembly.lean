module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Assembling a morphism from its stalks

With raw evaluation, a family of local-ring points comes from
a morphism iff supports vary continuously and regularity of
functions is preserved.
-/

noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}


section
variable {f : C(X,Y)} (u : RingSh.Map (TopSite.map f) Y.𝒪 X.𝒪)

private def app (U : Y.Opens) :
    Γ(Y, U) →+* Γ(X, TopologicalSpace.Opens.comap f U) :=
  (X.secEquiv _).symm.toRingHom.comp ((u.app U).comp (Y.secEquiv U).toRingHom)

private lemma sec_app (U : Y.Opens) (s : Γ(Y, U)) :
    X.secEquiv _ (app u U s) = u.app U (Y.secEquiv U s) :=
  (X.secEquiv _).apply_symm_apply _

private def ps : X.toPresheafedSpace ⟶ Y.toPresheafedSpace where
  base := TopCat.ofHom f
  c :=
    { app := fun U => CommRingCat.ofHom (app u U.unop)
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro s
        let j := homOfLE (OrderHomClass.mono (TopologicalSpace.Opens.comap f) (leOfHom i.unop))
        change app u V.unop (Y.presheaf.map i.unop.op s) =
          X.presheaf.map j.op (app u U.unop s)
        apply (X.secEquiv _).injective
        rw [sec_app, secEquiv_res, secEquiv_res, sec_app]
        rfl }


private lemma ps_stalk (x : X) :
    (ps u).stalkMap x = CommRingCat.ofHom (u x) := by
  apply Y.presheaf.stalk_hom_ext
  intro U hx
  refine (PresheafedSpace.stalkMap_germ (ps u) U x hx).trans ?_
  apply ConcreteCategory.hom_ext
  intro s
  change (X.secEquiv _ (app u U s)) x ⟨hx⟩ = _
  rw [sec_app]
  rfl

private def build (loc : ∀ x, IsLocalHom (u x)) : X ⟶ Y :=
  ⟨⟨ps u, fun x => by rw [ps_stalk]; exact loc x⟩⟩

private lemma build_mapOs (loc : ∀ x, IsLocalHom (u x)) (x : X) :
    (build u loc).mapOs x = u x :=
  congrArg CommRingCat.Hom.hom (ps_stalk u x)

end


/-- Assemble a morphism from a family of stalk-valued points. -/
public lemma assemble_ptOs (t : ∀ x : X, Y.pt (X.Os x))
    (c : Continuous fun x => (t x).support)
    (reg : ∀ x s, Y.RegAt (t x).support s → X.RegAt x (fun z => (t z).eval s)) :
    ∃ f : X ⟶ Y, ∀ x, f.pt (X.ptOs x) = t x := by
  let g : C(X,Y) := ⟨_, c⟩
  let u : RingSh.Map (TopSite.map g) Y.𝒪 X.𝒪 :=
    { stalk := fun x => (t x).evalOs
      good := Sheets.map_pull_iff.mpr fun x s hs =>
        X.regAt_𝒪.mpr (reg x s (Y.regAt_𝒪.mp hs)) }
  have loc : ∀ x, IsLocalHom (u x) :=
    fun x => inferInstanceAs (IsLocalHom (t x).evalOs)
  refine ⟨build u loc, fun x => ?_⟩
  rw [pt_ptOs, build_mapOs]
  exact (t x).ptOs_map_evalOs

end AlgebraicGeometry.Scheme
