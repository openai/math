module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Route
public import OAI.NumberTheory.Transcendence.PeriodLemmas.SchemePaths.Paths
import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower

/-!
Lifting paths along finite étale morphisms.
Using PeriodLemmas.SchemePaths.Paths and Gallery; includes direct adaptations.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open _root_.AlgebraicGeometry CategoryTheory EtSite OverPoint
open PeriodLemmas SchemePaths

namespace Boarding

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {x y : X.GeomPt}
  {U V : X.EtChart}

section
variable [Etale f]

abbrev push (U : X.EtChart) : Y.EtChart := .of (U.hom ≫ f)

def wrap (u : x.Lift U.hom) : (x.push f).Lift (push f U).hom :=
  ⟨u.hom,(Category.assoc ..).symm.trans (congrArg (· ≫ f) u.fac)⟩

variable [IsFinite f]
local instance : IsFinite (Scheme.EtChart.of f).hom := ‹IsFinite f›
local instance [IsFinite U.hom] : IsFinite (push f U).hom :=
  inferInstanceAs (IsFinite (U.hom ≫ f))

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

lemma wrapped (p : EtPath x y) [IsFinite U.hom] (u : x.Lift U.hom) :
    tr (push f U) ((map f).sendPath p) (wrap f u) = wrap f (tr U p u) := by
  have h : CommSq (𝟙 _) U.hom (push f U).hom f := ⟨Category.id_comp _⟩
  have k {x : X.GeomPt} (u : x.Lift U.hom) : wrap f u = u.map h :=
    Lift.ext (Category.comp_id _).symm
  rw [k,k,tr,Geom.sendPath_tr]
  exact p.tr_map _ _ (OverSite.squarePiece _ h).map u

lemma injective : Function.Injective ((map f).sendPath : EtPath x y → _) := by
  intro p q h
  refine ext_path fun U _ => Equiv.ext fun u => ?_
  have h' : wrap f (tr U p u) = wrap f (tr U q u) := by rw [← wrapped,← wrapped,h]
  have hh := congrArg Lift.hom h'
  exact Lift.ext hh

omit [IsLocallyNoetherian X] in
lemma test (p q : EtPath (x.push f) (y.push f))
    (h : ∀ (U : X.EtChart) [IsFinite U.hom] (u : x.Lift U.hom),
      tr (push f U) p (wrap f u) = tr (push f U) q (wrap f u)) : p = q := by
  refine ext_path fun T _ => Equiv.ext fun t => ?_
  have := OAI.AlgebraicGeometry.LisseRepresentation.isFinite_pull f T
  obtain ⟨u,rfl⟩ := (Lift.equiv x (T.isPullback f)).surjective t
  let g : push f (T.pull f) ⟶ T := ⟨_,(T.isPullback f).w⟩
  change tr T p ((wrap f u).res g) = tr T q ((wrap f u).res g)
  rw [natural,natural,h]

lemma lift_exists (p : EtPath (x.push f) (y.push f))
    (h : tr (.of f) p (x.taut f) = y.taut f) :
    ∃ q, (map f).sendPath q = p := by
  let π (U : X.EtChart) : push f U ⟶ .of f := ⟨U.hom,rfl⟩
  let e (U : X.EtChart) (x : X.GeomPt) :
      x.Lift U.hom ≃ {v : (x.push f).Lift (push f U).hom // v.res (π U) = x.taut f} :=
    { toFun u := ⟨wrap f u,Lift.ext u.fac⟩
      invFun v := ⟨v.1.hom,by have := congrArg Lift.hom v.2; exact this⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let t (U : X.EtChart) [IsFinite U.hom] : x.Lift U.hom ≃ y.Lift U.hom :=
    (e U x).trans (((tr _ p).subtypeEquiv (fun v => by
      rw [← natural,← h,Equiv.apply_eq_iff_eq])).trans (e U y).symm)
  have ht (U : X.EtChart) [IsFinite U.hom] (u) : wrap f (t U u) = tr _ p (wrap f u) := rfl
  obtain ⟨q,hq⟩ := (SchemePaths.paths x y t (by
    intro U V _ _ g u
    let i : push f U ⟶ push f V := ⟨g.left,
      (Category.assoc ..).symm.trans (congrArg (· ≫ f) g.w)⟩
    have := congrArg Lift.hom (natural i p (wrap f u))
    exact Lift.ext this)).exists
  exact ⟨q,test f _ _ (fun U _ u => by rw [wrapped,hq,ht])⟩

end

open OAI.NumberTheory.Transcendence.Curves.Paths

variable [Etale f] [IsFinite f] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {a b : X.pt ℂ} {c d : Y.pt ℂ}

lemma injectivePilot (i : f.pt a = c) (j : f.pt b = d) : Function.Injective (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f i j) := by
  subst c d
  exact injective f

lemma liftPilot (i : f.pt a = c) (p : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath c d) :
    ∃ b, ∃ j : f.pt b = d, ∃ q, OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f i j q = p := by
  subst c
  have : IsFinite (Scheme.EtChart.of f).hom := ‹IsFinite f›
  let v := tr (.of f) p ((Arch.toGeomPt a).taut f)
  have : ∃ b : X.pt ℂ, f.pt b = d ∧ v.hom = b.hom :=
    ⟨⟨v.hom⟩, by ext; exact v.fac, rfl⟩
  obtain ⟨b,rfl,hb⟩ := this
  exact ⟨b,rfl, lift_exists (x := Arch.toGeomPt a) (y := Arch.toGeomPt b) f p (Lift.ext hb)⟩

end Boarding

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  [Algebra.Etale R B] [Module.Finite R B]
  [IsNoetherianRing R]
  {x y : R →+* ℂ} {a b : B →+* ℂ}

omit [Algebra.Etale R B] [IsNoetherianRing R] in
local instance : IsFinite (Sp.map (algebraMap R B)) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

omit [Module.Finite R B] [IsNoetherianRing R] in
local instance : Etale (Sp.map (algebraMap R B)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

lemma injective_send (i : a.comp (algebraMap R B) = x) (j : b.comp (algebraMap R B) = y) :
    Function.Injective (send _ i j) := by
  have := IsNoetherianRing.of_finite R B
  apply Boarding.injectivePilot

lemma lift_send (i : a.comp (algebraMap R B) = x) (p : Route x y) :
    ∃ b : B →+* ℂ, ∃ j : b.comp (algebraMap R B) = y, ∃ q, send _ i j q = p := by
  have := IsNoetherianRing.of_finite R B
  obtain ⟨b,j,q,h⟩ := Boarding.liftPilot _ (seat _ i) p
  obtain ⟨b,rfl⟩ := show ∃ b', Sp.pt b' = b from ⟨_,Sp.pt_toRingHom b⟩
  have e := congrArg Scheme.pt.toRingHom j
  rw [Sp.map_pt,Sp.toRingHom_pt,Sp.toRingHom_pt,Sp.toRingHom_pt] at e
  exact ⟨b,e,q,h⟩

end OAI.AlgebraicGeometry.ZilberPink.Tangent
