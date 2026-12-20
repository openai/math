module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Level
public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh

/-!
# Degree zero cohomology of G_m
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {X Y : Scheme.{0}}

def unitSection (X : Scheme.{0}) : Additive Γ(X, ⊤)ˣ ≃+ (units X).Sections :=
  (MulEquiv.toAdditive (Units.mapEquiv (EtO.globalEquiv X).toMulEquiv)).trans
    ((EtO X).unitsAbOver (Sh.const (EtSite X) Unit).sheets)

lemma unitSection_apply (u : Γ(X, ⊤)ˣ) (x : X.GeomPt) :
    unitSection X (.ofMul u) x () = KummerRoot.unitD0 u x := rfl

def unitClass (X : Scheme.{0}) : Additive Γ(X, ⊤)ˣ ≃+ HU X 0 :=
  (unitSection X).trans (units X).hZero

lemma pullU_unitClass (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    pullU 0 f (unitClass Y (.ofMul u)) =
      unitClass X (.ofMul (Units.map f.appTop.hom u)) := by
  unfold pullU unitClass
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AbSh.Arrow.H_hZero]
  apply congrArg
  refine Sheets.Hom.ext (funext fun x => funext fun _ => ?_)
  exact congrFun (KummerRoot.unitsArrow_unitD0 f u) x

lemma pullU_zero_bijective (f : X ⟶ Y) (h : Bijective f.appTop) :
    Bijective (pullU 0 f) := by
  have b : Bijective ((unitClass Y) ∘ Additive.ofMul) :=
    (unitClass Y).bijective.comp Additive.ofMul.bijective
  apply (Bijective.of_comp_iff _ b).mp
  have e : (pullU 0 f) ∘ ((unitClass Y) ∘ Additive.ofMul) =
       unitClass X ∘ Additive.ofMul ∘ (Units.map f.appTop.hom) :=
    funext (pullU_unitClass f)
  rw [e]
  exact (unitClass X).bijective.comp (Additive.ofMul.bijective.comp (Units.map_bijective h))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
