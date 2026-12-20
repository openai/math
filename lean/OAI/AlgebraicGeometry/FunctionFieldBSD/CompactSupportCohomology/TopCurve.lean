module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Curves
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Base
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull

/-!
# Top cohomology and semilinear actions on a geometric curve

Use degree on Picard classes to see that semilinear base change acts
trivially on H² of roots of unity. Thus it also acts trivially on H²
of the constant sheaf if we incorporate the corresponding coefficient twist.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TopCurve
open Mu

variable {k : Type} [Field k]
variable {X : Scheme.{0}} {ℓ : ℕ}

private lemma root [IsAlgClosed k] (f : X ⟶ Sp k) (h : (ℓ : k) ≠ 0) :
    Nonempty (KummerRoot.On ℓ X) := by
  obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed h
  exact ⟨z.map (f.appTop.hom.comp Sp.global.toRingHom)⟩

section degree
variable [IsAlgClosed k] [Fact ℓ.Prime] [Curves] [ConnectedSpace X]
variable (f : X ⟶ Sp k) [Smooth f] [SmoothOfRelativeDimension 1 f] [IsProjective f]

include f in
public theorem card (h : (ℓ : k) ≠ 0) : Nat.card (Et.cohom (ZMod ℓ) X 2) = ℓ := by
  have := f.isIntegral_of_smooth
  obtain ⟨z⟩ := root f h
  obtain ⟨-,e,-⟩ := Curves.prime f (CurveGeom.dim_one f) h
  exact (Nat.card_congr ((Mu.exp z 2).trans e).toEquiv).trans (Nat.card_zmod _)

private lemma pull_eq [CompactSpace X] (h : (ℓ : k) ≠ 0)
    {σ : k →+* k} {m : X ⟶ X} (sq : IsPullback m f f (Sp.map σ))
    (x : H ℓ X 2) : pull ℓ 2 m x = x := by
  have := f.isIntegral_of_smooth
  obtain ⟨⟨L,hL⟩,e,he⟩ := Curves.prime f (CurveGeom.dim_one f) h
  obtain ⟨L,rfl⟩ := X.pic_surjective L
  have gen : x = (e x).val • c1 (.of_field f h) (X.pic L) := by
    apply e.injective
    rw [map_nsmul, he, hL, Int.cast_one, nsmul_one, ZMod.natCast_zmod_val]
  rw [gen, map_nsmul]
  congr 1
  apply e.injective
  have := LocallyOfFiniteType.isLocallyNoetherian f
  rw [pull_c1, he, he, Scheme.Hom.picMap_pic, Scheme.Pic.degree_pic,
    Scheme.Pic.degree_pic, LineBundle.degree_baseChange sq]

end degree

section constant
open KummerRoot (Const)

/-- An endo-arrow of a constant sheaf on a connected scheme comes from coefficients. -/
private lemma exists_const [ConnectedSpace X]
    {R : Type} [AddCommGroup R] {g : Geom (EtSite X) (EtSite X)}
    (a : (AbSh.const (EtSite X) R).Arrow (AbSh.const (EtSite X) R))
    (e : a.base = g) :
    ∃ ψ, a = .const g ψ := by
  subst e
  obtain ⟨x,-⟩ := OverPoint.center_surjective (Classical.ofNonempty : X)
  have h : (Sheets.const (EtSite X) R).Map (Sheets.const (EtSite X) R)
      (fun y => a.app y) := by
    nth_rw 1 [← Geom.pull_const a.base]
    exact a.map
  exact ⟨a.app x, AbSh.Arrow.ext rfl fun y =>
    heq_of_eq (AddMonoidHom.ext (congrFun (EtSite.const_map_preconnected h y x)))⟩

private lemma exists_iso [IsAlgClosed k] [ConnectedSpace X]
    (f : X ⟶ Sp k) (h : (ℓ : k) ≠ 0) (m : X ⟶ X) :
    ∃ (a : (mu ℓ X).Hom (Const ℓ X)) (ψ : ZMod ℓ →+ ZMod ℓ),
      (∀ x, Bijective (a.app x)) ∧
      a.arrow.comp (muMap ℓ m) = (AbSh.Arrow.const (EtSite.map m) ψ).comp a.arrow := by
  obtain ⟨z⟩ := root f h
  let a := (expMu z).binv (expMu_bijective z)
  have ha : a.arrow.IsPull := by
    have hz : (expMu z).arrow.IsPull := expMu_bijective z
    apply hz.of_comp
    rw [← AbSh.Hom.comp_arrow, AbSh.Hom.binv_comp]
    exact AbSh.Arrow.isPull_id
  have fac := ha.factor_comp (a.arrow.comp (muMap ℓ m)) (EtSite.map m)
    ((Geom.comp_id _).trans (Geom.id_comp _).symm)
  obtain ⟨ψ,hψ⟩ := exists_const _ (ha.factor_base (a.arrow.comp (muMap ℓ m)) (EtSite.map m)
    ((Geom.comp_id _).trans (Geom.id_comp _).symm))
  rw [hψ] at fac
  exact ⟨a,ψ,ha,fac.symm⟩

public theorem twist [IsAlgClosed k] [Fact ℓ.Prime] [Curves] [ConnectedSpace X]
    [CompactSpace X] (f : X ⟶ Sp k)
    [Smooth f] [SmoothOfRelativeDimension 1 f] [IsProjective f]
    (h : (ℓ : k) ≠ 0) {σ : k →+* k} {m : X ⟶ X}
    (sq : IsPullback m f f (Sp.map σ)) :
    ∃ (a : (mu ℓ X).Hom (Const ℓ X)) (ψ : ZMod ℓ →+ ZMod ℓ),
      (∀ x, Bijective (a.app x)) ∧
      a.arrow.comp (muMap ℓ m) = (AbSh.Arrow.const (EtSite.map m) ψ).comp a.arrow ∧
      ∀ x, (Et.post X ψ).H 2 ((Et.pull (ZMod ℓ) m).H 2 x) = x := by
  obtain ⟨a,ψ,ha,hw⟩ := exists_iso f h m
  refine ⟨a,ψ,ha,hw,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (switch ..).surjective x
  change (Et.post X ψ).H 2 (Et.pullH _ m 2 _) = _
  rw [pull_switch,post_switch]
  congr 1
  rw [← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H]
  have e : ((AbSh.Hom.const _ ψ).arrow.comp
      (AbSh.Arrow.const (EtSite.map m) (.id _))) = .const (EtSite.map m) ψ :=
    AbSh.Arrow.ext (Geom.comp_id _) fun _ => .refl _
  rw [e]
  obtain ⟨x,rfl⟩ := (a.bijective_H ha 2).2 x
  rw [← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H,
    ← hw, AbSh.Arrow.comp_H]
  exact congrArg _ (pull_eq f h sq x)

public lemma restrict_twist (h : Good ℓ X)
    {Y : Scheme} {m : X ⟶ X} {n : Y ⟶ Y} (j : Y ⟶ X)
    (sq : j ≫ m = n ≫ j)
    (a : (mu ℓ X).Hom (Const ℓ X)) (ψ : ZMod ℓ →+ ZMod ℓ)
    (ha : ∀ x, Bijective (a.app x))
    (w : a.arrow.comp (muMap ℓ m) = (AbSh.Arrow.const (EtSite.map m) ψ).comp a.arrow) :
    ∃ b : (mu ℓ Y).Hom (Const ℓ Y),
      (∀ x, Bijective (b.app x)) ∧
      b.arrow.comp (muMap ℓ n) = (AbSh.Arrow.const (EtSite.map n) ψ).comp b.arrow := by
  have t : (muMap ℓ j).IsPull := muMap_bijective h j
  let c := AbSh.Arrow.const (EtSite.map j) (.id (ZMod ℓ))
  have hc : c.IsPull := fun _ => bijective_id
  refine ⟨_, t.verticalFactor_bijective (k := c.comp a.arrow) (hc.comp ha) (Geom.id_comp _),
    t.cancel ((Geom.comp_id _).trans (Geom.id_comp _).symm) ?_⟩
  rw [AbSh.Arrow.comp_assoc, ← muMap_comp, ← sq, muMap_comp, ← AbSh.Arrow.comp_assoc,
    t.verticalFactor_comp, AbSh.Arrow.comp_assoc, w, ← AbSh.Arrow.comp_assoc]
  have e : c.comp (AbSh.Arrow.const (EtSite.map m) ψ) =
      (AbSh.Arrow.const (EtSite.map n) ψ).comp c := by
    change AbSh.Arrow.const ((EtSite.map m).comp (EtSite.map j)) ψ =
      AbSh.Arrow.const ((EtSite.map j).comp (EtSite.map n)) ψ
    rw [← EtSite.map_comp, ← EtSite.map_comp, sq]
  rw [e, AbSh.Arrow.comp_assoc, AbSh.Arrow.comp_assoc, t.verticalFactor_comp]

end constant
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.TopCurve
