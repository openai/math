module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dossier
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer

/-!
# Point coefficients

Use the general construction by probes with coefficients in points
of the algebraic group. It gives, up to canonical comparison, exactly
the Selmer complex on geometric coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime] [EtIntegralBC.{0}]


variable (A : AGp (Sp (G p)))

abbrev points : Crystal.Coeff p (rGW p) where
  obj X := .of (A.pt (Sp.pt X.r))
  map f := A.map f.ψ (by rw [Sp.pt_map, f.r])
  id _ x := AGp.map_id x
  comp _ _ x := (AGp.map_map ..).symm

namespace Points

variable {S S' : Type} [CommRing S] [CommRing S']
  {r : G p →+* S} {r' : G p →+* S'}
  (X : EulerLift (coordBase p) r) (Y : EulerLift (coordBase p) r')

abbrev shift {x y : (Sp (G p)).pt S} (e : x = y) : A.pt x ≃+ A.pt y where
  toFun a := ⟨a.val,a.property.trans e⟩
  invFun a := ⟨a.val,a.property.trans e.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := by cases e; intros; rfl

abbrev onStalk (x : (Sp S).GeomPt) :
    ((points A).pre X).stalk x ≃+ (A.et (Sp.map r)).stalk x :=
  shift A (Sp.map_pt _ _).symm

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods CategoryTheory

lemma model : ∃ h : ((points A).pre X).Valid,
    (((points A).pre X).ab h).sheets.Map (A.et (Sp.map r)).sheets (fun x => onStalk A X x) := by
  apply EtPre.valid_of_equiv _ (onStalk A X)
    (fun U => (shift A (Sp.map_pt r U.pt).symm).trans
      (Sec.ofPt.trans (A.etSec _ U.chart)))
  intro U a x t
  refine AGp.pt.ext (Scheme.pt.ext ?_)
  change t.span ≫ a.val.hom = Sp.map (U.ρ t) ≫ a.val.hom
  rw [U.ρ_hom]

lemma valid : (points A).Valid (coordBase p) := by
  intro S _ r X
  exact (model A X).choose

abbrev hom : ((valid A).ab X).Hom (A.et (Sp.map r)) where
  app x := (onStalk A X x).toAddMonoidHom
  map := (model A X).choose_spec

lemma natural (f : X.probe.Map Y.probe) :
    (A.etPull _ (X.over Y f)).comp (hom A X).arrow =
      (hom A Y).arrow.comp ((valid A).arrow X Y f) :=
  AbSh.Arrow.ext_apply ((Geom.id_comp _).trans (Geom.comp_id _).symm) fun _ _ _ =>
    AGp.pt.ext rfl

lemma global (a) :
    (hom A X).arrow.onGlobal ((valid A).secs X a) = A.ptSections (Sp.pt r) a := by
  refine Sheets.Hom.ext (funext fun x => funext fun _ => ?_)
  change (onStalk A X x) (((valid A).secs X a).app x ()) = _
  rw [(valid A).secs_app]
  refine AGp.pt.ext (Scheme.pt.ext ?_)
  change Sp.map x.locPoint.toRingHom ≫ a.val.hom = x.locPoint.hom ≫ a.val.hom
  rw [show Sp.map x.locPoint.toRingHom = x.locPoint.hom from Sp.map_pre _]

end Points

variable {A} (d : Condition A)

abbrev pointFile : Dossier p where
  c := points A
  valid := Points.valid A
  deep := d.geo
  φ_mem v _ h := d.frob_mem v h

namespace Points

abbrev pocket : (pointFile d).geo.toPocket.Hom d.sealG.toPocket where
  U := hom A (globalLift p)
  L v := hom A (localLift p v)
  res v := natural A (globalLift p) (localLift p v) (ιProbe p v)

abbrev arrow : (pointFile d).geo.Arrow d.sealG where
  toArrow := (pocket d).arrow
  D _ := .id _
  inc v x := global A (localLift p v) x.val

def cmp : (pointFile d).tot ⟶ₖ d.frame.geo := (arrow d).diagram.tot

lemma arrow_frob : d.sealFrob.comp (arrow d) = (arrow d).comp (pointFile d).frob :=
  Seal.Arrow.ext (Pocket.Arrow.ext
      (natural A (globalLift p) (globalLift p) (globalφ p))
      (fun v => natural A (localLift p v) (localLift p v) (localφ p v)))
    (fun _ => rfl)

lemma cmp_Φ : d.frame.Φ.comp (cmp d) = (cmp d).comp (pointFile d).Φ := by
  change d.sealFrob.diagram.tot.comp _ = _
  rw [cmp, ← Cospan.Hom.comp_tot, ← Seal.Arrow.comp_diagram, arrow_frob,
    Seal.Arrow.comp_diagram, Cospan.Hom.comp_tot]
  rfl

open Cx

omit [EtIntegralBC] in
private lemma prod_qiso {X : Cx} {Y : Cx} {X' : Cx} {Y' : Cx}
    {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'} (hf : f.Qiso) (hg : g.Qiso) :
    (prod.map f g).Qiso := by
  intro i
  have e : prod.HEquiv X' Y' i ∘ (prod.map f g).H i =
      Prod.map (f.H i) (g.H i) ∘ prod.HEquiv X Y i := by
    funext
    simp only [Function.comp_apply, prod.HEquiv_apply, Prod.map_apply,
      ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
    rfl
  rw [← (prod.HEquiv X' Y' i).bijective.of_comp_iff', e]
  exact ((hf i).prodMap (hg i)).comp (prod.HEquiv X Y i).bijective

omit [EtIntegralBC] in
private lemma tot_qiso {X : Cospan} {Y : Cospan} (f : X.Hom Y)
    (hu : f.U.Qiso) (hl : ∀ v, (f.L v).Qiso) (hd : ∀ v, (f.D v).Qiso) :
    f.tot.Qiso :=
  fiber.qiso_map f.expanded.square (prod_qiso hu (pi.qiso_map hd)) (pi.qiso_map hl)

lemma cmp_qiso : (cmp d).Qiso := by
  apply tot_qiso
  · change (pocket d).bank.U.Qiso
    rw [Pocket.Hom.bank_U]
    exact (hom A (globalLift p)).bijective_H (fun x => (onStalk A _ x).bijective)
  · intro v
    change ((pocket d).bank.L v).Qiso
    rw [Pocket.Hom.bank_L]
    exact (hom A (localLift p v)).bijective_H (fun x => (onStalk A _ x).bijective)
  · intro v
    exact Cx.Hom.qiso_id

end Points
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
