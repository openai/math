module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Sea
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Fixed
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Setup
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Strict
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Fixed point terms of the finite-level trace

As `Obs` taking H⁰ of fiber coefficients. Choose these by pullback
through the geometric Laurent line, for computing via a geometric
cover. Re-index to `Fix`, and compare with arbitrary choices.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry CategoryTheory

namespace Test
open La Sea

variable {p ℓ r : ℕ} [Fact p.Prime]

abbrev σ (p r : ℕ) [Fact p.Prime] := φk p ^ r
abbrev wind (p r : ℕ) [Fact p.Prime] := sweep (σ p r).toRingHom

/-- Semilinear fixed points on the geometric line. -/
abbrev Station (p r : ℕ) [Fact p.Prime] :=
  Fixed (C p).base (wind p r).main (σ p r).toRingHom

variable (x : Station p r)

def shadow : Fix p r :=
  ⟨⟨x.val ≫ Sp.map (cG p)⟩, Scheme.pt.ext (by
    change Sp.map (σ p r).toRingHom ≫ x.val ≫ Sp.map (cG p) = _
    rw [← Category.assoc, ← x.property.2, Category.assoc, over_base])⟩

def paths (p r : ℕ) [Fact p.Prime] : Station p r ≃ Fix p r :=
  Equiv.ofBijective shadow (by
    have pb : IsPullback (Sp.map (cG p)) (C p).base
        (Sp.map LaurentPolynomial.C) (Sp.map (ck p)) := by
      rw [line_base]
      exact pullback_G p
    refine ⟨?_, ?_⟩
    · exact fun x y h => Subtype.ext (pb.hom_ext (congrArg (fun z => z.val.hom) h)
        (x.property.1.trans y.property.1.symm))
    · intro y
      obtain ⟨x, hx, e⟩ := pb.exists_lift y.val.hom (𝟙 _) (by
        exact congrArg Scheme.pt.hom (Sp.ptEquiv.injective (Subsingleton.elim _ _)))
      refine ⟨⟨x, e, pb.hom_ext ?_ ?_⟩, Subtype.ext (Scheme.pt.ext hx)⟩
      · rw [Category.assoc, over_base, hx, Category.assoc, hx]
        exact congrArg Scheme.pt.hom y.property.symm
      · rw [Category.assoc, (wind p r).semi_main, ← Category.assoc, e, Category.assoc,
          e, Category.comp_id, Category.id_comp])

variable (A : SystemCoeff p)

abbrev port := (EtSite.map x.val).pullAb (base A)
abbrev berth := (EtSite.map x.val).pullAbArrow (base A)
lemma berth_pull : (berth x A).IsPull := (EtSite.map x.val).isPull_pullAbArrow _

abbrev portUnit := (berth x A).comp (Sea.unit A)

lemma unit_pull : (portUnit x A).IsPull :=
  (berth_pull x A).comp ((down p).isPull_pullAbArrow _)

abbrev portF : (port x A).Arrow (port x A) :=
  (berth_pull x A).factor ((berth x A).comp (actBase (σ p r) A))
    (EtSite.map (Sp.map (σ p r).toRingHom))
    (by
      change (EtSite.map (wind p r).main).comp (EtSite.map x.val) = (EtSite.map x.val).comp _
      rw [← EtSite.map_comp, ← EtSite.map_comp, x.property.2])

lemma portF_berth :
    (portF x A).comp (berth x A) = (berth x A).comp (actBase (σ p r) A) :=
  AbSh.Arrow.IsPull.factor_comp ..

lemma portF_unit : (portF x A).comp (portUnit x A) = portUnit x A := by
  rw [portUnit, ← AbSh.Arrow.comp_assoc, portF_berth, AbSh.Arrow.comp_assoc, act_unit]

variable {A} {B : SystemCoeff p}

abbrev post (f : A.Hom B) : (port x A).Hom (port x B) :=
  (EtSite.map x.val).pullAbHom (baseMap f)

lemma post_berth (f : A.Hom B) :
    (post x f).arrow.comp (berth x A) = (berth x B).comp (baseMap f).arrow :=
  ((EtSite.map x.val).pullAbArrow_nat _).symm

lemma comm_H {S : Site} {A B C D : AbSh S}
    {u : A.Hom B} {v : C.Hom D} {a : B.Arrow D} {b : A.Arrow C}
    (h : a.comp u.arrow = v.arrow.comp b) (y) :
    a.H 0 (u.H 0 y) = v.H 0 (b.H 0 y) := by
  have := congrArg (fun t => t.H 0) h
  simp only [AbSh.Arrow.comp_H, AbSh.Hom.arrow_H] at this
  exact DFunLike.congr_fun this y

abbrev portObs : Obs.{1} (EtSite (Sp (G p))) where
  obj A := (port x A).H 0
  map := (AbSh.Hom.HAdd 0).comp ⟨⟨post x, rfl⟩, fun _ _ => rfl⟩
  id := AbSh.Hom.id_H ..
  comp f g := AbSh.Hom.comp_H (post x f) (post x g) _
  phi A := (portF x A).H 0
  comm f := comm_H (u := post x f) (v := post x f) (by
    apply (berth_pull x _).cancel ((Geom.id_comp _).trans (Geom.comp_id _).symm)
    have e : (baseMap f).arrow.comp (actBase (σ p r) _) =
        (actBase (σ p r) _).comp (baseMap f).arrow :=
      congrArg Sel.Pocket.Arrow.U (Sea.nat _ f)
    rw [AbSh.Arrow.comp_assoc, post_berth, AbSh.Arrow.comp_assoc, portF_berth,
        ← AbSh.Arrow.comp_assoc, ← AbSh.Arrow.comp_assoc, post_berth, portF_berth,
        AbSh.Arrow.comp_assoc, AbSh.Arrow.comp_assoc, e])

abbrev portTest (f : A.Hom A) := (post x f).arrow.comp (portF x A)

lemma trace_test (f : A.Hom A) (n : ℕ) :
    (portObs x).trace n f = ztr n ((portTest x f).H 0) := by
  rw [portTest, AbSh.Arrow.comp_H, AbSh.Hom.arrow_H]
  rfl

section Strict

variable (t : (Sp (k p)).GeomPt)
variable (D : AbSh.{1,0} (EtSite (Sp (k p))))

private def sectionVal : D.Sections →+ D.stalk t :=
  ⟨⟨fun s => s.app t (), rfl⟩, fun _ _ => rfl⟩

private def ev : D.H 0 ≃+ D.stalk t :=
  D.hZero.symm.trans (AddEquiv.ofBijective (sectionVal t D)
    (EtSite.eval_bijective_of_strict D.sheets (isStrictCenter_field _)))

end Strict

variable {n : ℕ}

lemma free (h : LocalFree n A) :
    ZFree n ((port x A).H 0) :=
  (h.free _).of_equiv (ev (.of (𝟙 _)) (port x A)).symm

lemma good : (portObs x).Good n := by
  refine ⟨?_, ?_⟩
  · intro A h
    let t := Scheme.GeomPt.of (𝟙 (Sp (k p)))
    have : Finite ((port x A).stalk t) := h.lisse.finite _
    exact Finite.of_injective _ (ev t (port x A)).injective
  · intro A B C _ _ _ f g s
    have h : AbSh.ShortExact (post x f) (post x g) :=
      (s.pullAb _).pullAb _
    change Injective ((post x f).H 0) ∧ _ ∧ Surjective ((post x g).H 0)
    exact ⟨Cx.inj_of_exact_zero (h.les.left (sub_add_cancel 0 1))
          ((port x C).H_sepClosed (by decide)),
        h.les.mid 0,
        Cx.surj_of_exact_zero (h.les.right rfl) ((port x A).H_sepClosed (by decide))⟩

/-- Convert fixed-point observation to any other fiber model. -/
lemma compare (h : LocalFree n A) (M : FiberModel A (paths p r x)) :
    (portObs x).trace n (.id A) = ztr n (M.F.H 0) := by
  rw [Obs.trace, Obs.id]
  have e : M.i.base = (portUnit x A).base := M.base.trans (EtSite.map_comp ..)
  let u := (unit_pull x A).verticalFactor M.i e
  have un : u.arrow.comp (portUnit x A) = M.i := (unit_pull x A).verticalFactor_comp ..
  have bij := u.bijective_H ((unit_pull x A).verticalFactor_bijective M.pull e) 0
  have sq : M.F.comp u.arrow = u.arrow.comp (portF x A) := by
    apply (unit_pull x A).cancel
    · exact (Geom.id_comp _).trans (M.baseF.trans (Geom.comp_id _).symm)
    · rw [AbSh.Arrow.comp_assoc, un, M.comp, AbSh.Arrow.comp_assoc, portF_unit, un]
  exact ztr_conj (free x h) bij (fun _ => (comm_H sq _).symm)

end Test
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
