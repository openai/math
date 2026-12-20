module
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.RingTheory.Flat.TorsionFree

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse
public import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular
import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular

/-!
# Generization criterion for morphisms

On locally noetherian schemes, a family in a sheaf with injective
generization maps is a section as soon as compatible with
generizations. Indeed equality locus against a genuine section is
clopen; this reduces our claim to realizing germ values at one point
at a time. The clopen technique and usage here are from
`OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse`.

In particular applies to the represented sheaf on a regular scheme.
-/

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  {A : (EtSite X).pt → Type*} {U : X.EtChart} (a : Sheets A)
  (inj : ∀ ⦃x y⦄ (g : (EtSite X).Gen x y), Injective (g.act a))

include inj


private lemma gen_locus (r t : (EtSite X).Fam A U) (hr : a.Good r)
    (ht : ∀ ⦃x y⦄ (g : (EtSite X).Gen x y) u,
      g.act a (t x u) = t y (g.on u)) :
    ∃ O : U.left.Opens, ∀ (x : X.GeomPt) (u : x.Lift U.hom),
      u.up.center ∈ O ↔ r x u = t x u := by
  have := LocallyOfFiniteType.isLocallyNoetherian U.hom
  obtain ⟨O,hO,e⟩ := EtSite.clopen_of_gen (X := U.left)
    (fun x => r _ (x.taut U.hom) = t _ (x.taut U.hom)) (by
      intro x y g
      let k : (EtSite X).Gen (x.push U.hom) (y.push U.hom) := g.push (EtSite.map U.hom)
      have hk : k.on (x.taut U.hom) = y.taut U.hom := g.act_global (OverSite.taut_global U)
      rw [← (inj k).eq_iff, k.act_good hr, ht, hk])
  refine ⟨⟨O,hO.isOpen⟩, fun x u => ?_⟩
  induction x, u using OverPoint.Lift.induction with
  | taut y => exact e y


public lemma Sheets.good_of_gen (t : (EtSite X).Fam A U)
    (ht : ∀ ⦃x y⦄ (g : (EtSite X).Gen x y) u,
      g.act a (t x u) = t y (g.on u)) : a.Good t := by
  refine a.locality fun x u => ?_
  obtain ⟨V,v,i,rfl,r,hr,e⟩ := a.exists_good_over u (t x u)
  obtain ⟨O,hO⟩ := gen_locus a inj r (fun y w => t y ((EtSite X).map i y w)) hr
    (fun x y g w => by rw [ht,g.nat])
  obtain ⟨w,hw⟩ := OverPoint.Lift.refine_open v O ((hO x v).mpr e)
  have he : MorphismProperty.IsMultiplicative @Etale.{0} :=
    HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities
  have : MorphismProperty.IsStableUnderComposition @Etale.{0} := he.toIsStableUnderComposition
  let f := (show X.EtChart from V).joinHom (Scheme.EtChart.of O.ι)
  refine ⟨_, w, f ≫ i, by rw [Site.map_comp]; exact congrArg _ hw,
    (hr.res f).congr fun y u => ?_⟩
  rw [Site.map_comp]
  apply (hO _ _).mp
  exact (OverPoint.Lift.up u).center.property

public lemma Sheets.map_of_gen {B : (EtSite X).pt → Type*} (b : Sheets B)
    (f : ∀ x, B x → A x)
    (h : ∀ ⦃x y⦄ (g : (EtSite X).Gen x y) v, g.act a (f x v) = f y (g.act b v)) :
    b.Map a f :=
  fun _ _ e => a.good_of_gen inj _ (fun _ _ g _ => by rw [h, g.act_good e])

omit inj [IsLocallyNoetherian X]


variable {x y : X.GeomPt} [IsRegularLocalRing (X.Os x.center)]

public lemma Site.Gen.injective_onO (g : (EtSite X).Gen x y) :
    Injective g.onO := by
  have := x.regular_O
  have := IsRegularLocalRing.isDomain x.O
  let := g.onO.toAlgebra
  have : Module.Flat x.O y.O := Flat.SpecMap_iff.mp (inferInstanceAs (Flat g.onLoc))
  exact FaithfulSMul.algebraMap_injective x.O y.O


public lemma AGp.et_gen_injective {S : Scheme.{0}} [IsLocallyNoetherian S]
    (B : AGp S) (s : X ⟶ S) (g : (EtSite X).Gen x y) :
    Injective (g.act (B.et s).sheets) := by
  intro a b e
  rw [et_gen, et_gen] at e
  have : IsSchemeTheoreticallyDominant g.onLoc := dense_specMap _ g.injective_onO
  exact pt.ext (Scheme.pt.ext (ext_of_dense B.alg.π
    (congrArg Scheme.pt.hom (a.property.trans b.property.symm)) g.onLoc
    (congrArg (·.val.hom) e)))

end OAI.NumberTheory.Transcendence
