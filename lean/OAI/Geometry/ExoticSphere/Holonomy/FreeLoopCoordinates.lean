import OAI.CategoryTheory.GroupoidCoefficients.SurfaceLoops
import OAI.Geometry.ExoticSphere.Holonomy.ReflectedContexts

/-!
A free basis of loops gives coordinates for local systems and records the paths induced by legs and
turns.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open _root_.CategoryTheory Category OAI.CategoryTheory.GroupoidCoefficients JetCharts

local notation "Π₁" => FundamentalGroupoid

abbrev loopGroup {X : Type} [TopologicalSpace X] (x : X) :=
  CategoryTheory.End (FundamentalGroupoid.mk x)

structure LoopBasis (F : ProductChart) (s : Surface) where
  basepoint : F.surface.X
  generators : Edges s → loopGroup basepoint
  free : Freely generators
  paths (y : Π₁ F.surface.X) : Nonempty (FundamentalGroupoid.mk basepoint ⟶ y)

variable {F G : ProductChart} {s : Surface} {S T : Manifold.Collars.OrientedManifold 2}

abbrev FiberEmbedding.fund (f : FiberEmbedding S T) : Π₁ S.X ⥤ Π₁ T.X :=
  FundamentalGroupoid.map ⟨_, f.cont⟩

namespace LoopBasis

abbrev post (x : Holonomy.LoopBasis F s) : Π₁ F.surface.X := ⟨x.basepoint⟩

abbrev freeGenerators (x : Holonomy.LoopBasis F s) :
    CategoryTheory.GroupoidCoefficients.LoopBasis s (Π₁ F.surface.X) :=
  ⟨x.post, x.generators, x.free, x.paths⟩

lemma paths_of_decomposable (h : F.Decomposable) (x : F.surface.X) (y : Π₁ F.surface.X) :
    Nonempty (FundamentalGroupoid.mk x ⟶ y) := by
  have := h.path
  exact ⟨⟦PathConnectedSpace.somePath _ y.as⟧⟩

abbrev mappedGenerator (y : Holonomy.LoopBasis G s) (i : Legs s) : loopGroup y.basepoint :=
  legWord s i y.generators

/-- The annular edge maps up to an approach path to `target`. -/
def Approaches (x : Holonomy.LoopBasis F .annulus) (f : FiberEmbedding F.surface T)
    {b : Π₁ T.X} (target : CategoryTheory.End b) : Prop :=
  ∃ p : b ⟶ f.fund.obj x.post,
    p ≫ f.fund.map (x.generators 0) = target ≫ p

def Along (x : Holonomy.LoopBasis F .annulus) (y : Holonomy.LoopBasis G s)
    (f : DirectEmbedding F G) (i : Legs s) : Prop :=
  x.Approaches f.toFiberEmbedding (y.mappedGenerator i)

def MapsMeridian (x : Holonomy.LoopBasis F .annulus)
    (f : FiberEmbedding F.surface F.surface) (rev : Bool) : Prop :=
  x.Approaches f (if rev then (x.generators 0)⁻¹ else x.generators 0)

lemma Approaches.swap
    {x : Holonomy.LoopBasis F .annulus} {f : FiberEmbedding F.surface T}
    {b : Π₁ T.X} {target : CategoryTheory.End b}
    (h : x.Approaches f target) :
    ∃ p : f.fund.obj x.post ⟶ b,
      f.fund.map (x.generators 0) ≫ p = p ≫ target := by
  obtain ⟨p, hp⟩ := h
  exact ⟨inv p, (by
      apply (cancel_epi p).mp
      rw [← assoc, hp, assoc, IsIso.hom_inv_id, comp_id, IsIso.hom_inv_id_assoc])⟩

lemma Along.braid_transport
    {x : Holonomy.LoopBasis F .annulus} {y : Holonomy.LoopBasis G s} {f : DirectEmbedding F G}
      {i : Legs s}
    (h : x.Along y f i) :
    x.freeGenerators.IntertwinesLoops y.freeGenerators (boundaryWord s i)
      f.toFiberEmbedding.fund := by
  obtain ⟨p, h⟩ := Approaches.swap h
  exact LoopBasis.braids_boundaryWord _ _ _ _ _ h

lemma MapsMeridian.forward
    {x : Holonomy.LoopBasis F .annulus} {f : FiberEmbedding F.surface F.surface}
      (h : x.MapsMeridian f false) :
    x.freeGenerators.IntertwinesLoops x.freeGenerators generatorLoop f.fund := by
  obtain ⟨p, h⟩ := Approaches.swap h
  exact LoopBasis.braids_generatorLoop_zero _ _ _ _ h

lemma MapsMeridian.reverse
    {x : Holonomy.LoopBasis F .annulus} {f : FiberEmbedding F.surface F.surface}
      (h : x.MapsMeridian f true) :
    x.freeGenerators.IntertwinesLoops x.freeGenerators inverseAnnulusLoop f.fund := by
  obtain ⟨p, h⟩ := Approaches.swap h
  exact LoopBasis.braids_inverseAnnulusLoop _ _ _ _ h

end LoopBasis

/-! Annulus marking and turns. -/

def windingEquiv (x : torus.surface.X) : loopGroup x ≃* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (windingNumber a)
  invFun n := arc x x n.toAdd
  left_inv := arc_windingNumber
  right_inv n := congrArg Multiplicative.ofAdd (windingNumber_arc x x n.toAdd)
  map_mul' a b := congrArg Multiplicative.ofAdd ((windingNumber_trans b a).trans (add_comm ..))

private theorem arc_free (x : torus.surface.X) :
    Freely (fun _ : Edges .annulus => show loopGroup x from arc x x 1) := by
  suffices Freely (fun _ : Edges .annulus => Multiplicative.ofAdd (1 : ℤ)) from
    this.equiv (windingEquiv x).symm
  intro H _ f
  have v : zpowersHom H (f 0) (Multiplicative.ofAdd 1) = f 0 :=
    show f 0 ^ (1 : ℤ) = _ from zpow_one _
  refine ⟨zpowersHom H (f 0), fun i => ?_, fun g hg =>
    MonoidHom.ext_mint ((hg 0).trans v.symm)⟩
  rw [(@Subsingleton.elim (Fin 1) _ i 0)]
  exact v

def annularLoopBasis : Holonomy.LoopBasis torus .annulus where
  basepoint := (1, 0)
  generators _ := arc _ _ 1
  free := arc_free _
  paths _ := ⟨arc _ _ 0⟩

theorem annularLoopBasis_windingNumber (i) : windingNumber (annularLoopBasis.generators i) = 1 :=
  windingNumber_arc ..

theorem annularLoopBasis_reverse_windingNumber (i) :
    windingNumber (show loopGroup annularLoopBasis.basepoint from (annularLoopBasis.generators
          i)⁻¹) = -1 :=
  (congrArg Multiplicative.toAdd (map_inv (windingEquiv _) (annularLoopBasis.generators i))).trans
    (congrArg Neg.neg (annularLoopBasis_windingNumber i))

open Manifold.Gluing Manifold.Cutting Manifold.Surface

def annularRotation : DirectEmbedding torus torus :=
  .straight _ _ {
    f := Prod.map Inv.inv reflectBand
    inj := inv_injective.prodMap reflectBand_inv.injective
    preservesOrientation := by
      have v := Manifold.Orientation.negative_reflect_circ.prod reflectBand_reversesOrientation
      rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
          Manifold.TangentOrientation.AtlasOrientation.neg_neg] at v
      exact v }

theorem windingNumber_map_inv (p : Path.Homotopic.Quotient annularLoopBasis.basepoint
      annularLoopBasis.basepoint)
    (f : C(torus.surface.X, torus.surface.X))
    (eqn : ∀ x, (f x).1 = x.1⁻¹) :
    windingNumber (p.map f) = -(windingNumber p) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
    obtain ⟨r, h⟩ := windingNumber_wireTransport p rfl
    have s : azimuth annularLoopBasis.basepoint = 0 := by simp [azimuth,annularLoopBasis]
    have t : azimuth (f annularLoopBasis.basepoint) = 0 := by simp [azimuth,eqn,annularLoopBasis]
    exact windingNumber_eq (p.map f.continuous) (-(windingNumber ⟦p⟧))
      (fun t => -r t) r.continuous.neg
      (fun t => by rw [Circle.exp_neg, h, ← eqn]; rfl)
      (by rw [r.source, s, t, neg_zero])
      (by rw [r.target, angleAt, angleAt, s, t]; push_cast; ring)

theorem annularLoopBasis_approaches {f : FiberEmbedding torus.surface torus.surface}
    {b : Π₁ torus.surface.X} {target : CategoryTheory.End b}
    (hw : windingNumber (f.fund.map (annularLoopBasis.generators 0)) = windingNumber target) :
    annularLoopBasis.Approaches f target := by
  refine ⟨arc _ _ 0, windingNumber_injective _ _ ?_⟩
  exact (windingNumber_trans (arc _ _ 0) _).trans (by
    rw [hw, add_comm]
    exact (windingNumber_trans target _).symm)

theorem allowFlip_false (f : FiberEmbedding torus.surface torus.surface)
    (eqn : ∀ x, (f.base x).1 = x.1) :
    annularLoopBasis.MapsMeridian f false := by
  apply annularLoopBasis_approaches
  exact windingNumber_vertical _ ⟨_, f.cont⟩ eqn

theorem allowFlip_true (f : FiberEmbedding torus.surface torus.surface)
    (eqn : ∀ x, (f.base x).1 = x.1⁻¹) :
    annularLoopBasis.MapsMeridian f true := by
  apply annularLoopBasis_approaches
  exact (windingNumber_map_inv _ ⟨_, f.cont⟩ eqn).trans
    ((congrArg Neg.neg (annularLoopBasis_windingNumber 0)).trans (annularLoopBasis_reverse_windingNumber 0).symm)

theorem allowFlip_annulusReflection :
    annularLoopBasis.MapsMeridian annulusReflection.reflection false :=
  allowFlip_false _ (fun _ => rfl)

theorem allowFlip_annularRotation :
    annularLoopBasis.MapsMeridian annularRotation.toFiberEmbedding true :=
  allowFlip_true _ (fun _ => rfl)

/-- Test at a loop at any annular basepoint with the designated wind. -/
theorem annularLoopBasis_stem {f : FiberEmbedding torus.surface T}
    {b : Π₁ T.X} {target : CategoryTheory.End b}
    {z : Π₁ torus.surface.X} (q : CategoryTheory.End z) (hz : windingNumber q = 1)
    (p : b ⟶ f.fund.obj z)
    (hp : p ≫ f.fund.map q = target ≫ p) :
    annularLoopBasis.Approaches f target := by
  let a : z ⟶ annularLoopBasis.post := arc _ _ 0
  refine ⟨p ≫ f.fund.map a, ?_⟩
  have k : a ≫ annularLoopBasis.generators 0 = q ≫ a :=
    windingNumber_injective _ _ ((windingNumber_trans a (annularLoopBasis.generators 0)).trans (by
      rw [annularLoopBasis_windingNumber, ← hz, add_comm]
      exact (windingNumber_trans q a).symm))
  rw [assoc, ← Functor.map_comp, k, Functor.map_comp, ← assoc, hp, assoc]

/-- Loop criterion for a leg ribbon, with possibly different endpoints downstairs. Thus path
formulas do not require casts on endpoints. -/
theorem annularLoopBasis_along
    {z : torus.surface.X} {t : G.surface.X}
    (y : Holonomy.LoopBasis G s) (f : DirectEmbedding torus G) (i : Legs s)
    (q : Path z z) (hz : windingNumber ⟦q⟧ = 1)
    (r : Path t t)
    (hr : ∀ u, f.base (q u) = r u)
    (p : Path.Homotopic.Quotient y.basepoint t)
    (hp : p.trans ⟦r⟧ = (show Path.Homotopic.Quotient y.basepoint y.basepoint from y.mappedGenerator
          i).trans p) :
    annularLoopBasis.Along y f i := by
  obtain rfl : f.base z = t := by simpa using hr 0
  obtain rfl : q.map f.cont = r := Path.ext (funext hr)
  exact annularLoopBasis_stem (z := ⟨z⟩) ⟦q⟧ hz p hp

end Holonomy

end

end OAI.Geometry.ExoticSphere
