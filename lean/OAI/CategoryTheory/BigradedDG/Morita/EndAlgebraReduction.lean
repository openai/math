import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization
import OAI.Geometry.ExoticSphere.Detection.TraceTransport

/-!
Restriction to an endomorphism algebra reduces pointed cofiber estimates to tests on individual
columns of a bimodule.
-/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace CategoryTheory.BigradedDG.Morita.BundledCategory
variable (S : BundledCategory)

/-- Orthogonal block criterion at u, use on perfect presentation. -/
def GeneratesWithOrthogonal (u : S) : Prop :=
  ∀ P : Morita.RightModule S.underlying, Subsingleton (P.cohomology () u) →
    (∀ v, Subsingleton (S.cohomology v u) ∧ Subsingleton (S.cohomology u v) →
        Subsingleton (P.cohomology () v)) →
    ∀ v, Subsingleton (P.cohomology () v)

end CategoryTheory.BigradedDG.Morita.BundledCategory

variable {I : Type} {A : Morita.IndexedCategory I} {i : I}

abbrev CategoryTheory.BigradedDG.Morita.atEndRight :=
  Morita.restrictRight (fun _ : Unit => i) () (B := A)

abbrev CategoryTheory.BigradedDG.Morita.atEndLeft :=
  Morita.restrictLeft (fun _ : Unit => i) () (B := A)

abbrev Geometry.ExoticSphere.Detection.TracePairing.atEndAlgebra :=
  Geometry.ExoticSphere.Detection.TracePairing.restrict (fun _ : Unit => i) () (B := A)

structure CategoryTheory.BigradedDG.Morita.BlockRestriction where
  toExtension {I : Type} {A : Morita.IndexedCategory I} (h : Morita.PerfectHull A) (i) (b : h.category.GeneratesWithOrthogonal (h.includeObj i))
    (P : Morita.PointedRightModule A i) :
    Morita.PointedMap P ((Morita.atEndRight P).comp ((A.inclusion (fun _ => i)).pointedAt ()))

namespace CategoryTheory.BigradedDG.Morita.BlockRestriction
variable (q : BlockRestriction) (p : RestrictionCalculus) (h : PerfectHull A)
  (b : h.category.GeneratesWithOrthogonal (h.includeObj i))
variable (Y : Geometry.ExoticSphere.Detection.TracePairing A i)

def restrictPairing :
    PointedMap (Y.east.comp Y.west) ((atEndRight Y.east).comp (atEndLeft Y.west)) :=
  (((q.toExtension h i b Y.east).append Y.west).trans
      (PointedZigzag.associator ..).symm.toPointedMap).trans
    (((p.restrictLeft (fun _ => i) () Y.west).ext.symm.toPointedMap).prepend (atEndRight Y.east))

def transport : Geometry.ExoticSphere.Detection.TraceTransport Y Y.atEndAlgebra where
  east := id
  west := id
  send := {
    map := (q.restrictPairing p h b Y).map.cohomMap
    map_vacuum := (q.restrictPairing p h b Y).map_point
    map_marked := by
      let x : (atEndLeft Y.west).bimodule.cohomology () () :=
        Y.markedPairing.trace.val ▷ Y.west.point
      let x' : Y.west.bimodule.cohomology i () := x
      let m := q.toExtension h i b Y.east
      have t :
          m.map.cohomMap Y.east.point = ((atEndRight Y.east).point ⋈ (A.inclusion (fun _ => i)).mark
              ()) :=
        m.map_point
      dsimp only [Geometry.ExoticSphere.Detection.MarkedPairing.marked]
      rw [barPairing_balance]
      refine Eq.trans ?_ (barPairing_balance _ _ _).symm
      simp only [restrictPairing, PointedZigzag.trans, PointedZigzag.append, PointedZigzag.prepend,
          PointedZigzag.toPointedMap, PointedZigzag.symm, PointedZigzag.associator]
      change _ = (atEndRight Y.east).point ⋈ x
      rw [Zigzag.trans_cohomMap, Zigzag.trans_cohomMap]
      rw [Zigzag.append_barPairing]
      rw [t]
      rw [Zigzag.toDerivedMap_cohomMap, barAssociator_symm_pair, Zigzag.prepend_barPairing,
          Zigzag.toDerivedMap_cohomMap]
      congr 1
      let e := p.restrictLeft (fun _ => i) () Y.west
      change e.ext.map.symm.cohomMap (_ ⋈ x') = x
      exact (congrArg e.ext.map.symm.cohomMap (e.app _ x).symm).trans (e.ext.map.symm_apply x)
  }

end CategoryTheory.BigradedDG.Morita.BlockRestriction

end

end OAI

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B : Morita.DGAlgebra} {S : Set (AlgebraCohomology A)} {F : AlgebraMorphism A B}

lemma CohomologyMap.eq_zero_below {X Y} (f : CohomologyMap X Y) {s} (h : VanishesBelow X s)
    {g} (l : totalDegree g < s)
    {x} (hx : Homogeneous g (f x)) : f x = 0 := by
  have e : f (X.coh.cx.proj g x) = Y.coh.cx.proj g (f x) :=
    X.coh.cx.map_proj _ f.toLinearMap (fun _ _ => f.map_degree) g x
  rw [← Y.coh.cx.mem_component.mp hx, ← e,
    h l (show Homogeneous g (X.coh.cx.proj g x) from X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..)),
    map_zero]

/-- Fractions preserve lower bounds. -/
lemma IsLocalization.relativeBound (b : FractionCalculus) {T : Set (EndFamily A)}
    (loc : IsLocalization T F) :
    F.bimodule.ShiftsBound 0 := by
  rintro M s t ⟨⟩ ⟨⟩ g l y hy
  have c := (b.bimoduleFractions loc).right M () ()
  obtain ⟨d, hd, x, e⟩ := c.clearsDenominators y
  obtain ⟨n, hn⟩ := loc.ore.degree hd
  have k : totalDegree (g + (2*n, -(2*n))) < s := by
    change g.1 + g.2 < s + 0 at l
    change g.1 + 2*n + (g.2 + -(2*n)) < s
    omega
  have r := hy.rightAction (F.mapCohomology.map_degree (hn ()))
  apply (c.action_bijective d hd).injective
  change y ◁ _ = 0 ◁ _
  rw [e, map_zero, LinearMap.zero_apply]
  rw [e] at r
  exact (F.pointedBimodule.pairRight M).eq_zero_below (t ..) k r

structure TorsionBound (P : PointedLeftModule A ()) (S : Set (AlgebraCohomology A)) : Prop where
  relativeBound : P.bimodule.ShiftsBound 0
  kernel_torsion {M : Morita.RightModule A} {s} (t : M.VanishesBelow s)
    {g} (l : totalDegree g ≤ s) {x : M.cohomology () ()} (hx : Homogeneous g x) (z : x ⋈ P.point = 0) :
    ∃ d ∈ S, (∃ n : ℤ, Homogeneous (2*n, -(2*n)) d.val) ∧ x ◁ d.val = 0

variable {P P' : PointedLeftModule A ()} {Q : PointedLeftModule B ()}

lemma IsLocalization.torsionBound (b : FractionCalculus)
    (loc : IsLocalization (constantFamilies S) F)
    (h : Q.CofiberBound 0) : TorsionBound (F.pointedBimodule.comp Q) S where
  relativeBound := (loc.relativeBound b).comp h.relativeBound
  kernel_torsion {M _} t _ l {x} hx z := by
    have e : (x ⋈ F.mark ()) = 0 := by
      apply (h.zero ((loc.relativeBound b).apply_zero t)).inj l
        ((F.pointedBimodule.pairRight M).map_degree hx)
      change (x ⋈ F.mark ()) ⋈ Q.point = 0
      change x ⋈ F.mark () ⋈ Q.point = 0 at z
      rw [← barAssociator_pair, z, map_zero]
    obtain ⟨d, hd, w⟩ := ((b.bimoduleFractions loc).right M () ()).kernel_torsion x e
    obtain ⟨n, g⟩ := loc.ore.degree hd
    exact ⟨_, hd, ⟨n, g ()⟩, w⟩

lemma TorsionBound.equiv (h : TorsionBound P S) (e : PointedEquivalence P P') :
    TorsionBound P' S where
  relativeBound := h.relativeBound.equiv e.map
  kernel_torsion {M _} t _ l _ hx z :=
    h.kernel_torsion t l hx (by
      rw [← e.symm.map_point, ← Zigzag.prepend_barPairing, z, map_zero])

lemma ModuleCounit.adjunct_ract {M : Morita.RightModule B} (d : ModuleCounit F M)
    (x : d.restriction.cohomology () ()) (y : A.cohomHom () ()) :
    d.adjunct () (x ◁ y) = d.adjunct () x ◁ F.mapCohomology y := by
  change d.counit.mapCohomology (d.comparison.cohomMap ((x ◁ y) ⋈ F.mark ())) = _
  rw [barPairing_balance, ← F.lift_mark, ← barPairing_rightAction, Zigzag.rightAction,
      BimoduleMap.rightAction]
  rfl

theorem LeftStrict.reflect_denominatorBound (b : HasModuleCounits) (f : LeftStrict F)
    (h : TorsionBound (F.pointedBimodule.comp Q) S) :
    TorsionBound Q (F.ring '' S) where
  relativeBound := f.reflect_relativeBound b h.relativeBound
  kernel_torsion {M s} t {g} l {x} hx z := by
    obtain ⟨d⟩ := b F M
    obtain ⟨y, rfl⟩ := (d.adjunct_bij ()).surjective x
    have gy := (d.adjunct ()).reflects_degree (d.adjunct_bij ()).injective hx
    have w : y ⋈ F.mark () ⋈ Q.point = 0 := by
      apply ((d.tensorComparison Q.bimodule).bijective () ()).injective
      rw [map_zero]
      apply (d.extension_coneBound b f h.relativeBound t).inj (by omega)
        ((d.tensorComparison Q.bimodule).cohomMap.map_degree (((F.pointedBimodule.comp Q).pairRight d.restriction).map_degree gy))
      change (d.counit.append Q.bimodule).mapCohomology ((d.tensorComparison Q.bimodule).cohomMap
          (y ⋈ F.mark () ⋈ Q.point)) = _
      rw [ModuleCounit.tensorComparison, Zigzag.trans_cohomMap, barAssociator_pair,
          Zigzag.append_barPairing, BimoduleMap.append_barPairing]
      exact z
    obtain ⟨k, hk, ⟨n, kn⟩, e⟩ := h.kernel_torsion (d.restriction_lower t) l gy w
    exact ⟨_, ⟨k, hk, rfl⟩, ⟨n, F.mapCohomology.map_degree kn⟩, by
      change _ ◁ F.mapCohomology k.val = _
      rw [← d.adjunct_ract, e, map_zero]⟩

def tensorDenominators (S : Set (AlgebraCohomology A)) (T : Set (AlgebraCohomology B)) :
    Set (AlgebraCohomology (A ▪ B)) :=
  {d | ∃ a ∈ S, ∃ b ∈ T, d = (includeLeft A B).ring a * (includeRight A B).ring b}

def TensorTorsionBound :=
  ∀ {A B : Morita.DGAlgebra} {S T} {P : PointedLeftModule A ()} {Q : PointedLeftModule B ()},
    TorsionBound P S → TorsionBound Q T → TorsionBound (tensorLeftModules P Q)
      (tensorDenominators S T)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i : I} {f : I → J}

abbrev RightAdjoint.atPt {F : QuasiFunctor A B f} (r : RightAdjoint F) (i) :
    PointedBimodule B A (f i) i :=
  ⟨_, r.generator i, r.generator_gr i⟩

set_option genInjectivity false

structure RightAdjoints where
  chooseAdjoint {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J}
    (F : QuasiFunctor A B f) : RightAdjoint F
  pairsBijectively {A B : Morita.DGAlgebra} {F : AlgebraMorphism A B} (r : RightAdjoint F) : UniversalPairingIso r.pointedBimodule
  unitMap {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J}
    {F : QuasiFunctor A B f} {i} (r : RightAdjoint F) (k : PointedLeftModule A i) :
    PointedMap k ((F.pointedAt i).comp ((r.atPt i).comp k))

abbrev RightAdjoints.ext (b : RightAdjoints) (F : QuasiFunctor A B f) (k : PointedLeftModule A i) :
    PointedLeftModule B (f i) :=
  ((b.chooseAdjoint F).atPt i).comp k

structure LocalizedEndBaseChange where
  commute (b : RightAdjoints) {I : Type} {A B : IndexedCategory I} {F : QuasiFunctor A B id} {s : Set (EndFamily A)}
    (h : IsLocalization s F) {i} (k : PointedLeftModule A i) :
    PointedEquivalence (b.ext (F.endAt i) (atEndLeft k)) (atEndLeft (b.ext F k))

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : Morita.DGAlgebra}
open Function

structure CentralInvolution (A : Morita.DGAlgebra) where
  val : AlgebraCohomology A
  degree : Homogeneous 0 val.val
  central (x) : Commute val x
  square_eq_one : val * val = 1

def CentralInvolution.projector (s : CentralInvolution A) := (1/2 : ℂ) • (1 + s.val)

/-- Positive factor map, with elementary tests. -/
structure PositiveFactor (s : CentralInvolution A) where
  target : Morita.DGAlgebra
  map : AlgebraMorphism A target
  isLocalization : IsLocalization (generatedFamilies {s.projector}) map
  image_eq_one : map.ring s.val = 1
  surjective : Surjective map.ring
  ker (x) : map.ring x = 0 → x * (1 + s.val) = 0

/-- Inclusion of positive part after projecting a pointed left module. -/
structure TensorInjection (Y X : PointedLeftModule A ()) where
  inc : PointedMap Y X
  tensor_injective (M : Morita.RightModule A) : Injective ((inc.map.prepend M).cohomMap (i := ()) (j := ()))

structure PositiveFactors where
  factor {A : Morita.DGAlgebra} (s : CentralInvolution A) : PositiveFactor s
  baseChange {A B : Morita.DGAlgebra} {s : CentralInvolution A} {t : CentralInvolution B} (f : AlgebraMorphism A B) (h : f.ring s.val = t.val) :
    ∃ g, BaseChangeSquare f (factor s).map (factor t).map g
  reflects_zero {A : Morita.DGAlgebra} {s : CentralInvolution A} {X : PointedRightModule A ()} (h : X.point ◁ s.val.val = X.point)
      (z : (X.comp (factor s).map.pointedBimodule).point = 0) : X.point = 0
  inclusion (d : RightAdjoints) {A : Morita.DGAlgebra} {s : CentralInvolution A} {X : PointedLeftModule A ()}
      (h : s.val.val ▷ X.point = X.point) :
    Nonempty (TensorInjection ((factor s).map.pointedBimodule.comp (d.ext (factor s).map X)) X)

lemma TensorInjection.cofiberBound {Y X : PointedLeftModule A ()} (e : TensorInjection Y X)
    {f : AlgebraMorphism C A} (p : (f.pointedBimodule.comp X).CofiberBound 0) :
    (f.pointedBimodule.comp Y).CofiberBound 0 := by
  refine p.of_map (e.inc.prepend _) ?_
  intro M n l
  have hx := (p.relativeBound l).equiv (barAssociator M f.bimodule X.bimodule)
  have hy : ((M ⊚ f.bimodule) ⊚ Y.bimodule).VanishesBelow (n+0) := by
    rintro ⟨⟩ ⟨⟩
    exact VanishesBelow.of_inj (hx () ()) (e.tensor_injective _)
  exact hy.equiv (barAssociator M f.bimodule Y.bimodule).symm

lemma cofiberBound_assoc {i j s : Unit} {p : PointedBimodule C A i j} {q : PointedBimodule A B j s}
    {k : PointedLeftModule B s}
    (h : (p.comp (q.comp k)).CofiberBound 0) : ((p.comp q).comp k).CofiberBound 0 :=
  h.equiv (PointedZigzag.associator ..)

lemma pointed_comp (f : AlgebraMorphism C A) (g : AlgebraMorphism A B) :
    ((f.compose g).pointedBimodule : PointedBimodule C B () ()) =
      (f.pointedBimodule : PointedBimodule C A () ()).comp g.pointedBimodule := rfl

lemma cofiberBound_comp {f : AlgebraMorphism C A} {g : AlgebraMorphism A B}
    {k : PointedLeftModule B ()}
    (h : (f.pointedBimodule.comp (g.pointedBimodule.comp k)).CofiberBound 0) :
    ((f.compose g).pointedBimodule.comp k).CofiberBound 0 := by
  rw [pointed_comp]
  exact cofiberBound_assoc h

lemma PositiveFactors.cofiberBound (b : PositiveFactors) (d : RightAdjoints)
    {s : CentralInvolution A} {X : PointedLeftModule A ()} (h : s.val.val ▷ X.point = X.point)
    {f : AlgebraMorphism C A} (p : (f.pointedBimodule.comp X).CofiberBound 0) :
    ((f.compose (b.factor s).map).pointedBimodule.comp (d.ext (b.factor s).map X)).CofiberBound 0 :=
  cofiberBound_comp ((b.inclusion d h).some.cofiberBound p)

lemma leftStrict_of_bijective (b : FractionCalculus) {F : AlgebraMorphism A B}
    (e : Bijective F.ring) :
    LeftStrict F := by
  have l : IsLocalization {1} F := by
    constructor
    · refine ⟨rfl, by simp, by simp, ?_, ?_⟩
      · rintro _ rfl; exact ⟨0, A.one_degree⟩
      · rintro _ rfl i j x
        use 1
        change A.one j ⋄ x - x ⋄ A.one i = _
        simp
    · rintro _ rfl i
      exact (isUnit_one.map _)
    · rintro ⟨⟩ ⟨⟩
      have bh : Bijective (F.mapCohomology (i := ()) (i' := ())) := e
      constructor
      · rintro _ rfl
        change Bijective fun x => F.mapCohomology (A.one ()) ⋄ x
        simp only [QuasiFunctor.mapCohomology_one, id_cohomComp]
        exact bijective_id
      · intro x z
        exact ⟨1,rfl,(id_cohomComp x).trans <| bh.1 (z.trans (map_zero _).symm)⟩
      · intro y
        exact ⟨1, rfl, let ⟨x, h⟩ := bh.2 _; ⟨x, h.symm⟩⟩
  intro M _ _
  apply ConeBound.of_bij
  have w := (b.bimoduleFractions l).right M () ()
  constructor
  · intro x y e
    obtain ⟨_, rfl, z⟩ :=
      w.kernel_torsion (x-y) (show F.pointedBimodule.pairRight M (x-y) =
          0 by rw [map_sub, e, sub_self])
    exact sub_eq_zero.mp ((rightAction_one _).symm.trans z)
  · intro y
    obtain ⟨_, rfl, x, e⟩ := w.clearsDenominators y
    change y ◁ F.mapCohomology (A.one ()) = _ at e
    rw [QuasiFunctor.mapCohomology_one, rightAction_one] at e
    exact ⟨x, e.symm⟩

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {i : I} {j : J} {k : K} {P : PointedBimodule A B i j}

structure NonnegativeBounds (P : PointedBimodule A B i j) : Prop where
  relativeBound : P.bimodule.ShiftsBound 0
  cofiberBound : P.CofiberBound 0

lemma NonnegativeBounds.comp {Q : PointedBimodule B C j k} (h : NonnegativeBounds P)
    (g : NonnegativeBounds Q) :
    NonnegativeBounds (P.comp Q) :=
  ⟨h.relativeBound.comp g.relativeBound, h.cofiberBound.comp_of_relativeBound h.relativeBound
      g.cofiberBound⟩

lemma NonnegativeBounds.equiv {P' : PointedBimodule A B i j} (h : NonnegativeBounds P)
    (e : PointedEquivalence P P') :
    NonnegativeBounds P' :=
  ⟨h.relativeBound.equiv e.map, h.cofiberBound.equiv e⟩

def RightAdjoint.TestBijective {f : K → J} {F : QuasiFunctor C B f} (r : RightAdjoint F) : Prop :=
  ∀ k R, Function.Bijective ((r.atPt k).pairRight R)

lemma RightAdjoint.read_par {C : IndexedCategory J} {F : QuasiFunctor C B id} (r : RightAdjoint F)
    (h : r.TestBijective)
    (g : NonnegativeBounds (P.comp (r.atPt j))) : NonnegativeBounds P where
  relativeBound R _ low _ k :=
    let t := (g.relativeBound low).equiv (barAssociator R P.bimodule r.bimodule)
    (t () k).of_inj ((h k _).injective)
  cofiberBound R _ low :=
    (g.cofiberBound low).of_bijective_square ((barAssociator R P.bimodule r.bimodule).bijective () j)
      (h _ _) fun x => barAssociator_pair x _ _

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {i : I} {j : J} {k : K} {f : I → J} {F : QuasiFunctor A B f}

def QuasiFunctor.pointedOfEq (F : QuasiFunctor A B f) (i j) (h : f i = j) :
    PointedBimodule A B i j :=
  let u := F.pointedAt i
  let e : Σ t : F.bimodule.cohomology i j, PLift (Homogeneous 0 t) := by
    subst j; exact ⟨u.point, ⟨u.point_degree⟩⟩
  ⟨F.bimodule, e.1, e.2.down⟩

def RightAdjoint.atEq (r : RightAdjoint F) (i j) (h : f i = j) : PointedBimodule B A j i :=
  let u := r.atPt i
  let e : Σ t : r.bimodule.cohomology j i, PLift (Homogeneous 0 t) := by
    subst j; exact ⟨u.point, ⟨u.point_degree⟩⟩
  ⟨r.bimodule, e.1, e.2.down⟩

abbrev endInclusion (A : IndexedCategory I) (i : I) := A.inclusion (fun _ : Unit => i)

abbrev pointedEndInclusion (A : IndexedCategory I) (i : I) :
    PointedBimodule (A.endAlgebra i) A () i :=
  (endInclusion A i).pointedAt ()

namespace PointedBimodule

def PairsBijectively (P : PointedBimodule A B i j) : Prop :=
  ∀ M, Bijective (P.pairRight M)

lemma PairsBijectively.cofiberBound {P : PointedBimodule A B i j} (h : P.PairsBijectively) :
    P.CofiberBound 0 :=
  fun M _ _ => ConeBound.of_bij (h M)

lemma PairsBijectively.comp {P : PointedBimodule A B i j} {Q : PointedBimodule B C j k}
    (h : P.PairsBijectively) (g : Q.PairsBijectively) :
    (P.comp Q).PairsBijectively := by
  intro M
  let α := (barAssociator M P.bimodule Q.bimodule).symm
  have t := (α.bijective () k).comp ((g _).comp (h M))
  have e : α.cohomMap ∘ ((Q.pairRight _) ∘ P.pairRight M) = (P.comp Q).pairRight M := by
    funext x; exact barAssociator_symm_pair x P.point Q.point
  rw [← e]
  exact t

end PointedBimodule

set_option genInjectivity false

/-- Core reduction. -/
structure EndAlgebraReduction where
  adjoint_bijective {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f} {F : QuasiFunctor A B f}
    (r : RightAdjoint F) : r.TestBijective
  inclusion_bijective {I : Type} (A : IndexedCategory I) (i) : (pointedEndInclusion A i).PairsBijectively

  fullyFaithful_cancellation {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f} (F : QuasiFunctor A B f)
    (ff : F.FullyFaithful) (r : RightAdjoint F) (i j) (e : f i = j) (u : PointedLeftModule B j) :
    PointedEquivalence ((pointedEndInclusion B j).comp
          ((r.atEq i j e).comp
            ((F.pointedOfEq i j e).comp u))) ((pointedEndInclusion B j).comp u)
  restrictAction {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f} (F : QuasiFunctor A B f)
    (i j) (e : f i = j) (u : PointedLeftModule B j) :
    PointedEquivalence ((pointedEndInclusion A i).comp ((F.pointedOfEq i j e).comp u))
       ((((F.sub _ _ id fun _ => e) : AlgebraMorphism (A.endAlgebra i) (B.endAlgebra j))).pointedBimodule.comp (atEndLeft u))

lemma EndAlgebraReduction.pairsBijectively (p : EndAlgebraReduction) (r : RightAdjoint F)
    (e : f i = j) :
    (r.atEq i j e).PairsBijectively := by
  subst j
  exact p.adjoint_bijective r i

namespace PointedBimodule

/-- Relative bound zero at column. -/
def PreservesColumnBound (P : PointedBimodule A B i j) (x : J) : Prop :=
  ∀ ⦃M : Morita.RightModule A⦄ ⦃n⦄, M.VanishesBelow n → VanishesBelow ((M ⊚ P.bimodule).c () x) n

lemma PreservesColumnBound.adjoint {P : PointedBimodule C B k j} (p : EndAlgebraReduction)
    (r : RightAdjoint F) (e : f i = j) (x) (h : P.PreservesColumnBound (f x)) :
    (P.comp (r.atEq i j e)).PreservesColumnBound x := by
  intro M n l
  exact (ConeBound.of_bij ((barAssociator M P.bimodule r.bimodule).symm.bijective
        () x)).vanishesBelow
    ((ConeBound.of_bij (p.adjoint_bijective r x _)).vanishesBelow (h l))

lemma PairsBijectively.nonnegativeBounds {P : PointedBimodule A B i j} (h : P.PairsBijectively)
    (w : ∀ x, P.PreservesColumnBound x) :
    NonnegativeBounds P where
  cofiberBound := h.cofiberBound
  relativeBound := by
    intro M n l
    rw [add_zero]
    exact fun _ x => w x l

end PointedBimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-- h bound on support. -/
def cohomSupport (X : Cochain) : Set Degree :=
  {d | ∃ x : Cohomology X, Homogeneous d x ∧ x ≠ 0}

def HasUpperBound (s : Set Degree) (k : ℤ) : Prop :=
  ∀ d ∈ s, d.1 ≤ k

def BoundedAbove (s : Set Degree) : Prop := ∃ k, HasUpperBound s k

/-- δ lower bound on support. -/
def HasDeltaLowerBound (s : Set Degree) (k : ℤ) : Prop :=
  ∀ d ∈ s, k ≤ totalDegree d

lemma support_lowerBound_iff {X : Cochain} {k} :
    HasDeltaLowerBound (cohomSupport X) k ↔ VanishesBelow X k := by
  constructor
  · intro h d l x g; by_contra n
    exact l.not_ge (h d ⟨x, g, n⟩)
  · rintro h d ⟨_, g, n⟩
    exact le_of_not_gt fun l => n (h l g)

/-- Limited test. -/
structure BoundedTestModule (A : Morita.DGAlgebra) where
  rightModule : Morita.RightModule A
  boundedAbove : BoundedAbove (cohomSupport (rightModule.c () ()))
  nonnegative : rightModule.VanishesBelow 0

def NonpositiveCohomology (A : Morita.DGAlgebra) : Prop :=
  HasUpperBound (cohomSupport (A.homComplex () ())) 0

structure BoundedTestCriterion : Prop where
  /-- Sequence module test. -/
  boundedAbove {I : Type} {A : IndexedCategory I} (S : Set I) (i : I) (v : A.cohomHom i i) (d)
    (g : Homogeneous d v) (pos : 0 ≤ d.1)
    (forallM : ∀ Q : Morita.RightModule A, (∀ j ∈ S, Subsingleton (Q.cohomology () j)) →
      Function.Injective (Q.rightEndAction () v))
    (M : Morita.RightModule A) (tops : ∀ j ∈ S, BoundedAbove (cohomSupport (M.c () j)))
    (nil : Morita.LocallyNilpotent (M.rightEndAction () v)) :
    BoundedAbove (cohomSupport (M.c () i))

  all_modules {A : Morita.DGAlgebra} {I : Type} {B : IndexedCategory I} (low : NonpositiveCohomology A) {i}
    (P : PointedBimodule A B () i) (j)
    (limited : ∀ M : BoundedTestModule A, VanishesBelow ((M.rightModule ⊚ P.bimodule).c () j) 0) :
    P.PreservesColumnBound j

  locallyNilpotent {I : Type} {B : IndexedCategory I} {A : Morita.DGAlgebra} {i} (M : Morita.RightModule A)
    (P : PointedBimodule A (B.endAlgebra i) () ()) {j} (v : B.cohomHom j j)
    (n : B.LocallyNilpotentCommutator v (0 : B.cohomHom i i)) :
    Morita.LocallyNilpotent ((M ⊚ (P.comp (pointedEndInclusion B i)).bimodule).rightEndAction () v)

variable {I : Type} {A : IndexedCategory I} {i j : I}

lemma CohomologyIso.support_subset (u : CohomologyIso A i j) (M : Morita.RightModule A) :
    cohomSupport (M.c () i) ⊆ cohomSupport (M.c () j) := by
  rintro d ⟨x, g, n⟩
  refine ⟨x ◁ u.inv, (add_zero d ▸ g.rightAction u.inv_degree), ?_⟩
  intro e
  have : (x ◁ u.inv) ◁ u.val = 0 := by rw [e,map_zero]; exact LinearMap.zero_apply _
  rw [rightAction_assoc, u.inverse_laws.2, rightAction_one] at this
  exact n this

lemma CohomologyIso.boundedAbove (u : CohomologyIso A i j) (M : Morita.RightModule A)
    (h : BoundedAbove (cohomSupport (M.c () j))) : BoundedAbove (cohomSupport (M.c () i)) :=
  h.imp fun _ a d v => a d (u.support_subset M v)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

def BarBoundOverLines : Prop :=
  ∀ {I J : Type} {S : BundledCategory} {f : I → S} {A : IndexedCategory J} {i : I} {j : J}
    (P : PointedBimodule (S.underlying.restrict f) A i j),
    S.PositiveGenerators f → P.bimodule.VanishesBelow 0 → P.point ≠ 0 → NonnegativeBounds P

namespace BundledCategory
variable {I : Type} {S : BundledCategory} {f : I → S} {x y : S}

lemma ShiftSupport.low (p : S.ShiftSupport f) (a : S.GeneratedOnDiagonal f x)
    (b : S.GeneratedOnDiagonal f y) :
    VanishesBelow (S.homComplex x y) 0 :=
  (p.nonnegativeHoms x y ((p.builds _ _).mp a) ((p.builds _ _).mp b)).1

lemma GeneratedOnDiagonal.copy (h : ∃ i, S.Isomorphic x (f i)) : S.GeneratedOnDiagonal f x := by
  obtain ⟨i, ⟨iso⟩⟩ := h
  exact GeneratedInDegrees.cell i 0 rfl _
    ⟨iso.inv, iso.val, iso.inv_degree, by simpa using iso.degree, iso.inverse_laws.symm⟩

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace EndAlgebraReduction

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {i : I} {j : J} {k : K} {f : I → J} {F : QuasiFunctor A B f}

def BoundOnColumns (Q : PointedLeftModule A i) (w : Set I) : Prop :=
  ∀ ⦃J : Type⦄ ⦃B : IndexedCategory J⦄ ⦃j⦄ (P : PointedBimodule B A j i), P.PairsBijectively →
    (∀ x ∈ w, P.PreservesColumnBound x) → (P.comp Q).CofiberBound 0

lemma boundOnColumns_univ {Q : PointedLeftModule A i} (q : Q.CofiberBound 0) :
    BoundOnColumns Q Set.univ := by
  intro _ _ _ P s w
  exact s.cofiberBound.comp_of_relativeBound (s.nonnegativeBounds fun x => w x
      trivial).relativeBound q

lemma BoundOnColumns.step {Q : PointedLeftModule A i} {w} (h : BoundOnColumns Q w)
    (u : EndAlgebraReduction) (r : RightAdjoint F) (e : f i = j) :
    BoundOnColumns ((r.atEq i j e).comp Q) (f '' w) := by
  intro _ _ _ P s worth
  exact (h _ (s.comp (u.pairsBijectively r e)) fun x a =>
    (worth _ ⟨_, a, rfl⟩).adjoint u r e x).equiv (PointedZigzag.associator ..).symm

lemma BoundOnColumns.equiv {Q T : PointedLeftModule A i} {w} (h : BoundOnColumns Q w)
    (z : PointedEquivalence Q T) :
    BoundOnColumns T w :=
  fun _ _ _ P s m => (h P s m).equiv (z.prepend _)

lemma BoundOnColumns.restrictEnd {Q : PointedLeftModule A i} {w} (h : BoundOnColumns Q w)
    (u : EndAlgebraReduction)
    (P : PointedBimodule C (A.endAlgebra i) k ()) (s : P.PairsBijectively)
    (m : ∀ x ∈ w, (P.comp (pointedEndInclusion A i)).PreservesColumnBound x)
    {T : PointedLeftModule (A.endAlgebra i) ()} (z : PointedEquivalence
        ((pointedEndInclusion A i).comp Q) T) :
    (P.comp T).CofiberBound 0 :=
  ((h _ (s.comp (u.inclusion_bijective _ _)) m).equiv (PointedZigzag.associator ..).symm).equiv
    (z.prepend _)

lemma BoundOnColumns.fullyFaithful (u : EndAlgebraReduction) (F : QuasiFunctor A B f)
    (r : RightAdjoint F) (ff : F.FullyFaithful) (e : f i = j)
    (Y : PointedLeftModule B j) {w} (h : BoundOnColumns ((F.pointedOfEq i j e).comp Y) w)
    (P : PointedBimodule C (B.endAlgebra j) k ()) (s : P.PairsBijectively)
    (m : ∀ x ∈ w, (P.comp (pointedEndInclusion B j)).PreservesColumnBound (f x))
    {T : PointedLeftModule (B.endAlgebra j) ()} (z : PointedEquivalence
        ((pointedEndInclusion B j).comp Y) T) :
    (P.comp T).CofiberBound 0 :=
  (h.step u r e).restrictEnd u P s (by rintro _ ⟨x, a, rfl⟩; exact m x a)
    ((u.fullyFaithful_cancellation F ff r i j e Y).trans z)

end EndAlgebraReduction

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace BundledCategory

structure DegreeSupport (S : BundledCategory) (p : S → Set Degree) : Prop where
  zero {x} : S.one x = 0 → p x = ∅
  isomorphic {x y} : S.Isomorphic x y → p x = p y
  shift {x y d} : S.ShiftedIso x y d → ∀ k, k+d ∈ p y ↔ k ∈ p x
  retract {x y} : S.Retract x y → p x ⊆ p y
  ext {x y z} : S.FormsTriangle x y z → p y ⊆ p x ∪ p z
  lift {x y z} : S.FormsTriangle x y z → ∀ k ∈ p x, k-step ∈ p z ∨ k ∈ p y
  drop {x y z} : S.FormsTriangle x y z → ∀ k ∈ p z, k ∈ p y ∨ k+step ∈ p x

theorem DegreeSupport.exists_generator {S : BundledCategory} {p : S → Set Degree}
    (B : S.DegreeSupport p)
    {I : Type*} {f : I → S} {ok : I → Degree → Prop}
    {x} (g : S.GeneratedInDegrees f ok x)
    {d} (h : d ∈ p x) : ∃ i r, ok i r ∧ d-r ∈ p (f i) := by
  induction g with
  | cell i r o y c =>
    exact ⟨i, r, o, (B.shift c _).1 (by simpa)⟩
  | zero _ e => rw [B.zero e] at h; cases h
  | retract r _ ih => exact ih (B.retract r h)
  | ext tri _ _ lh rh => exact (B.ext tri h).elim lh rh

end BundledCategory

lemma delta_sub (d k : Degree) : totalDegree (d-k) = totalDegree d - totalDegree k := by
  change d.1-k.1+_ = _
  simp only [totalDegree, Prod.snd_sub]
  omega

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : Cochain}

theorem CohomologyMap.exists_chainLift (u : CohomologyMap X Y) :
    ∃ h : Hom X Y, CohomologyMap.ofMap h = u := by
  obtain ⟨t, e⟩ := X.onto.exists_extend
  let f (i : Degree) := (X.coh.cx.proj i).comp t
  let g := X.cx.sumMaps f
  have l {i x} (h : x ∈ X.G i) : Homogeneous i (g x) := by
    rw [X.cx.sumMaps_apply h f]
    exact X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..)
  have eq (x : X.cycles) : g x.val = X.onto x := by
    induction x using X.cycleComplex.induction with
    | H i x h =>
      have hx : x.val ∈ X.G i :=
        X.cx.mem_component.mpr (congrArg Subtype.val (X.cycleComplex.mem_component.mp h))
      rw [X.cx.sumMaps_apply hx f]
      change X.coh.cx.proj i ((t.comp X.cycles.subtype) x) = _
      rw [e]
      exact congrArg X.onto (X.cycleComplex.mem_component.mp h)
    | A x y hx hy => simp [hx,hy]
  have d (x) : g (X.d x) = 0 :=
    (eq ⟨_, X.dd x⟩).trans ((X.cl_eq0 _).mpr ⟨x, rfl⟩)
  let v := (representatives Y).toLinearMap.comp u.toLinearMap
  refine ⟨⟨v.comp g, fun _ _ h => (representatives Y).degree (u.map_degree (l h)), fun x => ?_⟩, ?_⟩
  · change v (g (X.d x)) = _
    rw [d, map_zero]
    exact ((representatives Y).closed _).symm

  · apply DFunLike.ext _ _
    intro z
    obtain ⟨y, hy, rfl⟩ := X.surj z
    change Y.cl _ ((representatives Y).closed (u (g y))) = _
    rw [(representatives Y).class_eq]
    exact congrArg u (eq ⟨y, hy⟩)

end

end OAI.CategoryTheory.BigradedDG.Morita
