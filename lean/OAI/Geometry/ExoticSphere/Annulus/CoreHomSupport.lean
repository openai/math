import OAI.CategoryTheory.DGCat.TwistedExtension
import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.ExoticSphere.JetBounds.Corner
import OAI.Geometry.ExoticSphere.MeridianTrace.ProductSheets

/-!
Formulate the trace and support conditions that relate morphisms between parallel cores to
Hochschild homology.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

namespace Annulus.ParallelCores

open Skein Skein.TangleCategory Skein.SignedDisk MeridianTrace AnnularWords Skein.EnhancedSewing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {R : PhasedCategories} {K : BallOperations} {T : TangleOperations}

abbrev PlateCategory (R : PhasedCategories) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory :=
  (R.C (meridianObject Manifold.Collars.planeDisk)).bundled

def threadObj (R : PhasedCategories) (p : OrderedConfig) : PlateCategory R := meridianWire p.config

def words (p : OrderedConfig) : Word .bare := Word.ofSigns ⟨p.ord.n, p.sign⟩

theorem words_cat (J : Juxtaposition T) (e) (p q : OrderedConfig) :
    (words p).append (words q) = words (J.cat e p q) := by
  apply Word.list_injective
  dsimp only
  rw [Word.list_append]
  let f : SignedPoint → Bool := fun | .single b => b | .double b => b
  have g (x : OrderedConfig) : (words x).list = x.boundaryList.map f := by rw [OrderedConfig.boundaryList,List.map_ofFn]; rfl
  rw [g, g, g, ← List.map_append, ← J.merge e p q]
  rfl

theorem threadObj_cat (R : PhasedCategories) (J : Juxtaposition T) (e : OrderedPair)
    (p q : OrderedConfig) :
    (meridianPairAction R.emptyBoundaryOps e.toSplitPlace).obj (threadObj R p) (threadObj R q) =
      threadObj R (J.cat e p q) :=
  meridianWire_mix _ T _ _ _

/-- An additive law tested on strict extensions. -/
structure AdditiveInvariant {S : Morita.BundledCategory} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : S → V) :
    Prop where
  zero (x) : S.one x = 0 → f x = 0
  shift {x y g} : S.ShiftedIso x y g → f y = sign ℂ g • f x
  open' {x y z} {u : S.homComplex x y} : CategoryTheory.DGCat.TwistedComplex.ExtensionData S.underlying.toCategory x y z u → f z = f x + f y

theorem AdditiveInvariant.iso {S : Morita.BundledCategory} {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : S → V} (h : AdditiveInvariant f)
    {x y} (iso : S.Iso x y) : f x = f y := by
  let d : S.ShiftedIso x y 0 := ⟨_, _, iso.degree, by rw [neg_zero]; exact iso.inv_degree, iso.inverse_laws⟩
  rw [h.shift d, Algebra.BigradedComplex.sign_zero, one_smul]

structure HomSupport (S : Sectors) (w v : Word .bare) (X : Cochain) where
  read (n : ℕ) : w.weight = v.weight → w.n + v.n = 2*n → JetBounds.HochschildComparison S n X
  vacant : w.weight ≠ v.weight → Subsingleton (Morita.Cohomology X)

structure TraceBasis (S : Sectors) (V : TangleAction K T S.zero.toSector)
    (r : FilmEvaluation K R) where
  close (p q : OrderedConfig) : S.zero.field p q → (PlateCategory R).cohomology (threadObj R p) (threadObj R q)
  add (p q) : AdditiveInvariant (close p q)
  graded (p q x) : Morita.Homogeneous 0 (close p q x)
  sheet {p q} (a : DiskTangle p q) : close p q (V.obj a) = sheetValue r a
  independent (p q) :
    LinearIndependent ℂ (fun x => close p q (S.zero.matching x))
  span (p q) (u : (PlateCategory R).cohomology (threadObj R p) (threadObj R q)) : Morita.Homogeneous 0 u →
    u ∈ Submodule.span ℂ (Set.range (fun x => close p q (S.zero.matching x)))
  concentration : DegreeBound (threadObj R)
  homSupport (p q) : HomSupport S (words p) (words q) ((PlateCategory R).homComplex (threadObj R p) (threadObj R q))

variable {b : CylinderOps}

structure PlateComparison (D : AnnularModel R b) where
  keys (h) : Word h → OrderedConfig
  words_eq (h x) : words (keys h x) = x.erase
  op (h) : SurfaceCategory R h D.models.annulus ⥤ₕ PlateCategory R
  fullyFaithful (h) : (op h).underlying.FullyFaithful
  iso (h x) : (PlateCategory R).Iso ((op h).obj ((D.model h).words.obj x)) (threadObj R (keys h x))

structure CoreHomSupport (S : Sectors) (D : AnnularModel R b) where
  hasHomSupport (h) (x y : Word h) :
    HomSupport S x.erase y.erase ((SurfaceCategory R h D.models.annulus).homComplex ((D.model h).words.obj x) ((D.model h).words.obj y))

variable {S : Sectors} {V : TangleAction K T S.zero.toSector} {r : FilmEvaluation K R}

def HomSupport.pull {C D} {x y : Word .bare} (f : Morita.CohomologyMap C D)
    (bij : Function.Bijective f) (a : HomSupport S x y D) : HomSupport S x y C where
  read n e l :=
    let u := a.read n e l
    ⟨u.model, u.cohomologyMap.comp f, u.bij.comp bij⟩
  vacant ne := ⟨fun _ _ => bij.1 ((a.vacant ne).allEq _ _)⟩

private def pullbackByIso {Z : Morita.BundledCategory} {i j k l} {x y : Word .bare}
    (c : Z.Iso i k) (d : Z.Iso j l) (a : HomSupport S x y (Z.homComplex k l)) :
    HomSupport S x y (Z.homComplex i j) := by
  refine HomSupport.pull (Morita.CohomologyMap.atRight (Z.underlying.compPair k i j) c.inv_degree)
    ?_ ?_
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨fun y => y ⋄ c.val,
        fun y => show (y ⋄ c.inv) ⋄ _ = _ by rw [Morita.cohomComp_assoc, c.inverse_laws.2, Morita.cohomComp_id],
        fun y => show (_ ⋄ _) ⋄ c.inv = _ by rw [Morita.cohomComp_assoc, c.inverse_laws.1, Morita.cohomComp_id]⟩
  · refine HomSupport.pull (Morita.CohomologyMap.atLeft (Z.underlying.compPair k j l) d.degree) ?_ a
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun y => d.inv ⋄ y,
        fun y => show _ ⋄ d.val ⋄ _ = _ by rw [← Morita.cohomComp_assoc, d.inverse_laws.2, Morita.id_cohomComp],
        fun y => show d.val ⋄ _ ⋄ _ = _ by rw [← Morita.cohomComp_assoc, d.inverse_laws.1, Morita.id_cohomComp]⟩

def PlateComparison.coreHomSupport {D : AnnularModel R b} (L : PlateComparison D)
    (a : TraceBasis S V r) : CoreHomSupport S D where
  hasHomSupport h x y := by
    refine HomSupport.pull (L.op h).mapCohomology (L.fullyFaithful h _ _)
      (pullbackByIso (L.iso h x) (L.iso h y) ?_)
    rw [← L.words_eq, ← L.words_eq]
    apply a.homSupport

end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere
