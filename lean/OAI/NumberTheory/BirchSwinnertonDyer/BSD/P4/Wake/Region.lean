module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StockEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Nominal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4.Wake

open Canvas SharedCat StdD Sharp

open scoped Rect.BottomWeight

variable {p : Rect.Site} {M : Type} {B : Basin} (S : B.toContext.AxisRegion) (W : Swatch p M)
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category.{1} C] [Abelian C]
abbrev gate := (W.palette B).gate S

local notation "std" => Rect.Backdrop.nominal_standard_basin B
lemma check (F : MatP S.ring ⥤ C) [F.Additive] :
    Sentinels (((gate S W).panel.apply F).valid .main) S.axes :=
  panel_posts B W std (fits_region S) F

section
variable [Finite M] (a : (gate S W).Key)

abbrev lib := native a (check S W (Env.free _)).v

abbrev read (N : RObj S.ring C) := enter a N (check S W N.evalP).v

end

-- explicit clipping
abbrev stock := B.R.stock.res S.ring.subtype

open Rect

abbrev frame (B : Basin) (W : Swatch p M) := (standard B W).ink

def narrow :
    (nominal B W).ink ⟶ ((gate S W).enter (stock S)).ink :=
  (frame B W).whisker B.R.stockEval.inv ≫
    ((frame B W).toClip (onAxes S.axes) (onAxes_down _)).post _

lemma narrow_clear : Clear S.axes (narrow S W) := by
  let f := (frame B W).whisker B.R.stockEval.inv
  have : IsIso f := View.isIso _ fun i => by
    unfold f
    rw [View.whisker_app]
    infer_instance
  exact (Clear.of_isIso S.axes f).comp
    (Clear.post (f := (frame B W).toClip (onAxes S.axes) (onAxes_down _))
      (fun i h => (frame B W).isIso_toClip _ _ i h) _)

lemma nominal_cofaces [fl : Flooring p.cfg] : Cofaces (nominal B W).V B.model.axes :=
  (whole_posts std W (adeles B)).v

variable [Finite M]

/-- Compose region comparison with clipping.

In particular apply `Sample.larger_clip` to see that the finite-block map from
the matrix complex is the one for the door (on subblocks of the region),
under the canonical isomorphism given by clipping. -/
def aboard (a : (gate S W).Key) :
    Sample p.cfg.bottomWeight (nominal B W) (page a (stock S)) :=
  (read S W a _).larger (narrow S W) S.incl (nominal_cofaces W) (narrow_clear S W)

variable (A : B.toContext.District)

abbrev matrix : CochainComplex (P3.Vol.QForm B.R.sat) ℤ :=
  ((W.system B).eval A).obj (B.toContext.supply.on A.s B.R.stock)

def aboardDistrict : Sample p.cfg.bottomWeight (nominal B W) (matrix W A) :=
  aboard (B.toContext.areaRegion A) W (((W.palette B).door A).key)

lemma matrix_zero
    (h : ∀ n, IsZero ((W.system B).hw B.R.stock A n)) :
    TrueMarks B W :=
  ⟨fun l => (aboardDistrict W A).exactAt
    (fun n => (exactAt_iff_isZero_homology (matrix W A) n).mpr (h n)) l⟩

end BSD.P4.Wake

end OAI.NumberTheory.BirchSwinnertonDyer
