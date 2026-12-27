module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HodgePeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.CRImpl.CRImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.CategoryTheory CategoryTheory Log P3.Vol Common Module
local notation "Sect" => LocallyConstant ArchSector ℂ
local notation "Ω" => AlgebraicClosure ℚ

variable {C : Context} (P : Pool C)
variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
  {a b : Shape} (M : OneMotive Y a) (N : OneMotive Z b)

/-- Periods factor through J. -/
@[reassoc] lemma projJ_period (l : Dual ℚ Y.Lie) :
    (P.projJ M.primary).real ≫ (P.incJ M.primary).real ≫ P.period M l =
      P.period M l := by
  exact CRImpl.projJ_period P M l

lemma period_span {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ Y.Lie) :
    ∑ i, ((P.incJ M.primary).real ≫ P.period M (b.coord i)) ≫
      (P.liftCol M (b i) ≫ (P.projJ M.primary).real) = 𝟙 _ := by
  exact CRImpl.period_span P M b

/-- Real Lie coordinates on a horizontal constant, including marked. -/
def archLie :
    Columns ℚ Y.Lie ((Raw.unit C.R.A).real) ((P.J M.primary).real) where
  col x := P.liftCol M x ≫ (P.projJ M.primary).real
  row l := (P.incJ M.primary).real ≫ P.period M l
  col_row x l := by rw [Category.assoc, projJ_period, liftCol_period]
  span := ⟨_, inferInstance, finBasis ℚ Y.Lie, P.period_span M _⟩

lemma archLie_col (x) :
    (P.archLie M).col x = P.liftCol M x ≫ (P.projJ M.primary).real := rfl

lemma archLie_row (l) :
    (P.archLie M).row l = (P.incJ M.primary).real ≫ P.period M l := rfl

/-- Projected Lie rows are the period rows. -/
@[reassoc] lemma projJ_archLie_row (l) :
    (P.projJ M.primary).real ≫ (P.archLie M).row l = P.period M l :=
  P.projJ_period M l

lemma psiInv_projJ_archLie_row (i l) :
    P.psiInv M.primary i ≫ (P.projJ M.primary).real ≫ (P.archLie M).row l =
    P.thetaHom (.const _ (Y.lieDualOver ℂ l (M.perCol i))) := by
  rw [projJ_archLie_row, psiInv_period]

variable (C) in
lemma shows_archLie_col (x) :
    ArchShows C (fun P => (P.archLie M).col x) :=
  (shows_liftCol C M x).comp (shows_projJ C M.primary).real

variable (C) in
lemma shows_archLie_row (l) :
    ArchShows C (fun P => (P.archLie M).row l) :=
  (shows_incJ C M.primary).real.comp (shows_period C M l)

lemma archLie_col_over (x) :
    ((P.archLie M).col x).over (C.R.paletteReal.live P.supp) :=
  (shows_archLie_col C M x).over P

lemma archLie_row_over (l) :
    ((P.archLie M).row l).over (C.R.paletteReal.live P.supp) :=
  (shows_archLie_row C M l).over P

@[reassoc] lemma projJ_jmap_real (V W : Primary) (f : V.obj.GeoMap W.obj) :
    (P.projJ V).real ≫ (P.jmap V W f).real =
      (P.dmap V W f).real ≫ (P.projJ W).real := by
  let T := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ
  exact (T.map_comp ..).symm.trans
    ((congrArg T.map (P.projJ_jmap V W f)).trans (T.map_comp ..))

variable {M N}

/-- Naturality for geometric morphisms. -/
lemma archLie_geo {u : Y.HomOver Z Ω} {d} (h : M.IsMapOver N u d) (x l) :
    (P.archLie M).col x ≫
      (P.jmap M.primary N.primary (M.geoCof N u d h)).real ≫
      (P.archLie N).row l =
    (P.alphaHom (Z.lieDualOver Ω l (u.lie (Y.lieExtend Ω x)))).toReal := by
  rw [archLie_col, Category.assoc, projJ_jmap_real_assoc, projJ_archLie_row,
      liftCol_dmap_period]

lemma archLie_geo_empty (u : Y.HomOver Z Ω) (x l) :
    (P.archLie Y.emptyMotive).col x ≫
      (P.jmap Y.primary Z.primary u.geoCof).real ≫
      (P.archLie Z.emptyMotive).row l =
    (P.alphaHom (Z.lieDualOver Ω l (u.lie (Y.lieExtend Ω x)))).toReal :=
  P.archLie_geo (OneMotive.isMapOver_empty _ _ _ _) x l

@[reassoc] lemma archLie_col_map (u : Y ⟶ Z) {d} (h : M.IsMap N u d) (x) :
    (P.archLie M).col x ≫
      (P.jmap M.primary N.primary (M.map N u d h).geo).real =
      (P.archLie N).col (u.lie x) := by
  refine (P.archLie N).row_ext fun l => ?_
  rw [Category.assoc, Columns.col_row, ← OneMotive.geoCof_baseChange, archLie_geo,
      GS.NatHom.baseChange_lie, u.lieOver_lieExtend, Z.lieDualOver_lieExtend,
      Algebra.algebraMap_eq_smul_one, ← thetaHom_eval, map_rat_smul, map_one,
      ← thetaMap_apply, map_rat_smul, map_one]
  rfl

@[reassoc] lemma archLie_col_ι (M : OneMotive Y a) (x) :
    (P.archLie Y.emptyMotive).col x ≫ (P.jmap Y.primary M.primary M.ι.geo).real =
    (P.archLie M).col x :=
  P.archLie_col_map (𝟙 Y) (OneMotive.isMap_empty _ _ _ _) x



section Vector

variable (M)

private def advice (x : Y.LieOver ℝ) (j : M.shape) : Sect :=
  LocallyConstant.const _ ((M.per_surjective (Y.lieExtendOver ℝ ℂ x)).choose j)

/-- Column of real Lie coordinates at a real vector. -/
@[no_expose] def archPoint (x : Y.LieOver ℝ) :
    (Raw.unit C.R.A).real ⟶ (P.J M.primary).real :=
  P.pathCol M.primary (advice M x) ≫ (P.projJ M.primary).real

private lemma pathCol_period_real (x : Y.LieOver ℝ) (l : Dual ℚ Y.Lie)
    (v : M.shape → Sect)
    (h : ∀ γ, M.per (fun j => v j γ) = Y.lieExtendOver ℝ ℂ x) :
    P.pathCol M.primary v ≫ P.period M l = (Y.lieDualOver ℝ l x) • (𝟙 _) := by
  rw [P.pathCol_period M v l ((Y.lieDualOver ℝ l x) • 1)]
  · rw [thetaHom_smul, thetaHom_one]
  intro γ
  rw [h, GS.lieExtendOver_apply, Y.lieDualOver_lieMapOver]
  change (Y.lieDualOver ℝ l x) • (1 : ℂ) = _
  rw [Algebra.smul_def, mul_one]
  rfl

lemma archPoint_row (x : Y.LieOver ℝ) (l : Dual ℚ Y.Lie) :
    P.archPoint M x ≫ (P.archLie M).row l = (Y.lieDualOver ℝ l x) • (𝟙 _) := by
  rw [archPoint, Category.assoc, projJ_archLie_row]
  exact P.pathCol_period_real M x l _ (fun _ => (M.per_surjective _).choose_spec)

variable (C) in
lemma shows_archPoint (x : Y.LieOver ℝ) :
    ArchShows C (fun P => P.archPoint M x) :=
  (shows_pathCol C M.primary _).comp (shows_projJ C M.primary).real

variable (Y) in
/-- Vector on the unmarked Lie quotient. -/
abbrev archVector (x : Y.LieOver ℝ) := P.archPoint Y.emptyMotive x

variable (Y) in
lemma archVector_row (x : Y.LieOver ℝ) (l : Dual ℚ Y.Lie) :
    P.archVector Y x ≫ (P.archLie Y.emptyMotive).row l = (Y.lieDualOver ℝ l x) • (𝟙 _) :=
  P.archPoint_row Y.emptyMotive x l

@[reassoc] lemma jmap_ι_archLie_row (l : Dual ℚ Y.Lie) :
    (P.jmap Y.primary M.primary M.ι.geo).real ≫ (P.archLie M).row l =
    (P.archLie Y.emptyMotive).row l := by
  refine (P.archLie Y.emptyMotive).col_ext fun y => ?_
  rw [archLie_col_ι_assoc, Columns.col_row, Columns.col_row]

lemma archVector_ι (x : Y.LieOver ℝ) :
    P.archVector Y x ≫ (P.jmap Y.primary M.primary M.ι.geo).real =
    P.archPoint M x := by
  refine (P.archLie M).row_ext fun l => ?_
  rw [Category.assoc, jmap_ι_archLie_row, archVector_row, archPoint_row]

lemma pathCol_archVector (x : Y.LieOver ℝ)
    (v : M.shape → Sect)
    (h : ∀ γ, M.per (fun j => v j γ) = Y.lieExtendOver ℝ ℂ x) :
    P.pathCol M.primary v ≫ (P.projJ M.primary).real =
    P.archVector Y x ≫ (P.jmap Y.primary M.primary M.ι.geo).real := by
  refine (P.archLie M).row_ext fun l => ?_
  rw [Category.assoc, projJ_archLie_row, pathCol_period_real _ _ x l _ h,
      archVector_ι, archPoint_row]

end Vector

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
