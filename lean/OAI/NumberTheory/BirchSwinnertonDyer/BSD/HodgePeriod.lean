module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PerMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaShows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P3.Vol Common Module
local notation "Sect" => LocallyConstant ArchSector ℂ
local notation "Ω" => AlgebraicClosure ℚ


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows.sum_of_fits {R : Type*} [Ring R] {I : Type}
    {L : Plot R} {b : Budget I} {S : I → Subring R} {X Y : I → Raw R}
    (hx : b.Fits fun i => (X i).shape) (hy : b.Fits fun i => (Y i).shape)
    {ι : Type*} {f : ι → ∀ i, X i ⟶ Y i} (s : Finset ι)
    (hf : ∀ j ∈ s, L.Shows b S (f j)) :
    L.Shows b S (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero hx hy
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

namespace Bead

variable {C : Context} (B : Bead C) {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape}
  (M : OneMotive Y a) (l : Dual ℚ Y.Lie)

/-- Real period row at a unary bead. -/
def period (l : Dual ℚ Y.Lie) (τ : ℕ := 1) :
    (B.D M.primary τ).real ⟶ (B.S τ).real :=
  ∑ j, B.psi M.primary j τ ≫ B.theta (.const _ (Y.lieDualOver ℂ l (M.perCol j))) τ

lemma psiInv_period (j τ) :
    B.psiInv M.primary j τ ≫ B.period M l τ =
      B.theta (.const _ (Y.lieDualOver ℂ l (M.perCol j))) τ :=
  B.psiInv_through M.primary
    (fun j => B.theta (.const _ (Y.lieDualOver ℂ l (M.perCol j))) τ) j

lemma period_coord {I : Type*} (b : Basis I ℚ Y.Lie) (i : I) (τ) :
    B.period M (b.coord i) τ =
      ∑ j, B.psi M.primary j τ ≫ B.theta (.const _ (M.perMatrix b i j)) τ := by
  simp only [period, GS.lieDualOver, ← GS.lieBasisBC_coord]; rfl

@[reassoc] lemma period_short :
    B.period M l 2 ≫ B.shortS.real = (B.shortD M.primary).real ≫ B.period M l := by
  simp only [period, Preadditive.comp_sum, Preadditive.sum_comp,
    Category.assoc, theta_short, psi_short_assoc]

variable (C) in
lemma shows_period (s : Spec) {τ} (h : τ = 1 ∨ τ = 2) :
    ArchShows C (fun x => (s.on C x).period M l τ) := by
  unfold ArchShows period
  apply Plot.Shows.sum_of_fits
  · exact (s.shows_D C M.primary τ).fits
  · exact (s.shows_S C τ).fits
  · exact fun j _ => (shows_psi C s M.primary j τ).comp (s.shows_theta C _ h)

lemma period_over {τ} (h : τ = 1 ∨ τ = 2) :
    (B.period M l τ).over (C.R.paletteReal.live B.support) :=
  (shows_period C M l B.toSpec h).over B.x

end Bead

namespace Pool

variable {C : Context} (P : Pool C)

abbrev ArchShows (C : Context) {X Y : Pool C → Raw (End C.R.W.arch)}
    (f : ∀ P, X P ⟶ Y P) :=
  (archPlot C.R.W.arch).Shows (Budget.basic 0)
    (fun P => C.R.paletteReal.live P.supp) f

variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
  {a b : Shape} (M : OneMotive Y a) (N : OneMotive Z b)

section Row
variable (l : Dual ℚ Y.Lie)

/-- Packed period. -/
def period (l : Dual ℚ Y.Lie) :
    (P.D M.primary).real ⟶ (Raw.unit C.R.A).real :=
  ∑ j, P.psi M.primary j ≫ P.thetaHom (.const _ (Y.lieDualOver ℂ l (M.perCol j)))

lemma psiInv_period (j) :
    P.psiInv M.primary j ≫ P.period M l =
      P.thetaHom (.const _ (Y.lieDualOver ℂ l (M.perCol j))) :=
  P.psiInv_through M.primary
    (fun j => P.thetaHom (.const _ (Y.lieDualOver ℂ l (M.perCol j)))) j

lemma period_coord {I : Type*} (c : Basis I ℚ Y.Lie) (i : I) :
    P.period M (c.coord i) =
      ∑ j, P.psi M.primary j ≫ P.thetaHom (.const _ (M.perMatrix c i j)) := by
  simp only [period, GS.lieDualOver, ← GS.lieBasisBC_coord]; rfl

variable (C) in
lemma shows_period :
    ArchShows C (fun P => P.period M l) := by
  unfold ArchShows period
  apply Plot.Shows.sum_of_fits
  · exact (showsD C M.primary).fits
  · exact .const _ _
  · exact fun j _ => (shows_psi C M.primary j).comp (shows_thetaHom C _)

end Row

section Path

/-- A sector-labelled Betti vector as a morphism. -/
def pathCol (V : Primary) (v : V.obj.ι → Sect) :
    (Raw.unit C.R.A).real ⟶ (P.D V).real :=
  ∑ j, P.thetaHom (v j) ≫ P.psiInv V j

variable (C) in
lemma shows_pathCol (V : Primary) (v : V.obj.ι → Sect) :
    ArchShows C (fun P => P.pathCol V v) := by
  unfold ArchShows pathCol
  apply Plot.Shows.sum_of_fits
  · exact .const _ _
  · exact (showsD C V).fits
  · exact fun j _ => (shows_thetaHom C _).comp (shows_psiInv C V j)

@[reassoc] lemma pathCol_psi (V : Primary) (v : V.obj.ι → Sect) (i) :
    P.pathCol V v ≫ P.psi V i = P.thetaHom (v i) :=
  P.through_psi V (fun i => P.thetaHom (v i)) i

lemma thetaHom_sum {ι : Type*} (s : Finset ι) (v : ι → Sect) :
    P.thetaHom (∑ i ∈ s, v i) = ∑ i ∈ s, P.thetaHom (v i) :=
  map_sum (AddMonoidHom.mk' _ P.thetaHom_add) v s

/-- Matrix action on path columns. -/
def labelAct {V W : Coeff} (f : V.GeoMap W)
    (v : V.ι → Sect) (i : W.ι) : Sect :=
  ∑ j, ((f.label i j).map fun z : ℤ => (z : ℂ)) * v j

lemma pathCol_dmap (V W : Primary) (f : V.obj.GeoMap W.obj) (v : V.obj.ι → Sect) :
    P.pathCol V v ≫ (P.dmap V W f).real =
    P.pathCol W (labelAct f v) := by
  refine P.psi_ext W fun i => ?_
  simp only [Category.assoc, dmap_psi, Preadditive.comp_sum,
    pathCol_psi_assoc, pathCol_psi, labelAct, thetaHom_sum, thetaHom_mul]

private lemma sum_sector {ι : Type*} (s : Finset ι) (f : ι → Sect) (γ : ArchSector) :
    (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ :=
  map_sum (LocallyConstant.evalRingHom γ) f s

open scoped _root_.Matrix in
lemma labelAct_apply {V W : Coeff} (f : V.GeoMap W)
    (v : V.ι → Sect) (γ : ArchSector) :
    (fun i => labelAct f v i γ) =
    (f.conj γ.gal).castInt ℂ *ᵥ (fun j => v j γ) := by
  funext i
  rw [labelAct, sum_sector]
  rfl

lemma pathCol_period (v : M.shape → Sect) (l : Dual ℚ Y.Lie)
    (φ : Sect)
    (h : ∀ γ, φ γ = Y.lieDualOver ℂ l (M.per (fun j => v j γ))) :
    P.pathCol M.primary v ≫ P.period M l = P.thetaHom φ := by
  simp only [period, Preadditive.comp_sum, pathCol_psi_assoc, ← thetaHom_mul, ← thetaHom_sum]
  congr 1
  ext γ
  rw [sum_sector, h, M.per_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

end Path

lemma labelAct_geo_per {u : Y.HomOver Z Ω} {d} (h : M.IsMapOver N u d)
    (v : M.shape → Sect) (γ : ArchSector) :
    N.per (fun j => labelAct (M.geoCof N u d h) v j γ) =
      (u.mapOver γ.emb).lie (M.per (fun i => v i γ)) := by
  refine (congrArg N.per (labelAct_apply (M.geoCof N u d h) v γ)).trans ?_
  rw [ OneMotive.geoCof_conj, OneMotive.geoMat,
      GS.NatHom.gal, GS.NatHom.mapOver_mapOver]
  exact (h.mapOver γ.emb).per _

/-- A section of the classical period map on rational Lie vectors. -/
def liftPath (v : Y.Lie) (j : M.shape) : Sect :=
  LocallyConstant.const _ ((M.per_surjective (Y.lieExtend ℂ v)).choose j)

lemma liftPath_per (v : Y.Lie) (γ : ArchSector) :
    M.per (fun i => liftPath M v i γ) = Y.lieExtend ℂ v :=
  (M.per_surjective _).choose_spec

/-- Column giving a splitting at a rational Lie vector. -/
def liftCol (v : Y.Lie) :
    (Raw.unit C.R.A).real ⟶ (P.D M.primary).real :=
  P.pathCol M.primary (liftPath M v)

variable (C) in
lemma shows_liftCol (v : Y.Lie) :
    ArchShows C (fun P => P.liftCol M v) :=
  shows_pathCol C _ _

lemma liftCol_period (v : Y.Lie) (l : Dual ℚ Y.Lie) :
    P.liftCol M v ≫ P.period M l = (l v) • (𝟙 _) := by
  rw [liftCol, pathCol_period P M _ l (l v • 1)]
  · rw [← thetaMap_apply, map_rat_smul, map_one]; rfl
  · intro γ
    rw [liftPath_per, GS.lieDualOver_lieExtend]
    change l v • (1 : ℂ) = _
    rw [Algebra.smul_def, mul_one]

lemma liftCol_dmap_period {u : Y.HomOver Z Ω} {d} (h : M.IsMapOver N u d)
    (v : Y.Lie) (l : Dual ℚ Z.Lie) :
    P.liftCol M v ≫ (P.dmap M.primary N.primary (M.geoCof N u d h)).real ≫ P.period N l =
    (P.alphaHom (Z.lieDualOver Ω l (u.lie (Y.lieExtend Ω v)))).toReal := by
  rw [liftCol, ← Category.assoc, pathCol_dmap, ← thetaHom_eval]
  apply pathCol_period
  intro γ
  rw [ArchSector.eval_apply, labelAct_geo_per, liftPath_per,
      ← Z.lieDualOver_lieMapOver, ← u.mapOver_lie, Y.lieMapOver_lieExtend]

lemma pathCol_basis (V : Primary) (j : V.obj.ι) :
    P.pathCol V (Pi.single j 1) = P.psiInv V j := by
  refine P.psi_ext V fun i => ?_
  rw [psiInv_psi, pathCol_psi]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same, thetaHom_one, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h, ite_eq_right (Ne.symm h), ← thetaMap_apply, map_zero]
    rfl

lemma dmap_period_id (N : OneMotive Y b) {d} {u : Y.HomOver Y Ω}
    (hu : u = 𝟙 _) (h : M.IsMapOver N u d) (l : Dual ℚ Y.Lie) :
    (P.dmap M.primary N.primary (M.geoCof N _ d h)).real ≫ P.period N l =
    P.period M l := by
  refine P.psiInv_ext _ fun i => ?_
  rw [psiInv_period, ← pathCol_basis, ← Category.assoc, pathCol_dmap]
  apply pathCol_period
  intro γ
  rw [labelAct_geo_per, hu, GS.NatHom.id_mapOver]
  have e : (fun j : M.shape => ((Pi.single i 1 : M.shape → Sect) j) γ) =
      (Pi.single i (1 : ℂ) : M.shape → ℂ) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
      rfl
  rw [e, M.per_single, one_smul]
  rfl

lemma dmap_period_map (N : OneMotive Y b) {d}
    (h : M.IsMap N (𝟙 _) d) (l : Dual ℚ Y.Lie) :
    (P.dmap M.primary N.primary (M.map N _ d h).geo).real ≫ P.period N l =
    P.period M l := by
  rw [← OneMotive.geoCof_baseChange]
  exact P.dmap_period_id M N GS.NatHom.id_baseChange h.baseChange l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
