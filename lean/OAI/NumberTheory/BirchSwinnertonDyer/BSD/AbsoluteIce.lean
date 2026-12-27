module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.DeRham
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Timbre.Hue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.GeoJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
# Finite Lie realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

open Hodge
variable {p : Nat.Primes} (L : Base p)


open scoped TensorProduct
variable (C : Context)

abbrev Shelf := L ⊗[ℚ_[p]] C.R.F p

abbrev includeF : C.R.F p →ₐ[ℚ_[p]] Shelf L C := Algebra.TensorProduct.includeRight

abbrev freeze := Raw.baseChange (includeF L C).toRingHom

abbrev readF := Raw.baseChange (C.R.af p) ⋙ freeze L C

lemma freeze_smul {X Y : Raw (C.R.F p)} (r : ℚ_[p]) (f : X ⟶ Y) :
    (freeze L C).map (r • f) = algebraMap ℚ_[p] L r • (freeze L C).map f := by
  refine Proj.Hom.ext_matrix ?_
  ext i j
  change includeF L C (r • f.matrix i j) = algebraMap ℚ_[p] L r • includeF L C (f.matrix i j)
  rw [map_smul,algebraMap_smul]

variable {K : Type} [Field K] [NumberField K]
  (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

    (σ : K →ₐ[ℚ] L)


variable {C}

abbrev frost (τ : K →ₐ[ℚ] L) :=
  ((color P j).push (readF L C)).split τ (Module.finBasis ℚ K)

lemma frost_scale (x k) :
    (frost L P j σ).scalar x ≫ (readF L C).map ((color P j).scalar k) =
    (frost L P j σ).scalar (x * σ k) :=
  Timbre.split_scale ..

lemma frost_scalar (x) :
    (frost L P j σ).scalar x = x • (frost L P j σ).scalar 1 := by
  unfold frost; rw [Timbre.split_scalar,Timbre.split_one]

variable (V : GS ℚ) [V.IsSplitSemiAV]

def tip (x) := (freeze L C).map ((P.jetD V.primary p).col x)

def stem (u) := (freeze L C).map ((P.jetD V.primary p).row u)

abbrev teeth (V : Primary) (p : Nat.Primes) := Module.finBasis ℚ_[p] (V.dR p)

def comb := (basis_upD L V (teeth V.primary p)).choose

lemma comb_apply (i) : comb L V i = upD L V (teeth V.primary p i) :=
  (basis_upD L V (teeth V.primary p)).choose_spec i

def snow (τ : K →ₐ[ℚ] L) :=
  Inlet.basis (comb L V) (frost L P j τ) (fun i => tip L P V (teeth V.primary p i))


lemma snow_comb (i) :
    (snow L P j V σ).col (comb L V i) =
      (frost L P j σ).scalar 1 ≫ tip L P V (teeth V.primary p i) :=
  Inlet.basis_basis ..

lemma snow_up (x) :
    (snow L P j V σ).col (upD L V x) =
      (frost L P j σ).scalar 1 ≫ tip L P V x := by
  rw [← (teeth V.primary p).sum_repr x]
  simp only [map_sum,tip,Columns.col_sum,Functor.map_sum]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ,← Inlet.smul,← comb_apply,snow_comb,
    ← Category.assoc,Timbre.mul,mul_one,frost_scalar,Linear.smul_comp,
    Columns.col_smul,freeze_smul,Linear.comp_smul]
  rfl

lemma snow_free : Inlet.Free (snow L P j V) := by
  apply Inlet.free_frame _ _ _ (fun i => stem L P V ((teeth V.primary p).coord i))
    (fun _ => snow_comb L P j _ V)
  · intro m n
    rw [tip,stem,← Functor.map_comp,Columns.col_row]
    by_cases m=n
    · subst n; simp
    · simp [*]
  · exact fun _ _ ne => Timbre.split_orth _ _ _ _ ne

lemma frost_total (h : Nat.card (K →ₐ[ℚ] L) = finrank ℚ K) :
    ∑ σ, (frost L P j σ).scalar 1 = 𝟙 _ := by
  simp only [frost,Timbre.split_one,Timbre.flash_sum _ _ h]
  change (readF L C).map ((color P j).scalar 1) = _
  rw [color_one,(readF L C).map_id]


lemma snow_spans (h : Nat.card (K →ₐ[ℚ] L) = finrank ℚ K) :
    Inlet.Spans (snow L P j V) := by
  refine Inlet.spans_frame _ _ _ (fun i => stem L P V ((teeth V.primary p).coord i))
    (fun _ => snow_comb L P j _ V) ?_ (frost_total L P j h)
  have h := congrArg (freeze L C).map ((P.jetD V.primary p).total (teeth V.primary p))
  rw [Functor.map_sum,(freeze L C).map_id] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => (Functor.map_comp ..).symm

section
variable {V} {W : GS ℚ} [W.IsSplitSemiAV]

lemma tip_geo (f : V.HomOver W K) {ι : Type} [Fintype ι]
    {x : V.primary.dR p} {z : ι → K} {y : ι → W.primary.dR p}
    (h : (f.mapOver j).geoCof.DRFormula x (fun i => j (z i)) y) :
    tip L P V x ≫ (readF L C).map (geoD P j f).rational =
    ∑ i, (readF L C).map ((color P j).scalar (z i)) ≫ tip L P W (y i) := by
  change (freeze L C).map _ ≫ (freeze L C).map
    ((P.dmap V.primary W.primary _).finite p) = _
  rw [← Functor.map_comp,P.jetD_dmap _ _ _ _ _ _ _ h,Functor.map_sum]
  simp only [Functor.map_comp]; rfl


lemma snow_geo (f : V.HomOver W K) (x) :
    (snow L P j V σ).col x ≫ (readF L C).map (geoD P j f).rational =
    (snow L P j W σ).col ((deRham L).map (f.mapOver σ) x) := by
  refine Inlet.from_basis
    (F := (snow L P j V σ).comp ((readF L C).map (geoD P j f).rational))
    (G := (snow L P j W σ).pre ((deRham L).map (f.mapOver σ))) (comb L V) ?_ x
  intro i
  obtain ⟨y,h⟩ := (geo_defined j f).drFormula_basis (teeth V.primary p i) (Module.finBasis ℚ K)
  change (snow L P j V σ).col _ ≫ _ =
    (snow L P j W σ).col ((deRham L).map (f.mapOver σ) _)
  rw [comb_apply,snow_up,Category.assoc,tip_geo L P j f h,
      dr_formula L j σ f h, map_sum,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Inlet.smul,snow_up,← Category.assoc,frost_scale,one_mul,
      ← Category.assoc,Timbre.mul,mul_one]
end

lemma row_jet (u : Dual ℚ V.Lie) :
    (P.finLie V.emptyMotive p).row u =
      (P.jetJ V.primary p).row ((V.lieDualOver ℚ_[p] u).comp (V.cofLieChart p).toLinearMap) := by
  apply (P.finLie V.emptyMotive p).col_ext
  intro x
  rw [Columns.col_row,finLie_col,OneMotive.cofLieChart_empty,Columns.col_row]

  erw [LinearMap.comp_apply, LinearEquiv.coe_coe, (V.cofLieChart p).apply_symm_apply,
    lieDualOver_lieExtend, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

lemma tip_read (x u) :
    tip L P V x ≫ (readF L C).map (P.projJ V.primary).rational ≫
      (freeze L C).map ((P.finLie V.emptyMotive p).row u) =
    V.lieDualOver L u ((deRham L).period _ (upD L V x)) • 𝟙 _ := by
  change (freeze L C).map _ ≫ (freeze L C).map ((P.projJ _).finite p) ≫
    (freeze L C).map ((P.finLie _ p).row u) = _
  rw [row_jet,← Functor.map_comp,← Functor.map_comp,jetD_projJ_assoc,Columns.col_row,
      freeze_smul,(freeze L C).map_id,period_upD]
  congr 1
  exact (V.lieDualOver_lieMapOver u (IsScalarTower.toAlgHom ℚ ℚ_[p] L)
    ((V.cofLieChart p) (V.primary.tan p x))).symm

lemma snow_read (x u) :
    (snow L P j V σ).col x ≫ (readF L C).map (P.projJ V.primary).rational ≫
      (freeze L C).map ((P.finLie V.emptyMotive p).row u) =
      (frost L P j σ).scalar (V.lieDualOver L u ((deRham L).period _ x)) := by
  refine Inlet.from_basis
    (F := (snow L P j V σ).comp ((readF L C).map _ ≫ (freeze L C).map _))
    (G := Inlet.covector _ ((V.lieDualOver L u).comp ((deRham L).period _)))
    (comb L V) ?_ x
  intro i
  change (snow L P j V σ).col _ ≫ _ =
    (frost L P j σ).scalar (V.lieDualOver L u ((deRham L).period _ (comb L V i)))
  rw [comb_apply,snow_up,Category.assoc,tip_read,Linear.comp_smul]
  erw [Category.comp_id]
  exact (frost_scalar ..).symm


def Split (K : Type) [Field K] [NumberField K] (L : Base p) : Prop :=
  Nat.card (K →ₐ[ℚ] L) = finrank ℚ K

private lemma esplit (K : Type) [Field K] [NumberField K]
    (F B : Type) [Field F] [Field B] [CharZero F] [CharZero B] [Algebra F B] [IsAlgClosure F B] [IsAlgClosed B] :
    ∃ M : IntermediateField F B, FiniteDimensional F M ∧ Nat.card (K →ₐ[ℚ] M) = finrank ℚ K := by
  let b := Module.finBasis ℚ K
  let S := Set.range fun z : (K →ₐ[ℚ] B) × Fin (finrank ℚ K) => z.1 (b z.2)
  let M := IntermediateField.adjoin F S
  have : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  refine ⟨M,this,?_⟩
  let M' := M.restrictScalars ℚ
  have bij : Function.Bijective (fun f : K →ₐ[ℚ] M' => M'.val.comp f) := by
    refine ⟨fun _ _ e => AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x), fun g => ?_⟩
    refine ⟨g.codRestrict M'.toSubalgebra (fun x => ?_), rfl⟩
    rw [← b.sum_repr x,map_sum]
    refine M'.sum_mem fun i _ => ?_
    rw [Algebra.smul_def,map_mul g,g.commutes,← Algebra.smul_def]
    exact M'.smul_mem (IntermediateField.subset_adjoin F S ⟨⟨g,i⟩,rfl⟩)
  change Nat.card (K →ₐ[ℚ] M') = _
  rw [Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card,AlgHom.card]


theorem exists_split (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ L : Base p, Split K L := by
  obtain ⟨M,h,n⟩ := esplit K ℚ_[p] (PadicAlgCl p)
  exact ⟨.ofField M,n⟩

/-! ## Differential

At a splitting local field we have labels over a field of definition.
The Lie-coordinate matrix entry acts on each label by the corresponding
conjugate differential. Our stronger compatibility with the arithmetic
scalar action lets us identify the whole operator with that scalar action.
-/

private lemma snow_surj (x : V.Lie) :
    ∃ d, (deRham L).period (V.bc _) d = V.lieExtend L x ∧
      (frost L P j σ).scalar 1 ≫ (freeze L C).map ((P.finLie V.emptyMotive p).col x) =
        (snow L P j V σ).col d ≫ (readF L C).map (P.projJ V.primary).rational := by
  obtain ⟨t,ht⟩ := V.primary.tan_surjective p ((V.cofLieChart p).symm (V.lieExtend ℚ_[p] x))
  refine ⟨upD L V t,?_,?_⟩
  · rw [period_upD,ht,LinearEquiv.apply_symm_apply,lieExtendOver_lieExtend]
  · rw [finLie_col,OneMotive.cofLieChart_empty,← ht,← jetD_projJ,Functor.map_comp,
      ← Category.assoc,snow_up]
    rfl

variable {V} {W : GS ℚ} [W.IsSplitSemiAV]

private lemma geoJ_proj (f : V.HomOver W K) :
    (readF L C).map (P.projJ V.primary).rational ≫
      (freeze L C).map ((geoJ P j f).finite p) =
    (readF L C).map (geoD P j f).rational ≫
      (readF L C).map (P.projJ W.primary).rational := by
  let F := Raw.baseChange C.R.W.aAQ ⋙ readF L C
  change F.map _ ≫ F.map (geoJ P j f) = F.map _ ≫ F.map _
  rw [← F.map_comp,← F.map_comp,geoJ,(geoD_filtered P j f).proj]

/-- Read geometric map on J, on a label. -/
lemma frost_differential (f : V.HomOver W K) (x : V.Lie) (u : Dual ℚ W.Lie) :
    (frost L P j σ).scalar 1 ≫
        (freeze L C).map ((P.finLie V.emptyMotive p).col x ≫ (geoJ P j f).finite p ≫
          (P.finLie W.emptyMotive p).row u) =
      (frost L P j σ).scalar (σ (W.lieDualOver K u (f.lie (V.lieExtend K x)))) := by
  obtain ⟨d,hd,e⟩ := snow_surj L P j σ V x
  rw [Functor.map_comp,Functor.map_comp,← Category.assoc,e,Category.assoc,
    ← Category.assoc ((readF L C).map _), geoJ_proj,Category.assoc,
    ← Category.assoc,snow_geo,snow_read,(deRham L).natural,hd,
    ← lieMapOver_lieExtend V σ x,f.mapOver_lie,W.lieDualOver_lieMapOver]

/-- Finite realization with field of definition. -/
lemma fin_differential (p : Nat.Primes) (f : V.HomOver W K) (x : V.Lie) (u : Dual ℚ W.Lie) :
    (P.finLie V.emptyMotive p).col x ≫ (geoJ P j f).finite p ≫ (P.finLie W.emptyMotive p).row u =
      ((color P j).scalar (W.lieDualOver K u (f.lie (V.lieExtend K x)))).toFinite p := by
  obtain ⟨L,hL⟩ := exists_split K p
  have : (freeze L C).Faithful := Raw.faithful_baseChange _
    (Algebra.TensorProduct.includeRight_injective (RingHom.injective _))
  apply (freeze L C).map_injective
  change _ = (readF L C).map ((color P j).scalar _)
  erw [← Category.id_comp ((freeze L C).map _), ← Category.id_comp ((readF L C).map _),
    ← frost_total L P j hL, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun σ _ => by rw [frost_differential,frost_scale,one_mul]

end BSD.Common.GS.Ambient

namespace BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Common GS GS.Ambient
variable {C : Context} (P : Pool C)
variable {V W : GS ℚ} [V.IsSplitSemiAV] [W.IsSplitSemiAV]

local notation "Ω" => AlgebraicClosure ℚ

/-- Finite differential in local Lie coordinates, with the same arithmetic
scalar action as at infinity. -/
theorem finLie_geo (p : Nat.Primes) (f : V.HomOver W Ω) (x u) :
    (P.finLie V.emptyMotive p).col x ≫
        (P.jmap V.primary W.primary f.geoCof).finite p ≫ (P.finLie W.emptyMotive p).row u =
      (P.alphaHom (W.lieDualOver Ω u (f.lie (V.lieExtend Ω x)))).toFinite p := by
  obtain ⟨K,hK,g,rfl⟩ := exists_hom_finite_base (X := V) (Y := W) f
  have : NumberField K := {}
  let j := IsScalarTower.toAlgHom ℚ K Ω
  erw [← V.lieMapOver_lieExtend j, NatHom.extendOver,g.mapOver_lie,W.lieDualOver_lieMapOver]
  exact fin_differential P j p g x u

end BSD.P4.Pool

end OAI.NumberTheory.BirchSwinnertonDyer
