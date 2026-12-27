module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.PeriodField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LocallyProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Incidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Suspend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Interval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerIntegration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSSCompare


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

namespace Perennial

open BSDSpec.Periods Plate CategoryTheory AlgebraicGeometry Function
open scoped Common.Analytic

abbrev base := RingHom.id Qbar
abbrev complex := arch base

section

open Sing

private lemma writtenOn_period {Y : Type} [TopologicalSpace Y] (M : Stage Y) (n : ℕ)
    {a : M.Form} (ha : M.Holds a) :
    WrittenOn M n (M.period a) a := by
  rw [Stage.period_cl M ha]
  refine ⟨(integrateRaw M ha.form), fun u hu => ?_, fun c hc => ?_⟩
  · have e : (Pi.basisFun ℝ (Fin n) : Fin n → _) = (fun i => Pi.single i 1) := by
      funext i; simp
    exact (integrateRaw_sCube ha.form hu).trans (by rw [boxIntegral, e]; rfl)
  · rw [DG.Hom.H_cl]
    exact M.bEval_per _ ha.cycle c hc

private lemma fill (X : QP Qbar) (h : IsAffine X.space.scheme.left) (n : ℕ) :
    Filled X complex n (X.realizeN base n).sheet := by
  let L := (Betti (X.pt complex) ℂ).sliceIn ℂ n ∘ₗ inflateN (X.pt complex) ℂ n
  refine ⟨L, ?_, ?_⟩
  · intro c x
    exact congrArg ((Betti (X.pt complex) ℂ).sliceIn ℂ n)
      (inflateN_tmul (X.pt complex) ℂ n c x)
  let v (e : X.space.DExpr n) := (X.scene complex).period (X.ink complex e)
  have eqv (w : Betti (X.pt complex) ℂ) :
      (∃ e, e.Closed ∧ v e = w) ↔ ∃ x ∈ (X.realizeN base n).D, L x = w :=
    have : X.space.Aff := ⟨h⟩
    X.period_ink_Qbar w
  choose p hp he using fun e : {e : X.space.DExpr n // e.Closed} =>
    (eqv _).mp ⟨e, e.2, rfl⟩
  refine ⟨p, Set.Subset.antisymm ?_ ?_, fun e => ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact hp e
  · intro x hx
    obtain ⟨e, hc, hv⟩ := (eqv _).mpr ⟨x, hx, rfl⟩
    exact ⟨⟨e, hc⟩, inflateN_injective _ _ _ (Subtype.ext ((he ⟨e, hc⟩).trans hv))⟩
  · refine Eq.mpr (congrArg (fun w => WrittenOn (X.scene complex).toStage n w (X.ink complex e.val))
      (he e)) ?_
    exact writtenOn_period _ _ ⟨X.good_ink _ _, X.d_ink_zero _ e.2⟩

end

lemma specimen_pictorial {A : Type} [CommRing A] (t : Specimen A) (n : ℕ) :
    Pictorial (X := t.points complex) (t.variety.realizeN base n).sheet id :=
  t.pictorial complex _ (Sing.forgetCh_qi _) (t.variety.realizeN base n).form.span
    (fill _ (GeoOps.spec_isAffine _) n)

lemma specimen_factors {A : Type} [CommRing A] (t : Specimen A) (n : ℕ) :
    Factors (t.variety.realizeN base n).sheet
      (integral (X := t.points complex) (n := n)) :=
  (specimen_pictorial t n).factors

open scoped TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma range_smooth {R : Type} [CommRing R] (X : QP R) (s : R →+* Qbar) (n : ℤ) :
    RangeWt (X.realizeN s n) n (2*n) := by
  intro ε hε
  filter_upwards [Weight.eventually_weight_realizeN X s n hε] with f hf z hz
  obtain ⟨_,lo,hi,_⟩ := hf _ z hz
  exact ⟨lo,hi⟩

lemma realized {D : Set (ℂ ⊗[ℚ] V)} {n : ℕ} (h : Presented D n) :
    ∃ W : Rzn V, W.sheet = D ∧ W.Eligible ∧ RangeWt W n (2*n) ∧
      ∃ (X : QP Qbar), ∃ f, (X.realizeN base n).Hom W f ∧ Function.Bijective f := by
  obtain ⟨_, A, _, X, hX, h⟩ := h
  obtain ⟨i, hi, rfl⟩ := affine_exists_locus complex hX
  obtain ⟨e, he⟩ := (specimen_factors ⟨i, hi⟩ n).exists_equiv h
  let Y := QP.spec i hi
  have r := range_smooth Y base n
  rw [Int.cast_natCast] at r
  have g : (Y.realizeN base n).Hom _ _ := (Y.realizeN base n).hom_map e
  exact ⟨_, (g.image_sheet e.surjective).symm.trans he, (Y.realizeN_eligible base n).map e,
    r.surj g e.surjective, Y, _, g, e.bijective⟩

theorem vista : Vista := by
  intro V _ _ D n h
  obtain ⟨W,e,h,r,-⟩ := realized h
  exact ⟨W,e,h,r⟩

/-! ## Recognizing the comparisons -/

variable {R : Type} [CommRing R] {b : ℕ}

theorem recognition_of_bundle (X : QP R) (s : R →+* Qbar)
    {A : Type} [CommRing A] {i : Qbar →+* A} {hi : i.Smooth} {d : ℕ}
    (f : QP.spec i hi ⟶ X.bc s)
    (h : QP.LocallyProd f (QP.affine Qbar (Fin d))) (n : ℕ) :
    Pictorial (X := locus i complex) (X.realizeN s n).sheet (f.hom.app complex) := by
  have hf := (f.hom_seat_slice base n).comp (X.hom_bc_seatN s base n)
  have hb := (DG.Hom.bijective_iff_slice _).mp (h.bijective_affine complex ℚ) n
  refine ((specimen_pictorial ⟨i, hi⟩ n).comp (f.pt complex).hom.continuous
    _ ?_ hb (hf.image_sheet hb.surjective) :)
  intro; rfl

/-- Explicit recognition of the comparison for any smooth quasi-projective.
Present it using an affine-space bundle, with rows given by Betti evaluation
on the explicit cycles pushed forward from the bundle. -/
theorem recognition (X : QP R) (s : R →+* Qbar) :
    ∃ (A : Type) (_ : CommRing A) (i : Qbar →+* A) (hi : i.Smooth)
      (f : QP.spec i hi ⟶ X.bc s) (d : ℕ),
      QP.LocallyProd f (QP.affine Qbar (Fin d)) ∧
      ∀ n : ℕ, Pictorial (X := locus i complex) (X.realizeN s n).sheet (f.hom.app complex) := by
  obtain ⟨d, Y, u, ha, h⟩ := (X.bc s).jouanolou
  obtain ⟨A, _, i, hi, ⟨e⟩⟩ := exists_spec_iso Y ha
  have hp : QP.PB e.inv (e.inv ≫ u) u (𝟙 _) :=
    Common.Sch.PtPullback.of <| IsPullback.of_horiz_isIso ⟨rfl⟩
  exact ⟨A, _, i, hi, _, d, h.pb hp, recognition_of_bundle X s _ (h.pb hp)⟩

theorem presented (X : QP R) (s : R →+* Qbar) (n : ℕ) :
    Presented (X.realizeN s n).sheet n := by
  obtain ⟨A, _, i, hi, _, _, _, h⟩ := recognition X s
  exact ⟨(X.realizeN s n).finite, A, _, _, affine_locus i hi complex, (h n).factors⟩

theorem presented_base (X : QP Qbar) (n : ℕ) :
    Presented (X.realizeN base n).sheet n :=
  presented X base n

/-! ## Coverage -/

variable {F : IntermediateField ℚ ℂ}

/-- Generated by algebraic numbers and periods with purity certificates. -/
def certifiedField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z | IsAlgebraic ℚ z ∨
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
          (D : Set (ℂ ⊗[ℚ] V)) (n : ℕ),
        Presented D n ∧ Certified D n ∧ Period D z}

lemma covered_certified {n : ℕ} {W : Rzn V}
    (h : Presented W.sheet n) (hc : Certified W.sheet n) :
    W.Covered certifiedField := by
  intro z hz
  apply IntermediateField.subset_adjoin
  exact .inr ⟨V, _, _, W.sheet, n, h, hc, Rzn.period_spec.mp hz⟩

private lemma pd {X : QP Qbar} {d : ℕ} (hp : X.Proj) (hd : X.Dim d)
    (m n : ℤ) (e : m+n = 2*d) :
    ∃ f, (X.realizeN base m).Pair (X.realizeN base n) (Rzn.tate (-d)) f (seat base) ∧
      Injective f := by
  have := X.pd_slice_perfect hp hd (arch base) ℚ e
  exact ⟨_, X.pair_pd_seat_slice hp hd base m n,
    (LinearMap.IsPerfPair.bijective_left _).injective⟩

private lemma covered_pure {X : QP Qbar} {d : ℕ}
    (hp : X.Proj) (hd : X.Dim d) (n : ℕ) :
    (X.realizeN base n).Covered certifiedField := by
  by_cases h : n ≤ 2*d
  · obtain ⟨_, pf, inj⟩ := pd hp hd n (2*d-n : ℕ) (by omega)
    refine covered_certified (presented_base _ n)
      (pf.certified ?_ (by omega) (presented_base _ (2*d-n)))
    intro x hx
    exact inj (by rw [map_zero]; exact LinearMap.ext hx)
  · obtain ⟨_, _, inj⟩ := pd hp hd n (2*d-n) (by omega)
    apply Rzn.covered_of_zero
    intro x
    refine inj (LinearMap.ext fun y => ?_)
    have : y = 0 := Subtype.ext (Sing.Betti_GE _ _ (by omega) y.2)
    rw [this, map_zero, map_zero]

private lemma covered_proj_base {X : QP Qbar} (hp : X.Proj) (n : ℕ) :
    (X.realizeN base n).Covered certifiedField := by
  obtain ⟨I, _, Y, u, _, hd, hp', _, h⟩ := X.pure_models
  apply Rzn.covered_of_separates
  intro x hx
  have hi : ∃ i, (u i).B complex ℚ x.1 ≠ 0 := by
    by_contra! hi
    exact hx (Subtype.ext (show x.1 = 0 from h complex ℚ (funext fun i =>
      (hi i).trans (map_zero _).symm)))
  obtain ⟨i, hi⟩ := hi
  exact ⟨((Y i).realizeN base n).pack, _, _, (u i).hom_seat_slice base n,
    fun e => hi (congrArg Subtype.val e), covered_pure (hp' hp i) (hd i) n⟩

private lemma covered_id {V : Type} [AddCommGroup V] [Module ℚ V] {X Y : Rzn V}
    {l : Filter (GalAbs ℚ)} (hf : X.Hom Y LinearMap.id l) (h : Y.Covered F) :
    X.Covered F :=
  h.of_inj hf injective_id

lemma covered_proj {X : QP R} (hp : X.Proj) (s : R →+* Qbar) (n : ℕ) :
    (X.realizeN s n).Covered certifiedField :=
  covered_id (X.hom_bc_seatN s base n) (covered_proj_base (hp.bc s) n)

theorem platePure_le : platePure ≤ certifiedField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (hz|⟨X,s,n,p,h⟩)
  · apply IntermediateField.subset_adjoin
    exact .inl (mem_alg.mp hz)
  · exact covered_proj p s n h

theorem certifiedField_le (b : ℕ) : certifiedField ≤ field b := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (hz|⟨W,_,_,D,n,h,hc,hz⟩)
  · exact mem_field_alg b hz
  · exact hz.mem_field h (.inr hc)

private lemma covered_bridge {Y X : QP R} (u : Y ⟶ X)
    (s : R →+* Qbar) (n : ℤ) :
    (u.realizeRelN s n).Covered F ↔ ((Dia.pair u).realizeN s n).Covered F := by exact Iff.rfl

private lemma covered_relative_base (hb : 2 ≤ b) {Y X : QP Qbar} (u : Y ⟶ X)
    [IsClosedImmersion u.hom.scheme.left]
    (n : ℕ) (h : n ≤ 2*b - 3) :
    (u.realizeRelN base n).Covered (field b) := by
  obtain ⟨Z, hZ⟩ := PoGeo.suspend u
  obtain ⟨_, hf, inj⟩ := hZ n
  have cov := Rzn.covered_low (b := b) (presented_base Z (n+1)) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at cov
  exact (covered_bridge ..).mpr ((cov.twist 1).of_inj hf inj)

lemma covered_relative (hb : 2 ≤ b) {Y X : QP R} (u : Y ⟶ X)
    [IsClosedImmersion u.hom.scheme.left] (s : R →+* Qbar)
    (n : ℕ) (h : n ≤ 2*b - 3) :
    ((Dia.pair u).realizeN s n).Covered (field b) := by
  have := u.prop_bc @IsClosedImmersion inferInstance s
  apply (covered_bridge ..).mp
  exact (covered_id (u.hom_rel_bc_seatN s base n) (covered_relative_base hb (u.bc s) n h) :)

theorem covered (hb : 2 ≤ b) : plateField b ≤ field b := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (hz | rfl | h)
  · exact mem_field_alg b (mem_alg.mp hz)
  · exact pi_mem_field b
  cases h with
  | variety X s n h hz =>
    rcases h with hp | hn
    · exact certifiedField_le b (covered_proj hp s n hz)
    · exact Rzn.covered_low (presented X s n) hn hz
  | relative u s n h hz =>
    exact covered_relative hb u s n h hz
  | mixed A h hz =>
    obtain ⟨n, _, _, _, hp⟩ := PoGeo.piece_principal h 0
    exact hp.tatePeriod_mem (presented_base _ (2*n)) hz

end Perennial

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
