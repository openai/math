module

public import OAI.NumberTheory.Langlands.FRep.Spectrum
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.GlobalDescent

public import OAI.NumberTheory.Langlands.FRep.Positive
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.NumberTheory.Langlands.FRep.Geometric
import OAI.NumberTheory.Langlands.DMaps
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.HTFrame.Transport
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Paper IX: model dimensions and invariance of weights

Support for statement dictionaries: comparing numbers in mixed-order
and normalization results with numbers computed using models, e.g.
over a finite extension of ℚ_p. Same method as
`Duality.Steps`.
Also: preservation and shift of constituent weights as
after mx:defect (with caveat about dimension zero).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed.Check

open ArithmeticGeometry.Langlands Langlands Langlands.Extensions

open Module Langlands.FRep

set_option autoImplicit false

section

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E]

section

variable {G : Type} [Group G]

private theorem h0 [Algebra E (QpBar p)]
    {X : FRep (QpBar p) G} {Y : FRep E G} (e : (Y.baseChange (QpBar p)).Iso X) :
    Y.h0 = X.h0 := by
  rw [FRep.h0, ← homDim_baseChange (QpBar p)]
  exact (baseChange_one _).homDim e

variable [PeriodRings] [Algebra ℚ_[p] E] {X Y : FRep E G}
variable (i : G →* Gp p)

private theorem map (f : X.Hom Y) (x) (hx : x ∈ X.DCrisFixed i) :
    PT.map f.toLinearMap LinearMap.id x ∈ Y.DCrisFixed i := by
  obtain ⟨h1, h2⟩ := (mem_DCrisFixed ..).mp hx
  refine (mem_DCrisFixed ..).mpr ⟨map_left_mem_periods f h1, ?_⟩
  unfold PT.crisPhi at h2 ⊢
  rw [← PT.map_swap, h2]

private theorem fixed (e : X.Iso Y) :
    finrank E (X.DCrisFixed i) = finrank E (Y.DCrisFixed i) := by
  obtain ⟨f⟩ := e
  exact HTFrame.dim_transfer (PT.congr f.toLinearEquiv (.refl ..)) _ _
    (map i f.toIntertwiningMap) (map i f.symm.toIntertwiningMap)

end

variable [PeriodRings] [Algebra ℚ_[p] E]

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (X : FRep (QpBar p) (AbsGal K)) (Y : FRep E (AbsGal K))

public structure Summary : Prop where
  inv : Y.h0 = X.h0
  here (h : (resChar K).val = p) :
    let i := pGal K p h
    FiniteDimensional E (Y.DdR i) ∧
    finrank E (Y.DdR i) - finrank E (Y.DdRFil i 0) = X.localPosHT ∧
    FiniteDimensional E (Y.DCrisFixed i) ∧
    finrank E (Y.DCrisFixed i) = finrank (QpBar p) (X.DCrisFixed i)

variable [PeriodRingFacts] {X Y}

private theorem positive (h : (resChar K).val = p)
    (hx : X.DRAdmissible (pGal K p h)) (ho : IsOpen (Set.range (pGal K p h))) :
    finrank (QpBar p) (X.DdR (pGal K p h)) - finrank (QpBar p) (X.DdRFil (pGal K p h) 0) =
      X.localPosHT := by
  let l := (pClosure K p h).labelEquiv (isometry_pClosure K p h)
  rw [hx.codim_DdRFil ho 0, ← finsum_comp_equiv l, neg_zero]
  simp only [localPosHT, Multiset.countP_eq_card_filter]
  rfl

variable [Algebra E (QpBar p)] [IsScalarTower ℚ_[p] E (QpBar p)]

public theorem modelLocal (hx : X.LocalGeometric)
    (e : (Y.baseChange (QpBar p)).Iso X) : Summary X Y := by
  refine ⟨h0 e, fun h => ?_⟩
  intro i
  have ho : IsOpen (Set.range i) :=
    (pClosure K p h).isOpen_range (finite_pClosure K p h)
  refine ⟨Y.finiteDdR ho, ?_, Y.finiteDCrisFixed ho, ?_⟩
  · have d := positive h (e.dRAdmissible_iff.mpr (hx.dRAdmissible h)) ho
    have eq : X.localPosHT = (Y.baseChange (QpBar p)).localPosHT := by
      simp only [localPosHT, HTFrame.localHT_iso e]
    rw [eq, ← d, ← (Y.baseChangePeriods (QpBar p) (BdR.rep i)).finrank_eq,
      ← (Y.baseChangeDdRFil (QpBar p) i 0).finrank_eq, finrank_baseChange, finrank_baseChange]
  · rw [← fixed i e, ← (Y.baseChangeDCrisFixed (QpBar p) i).finrank_eq,
      finrank_baseChange]

end

variable {F : Type} [Field F] [NumberField F]
variable {X : FRep (QpBar p) (AbsGal F)}

public theorem positive_places :
    ∃ s : Finset (FinPlace F), (∀ v, v ∈ s ↔ (resChar v.Comp).val = p) ∧
      X.posHT = ∑ v ∈ s, (X.loc v).localPosHT := by
  let s := FinPlace.placesOver F ⟨p, Fact.out⟩
  have hs v : v ∈ s ↔ (resChar v.Comp).val = p := by
    rw [FinPlace.resChar_comp]
    erw [FinPlace.mem_placesOver]
    exact Subtype.ext_iff
  exact ⟨s, hs, X.posHT_eq s fun v => (hs v).mpr⟩

variable [PeriodRingFacts]
variable [Algebra E (QpBar p)] [IsScalarTower ℚ_[p] E (QpBar p)]
variable {Y : FRep E (AbsGal F)}

public theorem modelGlobal (hx : X.Geometric)
    (e : (Y.baseChange (QpBar p)).Iso X) :
    Y.h0 = X.h0 ∧ Y.dPlus = X.dPlus ∧ ∀ v, Summary (X.loc v) (Y.loc v) :=
  ⟨h0 e, Finset.sum_congr rfl fun v _ => h0 (e.galRes v.loc),
    fun v => modelLocal (hx.loc v) (e.loc v)⟩

end

open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
variable {X Y : FRep (QpBar p) (AbsGal F)} (ι : QpBar p ≃+* ℂ)
variable [PeriodRings] [GeoAPI] [GeoWeightPurity]

private theorem self (h : X.Geometric) : X.WeightsIn ι (X.weightSet ι) :=
  h.of_weightSet_subset (Set.Subset.refl _)

public theorem weightsBase (h : X.Geometric) (f : ClosureHom F L) :
    (X.galRes f).Geometric ∧ (X.galRes f).weightSet ι = X.weightSet ι := by
  have g := h.galRes f
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · exact ((weightsIn_galRes_iff h.finitelyRamified f).mpr (self ι h)).weightSet_subset
  · exact ((weightsIn_galRes_iff h.finitelyRamified f).mp (self ι g)).weightSet_subset

public theorem weightsTate (h : X.Geometric) (r j : ℤ) :
    (X.tate r).Geometric ∧
      (j - 2 * r ∈ (X.tate r).weightSet ι ↔ j ∈ X.weightSet ι) := by
  refine ⟨h.tate r, ?_, ?_⟩
  · intro m
    obtain ⟨a, ha, _, rfl, e⟩ := ((self ι h).tate r).weightSet_subset m
    change a + -(2 * r) = j - 2 * r at e
    rwa [show j = a by omega]
  · intro m
    have g := (self ι (h.tate r)).tate (-r)
    rw [tate_tate, add_neg_cancel, tate_zero] at g
    obtain ⟨a, ha, _, rfl, e⟩ := g.weightSet_subset m
    change a + -(2 * -r) = j at e
    rwa [show j - 2 * r = a by omega]

public theorem weightsTensor (h : X.Geometric) (c : Y.IsContinuous) (f : (Set.range Y.ρ).Finite) :
    (X.tensor Y).Geometric ∧
      (X.tensor Y).weightSet ι ⊆ X.weightSet ι ∧
      (0 < Y.dim → (X.tensor Y).weightSet ι = X.weightSet ι) := by
  have w : Y.HasWeight ι 0 := hasWeight_of_finite f
  have a := (self ι h).tensor w.weightsIn_singleton
  rw [show ({0} : Set ℤ) = 0 from rfl, add_zero] at a
  have g := h.tensor (c.openKer_of_finite f).geometric
  refine ⟨g, a.weightSet_subset, fun hn => Set.Subset.antisymm a.weightSet_subset ?_⟩
  apply WeightsIn.weightSet_subset
  filter_upwards [w, self ι g] with v hv hg x hx
  have d : 0 < (Y.gFrobRoots v).card := by rwa [gFrobRoots, card_roots]
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp d
  have ny := hv y hy
  rw [Int.cast_zero, zero_div, Real.rpow_zero] at ny
  have hxy : x * y ∈ (X.tensor Y).gFrobRoots v := by
    rw [gFrobRoots, roots_tensor, Multiset.mem_tensor]
    exact ⟨x, hx, y, hy, rfl⟩
  simpa only [map_mul, norm_mul, ny, mul_one] using hg (x * y) hxy

end OAI.NumberTheory.Langlands.BlochKato.Mixed.Check
