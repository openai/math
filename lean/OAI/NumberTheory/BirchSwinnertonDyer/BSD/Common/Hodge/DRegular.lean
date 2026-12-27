module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods.PeriodsBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.DRConstant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.STConstant

/-!
# Linear independence of periods

We use that, for each of our period rings, even the fraction field
gives no new Galois invariant constants.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Module Function

variable {p : Nat.Primes} {k : Kind} {K : Base p}

namespace Kind

variable (k p) in
def frac : IntermediateField ℚ_[p] (BDR p) :=
  .adjoin ℚ_[p] (k.ring p : Set _)

lemma mem_frac {x : BDR p} (hx : x ∈ k.ring p) : x ∈ k.frac p :=
  IntermediateField.subset_adjoin _ _ hx

lemma exists_mul_of_mem_frac {x : BDR p} (hx : x ∈ k.frac p) :
    ∃ y ∈ k.ring p, y ≠ 0 ∧ x * y ∈ k.ring p := by
  rw [frac, IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  by_cases hb' : b = 0
  · rw [hb', div_zero]
    exact ⟨1, (k.ring p).one_mem, one_ne_zero, by simp⟩
  · exact ⟨b,hb,hb',by rwa [div_mul_cancel₀ _ hb']⟩

private lemma unr_of_frac (hle : k.ring p ≤ BDR.st p) (a : K)
    (h : algebraMap _ (BDR p) a ∈ k.frac p) :
    ∃ c : K.unr, algebraMap _ (BDR p) c = algebraMap _ (BDR p) a := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p)] at h
  obtain ⟨b,hb,hb',hab⟩ := exists_mul_of_mem_frac h
  have ha : algebraMap _ (PadicAlgCl p) a ∈ K.unr.range := by
    rw [K.unr_range]
    exact ⟨K.algebraMap_mem_range a, BDR.mem_maxUnr_of_st_fraction (hle hb) hb' (hle hab)⟩
  obtain ⟨c,hc⟩ := (K.unr.mem_range _).mp ha
  exact ⟨c, by rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p),
    hc, ← IsScalarTower.algebraMap_apply]⟩

variable (K) in
lemma fixed_frac {x : BDR p} (hx : x ∈ k.frac p) (h : ∀ g, K.iota g • x = x) :
    ∃ c : k.coeff K, algebraMap _ _ c = x := by
  obtain ⟨a,rfl⟩ := BDR.fixed K h
  cases k
  · exact ⟨a,rfl⟩
  · exact unr_of_frac (BDR.cris_le_st p) a hx
  · exact unr_of_frac le_rfl a hx

private lemma retract (k : Kind) (p : Nat.Primes) :
    ∃ f : BDR p →+ BDR p, f 1 = 1 ∧ (∀ x, f x ∈ k.frac p) ∧
      ∀ x y, y ∈ k.ring p → f (x*y) = f x * y := by
  let i := Algebra.linearMap (k.frac p) (BDR p)
  obtain ⟨l,hl⟩ := i.exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot.mpr (algebraMap (k.frac p) (BDR p)).injective
  let f := i.comp l
  refine ⟨f.toAddMonoidHom, ?_, fun x => (l x).property, fun x y hy => ?_⟩
  · exact congrArg i (LinearMap.congr_fun hl 1)
  · rw [mul_comm x, mul_comm _ y]
    exact f.map_smul ⟨y, mem_frac hy⟩ x

end Kind

namespace D

variable {V : CRep ℚ_[p] (GalAbs K)} {ι : Type*}

private lemma relation_coeff {s : Finset ι} {j : ι} {x : ι → D k K V}
    (d : ι → BDR p) (hd : d j = 1) (hdr : ∑ i ∈ s, d i • (x i).val = 0)
    (hu : ∀ e : ι → BDR p, e j = 1 → ∑ i ∈ s, e i • (x i).val = 0 → ∀ i ∈ s, e i = d i)
    {i} (hi : i ∈ s) :
    ∃ c : k.coeff K, algebraMap _ _ c = d i := by
  apply Kind.fixed_frac K
  · obtain ⟨f,hf,hf',hf''⟩ := k.retract p
    suffices hz : f (d i) = d i from hz ▸ hf' (d i)
    refine hu (fun r => f (d r)) (by rw [hd, hf]) ?_ i hi
    ext l
    have h := congrArg f (DFunLike.congr_fun hdr l)
    rw [Periods.zero_apply, _root_.map_zero, Periods.sum_apply, map_sum] at h
    rw [Periods.zero_apply, Periods.sum_apply, ← h]
    exact Finset.sum_congr rfl fun r _ => (hf'' _ _ ((x r).property.2 l)).symm
  · intro g
    refine hu (fun r => K.iota g • d r) (by rw [hd, smul_one]) ?_ i hi
    have h := congrArg (Periods.gal K V g) hdr
    rw [_root_.map_zero, map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => by rw [Periods.gal_smul, (x r).property.1]

lemma linearIndependent_val {x : ι → D k K V} (h : LinearIndependent (k.coeff K) x) :
    LinearIndependent (BDR p) (fun i => (x i).val) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with | _ s ih =>
  intro b hb j hj
  by_contra hbj
  let d i := (b j)⁻¹ * b i
  have hd : d j = 1 := inv_mul_cancel₀ hbj
  have hdr : ∑ i ∈ s, d i • (x i).val = 0 := by
    simp only [d, mul_smul, ← Finset.smul_sum, hb, smul_zero]
  have hu (e : ι → BDR p) (hej : e j = 1) (he : ∑ i ∈ s, e i • (x i).val = 0)
      (i) (hi : i ∈ s) : e i = d i := by
    by_cases hij : i = j
    · rw [hij,hej,hd]
    refine sub_eq_zero.mp <| ih (s.erase j) (Finset.erase_ssubset hj) (fun r => e r - d r)
      ?_ i (Finset.mem_erase.mpr ⟨hij,hi⟩)
    rw [Finset.sum_erase_eq_sub hj, hej, hd, sub_self, zero_smul, sub_zero]
    simp only [sub_smul, Finset.sum_sub_distrib, he, hdr, sub_self]
  choose! c hc using fun i => relation_coeff d hd hdr hu (i := i)
  have hz : c j = 0 := linearIndependent_iff'.mp h s c (by
    apply D.ext
    rw [val_sum, val_zero, ← hdr]
    exact Finset.sum_congr rfl fun i hi => by
      rw [val_smul, ← hc i hi, IsScalarTower.algebraMap_smul]) j hj
  simpa [hd,hz] using hc j hj

lemma linearIndependent_val_iff (x : ι → D k K V) :
    LinearIndependent (BDR p) (fun i => (x i).val) ↔ LinearIndependent (k.coeff K) x :=
  ⟨fun h => .of_comp (incl k K V) (h.restrict_scalars' _), linearIndependent_val⟩

variable [Module.Finite ℚ_[p] V]

theorem moduleFinite : Module.Finite (k.coeff K) (D k K V) :=
  let b := Module.Free.chooseBasis (k.coeff K) (D k K V)
  have := (linearIndependent_val b.linearIndependent).finite
  .of_basis b

attribute [local instance] moduleFinite

theorem drFinite : Module.Finite K (DR K V) := moduleFinite (k := .dr)
theorem crisFinite : Module.Finite K.unr (Cris K V) := moduleFinite (k := .cris)
theorem stFinite : Module.Finite K.unr (ST K V) := moduleFinite (k := .st)
theorem padicFinite : Module.Finite ℚ_[p] (D k K V) := .trans (k.coeff K) _

variable (k K V) in
lemma finrank_le : finrank (k.coeff K) (D k K V) ≤ finrank ℚ_[p] V := by
  simpa only [Fintype.card_fin, Periods.finrank_eq] using
    (linearIndependent_val (finBasis (k.coeff K) (D k K V)).linearIndependent).fintype_card_le_finrank

private lemma exists_basis (b : Basis ι (BDR p) (Periods p V))
    (h : ∀ i, b i ∈ space k K V) :
    ∃ a : Basis ι (k.coeff K) (D k K V), ∀ i, (a i).val = b i := by
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  let x i : D k K V := ⟨b i,h i⟩
  have hx : LinearIndependent (k.coeff K) x :=
    (linearIndependent_val_iff x).mp b.linearIndependent
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' x hx ?_, ?_⟩
  · refine hx.fintype_card_le_finrank.antisymm ?_
    rw [← finrank_eq_card_basis b, Periods.finrank_eq]
    exact finrank_le k K V
  · intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Make a basis of D from a basis of the ambient space lying in D.
We don't need admissibility for this lemma. -/
def basisOfPeriods (b : Basis ι (BDR p) (Periods p V))
    (h : ∀ i, b i ∈ space k K V) : Basis ι (k.coeff K) (D k K V) :=
  (exists_basis b h).choose

lemma val_basisOfPeriods (b : Basis ι (BDR p) (Periods p V))
    (h : ∀ i, b i ∈ space k K V) (i : ι) :
    (basisOfPeriods b h i).val = b i :=
  (exists_basis b h).choose_spec i

end D

namespace IsAdm
variable {V : CRep ℚ_[p] (GalAbs K)}
  (h : IsAdm k K V) {ι : Type*} (b : Basis ι (k.coeff K) (D k K V))
include h

attribute [local instance] D.moduleFinite

private lemma span_top :
    ⊤ ≤ Submodule.span (BDR p) (Set.range fun i => (b i).val) := by
  have := h.finite
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  let S := Submodule.span (BDR p) (Set.range fun i => (b i).val)
  have hv (y : D k K V) : y.val ∈ S := by
    rw [← b.sum_repr y, D.val_sum]
    exact S.sum_mem fun i _ => by
      rw [D.val_smul]
      exact S.smul_of_tower_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have hs : D.span k K V ≤ S.restrictScalars ℚ_[p] := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,c,_,rfl⟩
    exact S.smul_mem _ (hv ⟨x,hx⟩)
  intro x _
  exact Periods.induction x (fun _ _ => S.add_mem) (fun _ v => S.smul_mem _ (hs (h.spans v)))

/-- Each basis of periods is a basis over the big field. -/
def comparison : Basis ι (BDR p) (Periods p V) :=
  Basis.mk (D.linearIndependent_val b.linearIndependent) (span_top h b)

lemma comparison_apply (i : ι) : h.comparison b i = (b i).val :=
  Basis.mk_apply ..

omit b in
lemma finrank_D : finrank (k.coeff K) (D k K V) = finrank ℚ_[p] V := by
  have := h.finite
  rw [← Periods.finrank_eq,
      finrank_eq_card_basis (h.comparison (finBasis _ _)), Fintype.card_fin]

lemma comparison_repr (x : D k K V) (i : ι) :
    (h.comparison b).repr x.val i = algebraMap _ _ (b.repr x i) := by
  let f := (((h.comparison b).coord i).restrictScalars (k.coeff K)).comp (D.incl k K V)
  let g := (Algebra.linearMap (k.coeff K) (BDR p)).comp (b.coord i)
  have e : f = g := by
    classical
    apply b.ext
    intro j
    change (h.comparison b).repr (b j).val i = algebraMap _ _ (b.repr (b j) i)
    rw [← h.comparison_apply b]
    simp [Finsupp.single_apply]
  exact LinearMap.congr_fun e x

lemma comparison_repr_mem {x : Periods p V} (hx : x ∈ D.span k K V) (i : ι) :
    (h.comparison b).repr x i ∈ k.ring p := by
  let f := (h.comparison b).coord i
  have hs : D.span k K V ≤ (k.ring p).toSubmodule.comap (f.restrictScalars ℚ_[p]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,c,hc,rfl⟩
    change f (c • y) ∈ k.ring p
    rw [map_smul]
    refine (k.ring p).mul_mem hc ?_
    rw [show f y = _ from h.comparison_repr b ⟨y,hy⟩ i]
    exact k.coeff_mem K _
  exact hs hx

lemma comparison_repr_pure (v : V) (i : ι) :
    (h.comparison b).repr (Periods.pure p V v) i ∈ k.ring p :=
  h.comparison_repr_mem b (h.spans v) i

/-- Criterion to compute the comparison over a module for the period ring.
For example, the period ring itself. -/
lemma comparison_repr_mem_iff (N : AddSubmonoid (BDR p))
    (hm : ∀ x ∈ N, ∀ y ∈ k.ring p, x * y ∈ N)
    (x : Periods p V) :
    (∀ i, (h.comparison b).repr x i ∈ N) ↔ ∀ l, x l ∈ N := by
  have := h.finite
  constructor
  · intro hx l
    have := b.linearIndependent.finite
    let := Fintype.ofFinite ι
    rw [← (h.comparison b).sum_repr x, Periods.sum_apply]
    exact N.sum_mem fun i _ => by
      rw [h.comparison_apply]
      exact hm _ (hx i) _ ((b i).property.2 l)
  · intro hx i
    change ((h.comparison b).coord i) x ∈ N
    refine Periods.induction_on (· ∈ N) x hx ?_ ?_
    · intro a c h1 h2
      rw [map_add]
      exact N.add_mem h1 h2
    · intro c v hc
      rw [map_smul]
      exact hm _ hc _ (h.comparison_repr_pure b v i)

/-- Restricting, a basis remains a basis. -/
def resBasis (L : Base p) (hl : K ≤ L) :
    Basis ι (k.coeff L) (D k L (V.res (K.res L hl))) :=
  have := h.finite
  D.basisOfPeriods (h.comparison b) fun i => by
    rw [comparison_apply]
    exact (D.res k K V L hl (b i)).property

lemma resBasis_apply (L : Base p) (hl : K ≤ L) (i : ι) :
    h.resBasis b L hl i = D.res k K V L hl (b i) := by
  apply D.ext
  have := h.finite
  rw [resBasis, D.val_basisOfPeriods, comparison_apply]
  rfl

/-- Extending to de Rham periods, a basis remains a basis. -/
def drBasis : Basis ι K (DR K V) :=
  have := h.finite
  D.basisOfPeriods (k := .dr) (h.comparison b) fun i => by
    rw [comparison_apply]
    exact (D.toDR k K V (b i)).property

lemma drBasis_apply (i : ι) : h.drBasis b i = D.toDR k K V (b i) := by
  apply D.ext
  have := h.finite
  rw [drBasis, D.val_basisOfPeriods, comparison_apply]
  rfl

end IsAdm

section
variable {V : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] V]
  {ι : Type*}

lemma isAdm_of_basis (b : Basis ι (BDR p) (Periods p V)) (h : ∀ i, b i ∈ D.space k K V)
    (hp : ∀ (v : V) i, b.repr (Periods.pure p V v) i ∈ k.ring p) :
    IsAdm k K V := by
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  refine ⟨inferInstance, fun v => ?_⟩
  rw [← b.sum_repr (Periods.pure p V v)]
  exact Submodule.sum_mem _ (fun i _ => D.smul_mem_span k K V (h i) (hp v i))

lemma isDR_iff_finrank : IsDR K V ↔ finrank K (DR K V) = finrank ℚ_[p] V := by
  refine ⟨fun h => h.finrank_D, fun h => ?_⟩
  have := D.drFinite (K := K) (V := V)
  let b := finBasis K (DR K V)
  have hb := D.linearIndependent_val (k := .dr) (K := K) (V := V) b.linearIndependent
  refine isAdm_of_basis (basisOfLinearIndependentOfCardEqFinrank' _ hb (by
      rw [Fintype.card_fin, h, Periods.finrank_eq])) (fun i => ?_) (fun _ _ => trivial)
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact (b i).property

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
