module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.VIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Tate

/-!
# The Hodge model of frame weights

Lemmas on adapted bases, and the ingredients implementing `WeightsOps`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module CategoryTheory

variable {p : Nat.Primes}

namespace Common.Hodge

variable {K : Base p} {V : CRep ℚ_[p] (GalAbs K)} {lo hi : ℤ}

namespace DR.Adapted

variable {ι : Type*} {b : Basis ι K (DR K V)} {w : ι → ℤ}
  (h : DR.Adapted b w)
include h

lemma basis_mem_fil (i : ι) : b i ∈ DR.fil K V (-w i) := by
  classical
  rw [h]
  intro j hj
  have ne : i ≠ j := fun e => by rw [e] at hj; exact lt_irrefl _ hj
  rw [Basis.repr_self, Finsupp.single_eq_of_ne ne.symm]

lemma weights_iff :
    Weights K V lo hi ↔ ∀ i, lo ≤ w i ∧ w i ≤ hi := by
  classical
  constructor
  · rintro ⟨up, down⟩ i
    constructor
    · by_contra! hh
      have z : b i ∈ DR.fil K V (1-lo) :=
        DR.fil_anti _ _ (by omega : 1-lo ≤ -w i) (h.basis_mem_fil i)
      rw [down, Submodule.mem_bot] at z
      exact b.ne_zero i z
    · by_contra! hh
      have z : b i ∈ DR.fil K V (-hi) := by rw [up]; trivial
      simpa using (h hi (b i)).mp z i hh
  intro H
  constructor
  · refine top_unique fun x _ => (h hi x).mpr fun i hi => ?_
    exact ((H i).2.not_gt hi).elim
  · refine bot_unique fun x hx => ?_
    rw [Submodule.mem_bot]
    apply b.repr.injective
    rw [← neg_sub, h] at hx
    rw [map_zero]
    exact Finsupp.ext fun i => hx i (lt_of_lt_of_le (by omega) (H i).1)

lemma totalWeight_bounds [Fintype ι] (hw : Weights K V lo hi) :
    Fintype.card ι * lo ≤ totalWeight K V ∧ totalWeight K V ≤ Fintype.card ι * hi := by
  rw [h.totalWeight_eq]
  have H := h.weights_iff.mp hw
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (H i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (H i).2)

end DR.Adapted

lemma Weights.widen (h : Weights K V lo hi) {lo' hi' : ℤ}
    (l : lo' ≤ lo) (u : hi ≤ hi') : Weights K V lo' hi' :=
  ⟨top_unique (h.1 ▸ DR.fil_anti K V (neg_le_neg u)),
    bot_unique (h.2 ▸ DR.fil_anti K V (sub_le_sub_left l _))⟩

lemma exists_weights (K : Base p) (V : CRep ℚ_[p] (GalAbs K))
    [Module.Finite ℚ_[p] V] : ∃ lo hi, Weights K V lo hi := by
  obtain ⟨b, w, h⟩ := DR.exists_adapted (K := K) (V := V) (Fintype.card_fin _).symm
  obtain ⟨lo, hlo⟩ := (Set.finite_range w).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range w).bddAbove
  exact ⟨lo, hi, h.weights_iff.mpr fun i => ⟨hlo (Set.mem_range_self i), hhi (Set.mem_range_self i)⟩⟩

end Common.Hodge

namespace P4.MatRep

open Common Hodge
open scoped Matrix ModuleTop

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ} {lo hi : ℤ}

lemma IsDR.potential (h : X.IsDR) : IsPotST (base p) X.V :=
  (isDR_iff X).mp h

lemma IsDR.adm (h : X.IsDR) : Hodge.IsDR (base p) X.V :=
  h.potential.isDR

lemma IsCris.adm (h : X.IsCris) : Hodge.IsCris (base p) X.V :=
  (isCris_iff X).mp h

lemma DRWeights.weights (h : X.DRWeights lo hi) : Weights (base p) X.V lo hi :=
  ((drWeights_iff X _ _).mp h).2

lemma finrank_V (X : LocalRep p ι) : finrank ℚ_[p] X.V = Fintype.card ι :=
  Module.finrank_fintype_fun_eq_card ℚ_[p]

lemma IsDR.exists_adapted (h : X.IsDR) :
    ∃ (b : Basis ι ℚ_[p] (DR (base p) X.V)) (w : ι → ℤ), DR.Adapted (K := base p) (V := X.V) b w :=
  DR.exists_adapted (h.adm.finrank_eq.trans (finrank_V X))

lemma IsDR.weight_bounds (h : X.IsDR) (hw : Weights (base p) X.V lo hi) :
    Fintype.card ι * lo ≤ X.totalWeight ∧ X.totalWeight ≤ Fintype.card ι * hi := by
  obtain ⟨_, _, hb⟩ := h.exists_adapted
  rw [totalWeight_eq]
  exact hb.totalWeight_bounds hw

lemma IsCris.exists_basis (h : X.IsCris) :
    Nonempty (Basis ι ℚ_[p] (Cris (base p) X.V)) :=
  ⟨(finBasisOfFinrankEq _ _ (h.adm.finrank_eq.trans (finrank_V X))).reindex
    (Fintype.equivFin ι).symm⟩

/-! ## Artin and Tate -/

lemma finite_range_rho (h : (Set.range X.act).Finite) :
    (Set.range X.V.ρ).Finite :=
  (h.image (fun M => (M.map (algebraMap _ ℚ_[p])).mulVecLin)).subset (by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, Set.mem_range_self g, rfl⟩)

lemma artinWeights (h : (Set.range X.act).Finite) : X.DRWeights 0 0 := by
  rw [drWeights_iff, isDR_iff]
  exact artin_isPotST_weights (finite_range_rho h)

lemma artinCris (h : (Set.range X.act).Finite) (hu : ∀ g ∈ localInertia ℚ_[p], X.act g = 1) :
    X.IsCris := by
  rw [isCris_iff]
  apply artin_isCris (finite_range_rho h)
  intro g hg
  apply LinearMap.ext
  intro x
  change (X.act g).map (algebraMap _ ℚ_[p]) *ᵥ x = x
  rw [hu g hg, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

variable (p ι) in
lemma trivFacts :
    (triv ℤ_[p] (Gp p) ι).IsCris ∧ (triv ℤ_[p] (Gp p) ι).DRWeights 0 0 := by
  have h : (Set.range (triv ℤ_[p] (Gp p) ι).act).Finite := Set.finite_range_const
  exact ⟨artinCris h (fun _ _ => rfl), artinWeights h⟩

variable (p ι) in
lemma tateFacts :
    Hodge.IsCris (base p) (tate p ι).V ∧ Weights (base p) (tate p ι).V 1 1 := by
  apply tate_isCris_weights
  intro g
  apply LinearMap.ext
  intro x
  let χ := algebraMap _ ℚ_[p] (cyc ℚ_[p] p g).val
  change ((tate p ι).act g).map (algebraMap _ ℚ_[p]) *ᵥ x = χ • x
  rw [tate_act]
  have e : ((cyc ℚ_[p] p g).val • (1 : Matrix ι ι ℤ_[p])).map (algebraMap _ ℚ_[p]) =
      χ • 1 := by
    ext i j
    by_cases h : i = j <;> simp [χ, h]
  rw [e, Matrix.smul_mulVec, Matrix.one_mulVec]

/-! ## Two more comparison isomorphisms -/

section General
variable {R G : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Group G] [TopologicalSpace G] (X : MatRep R G ι) (Y : MatRep R G κ)

def submatrixIso (e : κ ≃ ι) (h : ∀ g, Y.act g = (X.act g).submatrix e e) :
    X.toCRep ≅ Y.toCRep :=
  CRep.isoOfRepEquiv <| .ofLinearEquiv (LinearEquiv.funCongrLeft R R e) (fun g x => by
    change (X.act g *ᵥ x) ∘ e = Y.act g *ᵥ (x ∘ e)
    rw [h, Matrix.submatrix_mulVec_equiv]
    have t : (x ∘ e) ∘ e.symm = x := funext fun _ => congrArg x (e.apply_symm_apply _)
    rw [t])

def sumIso : X.toCRep.prod Y.toCRep ≅ (X.sum Y).toCRep :=
  CRep.isoOfRepEquiv <| .ofLinearEquiv
    (LinearEquiv.sumPiEquivProdPi R ι κ (fun _ => R)).symm (fun g x => by
      change Sum.elim (X.act g *ᵥ x.1) (Y.act g *ᵥ x.2) =
        (X.sum Y).act g *ᵥ Sum.elim x.1 x.2
      rw [sum_act, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add]; rfl)

end General

variable (X Y)

def VSumIso : X.V.prod Y.V ≅ (X.sum Y).V :=
  X.rational.sumIso Y.rational ≪≫ isoOfEq (X.rational_sum Y).symm

lemma VSumIso_hom (x : ι → ℚ_[p]) (y : κ → ℚ_[p]) :
    (X.VSumIso Y).hom (x, y) = Sum.elim x y := rfl

def VTwistIso : X.V.tensor (tate p Unit).V ≅ X.tateTwist.V :=
  X.VTensorIso (tate p Unit) ≪≫
    submatrixIso (X.tensor (tate p Unit)).rational X.tateTwist.rational
      (Equiv.prodPUnit ι).symm (fun g => by
        rw [rational_act, rational_act, tensor_act, tate_act, tateTwist_act]
        ext i j
        rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.map_apply]
        apply congrArg (algebraMap _ ℚ_[p])
        change _ * X.act g i j = X.act g i j * (_ * (1 : Matrix Unit Unit ℤ_[p]) () ())
        rw [Matrix.one_apply_eq, mul_one, mul_comm])

open scoped TensorProduct in
lemma VTwistIso_hom (x : ι → ℚ_[p]) (y : Unit → ℚ_[p]) (i : ι) :
    X.VTwistIso.hom (x ⊗ₜ[ℚ_[p]] y) i = x i * y () := rfl

variable {X Y}

/-- Transport all four predicates/numbers through a rational isomorphism. -/
lemma isoFacts (e : X.V ≅ Y.V) :
    (X.IsDR → Y.IsDR) ∧
    (X.IsCris → Y.IsCris) ∧
    (∀ {lo hi}, X.DRWeights lo hi → Y.DRWeights lo hi) ∧
    (X.IsDR → X.totalWeight = Y.totalWeight) := by
  simp only [isDR_iff, isCris_iff, drWeights_iff, totalWeight_eq]
  exact ⟨fun h => h.iso e, fun h => h.iso e,
    fun h => ⟨h.1.iso e, h.2.iso e⟩, fun _ => totalWeight_iso e⟩

/-- Bounds exist for every de Rham representation. -/
lemma someWeights (h : X.IsDR) : ∃ lo hi, X.DRWeights lo hi := by
  obtain ⟨lo, hi, w⟩ := exists_weights (base p) X.V
  exact ⟨lo, hi, (drWeights_iff ..).mpr ⟨h, w⟩⟩

end P4.MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
