module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension

/-!
# Small dimension lemmas for curves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land

open BSD.Common Dimension Order

variable {X Y Z : Land} {k : Type} [Field k] [Countable k]

omit [Countable k] in
private theorem frac_trdeg {S K : Type} [CommRing S] [Field K] [Algebra k S]
    [Algebra.FiniteType k S] [IsDomain S]
    [Algebra S K] [IsFractionRing S K] (hd : ringKrullDim S ≤ 1) :
    ∃ _ : Algebra k K, Algebra.trdeg k K ≤ 1 := by
  let := ((algebraMap S K).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S K := .of_algebraMap_eq' rfl
  obtain ⟨d,h,e⟩ := trdeg_dim_exists k S
  refine ⟨inferInstance,?_⟩
  have : Algebra.IsAlgebraic S K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := K)).mpr inferInstance
  rw [trdeg_invariant k S,h]
  rw [e] at hd
  exact_mod_cast hd

omit [Countable k] in
theorem ft_map {S : CommRingCat.{0}} (f : Spec S ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    (spPreimage f).FiniteType :=
  HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) |>.mp
    (show LocallyOfFiniteType (spMap (spPreimage f)) from by rw [spMap_spPreimage]; infer_instance)

theorem function_trdeg {f : X ⟶ spec k} (hf : Ft f) [IsIntegral X.scm]
    (hd : topologicalKrullDim X.scm ≤ 1) :
    ∃ _ : Algebra k X.scm.functionField, Algebra.trdeg k X.scm.functionField ≤ 1 := by
  obtain ⟨U,hU,m,-⟩ := exists_isAffineOpen_mem_and_subset
    (x := genericPoint X.scm) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨_,m⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X.scm U hU
  let := (spPreimage (hU.fromSpec ≫ f.scm)).toAlgebra
  have : Algebra.FiniteType k Γ(X.scm,U) := ft_map (hU.fromSpec ≫ f.scm)
  exact frac_trdeg ((Dimension.spec _).ge.trans ((le_lqf hU.fromSpec).trans hd))


theorem closed_iff {A : Scheme.{0}} (x : A) :
    IsClosed ({x} : Set A) ↔ height x = 0 := by
  rw [height_eq_zero]
  constructor
  · intro h y e
    have : y = x := h.closure_subset (specializes_iff_mem_closure.mp e)
    exact this ▸ le_rfl
  · intro h
    refine isClosed_of_closure_subset (fun y hy => ?_)
    have e := specializes_iff_mem_closure.mpr hy
    exact (e.antisymm (h e)).eq.symm

theorem zero_dim {A : Scheme.{0}} :
    topologicalKrullDim A ≤ 0 ↔ ∀ x : A, IsClosed ({x} : Set A) := by
  simp [Dimension.points,krullDim_eq_iSup_height,closed_iff]

theorem generic_of_nonclosed {A : Scheme.{0}} [IrreducibleSpace A]
    (hd : topologicalKrullDim A ≤ 1)
    {x : A} (h : ¬ IsClosed ({x} : Set A)) :
    x = genericPoint A := by
  by_contra ne
  apply h
  have l := height_add_one_le (Dimension.lt (genericPoint_specializes _) ne)
  have r : height x + 1 ≤ 0 + 1 :=
    l.trans (WithBot.coe_le_coe.mp (by
      rw [zero_add,WithBot.coe_one]
      exact (height_le_krullDim _).trans ((Dimension.points _).ge.trans hd)))
  exact (closed_iff x).mpr (nonpos_iff_eq_zero.mp
    ((ENat.add_le_add_iff_right (by simp)).mp r))


theorem finite_of_closed {f : X ⟶ spec k} (hf : Ft f)
    (h : ∀ x : X.scm, IsClosed ({x} : Set X.scm)) : FinMap f := by
  -- As for Common.Sch.dim_zero_iff
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero (zero_dim.mpr h)
  have : IsLocallyArtinian (spec k).scm :=
    inferInstanceAs (IsLocallyArtinian (Spec (.of k)))
  have : LocallyQuasiFinite f.scm :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      (fun _ => isDiscrete_iff_discreteTopology.mpr inferInstance)
  exact IsFinite.of_locallyQuasiFinite _

theorem closed_finite {f : X ⟶ Y} (hf : FinMap f) (x : X.scm) :
    IsClosed ({f.scm x} : Set Y.scm) ↔ IsClosed ({x} : Set X.scm) := by
  rw [closed_iff,closed_iff,height_finite f.scm]


theorem in_open [Nonempty X.scm] [IrreducibleSpace Y.scm]
    {j : X ⟶ Y} (hj : Op j)
    (hd : topologicalKrullDim Y.scm ≤ 1)
    (y : Y.Pt) (h : ¬ IsClosed ({y.top} : Set Y.scm)) :
    y ∈ Set.range j := by
  rw [hj.et.ft.mem_range, generic_of_nonclosed hd h]
  exact (genericPoint_specializes _).mem_open j.scm.isOpenEmbedding.isOpen_range
    ⟨Classical.ofNonempty,rfl⟩

theorem complement_finite [Nonempty X.scm] [IrreducibleSpace Y.scm]
    {f : Y ⟶ spec k} (hf : Ft f)
    (hd : topologicalKrullDim Y.scm ≤ 1)
    {j : X ⟶ Y} (hj : Op j)
    {i : Z ⟶ Y} (hi : Cl i)
    (disj : Disjoint (Set.range i) (Set.range j)) :
    FinMap (i ≫ f) := by
  apply finite_of_closed (hi.finMap.ft.comp hf)
  intro x
  obtain ⟨z,rfl⟩ := Z.top_surjective x
  rw [← closed_finite hi.finMap, ← apply_top]
  by_contra h
  exact Set.disjoint_left.mp disj ⟨_,rfl⟩ (in_open hj hd _ h)


/-- Geometry of the compact curve for the scalar trace computation. -/
structure Good (g : X ⟶ spec k) : Prop where
  proper : Proper g
  curve : SmoothOfRelativeDimension 1 g.scm
  finite : ∃ (P : Land) (f : X ⟶ P) (a : P ⟶ spec k),
    FinMap f ∧ IsP a ∧ f ≫ a = g

/-- Bijection on geometric points above non-closed points. -/
def ThinIso (f : X ⟶ Y) : Prop :=
  ∀ y : Y.Pt, ¬ IsClosed ({y.top} : Set Y.scm) → ∃! x, f x = y

variable {f : X ⟶ spec k}

private theorem facts (h : IsP f) :
    IsIntegral X.scm ∧ topologicalKrullDim X.scm = 1 := by
  obtain ⟨z,hz⟩ := h
  have := hz.zoom_iso
  let e : X.scm ≅ (PS k Bool).scheme.left := (Over.forget _).mapIso
    (Sch.modelMapIso f.viewModel (PS k Bool).model (asIso (f.zoom z)))
  have := PS.integral Bool k
  refine ⟨IsIntegral.of_isIso e.inv, (eq_finite e.hom).trans ?_⟩
  let I := {i : Bool // i ≠ false}
  have : Nontrivial (PS.aff k false).S :=
    inferInstanceAs (Nontrivial (MvPolynomial I k))
  rw [(PS k Bool).dim_eq_trdeg.1, ← (PS.aff k false).dim]
  change ringKrullDim (MvPolynomial I k) = 1
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, Dimension.field,
    zero_add, ENat.card_eq_coe_fintype_card, show Fintype.card I = 1 by decide,
    Nat.cast_one, WithBot.coe_one]

theorem ruler_integral (h : IsP f) : IsIntegral X.scm :=
  (facts h).1

theorem ruler_dim (h : IsP f) : topologicalKrullDim X.scm = 1 :=
  (facts h).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge
