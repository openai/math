module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Primary
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.RegAPI
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Moving a Mordell-Weil basis into deep level

Elementary lattice bookkeeping: the kernel of localization X→Q is
identified with an input torsionfree group B. Choose bases modulo torsion.
We compare height determinant in a suitable basis of B with the
regulator. The valuation correction is the index-length
len(image in Q) − len(torsion). If Q has mild ℓ-exponent so does
the index-length, even when Q itself is enormous.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function Module
open AddCommGroup (primaryComponent)

variable {X Y B Q : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup B] [AddCommGroup Q] {ℓ c r : ℕ}

abbrev tor (X : Type*) [AddCommGroup X] := Submodule.torsion ℤ X

lemma len_layer_tor [Fact ℓ.Prime] [Module.Finite ℤ X]
    (hc : len ℓ (tor X) ≤ c) : Finite (layer ℓ c X) ∧ len ℓ (layer ℓ c X) = len ℓ (tor X) := by
  have : Finite (tor X) := finite_torsion X
  let f := (tor X).toAddSubgroup.subtype
  have h (x : primaryComponent (tor X) ℓ) : f x ∈ layer ℓ c X := by
    rw [mem_layer, ← map_nsmul, kill_len hc x.property, map_zero]
  rw [← len_primary (X := (tor X))]
  suffices hh : Bijective (fun x : primaryComponent (tor X) ℓ => (⟨f x,h x⟩ : layer ℓ c X)) from
    ⟨Finite.of_surjective _ hh.2,(len_bijective _ hh).symm⟩
  constructor
  · intro x y e
    injection e with e
    exact Subtype.ext (Subtype.ext e)
  · rintro ⟨x,hx⟩
    rw [mem_layer] at hx
    have hx' : x ∈ tor X := by
      refine ⟨⟨(ℓ^c : ℕ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast pow_ne_zero c (Fact.out : ℓ.Prime).ne_zero)⟩, ?_⟩
      exact (natCast_zsmul x _).trans hx
    exact ⟨⟨⟨x,hx'⟩, c,Subtype.ext hx⟩,rfl⟩

private lemma bound_quot [Fact ℓ.Prime] [Free ℤ X] [Module.Finite ℤ X] [Finite Y]
    (f : X →+ Y) (hf : Surjective f)
    (hy : ∀ y ∈ primaryComponent Y ℓ, ℓ^c • y = 0) :
    len ℓ Y ≤ c * (finrank ℤ X : ℤ) := by
  let J := nsmulAddMonoidHom (α := Y) (ℓ^c)
  have ker : J.ker = primaryComponent Y ℓ :=
    le_antisymm layer_le_primary (fun y => hy y)
  have : len ℓ Y = len ℓ (Y ⧸ J.range) := by
    have t := len_ker_add_range ℓ J
    rw [ker,len_primary] at t
    have := len_subgroup ℓ J.range
    omega
  rw [this]
  let I := (nsmulAddMonoidHom (α := X) (ℓ^c)).range
  let g := QuotientAddGroup.map I J.range f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_nsmul f (ℓ^c) x).symm⟩)
  have hg : Surjective g := by
    rintro ⟨y⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨QuotientAddGroup.mk x,rfl⟩
  have card : Nat.card (X ⧸ I) = ℓ^(c * finrank ℤ X) :=
    (AddSubgroup.index_range_nsmul X (ℓ^c)).trans (pow_mul _ _ _).symm
  have : Finite (X ⧸ I) := Nat.finite_of_card_ne_zero
    (card ▸ pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  refine (len_le_surj ℓ hg).trans ?_
  simp [len, card]

lemma lift_hom {Z : Type*} [AddCommGroup Z]
    (f : X →+ Y) (hf : Surjective f) (g : X →+ Z) (h : f.ker ≤ g.ker) :
    ∃ a : Y →+ Z, ∀ x, a (f x) = g x := by
  obtain ⟨a,e⟩ := (f.liftOfSurjective hf).symm.surjective ⟨g,h⟩
  exact ⟨a, DFunLike.congr_fun (congrArg Subtype.val e)⟩

private abbrev down (i : B →+ X) : B →ₗ[ℤ] ModTor X :=
  (modTor X).comp i.toIntLinearMap

private lemma down_inj [IsTorsionFree ℤ B] (i : B →+ X) (hi : Injective i) :
    Injective (down i) := by
  refine (injective_iff_map_eq_zero _).mpr (fun x h => ?_)
  obtain ⟨⟨a,ha⟩,e⟩ := (Submodule.Quotient.mk_eq_zero (tor X)).mp h
  apply smul_right_injective _ (nonZeroDivisors.ne_zero ha)
  change a • x = a • 0
  exact hi (by rw [map_zsmul,smul_zero,map_zero]; exact e)

private lemma down_card [Fact ℓ.Prime] [Module.Finite ℤ (ModTor X)] [IsTorsionFree ℤ B] [Finite Q]
    [Free ℤ (ModTor X)]
    (i : B →+ X) (f : X →+ Q) (hi : Injective i) (he : Exact i f)
    (hq : ∀ y ∈ primaryComponent Q ℓ, ℓ^c • y = 0) :
    let Z := ModTor X ⧸ LinearMap.range (down i)
    Finite Z ∧ len ℓ Z = len ℓ f.range - len ℓ (tor X) ∧
      len ℓ Z ≤ c * (finrank ℤ X : ℤ) := by
  intro Z
  let r := LinearMap.range (down i)
  let loc := f.rangeRestrict
  have hl : Surjective loc := f.rangeRestrict_surjective
  let m := modTor X
  obtain ⟨a,ha⟩ := lift_hom loc hl ((r.mkQ).comp m).toAddMonoidHom (by
    intro x h
    obtain ⟨b,rfl⟩ := (he x).mp (congrArg Subtype.val (show loc x = 0 from h))
    exact (Submodule.Quotient.mk_eq_zero r).mpr ⟨b,rfl⟩)
  change f.range →+ Z at a
  change ∀ x, a (loc x) = r.mkQ (m x) at ha
  have hs : Surjective a := by
    intro z
    obtain ⟨x,rfl⟩ := (r.mkQ_surjective.comp (tor X).mkQ_surjective) z
    exact ⟨_,ha x⟩
  have : Finite Z := Finite.of_surjective _ hs
  refine ⟨this,?_,?_⟩
  · let j := loc.comp (tor X).subtype.toAddMonoidHom
    have hj : Injective j := by
      refine (injective_iff_map_eq_zero _).mpr ?_
      rintro ⟨x,hx⟩ h
      obtain ⟨b,rfl⟩ := (he x).mp (congrArg (fun z : f.range => z.val) h)
      have : b = 0 := down_inj i hi (by rw [map_zero]; exact (Submodule.Quotient.mk_eq_zero _).mpr hx)
      exact Subtype.ext (this ▸ map_zero i)
    rw [len_short ℓ hj _ hs]
    · omega
    · intro y
      constructor
      · obtain ⟨x,rfl⟩ := hl y
        rw [ha]
        intro h
        obtain ⟨b,e⟩ := (Submodule.Quotient.mk_eq_zero r).mp h
        have hz : x - i b ∈ tor X := (Submodule.Quotient.mk_eq_zero _).mp (by
          change m (x - i b) = _
          rw [map_sub]
          exact sub_eq_zero.mpr e.symm)
        refine ⟨⟨_,hz⟩, Subtype.ext ?_⟩
        exact show f (x - i b) = f x from by rw [map_sub,(he _).mpr ⟨b,rfl⟩, sub_zero]
      · rintro ⟨⟨x,hx⟩,rfl⟩
        change a (loc x) = _
        rw [ha,show m x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  · have hz (z) (h : z ∈ primaryComponent Z ℓ) : ℓ^c • z = 0 := by
      obtain ⟨y,rfl⟩ := hs z
      obtain ⟨t,ht,e⟩ := primary_lift a y h
      rw [← e, ← map_nsmul,
        show ℓ^c • t = 0 from Subtype.ext (hq _ (primary_map f.range.subtype ht)), map_zero]
    exact (bound_quot r.mkQ.toAddMonoidHom r.mkQ_surjective hz).trans_eq
      (congrArg (fun k : ℕ => c * (k : ℤ)) (finrank_quotient_eq_of_le_torsion le_rfl))

private lemma fullBasis
    (b : Basis (Fin r) ℤ X) (S : Submodule ℤ X) [Finite (X ⧸ S)] :
    Nonempty (Basis (Fin r) ℤ S) := by
  let := Free.of_basis b
  let := Module.Finite.of_basis b
  have : S.toAddSubgroup.FiniteIndex := ⟨show Nat.card (X ⧸ S) ≠ 0 from Nat.card_pos.ne'⟩
  have hr : finrank ℤ S = r :=
    (S.toAddSubgroup.finrank_eq_of_finiteIndex).trans
      ((finrank_eq_card_basis b).trans (Fintype.card_fin r))
  exact ⟨finBasisOfFinrankEq _ _ hr⟩

def rawDet (h : X →+ Y →+ ℚ) (x : Fin r → X) (y : Fin r → Y) : ℚ :=
  (Matrix.of (fun i j => h (x i) (y j))).det

lemma val_abs (p : ℕ) (q : ℚ) : padicValRat p |q| = padicValRat p q := by
  rcases abs_choice q with h|h
  · rw [h]
  · rw [h,padicValRat.neg]

theorem deep_basis [Fact ℓ.Prime] [IsTorsionFree ℤ B] [Finite Q]
    (h : X →+ Y →+ ℚ) (x : Fin r → X) (y : Fin r → Y)
    (hx : BasisMod x) (hd : rawDet h x y ≠ 0)
    (i : B →+ X) (f : X →+ Q) (hi : Injective i) (he : Exact i f)
    (hq : ∀ z ∈ primaryComponent Q ℓ, ℓ^c • z = 0) :
    len ℓ f.range - len ℓ (tor X) ≤ c * (r : ℤ) ∧
    ∃ b : Basis (Fin r) ℤ B, rawDet h (i ∘ b) y ≠ 0 ∧
      padicValRat ℓ (rawDet h (i ∘ b) y) =
      padicValRat ℓ (rawDet h x y) + (len ℓ f.range - len ℓ (tor X)) := by
  have rr := hx.finrank.trans (Fintype.card_fin _)
  let β := hx.basis
  have := Free.of_basis β
  have := Module.Finite.of_basis β
  obtain ⟨fin,card,le⟩ := down_card i f hi he hq
  rw [rr] at le
  refine ⟨card ▸ le, ?_⟩
  let S := LinearMap.range (down i)
  obtain ⟨b⟩ := fullBasis β S
  let e := LinearEquiv.ofInjective _ (down_inj i hi)
  refine ⟨b.map e.symm, ?_⟩
  have change_det (x' : Fin r → X) : rawDet h x' y =
      rawDet h x y * (β.det (modTor X ∘ x') : ℚ) :=
    (hx.det_change h x' y).trans (mul_comm _ _)
  rw [change_det]
  have eq : modTor X ∘ i ∘ (b.map e.symm) = Subtype.val ∘ b := by
    funext j
    rw [Function.comp_apply, Function.comp_apply, Basis.map_apply]
    exact congrArg (fun x : S => x.val) (e.apply_symm_apply _)
  rw [eq]
  have vol : |(β.det (Subtype.val ∘ b) : ℚ)| = Nat.card (ModTor X ⧸ S) := by
    rw [← Submodule.natAbs_det_basis_change β S b, Nat.cast_natAbs, Int.cast_abs]
  have nz : (β.det (Subtype.val ∘ b) : ℚ) ≠ 0 :=
    abs_ne_zero.mp (vol.symm ▸ Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨mul_ne_zero hd nz, ?_⟩
  rw [padicValRat.mul hd nz, ← card, len_eq, ← vol, val_abs]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
