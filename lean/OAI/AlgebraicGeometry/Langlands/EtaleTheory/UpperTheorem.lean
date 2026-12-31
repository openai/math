module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.UpperWeights.UpperStatement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Inputs
public import OAI.NumberTheory.Langlands.AG.ChowLemma
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Cube
import OAI.NumberTheory.Langlands.AG.Finite

/-! Upper weights for proper fibres, actual étale cohomology. -/

set_option autoImplicit false

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Opposite Upper


private lemma shift {ℓ : ℕ} {X P : Spc} {u v : P ⟶ X} (e : u = v) (i) :
    ((Adic.unit ℓ etale X).move e).H i = ((Adic.unit ℓ etale P).H i).id := by
  subst v
  exact Adic.id_H ..

private lemma aux [Inputs] [ChowLemma] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {n} (hn : 0 < n)
    {X Y P : Spc} [NoetherianScheme Y] (aff : IsAffine Y)
    (inv : InvertibleOn Y ℓ) {f : X ⟶ Y} (hf : Proper f) {y : spec Ω ⟶ Y}
    (hy : GFFixed p n y) {a : P ⟶ X} {b : P ⟶ spec Ω} (sq : IsPullback a b f y)
    (g : P ⟶ P) (ha : g ≫ a = a) (hb : g ≫ b = b ≫ spGF Ω p n) (i : ℕ) :
    FiniteDimensional ℚ_[ℓ] ((Adic.unit ℓ etale P).H i).Q ∧
    ∀ z ∈ Upper.spectrum ι ((Adic.unit ℓ etale P).pullH g i).Q,
      ‖z‖ ≤ ((p:ℝ)^n)^((i:ℝ)/2) := by
  let A := Adic.unit ℓ etale X
  let t := A.fiberTo f (geoPt y) a b sq.w i
  let e := LinearEquiv.ofBijective t.Q ((ProperBC.adic hf inv A).to _ _ _ sq i).Q
  have := ((Adic.good_unit ..).image hf inv i).Q (geoPt y)

  have : FiniteDimensional ℚ_[ℓ] ((Adic.unit ℓ etale P).H i).Q :=
    Module.Finite.equiv e
  have c : color ι (A.image f i) hy =
      Upper.spectrum ι ((Adic.unit ℓ etale P).pullH g i).Q := by
    refine spectrum_congr ι e ?_
    have h := A.fiberTo_pass f hy.step a b sq.w a b sq.w g ha hb i
    intro x
    change t.Q _ = _
    rw [← LinearMap.comp_apply, ← Tower.Hom.comp_Q, Adic.gf,h]
    erw [shift,Tower.Hom.comp_Q,Tower.id_Q,Tower.Hom.comp_Q]
    rfl
  refine ⟨inferInstance, ?_⟩
  rw [← c, show (i:ℝ)/2 = 1/2 * i by ring, Real.rpow_mul_natCast (by positivity),
    ← Real.sqrt_eq_rpow]
  exact proper_bound inv aff hf i n hn y hy

public theorem upperWeights [Inputs] [ChowLemma] : @UpperWeights etaleCohomology := by
  let := etaleCohomology
  constructor
  intro Ω _ _ ℓ _ nz ι p _ _ n hn X Y P _ f hf y hy a b sq g ha hb i
  obtain ⟨j,rfl⟩ := hy.descend
  let x := sp (GFSubfield Ω p n).subtype
  have s := pb.isPullback f j
  let c := s.lift a (b ≫ x) (sq.w.trans (Category.assoc b x j).symm)
  have l : c ≫ pb.fst f j = a := s.lift_fst ..
  have r : c ≫ pb.snd f j = b ≫ x := s.lift_snd ..
  have q := IsPullback.of_right (by rw [l]; exact sq) r s
  have h : GFFixed p n x := gfFixed_subfield ..
  have m : g ≫ c = c := s.hom_ext
    (by rw [Category.assoc,l,ha])
    (by rw [Category.assoc,r,← Category.assoc,hb,Category.assoc,h])
  apply aux ι hn (IsAffine.spec _) _ (hf.base s) h q g m hb i
  apply InvertibleOn.spec_iff.mpr
  refine isUnit_iff_ne_zero.mpr (fun e => nz.out ?_)
  rw [← map_natCast (GFSubfield Ω p n).subtype,e,map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
