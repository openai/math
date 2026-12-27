module

public import OAI.NumberTheory.EllipticCurve.TateShafarevich.AllPlaces
public import OAI.NumberTheory.ShaFiniteness.Statement
import all OAI.NumberTheory.ShaFiniteness.Statement
import all OAI.NumberTheory.EllipticCurve.TateShafarevich.AllPlaces
import OAI.NumberTheory.EllipticCurve.TateShafarevich.LocalRestriction

/-! The rational localization kernel in the finiteness proof uses one
embedding per place. The cocycle quotient allows every embedding. -/

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.TateShafarevich

open OAI.NumberTheory.ShaFiniteness Galois Descent
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic (Split)
open WeierstrassCurve.Affine
open scoped Classical

variable {E : WeierstrassCurve ℚ} (a : cocycles E ℚ Qbar)

private lemma restrict_zero {K : Type} [Field K] [CharZero K] (h : Split E a.val K) :
    res E K (embedding K) (mkH a) = 0 := by
  obtain ⟨P, hP⟩ := h (embedding K)
  change (QuotientAddGroup.mk (resZ E K (embedding K) a) : LocalH1 E K) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨P, Subtype.ext (funext fun σ => ?_)⟩
  exact (hP σ (resG K (embedding K) σ) (fun x => (resG_spec K (embedding K) σ x).symm)).symm

private lemma vanishes (h : IsLocallyTrivialCocycle E a.val) : mkH a ∈ Sha E := by
  have h' := local_iff.mp h
  rw [Sha, AddMonoidHom.mem_ker]
  exact Prod.ext (restrict_zero a h'.real) (funext fun p => restrict_zero a (h'.padic p))

private lemma split_of_witness (K : Type) [Field K] [Algebra ℚ K]
    (w : ∀ (j : Qbar →+* AlgebraicClosure K) (r : Gal(AlgebraicClosure K/K) → Gal(Qbar/ℚ)),
      (∀ σ x, j (r σ x) = σ (j x)) → ∃ P : Points E Qbar, ∀ σ,
        a.val (r σ) = act E (r σ) P - P) :
    IsCoboundaryOver E a.val K := by
  intro j
  let := j.toRingHom.toAlgebra
  let r := fun σ : Gal(AlgebraicClosure K/K) => AlgEquiv.restrictNormalHom (F := ℚ) (AlgebraicClosure ℚ) (σ.restrictScalars ℚ)
  have hr (σ x) : j (r σ x) = σ (j x) :=
    (σ.restrictScalars ℚ).restrictNormal_commutes (AlgebraicClosure ℚ) x
  obtain ⟨P, hP⟩ := w j.toRingHom r hr
  let Q : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point := P
  refine ⟨Point.map j Q, fun σ τ h => ?_⟩
  have e : τ = r σ := AlgEquiv.ext fun x => j.injective ((h x).trans (hr σ x).symm)
  subst τ
  have hp : a.val (r σ) = Point.map (r σ).toAlgHom Q - Q := hP σ
  erw [hp, map_sub]
  congr 1
  cases Q
  · rfl
  · exact (Point.some.injEq ..).mpr ⟨hr .., hr ..⟩

private lemma locally_trivial [E.IsElliptic] (ha : mkH a ∈ Sha E) :
    IsLocallyTrivialCocycle E a.val :=
  ⟨a.property.1, a.property.2,
    fun v => split_of_witness a _ (LocalWitness.atInfinity a ha v),
    fun v => split_of_witness a _ (LocalWitness.atFinite a ha v)⟩

variable (E)

private def cocycle (z : {z // IsLocallyTrivialCocycle E z}) : cocycles E ℚ Qbar :=
  ⟨z.val, z.property.1, z.property.2.1⟩

private lemma same (z w : {z // IsLocallyTrivialCocycle E z}) :
    mkH (cocycle E z) = mkH (cocycle E w) ↔
      ∃ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point, ∀ σ,
        z.val σ - w.val σ = Point.map σ.toAlgHom P - P := by
  change (QuotientAddGroup.mk (cocycle E z) : H1 E ℚ Qbar) =
    QuotientAddGroup.mk (cocycle E w) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, fun σ => congrArg (fun f : cocycles E ℚ Qbar => f.val σ) hP.symm⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, Subtype.ext (funext fun σ => (hP σ).symm)⟩

private def localizationMap : LocallyTrivialClasses E → Sha E :=
  Quot.lift (fun z => ⟨mkH (cocycle E z), vanishes _ z.property⟩)
    (fun z w h => Subtype.ext ((same E z w).mpr h))

/-- Identify the quotient by global coboundaries with the localization kernel. -/
public def localizationEquiv [E.IsElliptic] : LocallyTrivialClasses E ≃ Sha E := by
  apply Equiv.ofBijective (localizationMap E)
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | _ z =>
      induction y using Quot.inductionOn with
      | _ w =>
        intro h
        exact Quot.sound ((same E z w).mp (congrArg Subtype.val h))
  · intro x
    obtain ⟨a, ha⟩ := mkH_surjective x.val
    have h : mkH a ∈ Sha E := ha.symm ▸ x.property
    exact ⟨Quot.mk _ ⟨a.val, locally_trivial a h⟩, Subtype.ext ha⟩

end OAI.NumberTheory.EllipticCurve.TateShafarevich
