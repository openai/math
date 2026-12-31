module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.NumberTheory.Langlands.ResidueGal
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.DimensionExtension

/-! # All good places: specialization over a local field -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open NumberTheory.Langlands

open AG _root_.CategoryTheory IsLocalRing Space

/-- ℓ-adic cohomology of generic and special fibers of a smooth proper family
(pure-dimensional generic fiber), matching endomorphisms and Galois action.

Used for consequences of P8 Hasse results (good places). The instance
will be supplied for `etaleCohomology`, not a user assumption. -/
class Comparison [Cohomology] [FiniteDimensionality] : Prop where
  specialize {K : Type} [NontriviallyNormedField K] [LocalFld K]
      [IsUltrametricDist K] [CharZero K]
      {X : Var (integers K)} {Y : Var K} {Z : Var (resField K)}
      (y : X.BaseOver (algebraMap _ _) Y) (z : X.BaseOver (residue _) Z)
      {d} (hd : PureDim Y.obj.left d)
      (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : resField (AlgClosure K))] (i : ℕ) :
    ∃ e : Y.bar ℓ i (AlgClosure K) ≃ₗ[QpBar ℓ] Z.bar ℓ i (resField (AlgClosure K)),
      (∀ σ, Matches e ((Y.bar ..).ρ σ) ((Z.bar ..).ρ (residueGal _ _ σ))) ∧
      (∀ g, Matches e (Y.barMap _ _ _ (y.lift g)) (Z.barMap _ _ _ (z.lift g)))

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {X : Var (integers K)} {Y : Var K} {Z : Var (resField K)}
variable (y : X.BaseOver (algebraMap _ _) Y) (z : X.BaseOver (residue _) Z)

include y in
lemma family_dim {d} (hd : PureDim Y.obj.left d) : FibersPureDim X.obj.hom d := by
  apply X.smooth.fibersPureDim_of_dense (sp (algebraMap _ K))
  · unfold DenseRange sp
    rw [range_ptMap_Spec_map]
    refine Dense.preimage ?_ (ptSpec _).isOpenMap
    refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (algebraMap (integers K) K)).mpr ?_
    intro x hx
    rw [show x = 0 from Subtype.ext hx]
    exact Ideal.zero_mem _
  · have hy := (fibersPureDim_spec_iff Y.smooth.locallyFiniteExpansion
      (Field.toIsField K) d).mpr hd
    obtain ⟨c, -⟩ := y.factor (u := RingHom.id K) (X.changeOver (algebraMap _ K)) rfl
    exact hy.base c.sq

include y z in
lemma special_dim {d} (hd : PureDim Y.obj.left d) : PureDim Z.obj.left d :=
  (fibersPureDim_spec_iff Z.smooth.locallyFiniteExpansion
    (Field.toIsField (resField K)) d).mp ((family_dim y hd).base z.sq)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
