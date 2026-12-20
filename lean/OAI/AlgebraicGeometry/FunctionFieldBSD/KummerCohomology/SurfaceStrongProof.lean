module
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import all OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.HOneProof

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SurfaceStrong
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Birational
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.RationalBound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Purity
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SurfaceDecomposition
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Components
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry

/-!
# Exclusion implies strong Tate for surfaces

Reduction to irreducible components; replace the surface by the
birational surface provided by Exclusion. Its Brauer Tate eigenvectors
lift by surface decomposition to rational cohomological eigenvectors
restricting trivially on curves. But by RationalBound these must have
zero image.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces Filter SurfaceTate


variable {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
  {p : ℕ} [Fact p.Prime] [CharP k p]
  {ℓ : ℕ} [Fact ℓ.Prime]

variable [Purity] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness]

lemma high_surj (p : ℕ) [Fact p.Prime] [CharP k p]
    (C : SchFT k) [Smooth C.π] [IsProjective C.π] (hℓ : (ℓ : k) ≠ 0) :
    ∀ᶠ n in highly, Function.Surjective (fun x =>
      Et.pullQ ℓ 1 (highFrob p C n).hom x - p^n • x) := by
  have := (OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.smooth C.π hℓ).finiteQ 1
  filter_upwards [highly_pos, highFrob_isFrob p C] with n hn hf
  let g := Et.pullQ ℓ 1 (highFrob p C n).hom - p^n • LinearMap.id
  change Function.Surjective g
  refine g.injective_iff_surjective.mp ((injective_iff_map_eq_zero _).mpr fun x e => ?_)
  by_contra ne
  have lt := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hn.ne'
  apply one_decl (K := ℚ_[ℓ]) lt (.inr rfl)
  refine (Purity.pure k p hℓ).eigen ⟨inferInstance,inferInstance⟩ hn hf
    (Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_,ne⟩)
  rw [Module.End.mem_eigenspace_iff, Nat.cast_smul_eq_nsmul]
  exact sub_eq_zero.mp e


variable [Curves] [Numerical] [LocalEtaleClass] [RationalEtaleClasses] [EtaleOrientation] [CycleThm.{1}]
variable [EtIntegralBC.{0}]

lemma strong_of_bound
    {X D : SchFT k} [IsIntegral X.X] [Smooth X.π] [IsProjective X.π]
    [IsIntegral D.X] [Smooth D.π]
    (hd : Order.krullDim X.X = 2) (hD : Order.krullDim D.X = 1)
    (hℓ : (ℓ : k) ≠ 0)
    (i : D ⟶ X) [IsClosedImmersion i.hom]
    (hb : ∀ᶠ n in highly, ∀ f : (pair i.hom).Hom (pair i.hom),
      f.map = (highFrob p X n).hom → Bound X.π ℓ (p^n) f) :
    StrongTate p ℓ X := by
  have : IsProjective D.π := by
    have := IsProjective.of_isClosedImmersion i.hom
    rw [← i.over]
    exact IsProjective.comp _ _
  let P := pair i.hom
  have := IsProjective.of_isClosedImmersion P.inc
  have pr := IsProjective.comp P.inc X.π
  have := IsProjective.isProper (P.inc ≫ X.π)
  have : IsSFT (P.inc ≫ X.π) := {}
  obtain ⟨u,hu⟩ := IsClosedImmersion.exists_lift_of_reduced P.inc i.hom P.range_inc.le
  obtain ⟨v,hv⟩ := IsClosedImmersion.exists_lift_of_reduced i.hom P.inc P.range_inc.ge
  have : IsIso u := ⟨v, by rw [← cancel_mono P.inc, Category.assoc, hv, hu, Category.id_comp],
    by rw [← cancel_mono i.hom, Category.assoc, hu, hv, Category.id_comp]⟩
  let C : SchFT k := ⟨P.B,P.inc ≫ X.π⟩
  let j : C ⟶ X := ⟨P.inc,rfl⟩
  have : IsProjective C.π := pr
  have : Smooth C.π := by
    change Smooth (P.inc ≫ X.π)
    rw [← hu, Category.assoc, i.over]; infer_instance

  filter_upwards [hb, highFrob_absPower p X, highFrob_nat p j, high_surj p C hℓ]
    with n hn eq nat surj x hx
  let F := highFrob p X n
  let FC := highFrob p C n
  have nat' : FC.hom ≫ P.inc = P.inc ≫ F.hom := congrArg SFT.Hom.hom nat
  let f : P.Hom P := ⟨F.hom, by
    rw [← P.range_inc]
    rintro _ ⟨c,rfl⟩
    rw [← Scheme.Hom.comp_apply, ← nat', Scheme.Hom.comp_apply]
    exact Set.mem_range_self _⟩
  have fb : f.bound = FC.hom := by rw [← cancel_mono P.inc, f.bound_inc, nat']

  have xe : brPullZ ℓ F.hom x = p ^ n • x :=
    calc
      _ = brPullZ ℓ (absPower p X n) x := by rw [← eq, brPullZ_comp_apply, hx]
      _ = p ^ n • x := Deep.ATower.Lim.ext fun t => Subtype.ext (by
        rw [brPullZ_val, absPower, brPull, pullU_absolute]
        rfl)

  obtain ⟨y,ey,ky,hy⟩ := surface_lift X hℓ hd p F (p^n) (brToQ ℓ X.X x) (by
    rw [brPullQ_toQ, xe, map_nsmul])
  apply Tate.toRat_injective
  change brToQ ℓ X.X x = brToQ ℓ X.X 0
  rw [← ey,map_zero]
  exact bound_eigen (P := P) X.π f F.over _ hℓ (hn f rfl) (by rwa [fb])
    (OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.smooth X.π hℓ) (OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness.smooth C.π hℓ) y hy
    (by rw [← hu, pullQ_comp_apply, ky D hD i, map_zero]) ky


variable [Exclusion] [Fld.Generic]

lemma surface_piece (ne : ℓ ≠ p) (hℓ : (ℓ : k) ≠ 0)
    (X : SchFT k) [IsIntegral X.X] [Smooth X.π] [IsProjective X.π]
    (hd : Order.krullDim X.X ≤ 2) : StrongTate p ℓ X := by
  have dim := X.π.rdim_eq_dim (genericPoint X.X)
  rw [Scheme.topologicalKrullDim_eq] at dim
  generalize X.π.rdim _ = d at dim
  rw [← dim] at hd
  have hd' : d ≤ 2 := by exact_mod_cast hd
  interval_cases d
  · apply StrongTate.zero
    obtain ⟨z⟩ := EtBasis.nonempty hℓ
    have van := (etaleQ.strong z).toTheory.high (X := X)
      ⟨inferInstance,inferInstance⟩ ((CurveGeom.smdim X.π 0).mpr dim.symm) (i := 2) (by decide)
    intro x
    apply Tate.toRat_injective
    obtain ⟨y,e⟩ := toBrQ_surjective (.of_field X.π hℓ) (brToQ ℓ X.X x)
    have : Subsingleton (Et.cohomQ X.X ℓ 2) := van
    have : Subsingleton (HQ ℓ X.X 2) := (expQ z X.π 2).symm.injective.subsingleton
    rw [map_zero, ← e, Subsingleton.elim y 0, map_zero]
  · exact .zero (curve_br X.π (by simpa using dim.symm) hℓ)
  · obtain ⟨Y,D,g,i,_,_,_,_,d,⟨V,n,_⟩,_,_,e,h⟩ :=
      Exclusion.bound p X (by simpa using dim.symm) ℓ ne
    exact .of_injective g (br_birational X g.hom V n hℓ) (strong_of_bound d e hℓ i h)


public instance : SurfaceStrong where
  tate := by
    intro k _ _ _ p _ _ ℓ _ ne X _ _ dim
    exact .of_pieces X (fun i => surface_piece ne
      (CharP.cast_ne_zero_of_ne_of_prime k Fact.out ne.symm) _
      ((piece_dim X i).trans dim))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
