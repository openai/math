module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube.ClosedCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cache
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs

/-!
# The SNC cache computes compact-support cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC

open Common CategoryTheory Sing Function _root_.Topology Topology
open scoped Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S] (K : SNC R) (s : R →+* ℂ)

abbrev ccPt := K.D.ccube.map (QP.ptFunctor s)

theorem open_pt : IsOpenEmbedding (K.j.pt s) :=
  K.j.hom.isOpenEmbedding_app s

theorem range_pt (x : K.X.pt s) : x ∈ Set.range (K.j.pt s) ↔ K.D.Good x :=
  K.good.range x

theorem closedCube : (K.ccPt s).ClosedCube (Set.range (K.j.pt s)) where
  off x := (K.range_pt s x).trans (K.D.good_iff_cell x)
  metrizable := inferInstanceAs (TopologicalSpace.MetrizableSpace (K.X.pt s))
  lc t := inferInstanceAs (StronglyLocallyContractibleSpace ((K.D.cell t).pt s))
  closed t := (K.D.cellι t).hom.isClosedEmbedding_app s
  inter t x := (K.D.range_cellι t x).trans
    (forall_congr' (fun i => forall_congr' (fun _ => (K.D.range_cellι_singleton i x).symm)))

variable [LinearOrder K.D.I]

@[instance_reducible]
def cacheCompact (M : Type) [AddCommGroup M] :
    (CoCompact (K.U.pt s) M).Hom ((K.cache.pt s).eval (Sing M)) :=
  ((K.closedCube s).off.includeOpen M).comp (compactInside (K.open_pt s) M)

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem cacheCompact_apply (x : CoCompact (K.U.pt s) M) :
    K.cacheCompact s M x = (K.ccPt s).seed (Sing M) (compactPush (K.open_pt s) M x).1 := rfl

theorem cacheCompact_linear (M A : Type) [AddCommGroup M] [CommRing A] [Module A M] :
    (K.cacheCompact s M).Linear A :=
  ((K.closedCube s).off.includeOpen_linear M A).comp (compactInside_linear _ M A)

theorem cacheCompact_coeff (u : M →+ N) (x : CoCompact (K.U.pt s) M) :
    (tCoeff u).eval (K.cache.pt s) (K.cacheCompact s M x)
      = K.cacheCompact s N (kCoeff _ u x) := by
  refine ((K.closedCube s).off.includeOpen_coeff u (compactInside (K.open_pt s) M x)).trans ?_
  exact congrArg ((K.closedCube s).off.includeOpen N) (compactInside_kCoeff (K.open_pt s) u x).symm

abbrev toCache (M : Type) [AddCommGroup M] :
    (CompactBetti (K.U.pt s) M).Hom ((K.cache.pt s).B M) :=
  (K.cacheCompact s M).H

theorem toCache_bijective (M : Type) [AddCommGroup M] :
    Bijective (K.toCache s M) :=
  ((K.closedCube s).qi_includeOpen M).comp (compactInside_qi (K.open_pt s) M)

theorem toCache_linear (M A : Type) [AddCommGroup M] [CommRing A] [Module A M] :
    (K.toCache s M).Linear A :=
  (K.cacheCompact_linear s M A).H

theorem toCache_coeff (u : M →+ N) (x : CompactBetti (K.U.pt s) M) :
    (K.cache.pt s).coeff u (K.toCache s M x) = K.toCache s N ((kCoeff _ u).H x) :=
  DG.Hom.H_comm (K.cacheCompact_coeff s u) x

@[instance_reducible]
def fromCache (M : Type) [AddCommGroup M] :
    ((K.cache.pt s).B M).Hom (CompactBetti (K.U.pt s) M) :=
  (K.toCache s M).inverse₀ (K.toCache_bijective s M)

@[simp] theorem fromCache_toCache (x : CompactBetti (K.U.pt s) M) :
    K.fromCache s M (K.toCache s M x) = x := (K.toCache s M).inverse₀_apply _ _

@[simp] theorem toCache_fromCache (x : (K.cache.pt s).B M) :
    K.toCache s M (K.fromCache s M x) = x := (K.toCache s M).apply_inverse₀ _ _

theorem fromCache_bijective (M : Type) [AddCommGroup M] :
    Bijective (K.fromCache s M) :=
  ⟨LeftInverse.injective (K.toCache_fromCache s), LeftInverse.surjective (K.fromCache_toCache s)⟩

theorem fromCache_linear (M A : Type) [AddCommGroup M] [CommRing A] [Module A M] :
    (K.fromCache s M).Linear A :=
  (K.toCache_linear s M A).inverse (K.toCache_bijective s M)

theorem fromCache_coeff (u : M →+ N) (x : (K.cache.pt s).B M) :
    K.fromCache s N ((K.cache.pt s).coeff u x) = (kCoeff _ u).H (K.fromCache s M x) := by
  apply (K.toCache_bijective s N).injective
  rw [toCache_fromCache, ← toCache_coeff, toCache_fromCache]

-- Strict at default transparency.
theorem toCache_bc (r : R →+* S) (t : S →+* ℂ) (M : Type) [AddCommGroup M] :
    (K.bc r).toCache t M = K.toCache (t.comp r) M := rfl

theorem fromCache_bc (r : R →+* S) (t : S →+* ℂ) (M : Type) [AddCommGroup M] :
    (K.bc r).fromCache t M = K.fromCache (t.comp r) M := rfl

open Filter

theorem toCache_kPull {A Y : QP R} {j : A ⟶ Y} (a : K.D.ccube.Aug j)
    (f : K.U ⟶ Y) (e : f = K.j ≫ (show K.X ⟶ Y from a.main))
    {F : Filter (Y.pt s)} (dj : 𝓟 (Set.range (j.pt s)) ≤ F)
    (t : Tendsto (f.pt s) (cocompact _) F)
    (x : (KCo F M).H) :
    K.toCache s M ((kPull (f.cont s) t M).H x) =
      (a.toPair.pt s).B M ((kRel (j.cont s) dj M).H x) := by
  have : T4Space ((QP.ptFunctor s).obj (K.D.ccube.X ∅)) := inferInstanceAs (T4Space (K.X.pt s))
  exact a.toPair_kRel_compact (QP.ptFunctor s) (K.open_pt s) (K.closedCube s).off
    (f.cont s) (by subst f; rfl) dj t x

/-! ## Duality pairing -/

variable {A B : Type} [CommRing A] [CommRing B]

/-- Compact-support PD for SNC. -/
@[instance_reducible]
def pd (A : Type) [CommRing A] :
    (K.cache.pt s).B A →ₗ[A] K.U.B s A →ₗ[A] A :=
  (((K.U.bc s).scene (.id ℂ)).orientation.pd A).comp (K.fromCache_linear s A A).map

theorem pd_def (A : Type) [CommRing A] :
    K.pd s A = ((K.U.scene s).orientation.pd A).comp (K.fromCache_linear s A A).map := by rfl

theorem pd_eq (x) (y : K.U.B s A) :
    K.pd s A x y = (K.U.scene s).orientation.pd A (K.fromCache s A x) y := by
  rw [pd_def]; rfl

theorem pd_toCache (x) (y : K.U.B s A) :
    K.pd s A (K.toCache s A x) y = (K.U.scene s).orientation.pd A x y := by
  rw [pd_eq, fromCache_toCache]

theorem pd_bc (r : R →+* S) (t : S →+* ℂ) (A : Type) [CommRing A] :
    (K.bc r).pd t A = K.pd (t.comp r) A := rfl

theorem pd_coeff (u : A →+* B) (x y) :
    K.pd s B ((K.cache.pt s).coeff u.toAddMonoidHom x) (bCoeff _ u.toAddMonoidHom y) =
      u (K.pd s A x y) := by
  rw [pd_eq, pd_eq, fromCache_coeff]
  exact ((K.U.scene s).orientation.pd_coeff _ _ _).symm

variable {d : ℕ} (h : K.X.Dim d)
include h

theorem pairAt_pd (A : Type) [CommRing A] : PairAt (2*d) (K.pd s A) := by
  rw [show 2*(d:ℤ) = ↑(2*d) by push_cast; rfl]
  intro i j x y hx hy ne
  rw [pd_eq]
  exact (K.U.scene s).orientation.pairAt_pd ((h.of_etale K.j).rdim s) A
    ((K.fromCache s A).deg₀ hx) hy ne

omit h in
private theorem finite_B (X : QP R) (F : Type) [Field F] :
    Module.Finite F (X.B s F) := by
  exact (X.finiteType_pt s).finite F F

theorem pd_perfect (F : Type) [Field F] : (K.pd s F).IsPerfPair := by
  let e := LinearEquiv.ofBijective (K.fromCache_linear s F F).map (K.fromCache_bijective s F)
  rw [pd_def]
  have := finite_B s K.U F
  exact LinearMap.IsPerfPair.of_bijective _ <| show Bijective ((K.U.scene s).orientation.pd F ∘ e) from
    Bijective.comp (by
      have := (K.U.scene s).orientation.pd_perfect ((h.of_etale K.j).rdim s) F
      exact LinearMap.IsPerfPair.bijective_left _) e.bijective

theorem pd_slice_perfect (F : Type) [Field F] {i j : ℤ} (e : i+j=2*d) :
    (slicePair (K.pd s F) i j).IsPerfPair :=
  (K.pairAt_pd s h F).slice_perfect (K.pd_perfect s h F) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
