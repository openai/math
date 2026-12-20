module
public import OAI.NumberTheory.BSD.AG.Space.BasicOpen
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Affine points and primes

The point topology on an affine is exactly the induced topology
from the usual prime spectrum. Local rings are localizations at the
corresponding primes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

open Filter Topology

variable {A : Type} [CommRing A] {X Y : Space}


def Germ.prime (p : Point X) : Ideal (O X) :=
  Ideal.comap (O.eval p.x) (IsLocalRing.maximalIdeal p.R)

instance (p : Point X) : (Germ.prime p).IsPrime := by
  unfold Germ.prime
  infer_instance

theorem Germ.notMem_prime {p : Point X} {s : O X} :
    s ∉ Germ.prime p ↔ p ∈ basicOpen s :=
  IsLocalRing.notMem_maximalIdeal

theorem Germ.algebraMap_unit (p : Point X) (s : O X) :
    IsUnit (algebraMap _ (Germ p) s) ↔ s ∉ Germ.prime p := by
  rw [notMem_prime,Germ.isUnit_iff,algebraMap_apply,eval_mouth (s.reg.regAt p)]
  rfl

def Point.prime (p : Point X) : PrimeSpectrum (O X) :=
  ⟨Germ.prime p,inferInstance⟩

theorem Point.mem_basicOpen (p : Point X) (s : O X) :
    p.prime ∈ PrimeSpectrum.basicOpen s ↔ p ∈ basicOpen s :=
  (PrimeSpectrum.mem_basicOpen _ _).trans Germ.notMem_prime


theorem Point.continuous_prime : Continuous (Point.prime (X := X)) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨s,rfl⟩
  have e : Point.prime ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (O X))) = (basicOpen s : Set (Point X)) :=
    Set.ext fun p => p.mem_basicOpen s
  rw [e]
  exact (basicOpen s).2

namespace Affine
variable [Affine X]

theorem isInducing_prime : IsInducing (Point.prime (X := X)) := by
  rw [isInducing_iff_nhds]
  intro p
  refine le_antisymm (tendsto_iff_comap.mp (Point.continuous_prime.tendsto p)) ?_
  intro U h
  obtain ⟨s,h,k⟩ := Affine.mem_nhds_iff.mp h
  exact ⟨_,(PrimeSpectrum.basicOpen s).2.mem_nhds ((p.mem_basicOpen s).mpr h),
    fun q h => k ((q.mem_basicOpen s).mp h)⟩


theorem exists_prime (I : Ideal (O X)) [I.IsPrime] :
    ∃ p : Point X, Germ.prime p = I := by
  let L := Localization.AtPrime I
  have : Small.{0} L := small_of_isLocalization I.primeCompl
  let e := Shrink.ringEquiv.{0} L
  have : IsLocalHom e.toRingHom := ⟨fun x => (isUnit_map_iff e x).mp⟩
  have := e.toRingHom.domain_isLocalRing
  let R := LR.of (Shrink.{0} L)
  obtain ⟨x,h⟩ := (Affine.point_bijective (R := R)).2
    (e.symm.toRingHom.comp (algebraMap (O X) L))
  refine ⟨⟨R,x⟩,?_⟩
  ext s
  rw [← not_iff_not,Germ.notMem_prime]
  change IsUnit (O.eval x s) ↔ _
  change O.eval x = _ at h
  rw [h]
  exact (isUnit_map_iff e.symm _).trans (IsLocalization.AtPrime.isUnit_to_map_iff L I s)

theorem surjective_prime : Function.Surjective (Point.prime (X := X)) := by
  intro q
  obtain ⟨p,h⟩ := exists_prime q.asIdeal
  exact ⟨p,PrimeSpectrum.ext h⟩

instance compact : CompactSpace (Point X) where
  isCompact_univ := by
    rw [isInducing_prime.isCompact_iff,Set.image_univ,surjective_prime.range_eq]
    exact isCompact_univ


instance germ_isLocalization (p : Point X) :
    IsLocalization (Germ.prime p).primeCompl (Germ p) where
  map_units s := (Germ.algebraMap_unit _ _).mpr s.property
  surj g := by
    obtain ⟨f,hf,rfl⟩ := Germ.mouth_surj g
    obtain ⟨U,hU,k⟩ := hf
    obtain ⟨s,hs,h⟩ := Affine.exists_basicOpen hU
    let m : (Germ.prime p).primeCompl := ⟨s,Germ.notMem_prime.mpr hs⟩
    let z : O (basicOpen s).space := ⟨_,RegAt.shrink k h⟩
    obtain ⟨n,a,e⟩ := IsLocalization.Away.surj s z
    rw [← map_pow] at e
    refine ⟨(a,m^n),?_⟩
    change Germ.mouth p f * Germ.mouth p (s^n).val = Germ.mouth p a.val
    rw [← Germ.mouth_mul (show RegAt p f from ⟨U,hU,k⟩) ((s^n).reg.regAt p)]
    apply Germ.mouth_congr
    exact mem_of_superset ((basicOpen s).2.mem_nhds hs)
      (fun q hq => congrArg (fun t : O (basicOpen s).space => t.val.app (R := q.R) ⟨q.x,hq⟩) e)
  exists_of_eq {x y} e := by
    rw [Germ.algebraMap_apply,Germ.algebraMap_apply,
      Germ.mouth_eq (x.reg.regAt p) (y.reg.regAt p)] at e
    obtain ⟨s,hs,h⟩ := Affine.mem_nhds_iff.mp e

    have ee : algebraMap _ (O (basicOpen s).space) x =
        algebraMap _ (O (basicOpen s).space) y :=
      O.ext (Val.ext _ _ (fun t => h t.property))
    obtain ⟨n,en⟩ := IsLocalization.Away.exists_of_eq s ee
    let m : (Germ.prime p).primeCompl := ⟨s,Germ.notMem_prime.mpr hs⟩
    exact ⟨m^n,en⟩


theorem span_top {S : Set (O X)}
    (h : ∀ p : Point X, ∃ s ∈ S, p ∈ basicOpen s) :
    Ideal.span S = ⊤ := by
  by_contra hn
  obtain ⟨I,_,hi⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨p,rfl⟩ := exists_prime I
  obtain ⟨s,hs,hp⟩ := h p
  exact Germ.notMem_prime.mpr hp (hi (Ideal.subset_span hs))

end Affine

theorem basicOpen_cover {S : Set (O X)} (h : Ideal.span S = ⊤) (p : Point X) :
    ∃ s ∈ S, p ∈ basicOpen s := by
  by_contra! hn
  have : Ideal.span S ≤ Germ.prime p :=
    Ideal.span_le.mpr fun s hs => by
      by_contra k
      exact hn s hs (Germ.notMem_prime.mp k)
  rw [h,top_le_iff] at this
  exact p.prime.isPrime.1 this

end OAI.NumberTheory.BSD.AG
