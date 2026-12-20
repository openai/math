module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import OAI.AlgebraicGeometry.IdealSheaf.Stalk
public import OAI.AlgebraicGeometry.Resolution.Atlas.Basic
public import OAI.AlgebraicGeometry.Blowup
public import OAI.RingTheory.IdealClosure
public import OAI.RingTheory.LocalAlgebra.MonomialIdeal
import OAI.AlgebraicGeometry.Resolution.Atlas.BlowupStalk
import OAI.AlgebraicGeometry.Resolution.Atlas.FunctionField
import OAI.AlgebraicGeometry.Resolution.Atlas.IdealSheaves
import OAI.AlgebraicGeometry.Resolution.Atlas.NormalCenter
import OAI.AlgebraicGeometry.Blowup.Existence
import OAI.AlgebraicGeometry.Blowup.LocalRings
import OAI.RingTheory.CommonField.FiniteGeneration
import OAI.RingTheory.LocalAlgebra.RegularSmooth

/-!
# Principalization on integral schemes

The affine charts and stalks of a separated integral variety embed in its
function field. An ideal sheaf gives a compatible marking on these rings.
Resolve this marking by an atlas of normal centers and glue the centers
to an ideal sheaf. The stalks of its blowup are precisely the minimal
local rings principalizing the center, as in `Blowup.IsPoint`.
Thus the atlas result gives regularity of the blowup and monomiality
of the boundary. Integral closedness of the powers localizes to the stalks.
-/

open OAI.RingTheory OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra

universe u

open OAI.AlgebraicGeometry.IdealSheaf

namespace OAI.AlgebraicGeometry.Resolution

open Atlas Blowup

open _root_.AlgebraicGeometry CategoryTheory

namespace Atlas.Realization

variable {X Y : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]

/-- A sheaf ideal and its realization on an atlas. -/
private structure Marks (D : Realization X k K ι) (I : X.IdealSheafData)
    (m : ι → Submodule k K) : Prop extends IsMarking D.coordRing m where
  eq (i) : (I.ideal (D.chart i)).map (D.coordEquiv i) = ideal (D.coordRing i) (m i)

variable {D : Realization X k K ι} {I : X.IdealSheafData} {m : ι → Submodule k K}

/-- Extension out of a stalk. -/
private lemma Marks.map_stalk (hm : Marks D I m) {x : X} {i} (hx : x ∈ (D.chart i).1)
    {R : Subalgebra k K} (h : D.coordRing i ≤ R) (g : X.presheaf.stalk x →+* R)
    (comm : ∀ f, (g (X.presheaf.germ _ _ hx f) : K) = D.coordEquiv i f) :
    (stalk I x).map g = ideal R (m i) := by
  have heq : (I.ideal (D.chart i)).map (D.coordEquiv i).toRingHom = ideal (D.coordRing i) (m i) := hm.eq i
  have he : g.comp (X.presheaf.germ _ _ hx).hom =
      (Subalgebra.inclusion h).toRingHom.comp (D.coordEquiv i).toRingHom :=
    RingHom.ext fun f => Subtype.ext (comm f)
  rw [stalk_eq I hx, Ideal.map_map, he, ← Ideal.map_map, heq]
  exact map_ideal h (hm.le i)

private lemma Marks.unit (hm : Marks D I m) {x : X} {i} (hx : x ∈ (D.chart i).1) :
    UnitSpan (D.localRing x) (m i) ↔ x ∉ I.support := by
  have hle : m i ≤ (D.localRing x).toSubmodule :=
    fun _ h => (D.localization hx).le (hm.le i h)
  rw [← ideal_eq_top hle,
    ← hm.map_stalk hx (D.localization hx).le (D.stalkEquiv x : _ →+* _) (D.map_germ hx),
    Ideal.map_comap_of_equiv, Ideal.comap_eq_top_iff, stalk_eq_top_iff I]

private lemma Marks.smoothOff (hm : Marks D I m) [PerfectField k]
    (h : ∀ x : X, x ∉ I.support → IsRegularLocalRing (X.presheaf.stalk x)) (i) :
    Graded.SmoothOff (D.coordRing i) (m i) := by
  intro R _ hr hu
  obtain ⟨x, hx, rfl⟩ := D.exists_point hr
  have := h x ((hm.unit hx).mp hu)
  have := D.finiteType i
  have := hr.essFiniteType
  exact (regular_iff_formallySmooth k (D.localRing x)).mp (.of_ringEquiv (D.stalkEquiv x))

private lemma Marks.integrallyClosed_pow [IsIntegral X] (hm : Marks D I m)
    (x : X) {n : ℕ} (h : ∀ i, IsIntegrallyClosedIdeal (ideal (D.coordRing i) (m i) ^ n)) :
    IsIntegrallyClosedIdeal (stalk I x ^ n) := by
  obtain ⟨i, hx⟩ := D.cover x
  let U := D.chart i
  have hU : IsIntegrallyClosedIdeal (I.ideal U ^ n) := by
    rw [← Ideal.map_of_equiv (I := I.ideal U ^ n) (D.coordEquiv i), Ideal.map_pow]
    refine IsIntegrallyClosedIdeal.map_equiv ?_ (D.coordEquiv i).symm
    change IsIntegrallyClosedIdeal ((I.ideal (D.chart i)).map (D.coordEquiv i) ^ n)
    rw [hm.eq]
    exact h i
  have : Nonempty U.1 := D.nonempty i
  let S := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have : IsLocalization S (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, hx⟩
  rw [stalk_eq I hx, ← Ideal.map_pow]
  exact hU.localization S

private lemma Marks.regular_monomial {a : X.IdealSheafData} {b : ι → Submodule k K}
    (hm : Marks D I m) (hb : Marks D a b) [PerfectField k]
    (h : ∀ i, Graded.Resolves (D.coordRing i) (b i) (m i))
    {f : Y ⟶ X} (hf : IsProperModel I f) (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) ∧
      IsMonomial ((stalk a (f y)).map (f.stalkMap y).hom) := by
  obtain ⟨i, hy⟩ := D.cover (f y)
  obtain ⟨R, _, e, pt, comm⟩ :=
    D.exists_stalkEquiv_of_blowup hf y hy (hm.ne_zero i) (hm.le i) (hm.eq i)
  obtain ⟨hr, ha⟩ := (h i).smooth_monomial R pt
  constructor
  · have := D.finiteType i
    have := Algebra.FiniteType.isNoetherianRing k (D.coordRing i)
    have := pt.essFiniteType (finitelyGenerated_of_le (hm.le i))
    have := (regular_iff_formallySmooth k R).mpr hr
    exact .of_ringEquiv e.symm
  · apply (IsMonomial.map_equiv_iff e).mp
    change IsMonomial (((stalk a _).map _).map e.toRingHom)
    rw [Ideal.map_map, hb.map_stalk hy pt.le (e.toRingHom.comp (f.stalkMap y).hom) comm]
    exact ha

end Atlas.Realization

/-- A nonzero ideal supported on a closed set containing the nonregular locus
becomes a parameter monomial on a regular blowup. The center has the same
support and every positive power is integrally closed on the stalks. -/
public theorem exists_principalizing_blowup
    {k : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ Spec (.of k))
    [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
    (a : X.IdealSheafData) (ha : a ≠ ⊥)
    (hsmooth : ∀ x : X, x ∉ a.support → IsRegularLocalRing (X.presheaf.stalk x)) :
    ∃ (I : X.IdealSheafData) (Y : Scheme.{u}) (f : Y ⟶ X),
      I ≠ ⊥ ∧ I.support = a.support ∧ IsProperModel I f ∧
      (∀ (x : X) (n : ℕ), 0 < n → IsIntegrallyClosedIdeal (stalk I x ^ n)) ∧
      (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) ∧
      ∀ y : Y, IsMonomial ((stalk a (f y)).map (f.stalkMap y).hom) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  -- From scheme to algebra, apply algebraic resolution, and return.
  obtain ⟨K, ι, _, _, _, _, ⟨D⟩⟩ := Realization.exists_of_separated π
  obtain ⟨b, hmk, heq⟩ := D.exists_marking a ha
  have hb' : D.Marks a b := ⟨hmk, heq⟩
  obtain ⟨m, hmk', hr, hic⟩ :=
    exists_normal_center D.coordRing b ⟨D.finiteType, D.fractionRing, D.overlap⟩ hmk (hb'.smoothOff hsmooth)
  obtain ⟨I, hI, heq'⟩ := D.exists_idealSheaf hmk'
  have hm : D.Marks I m := ⟨hmk', heq'⟩
  obtain ⟨Y, f, hf⟩ := exists_blowup I hI
  -- Verify support, integral closedness of powers, and resolution conclusions on stalks.
  refine ⟨I, Y, f, hI, ?_, hf, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨i, hx⟩ := D.cover x
    change x ∈ I.support ↔ x ∈ a.support
    rw [← not_iff_not, ← hm.unit hx, ← hb'.unit hx]
    exact ((hr i).support _ (D.localization hx).le).symm
  · exact fun x n hn => hm.integrallyClosed_pow x fun i => hic i n hn
  · exact fun y => (hm.regular_monomial hb' hr hf y).1
  · exact fun y => (hm.regular_monomial hb' hr hf y).2

end OAI.AlgebraicGeometry.Resolution
