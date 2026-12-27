module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Frobenius induction formula

Compare on absolute local groups, including inertia invariants at all steps:

* localize both representations,
* apply Mackey for the product over all extensions of the place,
* apply the cyclic determinant calculation for each local coinduction.

Thus no almost-all qualifier is needed here.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerImpl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Representation Representation
open scoped RepNotation

section
variable {K : Type} [Field K] [NumberField K] [Places K]
    (geo : Bool) (v : FPlace K)

private noncomputable def frob :
    Subgroup.normalizer (localInertia v.Completion : Set (GalAbs v.Completion)) :=
  ⟨if geo then (localFrob _)⁻¹ else localFrob _, by
    rw [Subgroup.normalizer_eq_top_iff.mpr (by infer_instance)]
    trivial⟩

private theorem degree_frob :
    localDegreeMap _ (frob geo v).val = (if geo then ZHat.gen⁻¹ else ZHat.gen) := by
  cases geo <;> simp [frob]

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

local notation "D" => GalAbs v.Completion

private noncomputable def poly (τ : Representation k D V) : Polynomial k :=
  inertiaCharpoly τ _ (frob geo v)

private theorem poly_loc (ρ : Representation k (GalAbs K) V) :
    poly geo v (ρ.pull v.loc.toMonoidHom) = frobPoly geo ρ v := by
  rw [frobPoly_eq]
  refine inertiaCharpoly_pull ρ v.loc.toMonoidHom v.inertia _
    (v.frob geo) (frob geo v) rfl ?_
  have h : v.loc.toMonoidHom (frob geo v).val = (v.frob geo).val := by
    cases geo
    · rfl
    · exact map_inv v.loc.toMonoidHom (localFrob _)
  rw [h, inv_mul_cancel]
  exact v.inertia.one_mem

private theorem poly_equiv [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {τ : Representation k D V} {τ' : Representation k D W} (e : τ ≃ᵣ τ') :
    poly geo v τ = poly geo v τ' :=
  charpoly_inertiaRep_equiv e _ (frob geo v)

private theorem poly_pi {I : Type*} [Fintype I] {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)] [∀ i, FiniteDimensional k (U i)]
    (τ : ∀ i, Representation k D (U i)) :
    poly geo v (pi τ) = ∏ i, poly geo v (τ i) :=
  charpoly_inertiaRep_pi τ _ (frob geo v)

private theorem poly_coind [Infinite k] {L : Type} [Field L] [NumberField L] [Places L]
    [Algebra K L] (w : FPlace L) (r : GalAbs w.Completion →ₜ* D)
    [r.toMonoidHom.range.FiniteIndex]
    (hr : ∀ a, localDegreeMap _ (r a) = (localDegreeMap _ a) ^ w.inertiaDeg K)
    (τ : Representation k (GalAbs w.Completion) V) :
    poly geo v (coind r.toMonoidHom τ) =
      (poly geo w τ).expand k (w.inertiaDeg K) := by
  refine inertiaCharpoly_coind_deg τ r.toMonoidHom
    (localDegreeMap _).toMonoidHom (localDegreeMap _).toMonoidHom
    _ _ (frob geo v) (frob geo w) _ (w.inertiaDeg_pos K)
    (ker_localDegreeMap _).symm (ker_localDegreeMap _).symm ?_
    (localDegreeMap_surjective _) ((degree_frob geo w).trans (degree_frob geo v).symm) hr
  change localDegreeMap _ _ = _ ∨ localDegreeMap _ _ = _
  rw [degree_frob]
  split <;> simp

end

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (geo : Bool) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (ρ : Representation k (GalAbs L) V) (v : FPlace K)

/-- The local field extension data. -/
private theorem localData :
    ∃ (r : ∀ w : {w : FPlace L // w.below K = v},
        GalAbs w.val.Completion →ₜ* GalAbs v.Completion), ∃ t,
      IsCMackey (GalAbs.restrict i) v.loc (fun w => w.val.loc) r t ∧
      (∀ w, Topology.IsOpenEmbedding (r w)) ∧
      (∀ w a, localDegreeMap _ (r w a) = (localDegreeMap _ a) ^ (w.val.inertiaDeg K)) := by
  have h := Above.fiberF L v
  refine ⟨_, _, h.mackey i (Ref.canon K) (Ref.canon L),
    fun w => localRestrict_isOpenEmbedding (h.below w), ?_⟩
  rintro ⟨w,hw⟩
  let := w.completionAlg hw
  exact (w.isCompletionTower hw).localDegreeMap_restrict (GalAbs.lift _ _)

private theorem finiteIndex {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [CompactSpace G]
    {φ : H →ₜ* G} (h : Topology.IsOpenEmbedding φ) : φ.toMonoidHom.range.FiniteIndex :=
  Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Subgroup.quotient_finite_of_isOpen _ h.isOpen_range)

theorem frobPoly_coind :
    frobPoly geo (coind (GalAbs.restrict i).toMonoidHom ρ) v =
      ∏ w : {w : FPlace L // w.below K = v},
        (frobPoly geo ρ w.val).expand k (w.val.inertiaDeg K) := by
  obtain ⟨r, t, sq, hr, hd⟩ := localData i v
  have : ∀ w, (r w).toMonoidHom.range.FiniteIndex := fun w => finiteIndex (hr w)
  have := finiteIndex (GalAbs.restrict_isOpenEmbedding i)
  rw [← poly_loc, poly_equiv geo v (sq.repEquiv ρ), poly_pi]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [poly_coind geo v w.val (r w) (hd w), poly_loc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerImpl
