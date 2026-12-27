module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Relative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-! # Descent of homomorphisms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian BSD BSD.Common CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

variable (A B : GS K)

abbrev onHom : Representation ℤ (Galois K) (A.HomOver B Ω) where
  toFun g := (A.mapOverAddHom B g.toAlgHom).toIntLinearMap
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun u => u.gal_mul _ _

lemma val_fixed (L : IntermediateField K Ω) {g} (hg : g ∈ L.fixingSubgroup) :
    g.toAlgHom.comp L.val = L.val :=
  AlgHom.ext fun x => hg x

lemma val_fixed_int (L : IntermediateField K Ω) (f : A.HomOver B L)
    {g} (hg : g ∈ L.fixingSubgroup) :
    onHom A B g (f.mapOver L.val) = f.mapOver L.val := by
  change (f.mapOver _).mapOver g.toAlgHom = _
  rw [GS.NatHom.mapOver_mapOver, val_fixed L hg]

variable [A.IsAV] [B.IsAV]

lemma free : Module.Free ℤ (A ⟶ B) := by infer_instance

lemma home_free :
    Module.Free ℤ (A.spec ⟶ B.spec) ∧ Module.Finite ℤ (A.spec ⟶ B.spec) :=
  ⟨Module.Free.of_equiv (homLinearEquiv A B).symm,
   Module.Finite.equiv (homLinearEquiv A B).symm⟩

open Filter

lemma onHom_open : IsOpen ((onHom A B).ker : Set (Galois K)) := by
  have fixed (f : A.HomOver B Ω) :
      ∀ᶠ g in nhds 1, onHom A B g f = f := by
    obtain ⟨L, _, f, rfl⟩ := GS.exists_hom_finite_base f
    filter_upwards [L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem]
      with g hg using val_fixed_int A B L f hg
  let b := Module.Free.chooseBasis ℤ (A.HomOver B Ω)
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  filter_upwards [eventually_all.mpr (fun i => fixed (b i))]
    with g hg using show onHom A B g = 1 from b.ext hg

variable {R : Type} [Field R] [CharZero R]
variable {L : Type} [Field L] [Algebra K L]

/-- Invariant class lies in the base-changed room, by taking norms of
integral homomorphisms. -/
private lemma norm_move (i : L →ₐ[K] Ω)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (j : H →* Galois K) (hj : Continuous j)
    (desc : ∀ f, (∀ h, onHom A B (j h) f = f) → ∃ f₀ : A.HomOver B L, f₀.mapOver i = f)
    (u : Room A B Ω R) (hu : ∀ h, galRoom A B Ω R (j h) u = u) :
    u ∈ (move i).range := by
  let ρ := (onHom A B).comp j
  let D := H ⧸ ρ.ker
  have : Finite D := ρ.ker.quotient_finite_of_isOpen ((onHom_open A B).preimage hj)
  let := Fintype.ofFinite D
  let ψ := QuotientGroup.lift ρ.ker ρ le_rfl
  have val (d : D) : ψ d = ρ d.out := congrArg ψ d.out_eq.symm
  have norm (x : Room A B Ω R) :
      ∑ d : D, galRoom A B Ω R (j d.out) x ∈ (move i).range := by
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ e g => simp_rw [map_add, Finset.sum_add_distrib]; exact add_mem e g
    | tmul a f =>
      obtain ⟨f₀, hf⟩ := desc (∑ d, ψ d f) fun h => by
        rw [map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft (h : D)) _ _ ?_
        intro d
        rw [Equiv.coe_mulLeft, map_mul]
        rfl
      refine ⟨a ⊗ₜ f₀, ?_⟩
      rw [move_tmul, hf, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [val d]
      rfl
  specialize norm u
  simp_rw [hu, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R] at norm
  exact (Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := R)).mpr Fintype.card_ne_zero)).mp norm

variable [CharZero K]

omit [A.IsAV] [B.IsAV] in
lemma descent_int (F : IntermediateField K Ω) (f)
    (hf : ∀ g : F.fixingSubgroup, onHom A B g f = f) :
    ∃ f₀ : A.HomOver B F, f₀.mapOver F.val = f := by
  refine GS.hom_descent_extendOver F f fun σ => hf ⟨σ.restrictScalars K, ?_⟩
  exact fun x => σ.commutes x

lemma descent_val_iff (F : IntermediateField K Ω) (u : Room A B Ω R) :
    u ∈ (move F.val).range ↔ ∀ g : F.fixingSubgroup, galRoom A B Ω R g u = u := by
  constructor
  · rintro ⟨u, rfl⟩ ⟨g, hg⟩
    change move g.toAlgHom _ = _
    rw [move_move, val_fixed F hg]
  · have : CompactSpace F.fixingSubgroup :=
      isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed F).isCompact
    exact norm_move A B F.val F.fixingSubgroup.subtype continuous_subtype_val (descent_int A B F) u

lemma descent_ground_iff (u : Room A B Ω R) :
    u ∈ (move (Algebra.ofId K Ω)).range ↔ ∀ g, galRoom A B Ω R g u = u := by
  constructor
  · rintro ⟨u, rfl⟩ g
    change move g.toAlgHom _ = _
    rw [move_move]
    congr 1
    exact congrArg move (Subsingleton.elim ..)
  · refine norm_move A B _ (MonoidHom.id _) continuous_id ?_ u
    intro f hf
    exact GS.hom_descent_extendOver K f hf

lemma fixing_exists (H : Subgroup (Galois K)) (h : IsOpen (H : Set (Galois K))) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ L.fixingSubgroup = H := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  have e : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen h⟩
  rw [← InfiniteGalois.isOpen_iff_finite, e]
  exact ⟨h,rfl⟩

variable (R)

lemma tmul_injective (M : Type*) [AddCommGroup M] [Module.Free ℤ M] :
    Function.Injective (fun x : M => (1 : R) ⊗ₜ[ℤ] x) := by
  intro x y e
  apply (TensorProduct.lid ℤ M).symm.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap ℤ R)
    (FaithfulSMul.algebraMap_injective _ _)
  simpa using e

omit [CharZero K] in
lemma galRoom_ker (g) :
    galRoom A B Ω R g = 1 ↔ onHom A B g = 1 := by
  constructor
  · intro h
    refine LinearMap.ext fun f => tmul_injective R _ ?_
    change galRoom A B Ω R g (1 ⊗ₜ f) = 1 ⊗ₜ f
    rw [h]
    rfl
  · intro h
    refine LinearMap.ext fun u => ?_
    induction u using _root_.TensorProduct.inductionOn with
    | add _ _ e f => rw [map_add, e, f, map_add]
    | tmul a f =>
      change a ⊗ₜ[ℤ] onHom A B g f = _
      rw [h]
      rfl

lemma descent_all :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      Function.Surjective (move F.val : Room A B F R →ₗ[R] Room A B Ω R) := by
  obtain ⟨F,hF,e⟩ := fixing_exists _ (onHom_open A B)
  refine ⟨F,hF,fun x => (descent_val_iff A B F x).mpr fun g => ?_⟩
  have : onHom A B g = 1 :=
    show (g : Galois K) ∈ (onHom A B).ker from (le_of_eq e g.property)
  rw [(galRoom_ker A B R g).mpr this]
  rfl

omit [A.IsAV] [B.IsAV] in
lemma field_iff (F : IntermediateField K Ω) :
    Function.Surjective (fun f : A.HomOver B F => f.mapOver F.val) ↔
      ∀ g ∈ F.fixingSubgroup, onHom A B g = 1 := by
  constructor
  · intro h g hg
    refine LinearMap.ext fun u => ?_
    obtain ⟨u,rfl⟩ := h u
    exact val_fixed_int A B F u hg
  · intro h f
    refine descent_int A B F f fun g => ?_
    rw [h _ g.property]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
