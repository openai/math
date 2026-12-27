module

import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MONComponent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI

/-!
# Connected compact form at the identity component

For extraction, besides the compact-form results we use openness of
the connected component of a compact unitary subgroup;
the algebraic device is clopen cuts obtained from finite-index subgroups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open BSD BSD.P7.MON Filter Topology

variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : Subgroup (GL n ℂ)}

lemma zcl_connected_le {U : Subgroup (GL n ℂ)} (hc : ZClosed (M : Set (GL n ℂ)))
    (hu : U ≤ M) (h : IsPreconnected (U : Set (GL n ℂ))) :
    zcl U ≤ component M := by
  intro x hx
  refine mem_component.mpr ⟨zcl_minimal hu hc hx, fun A B hA hB hs hd ha =>
    zclosure_minimal ?_ hA (mem_zcl.mp hx)⟩
  intro y hy
  rcases hs (hu hy) with hya | hyb
  · exact hya
  · obtain ⟨_, hz, za, zb⟩ := isPreconnected_closed_iff.mp h A B
      hA.isClosed hB.isClosed (fun _ hz => hs (hu hz)) ⟨1, U.one_mem, ha⟩ ⟨y, hy, hyb⟩
    exact (hd _ (hu hz) za zb).elim

/-- Compact source for the algebraic group. -/
structure Capsule (M : Subgroup (GL n ℂ)) where
  K : Subgroup (GL n ℂ)
  compact : CompactSpace K
  connected : ConnectedSpace K
  unitary : Compact.IsU K
  incl : K →* M
  shift : GL n ℂ
  conjugate : ∀ x : K, (incl x : GL n ℂ) = shift * x.val * shift⁻¹
  dense : ZDense M (Set.range incl)
  closed : ZClosed (M : Set (GL n ℂ))

attribute [instance] Capsule.compact Capsule.connected

lemma Capsule.regular (C : Capsule M) : RegularMap C.incl := by
  apply RegularMap.of_le
  simp_rw [C.conjugate]
  exact regAlong_mul_le (regAlong_mul_le (regAlong_const_le _ _) le_rfl) (regAlong_const_le _ _)

private theorem capsule_of_unitary {U : Subgroup (GL n ℂ)} [CompactSpace U]
    (hc : ZClosed (M : Set (GL n ℂ))) (hu : Compact.IsU U) (P : GL n ℂ)
    (d : U →* GL n ℂ) (eq : ∀ x : U, d x = P * x.val * P⁻¹)
    (mem : ∀ x : U, d x ∈ M) (hd : (M : Set (GL n ℂ)) ⊆ zclosure (Set.range d)) :
    Cut M (component M) ∧ Nonempty (Capsule (component M)) := by
  let H := Subgroup.connectedComponentOfOne U
  have cut := cut_of_dense d hd H (Compact.open_component U hu)
  have cont : Continuous d := by
    rw [funext eq]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  have conn : IsConnected (H : Set U) := isConnected_connectedComponent
  have eqc : component M = zcl (H.map d) := by
    refine le_antisymm cut.le (zcl_connected_le hc ?_ ?_)
    · rintro _ ⟨x, _, rfl⟩; exact mem x
    · exact (conn.image d cont.continuousOn).isPreconnected
  rw [eqc]
  -- Unitary connected component conjugated back into the component.
  let K := H.map U.subtype
  have hk : K ≤ U := Subgroup.map_subtype_le _
  let f := Subgroup.inclusion hk
  have range : Set.range (fun x : K => d (f x)) = (H.map d : Set (GL n ℂ)) := by
    ext
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, (Subgroup.mem_map_iff_mem U.subtype_injective).mp (show x.val ∈ K from x.property), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨x, hx, rfl⟩⟩, rfl⟩
  have cpt : IsCompact (H : Set U) := isClosed_connectedComponent.isCompact
  refine ⟨cut, ⟨{
    K := K
    compact := isCompact_iff_compactSpace.mp (cpt.image continuous_subtype_val)
    connected := isConnected_iff_connectedSpace.mp (conn.image _ continuous_subtype_val.continuousOn)
    unitary := fun _ hx => hu _ (hk hx)
    incl := (d.comp f).codRestrict _ fun x => le_zcl (range.subset ⟨x, rfl⟩)
    shift := P
    conjugate := fun x => eq (f x)
    dense := ?_
    closed := cut.1
  }⟩⟩
  rw [zdense_range_iff, coe_zcl]
  exact zclosure_mono range.symm.subset

lemma capsule_of_reductive (h : IsReductive M) :
    Cut M (component M) ∧ Nonempty (Capsule (component M)) := by
  obtain ⟨V, hv⟩ := h.exists_maxCompact
  obtain ⟨P, hp⟩ := exists_unitary_conjugate hv.isCompact
  let e := MulAut.conj P
  have ce : Continuous e := (continuous_const.mul continuous_id').mul continuous_const
  let U := V.map e.toMonoidHom
  have : CompactSpace U := isCompact_iff_compactSpace.mp (hv.isCompact.image ce)
  have hu : Compact.IsU U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hp x hx
  apply capsule_of_unitary h.zclosed hu P⁻¹ (e.symm.toMonoidHom.comp U.subtype)
  · intro x
    rfl
  · rintro ⟨_, x, hx, rfl⟩
    change e.symm (e x) ∈ M
    simpa using hv.le hx
  · refine (zdense_range_iff.mp (h.zdense hv)).trans (zclosure_mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨e x, ⟨x, x.property, rfl⟩⟩, e.symm_apply_apply x⟩

namespace Capsule

variable (C : Capsule M)

include C in
lemma reductive : IsReductive M := by
  exact ⟨C.closed, ((Rho.regular_ofGL M).semisimple_pull_iff C.dense).mp
    (((Rho.regular_ofGL M).pull C.regular).semisimple_of_compact
      (isCompact_iff_compactSpace.mpr C.compact))⟩

lemma trace_incl (x : C.K) :
    (Rho.ofGL M.subtype).char (C.incl x) = Matrix.trace x.val.val := by
  rw [Rho.char_ofGL]
  change Matrix.trace (C.incl x).val.val = _
  rw [C.conjugate]
  rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

lemma spectra (x : C.K) :
    (Rho.ofGL M.subtype).roots (C.incl x) = x.val.val.charpoly.roots := by
  rw [Rho.roots_ofGL]
  change (C.incl x).val.val.charpoly.roots = _
  rw [C.conjugate]
  rw [Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

open scoped ComplexOrder in
lemma one_of_trace {x : C.K}
    (h : (Rho.ofGL M.subtype).char (C.incl x) = (Rho.ofGL M.subtype).char (C.incl 1)) : x = 1 := by
  rw [C.trace_incl, C.trace_incl] at h
  change Matrix.trace x.val.val = Matrix.trace (1 : Matrix n n ℂ) at h
  have hu : star x.val.val * x.val.val = 1 := (C.unitary _ x.property).1
  refine Subtype.ext (Units.ext (show x.val.val = 1 from sub_eq_zero.mp
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_)))
  rw [← Matrix.star_eq_conjTranspose, star_sub, star_one, sub_mul, one_mul, mul_sub,
    hu, mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, Matrix.trace_sub, h]
  simp

lemma scalarOnly (hi : (Rho.ofGL M.subtype).Irred) : Compact.ScalarOnly C.K := by
  intro a ha
  let V := Rho.ofGL M.subtype
  let e : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ V :=
    (MulSemiringAction.toAlgEquiv ℂ _ (ConjAct.toConjAct C.shift)).trans Matrix.toLinAlgEquiv'
  have hc (x : C.K) : Commute (e a) (V.ρ (C.incl x)) := by
    have he : V.ρ (C.incl x) = e x.val.val := by
      change Matrix.toLin' (C.incl x).val.val = _
      rw [C.conjugate]
      rfl
    rw [he]
    exact (ha x x.property).map e
  have hreg : V.Regular := Rho.regular_ofGL _
  let f : V.ρ.IntertwiningMap V.ρ := .mk (e a) fun g =>
    LinearMap.ext (hreg.intertwines_range hreg C.dense (e a)
      (fun x => LinearMap.congr_fun (hc x).eq) g)
  have : V.ρ.IsIrreducible := hi
  have schur := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := V.ρ)
  obtain ⟨c, h⟩ := schur.2 f
  refine ⟨c, e.injective ?_⟩
  rw [map_smul, map_one]
  exact congrArg Representation.IntertwiningMap.toLinearMap h.symm

end Capsule

variable {G : Type} [Group G]
open scoped BSDSpec.Abelian
variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {ρ : G →* GL n ℂ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

lemma open_and_capsule (hs : (Rho.ofGL ρ).Semisimple)
    (hw : Weak ℓ (Rho.ofGL ρ).char) :
    IsOpen ((component (zcl ρ.range)).comap ρ : Set G) ∧
    Nonempty (Capsule (component (zcl ρ.range))) := by
  obtain ⟨⟨_, B, hB, hc, hd⟩, cap⟩ := capsule_of_reductive (isReductive_zcl_range hs)
  have eq : ((component (zcl ρ.range)).comap ρ : Set G) = (ρ ⁻¹' B)ᶜ := Set.ext fun g =>
    ⟨fun h => Set.disjoint_left.mp hd h,
      fun h => (hc (le_zcl ⟨g, rfl⟩)).resolve_right h⟩
  exact ⟨eq.symm ▸ (soft_closed (hs.soft hw) hB).isOpen_compl, cap⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
