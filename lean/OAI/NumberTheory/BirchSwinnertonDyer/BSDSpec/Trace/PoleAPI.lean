module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Centered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Semisimple.Tensor

/-!
# Independence of Hom dimensions
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian BSD Filter Pole Log Transfer

variable {K : Type} [Field K] [NumberField K] [Places K]
  {V W V' W' : Rho (Galois K)}
  {ℓ ℓ' : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]
  {E E₂ E' E₂' : IntermediateField ℚ ℂ} {w : ℕ}

local notation "Pure" => IsPure (standard K)
local notation "Agree" => AgreeRoots (standard K)

omit [NumberField K] [Places K] in
lemma Pole.tate_adj (V W : Rho (Galois K)) (w : ℕ) :
    tate ℓ w ((V.adj ℓ w).tprod W).ss = V.ss.homDim W.ss := by
  rw [Rho.homDim_eq_invDim]
  have hs : (V.ss.dual.tprod W.ss).Semisimple :=
    V.semisimple_ss.dual.tprod W.semisimple_ss
  unfold Transfer.tate
  rw [_root_.ite_eq_left (active_nat w), m_nat]
  refine Rho.Iso.invDim_eq (Rho.Semisimple.iso_of_char_eq
    (Rho.semisimple_ss _ |>.twist _) hs ?_)
  ext g
  simp [Rho.adj, untwist, mul_assoc]
  exact inv_mul_cancel_left₀ (pow_ne_zero w ((Group.isUnit g).map (cyclo K ℓ)).ne_zero) _

lemma IsPure.mixed_adj (hv : Pure ℓ E w V) (hw : Pure ℓ E₂ w W) :
    IsMixed (standard K) ℓ (E ⊔ E₂) w ((V.adj ℓ w).tprod W) := by
  simpa [← two_mul, mul_div_cancel_left₀] using (hv.adj.tprod_sup hw).isMixed

lemma IsPure.hasPole_adj (hv : Pure ℓ E w V) (hw : Pure ℓ E₂ w W)
    {Λ : FPlace K → Multiset ℂ} (h : Valid FPlace.q Λ w)
    (he : ∀ᶠ v in cofinite, (Λ v).sum = ((V.adj ℓ w).tprod W).char v.arithFrob) :
    HasPole FPlace.q Λ w (V.ss.homDim W.ss) := by
  simpa [tate_adj] using (hv.mixed_adj hw).hasPole h he

lemma IsPure.homDim_eq
    (hv : Pure ℓ E w V) (hw : Pure ℓ E₂ w W)
    (hv' : Pure ℓ' E' w V') (hw' : Pure ℓ' E₂' w W')
    (av : Agree V V') (aw : Agree W W') :
    V.ss.homDim W.ss = V'.ss.homDim W'.ss := by
  rw [← tate_adj (ℓ := ℓ) V W w, ← tate_adj (ℓ := ℓ') V' W' w]
  apply (hv.mixed_adj hw).tate_eq (hv'.mixed_adj hw')
  have h := (av.adj ℓ ℓ' w).tprod aw
  exact h.mono fun v he ↦ by rw [← Rho.sum_roots, ← Rho.sum_roots, he]

lemma Rho.invDim_pull_of_range {G H L : Type} [Group G] [Group H] [Group L]
    (V : Rho G) {f : H →* G} {g : L →* G} (h : f.range = g.range) :
    (V.pull f).invDim = (V.pull g).invDim := by
  have e : (V.pull f).ρ.invariants = (V.pull g).ρ.invariants := by
    ext x
    change (∀ y, V.ρ (f y) x = x) ↔ ∀ y, V.ρ (g y) x = x
    rw [← Set.forall_mem_range (f := f) (p := fun y ↦ V.ρ y x = x),
        ← Set.forall_mem_range (f := g) (p := fun y ↦ V.ρ y x = x)]
    exact iff_of_eq (congrArg (fun s : Subgroup G ↦ ∀ y ∈ s, V.ρ y x = x) h)
  rw [invDim, invDim, e]

lemma Rho.homDim_pull_of_range {G H L : Type} [Group G] [Group H] [Group L]
    (V W : Rho G) {f : H →* G} {g : L →* G} (h : f.range = g.range) :
    (V.pull f).homDim (W.pull f) = (V.pull g).homDim (W.pull g) := by
  rw [homDim_eq_invDim, homDim_eq_invDim, ← pull_dual, ← pull_dual]
  exact (V.dual.tprod W).invDim_pull_of_range h

omit [Places K] in
lemma extension_for_open (H : Subgroup (Galois K)) (h : IsOpen (H : Set (Galois K))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L),
      (GalAbs.restrict i).toMonoidHom.range = H := by
  -- Compare `exists_prolong_fixed` in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Br/Descent.lean`.
  let L := IntermediateField.fixedField H
  have : FiniteDimensional K L := GalAbs.finite_fixedField H h
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective L.val
  refine ⟨L, inferInstance, NumberField.of_module_finite K L, inferInstance, i, ?_⟩
  rw [GalAbs.range_restrict, hi, IntermediateField.fieldRange_val]
  exact GalAbs.fixingSubgroup_fixedField H h

lemma IsPure.homDim_pull_eq
    (hv : Pure ℓ E w V) (hw : Pure ℓ E₂ w W)
    (hv' : Pure ℓ' E' w V') (hw' : Pure ℓ' E₂' w W')
    (av : Agree V V') (aw : Agree W W')
    (H : Subgroup (Galois K)) (h : IsOpen (H : Set (Galois K))) :
    (V.ss.pull H.subtype).homDim (W.ss.pull H.subtype) =
      (V'.ss.pull H.subtype).homDim (W'.ss.pull H.subtype) := by
  obtain ⟨L,_,_,_,i,hi⟩ := extension_for_open H h
  let := choices L
  let g := (GalAbs.restrict i).toMonoidHom
  have hg : g.range.FiniteIndex := by
    rw [show g.range = H from hi, Subgroup.finiteIndex_iff_finite_quotient]
    exact H.quotient_finite_of_isOpen h
  have he : H.subtype.range = g.range := H.range_subtype.trans hi.symm
  rw [Rho.homDim_pull_of_range V.ss W.ss he, Rho.homDim_pull_of_range V'.ss W'.ss he,
      ← (V.ss_pull g hg).homDim_eq (W.ss_pull g hg),
      ← (V'.ss_pull g hg).homDim_eq (W'.ss_pull g hg)]
  exact (hv.restrict i).homDim_eq (hw.restrict i) (hv'.restrict i) (hw'.restrict i)
    (av.restrict i hv.unram hv'.unram) (aw.restrict i hw.unram hw'.unram)

lemma IsPure.hom
    (hv : Pure ℓ E w V) (hw : Pure ℓ E₂ w W)
    (hv' : Pure ℓ' E' w V') (hw' : Pure ℓ' E₂' w W')
    (av : Agree V V') (aw : Agree W W') :
    Hom V V' W W' := by
  intro H h
  refine ⟨hv.homDim_pull_eq hw hv' hw' av aw H h, ?_⟩
  have hH : H.subtype.range.FiniteIndex := by
    rw [H.range_subtype, Subgroup.finiteIndex_iff_finite_quotient]
    exact H.quotient_finite_of_isOpen h
  have e := V.ss_pull H.subtype hH
  have e' := V'.ss_pull H.subtype hH
  rw [Rho.irred_iff, Rho.irred_iff (V'.pull _), e.homDim_eq e, e'.homDim_eq e',
      hv.homDim_pull_eq hv hv' hv' av av H h]

namespace Pole

lemma claim_standard (K : Type) [Field K] [NumberField K] [Places K] :
    Claim (standard K) := by
  refine ⟨exists_zeta K, fun ℓ _ ↦ ⟨?_, ?_⟩⟩
  · intro E α V h τ ht
    exact ⟨h.twisted ht, fun _ _ _ _ h' he ↦ h.mult_eq h' he ht⟩
  · intro w E E₂ V W hv hw ℓ' _ E' E₂' V' W' hv' hw' av aw
    exact hv.hom hw hv' hw' av aw

theorem goal : Goal canonical :=
  fun K _ _ ↦ letI := choices K; claim_standard K

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
