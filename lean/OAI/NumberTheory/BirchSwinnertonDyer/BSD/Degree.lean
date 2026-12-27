module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Relative local degrees

Tower and sum formulas. At finite places: `FPlace.relDegree_eq` (e times f).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L]
  {M : Type} [Field M] [NumberField M] [Places M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

namespace Place

lemma relDegree_self (v : Place K) : v.relDegree K = 1 :=
  (IsCompletionTower.refl v).finrank.symm.trans (Module.finrank_self _)

variable (K) in
lemma relDegree_pos (w : Place L) : 0 < w.relDegree K := by
  let := w.completionAlg (K := K) rfl
  have h := w.isCompletionTower (K := K) rfl
  have := h.finiteDimensional
  rw [← h.finrank]
  exact Module.finrank_pos

lemma relDegree_rat (v : Place K) : v.relDegree ℚ = v.localDegree := by
  cases v with
  | finite v => exact v.isCompletionTower_rat.finrank.symm
  | infinite v => exact v.isCompletionTower_rat.finrank.symm

variable (K L) in
lemma relDegree_tower (w : Place M) :
    w.relDegree K = (w.below L).relDegree K * w.relDegree L := by
  let := w.completionAlg (K := K) rfl
  have h := w.isCompletionTower (K := K) rfl
  let := w.completionAlg (K := L) rfl
  have h' := w.isCompletionTower (K := L) rfl
  let := (w.below L).completionAlg (w.below_below K L)
  have t := (w.below L).isCompletionTower (w.below_below K L)
  have := t.scalarTower_trans h' h
  rw [← h.finrank, ← h'.finrank, ← t.finrank, Module.finrank_mul_finrank]

variable (K) in
lemma localDegree_tower (w : Place L) :
    w.localDegree = (w.below K).localDegree * w.relDegree K := by
  rw [← relDegree_rat, ← relDegree_rat]
  exact w.relDegree_tower ℚ K

namespace IsCompletionTower

variable {v : Place K} {w w' : Place L} [NormedAlgebra v.Completion w.Completion]
  [NormedAlgebra v.Completion w'.Completion]
  (h : v.IsCompletionTower w) (h' : v.IsCompletionTower w')
include h h'

lemma autCompletionTo_commutes (σ : Gal(L/K)) (e : σ • w = w') (x) :
    w.autCompletionTo σ e (algebraMap v.Completion w.Completion x) =
      algebraMap v.Completion w'.Completion x := by
  refine congrFun (v.dense.equalizer
    ((w.isometry_autCompletionTo σ e).continuous.comp (continuous_algebraMap _ _))
    (continuous_algebraMap _ _) (funext fun y => ?_)) x
  simp only [Function.comp_apply, h.comm, autCompletionTo_algebraMap,
    h'.comm, AlgEquiv.commutes]

end IsCompletionTower

lemma relDegree_smul (w : Place L) (σ : Gal(L/K)) :
    (σ • w).relDegree K = w.relDegree K := by
  let := w.completionAlg (K := K) rfl
  have h := w.isCompletionTower (K := K) rfl
  let := (σ • w).completionAlg (w.below_smul σ)
  have h' := (σ • w).isCompletionTower (w.below_smul σ)
  let e : w.Completion ≃ₐ[(w.below K).Completion] (σ • w).Completion :=
    { w.autCompletion σ with commutes' := h.autCompletionTo_commutes h' σ rfl }
  rw [← h.finrank, ← h'.finrank]
  exact e.toLinearEquiv.finrank_eq.symm

omit [NumberField K] [Places K] in
lemma localDegree_smul (w : Place L) (σ : Gal(L/K)) :
    (σ • w).localDegree = w.localDegree := by
  have : CharZero K := CharZero.of_module L
  rw [← relDegree_rat, ← relDegree_rat, ← restrictScalars_smul (K := ℚ), relDegree_smul]

variable (L)

lemma sum_relDegree (v : Place K) :
    ∑ w : {w : Place L // w.below K = v}, w.1.relDegree K = Module.finrank K L := by
  let f : (L →ₐ[K] AlgebraicClosure K) → {w : Place L // w.below K = v} :=
    fun i => ⟨v.over i,v.below_over i⟩
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, AlgHom.card] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro w _
  rw [← v.card_fiber_over w.property]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
    (fun _ => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))

lemma sum_localDegree (v : Place K) :
    ∑ w : {w : Place L // w.below K = v}, w.1.localDegree =
      v.localDegree * Module.finrank K L := by
  rw [← v.sum_relDegree L, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [localDegree_tower K, w.property]
variable {L} (K)

lemma card_stabilizer [IsGalois K L] (w : Place L) :
    Nat.card (MulAction.stabilizer Gal(L/K) w) = w.relDegree K := by
  let W := {w' : Place L // w'.below K = w.below K}
  have e : MulAction.orbit Gal(L/K) w = {w' | w'.below K = w.below K} := by
    ext w'
    constructor
    · rintro ⟨σ,rfl⟩
      exact w.below_smul σ
    · exact fun h => exists_smul_eq (Eq.symm h)
  have idx : (MulAction.stabilizer Gal(L/K) w).index = Fintype.card W := by
    rw [MulAction.index_stabilizer, e, ← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card (α := W)
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := W))
  calc
    _ = Module.finrank K L := by
      rw [← idx, Subgroup.index_mul_card, IsGalois.card_aut_eq_finrank]
    _ = ∑ w' : W, w'.1.relDegree K := (sum_relDegree _ _).symm
    _ = ∑ _ : W, w.relDegree K := by
      apply Finset.sum_congr rfl
      rintro ⟨w',h⟩ -
      obtain ⟨σ,rfl⟩ := exists_smul_eq h.symm
      exact w.relDegree_smul σ
    _ = _ := by simp

end Place

namespace FPlace

lemma relDegree_self (v : FPlace K) : v.relDegree K = 1 :=
  (Place.finite v).relDegree_self

variable (K) in
lemma relDegree_pos (w : FPlace L) : 0 < w.relDegree K :=
  (Place.finite w).relDegree_pos K

lemma relDegree_rat (v : FPlace K) : v.relDegree ℚ = v.localDegree :=
  (Place.finite v).relDegree_rat

variable (K L) in
lemma relDegree_tower (w : FPlace M) :
    w.relDegree K = (w.below L).relDegree K * w.relDegree L :=
  (Place.finite w).relDegree_tower K L

variable (K) in
lemma localDegree_tower (w : FPlace L) :
    w.localDegree = (w.below K).localDegree * w.relDegree K :=
  (Place.finite w).localDegree_tower K

lemma relDegree_smul (w : FPlace L) (σ : Gal(L/K)) :
    (σ • w).relDegree K = w.relDegree K :=
  (Place.finite w).relDegree_smul σ

variable (L) (v : FPlace K) [Fintype {w : FPlace L // w.below K = v}]

lemma sum_relDegree :
    ∑ w : {w : FPlace L // w.below K = v}, w.1.relDegree K = Module.finrank K L := by
  rw [← (Place.finite v).sum_relDegree L]
  exact Fintype.sum_equiv (Place.finiteFiberEquiv L v) _ _ (fun _ => rfl)

lemma sum_localDegree :
    ∑ w : {w : FPlace L // w.below K = v}, w.1.localDegree =
      v.localDegree * Module.finrank K L :=
  (Fintype.sum_equiv (Place.finiteFiberEquiv L v) _ _ (fun _ => rfl)).trans
    ((Place.finite v).sum_localDegree L)

end FPlace

namespace IPlace

lemma relDegree_self (v : IPlace K) : v.relDegree K = 1 :=
  (Place.infinite v).relDegree_self

variable (K) in
lemma relDegree_pos (w : IPlace L) : 0 < w.relDegree K :=
  (Place.infinite w).relDegree_pos K

lemma relDegree_rat (v : IPlace K) : v.relDegree ℚ = v.localDegree :=
  (Place.infinite v).relDegree_rat

variable (K L) in
lemma relDegree_tower (w : IPlace M) :
    w.relDegree K = (w.below L).relDegree K * w.relDegree L :=
  (Place.infinite w).relDegree_tower K L

variable (K) in
lemma localDegree_tower (w : IPlace L) :
    w.localDegree = (w.below K).localDegree * w.relDegree K :=
  (Place.infinite w).localDegree_tower K

lemma relDegree_smul (w : IPlace L) (σ : Gal(L/K)) :
    (σ • w).relDegree K = w.relDegree K :=
  (Place.infinite w).relDegree_smul σ

variable (L) (v : IPlace K) [Fintype {w : IPlace L // w.below K = v}]

lemma sum_relDegree :
    ∑ w : {w : IPlace L // w.below K = v}, w.1.relDegree K = Module.finrank K L := by
  rw [← (Place.infinite v).sum_relDegree L]
  exact Fintype.sum_equiv (Place.infiniteFiberEquiv L v) _ _ (fun _ => rfl)

lemma sum_localDegree :
    ∑ w : {w : IPlace L // w.below K = v}, w.1.localDegree =
      v.localDegree * Module.finrank K L :=
  (Fintype.sum_equiv (Place.infiniteFiberEquiv L v) _ _ (fun _ => rfl)).trans
    ((Place.infinite v).sum_localDegree L)

end IPlace

namespace FPlace

omit [NumberField K] [Places K] in
lemma localDegree_smul (w : FPlace L) (σ : Gal(L/K)) :
    (σ • w).localDegree = w.localDegree :=
  (Place.finite w).localDegree_smul σ

variable (K)

omit [NumberField K] [Places K] in
lemma decompOver_eq_stabilizer (w : FPlace L) :
    w.decompOver K = MulAction.stabilizer Gal(L/K) (Place.finite w) := by
  ext
  rw [mem_decompOver, MulAction.mem_stabilizer_iff, Place.smul_finite, Place.finite.injEq]

private lemma relDegree_galois [IsGalois K L] (w : FPlace L) :
    w.relDegree K = w.ramificationIdx K * w.inertiaDeg K := by
  rw [← card_decompOver, decompOver_eq_stabilizer, Place.card_stabilizer]

variable (M) in
private lemma relDegree_of_tower [IsGalois K M] (w : FPlace L) :
    w.relDegree K = w.ramificationIdx K * w.inertiaDeg K := by
  have := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨u,rfl⟩ := below_surjective L M w
  apply Nat.eq_of_mul_eq_mul_right (u.relDegree_pos L)
  rw [← relDegree_tower, relDegree_galois, relDegree_galois,
    u.ramificationIdx_tower K L, u.inertiaDeg_tower K L]
  exact mul_mul_mul_comm _ _ _ _

lemma relDegree_eq (w : FPlace L) :
    w.relDegree K = w.ramificationIdx K * w.inertiaDeg K := by
  let E := IntermediateField.normalClosure K L (AlgebraicClosure L)
  have := NumberField.of_module_finite K E
  have : IsGalois K E := ⟨⟩
  exact w.relDegree_of_tower K E

lemma localDegree_eq (w : FPlace L) :
    w.localDegree = w.ramificationIdx ℚ * w.inertiaDeg ℚ :=
  w.relDegree_rat.symm.trans (w.relDegree_eq ℚ)

end FPlace

lemma Place.IsCompletionTower.finrank_eq {v : FPlace K} {w : FPlace L}
    [NormedAlgebra v.Completion w.Completion] (h : v.IsCompletionTower w) :
    Module.finrank v.Completion w.Completion = w.ramificationIdx K * w.inertiaDeg K :=
  h.finrank.trans (w.relDegree_eq K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
