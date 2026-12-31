module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive.LocalOrbit
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Local embeddings: all embeddings and orbit indexing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Function
open scoped Laurent.PAdic

variable (F : Type) [Field F] [NumberField F] (p : Nat.Primes)

abbrev Axis := Σ v : AbovePrime F p, Local v

def perm : Equiv.Perm (Axis F p) := Equiv.sigmaCongrRight next

variable {F p}

def point (σ : Axis F p) : F →ₐ[ℚ] CpUnram p :=
  (σ.2.toRingHom.comp (algebraMap ..)).toRatAlgHom

lemma frob_point (σ : Axis F p) (x) :
    Laurent.frob (point σ x) = point (perm F p σ) x := rfl

lemma norm_point (σ : Axis F p) (x) : ‖point σ x‖ = σ.1.1.toPlace.abv x :=
  ((isometry_emb _ σ.2).norm_map_of_map_zero (map_zero _) _).trans (Place.norm_algebraMap _ _)

variable (F p) in
lemma injective_point : Injective (point (F := F) (p := p)) := by
  intro a b e
  have ev : a.1 = b.1 := Subtype.ext (Place.finite.inj (Place.ext fun x => by
    rw [← norm_point a, ← norm_point b, e]))
  obtain ⟨v,σ⟩ := a
  obtain ⟨u,τ⟩ := b
  change v = u at ev
  subst u
  congr 1
  exact AlgHom.ext (v.1.toPlace.denseRange.induction_on ·
    (isClosed_eq (isometry_emb _ σ).continuous (isometry_emb _ τ).continuous)
    (DFunLike.congr_fun e))

private lemma onto {A B : Type} [Finite A] [Finite B] {f : A → B} (i : Injective f)
    (le : Nat.card B ≤ Nat.card A) : Bijective f := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [Fintype.bijective_iff_injective_and_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact ⟨i, le.antisymm' (Nat.card_le_card_of_injective f i)⟩

variable (h : ∀ v : AbovePrime F p, v.1.ramIdx ℚ = 1)
include h

lemma axes_over : Surjective (fun σ : Axis F p => σ.1) :=
  fun v => ⟨⟨v, (inhabited v (h v)).some⟩, rfl⟩

private lemma total :
    ∑ v : AbovePrime F p, v.1.inertiaDeg ℚ = Module.finrank ℚ F := by
  rw [← FinPlace.sum_ramIdx_mul_inertiaDeg F (FinPlace.ratEquiv.symm p)]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => ?_) _ _ (fun v => ?_)
  · rw [FinPlace.restrict_rat, FinPlace.ratEquiv.symm.injective.eq_iff]
  · change _ = v.1.ramIdx ℚ * v.1.inertiaDeg ℚ
    rw [h v,one_mul]

lemma axes_count : Nat.card (Axis F p) = Module.finrank ℚ F := by
  refine le_antisymm ((Nat.card_le_card_of_injective _ (injective_point F p)).trans
    (card_algHom_le_finrank ..)) ?_
  rw [← total h, Axis, Nat.card_sigma]
  exact Finset.sum_le_sum fun v _ => size_lower v (h v)

lemma point_bijective : Bijective (point (F := F) (p := p)) :=
  onto (injective_point F p) ((card_algHom_le_finrank ..).trans (axes_count h).ge)

private lemma size (v : AbovePrime F p) : Nat.card (Local v) = v.1.inertiaDeg ℚ := by
  have c := (total h).trans (axes_count h).symm
  rw [Axis, Nat.card_sigma] at c
  exact ((Finset.sum_eq_sum_iff_of_le (fun u _ => size_lower u (h u))).mp c v
    (Finset.mem_univ _)).symm

private lemma transitive (v : AbovePrime F p) (σ τ : Local v) :
    ∃ i : ℤ, (next v ^ i) σ = τ := by
  have c := period_lower v σ
  rw [← orbit_card, ← size h] at c
  obtain ⟨⟨τ,ht⟩,rfl⟩ := (onto Subtype.val_injective c).surjective τ
  exact ht

omit h in
private lemma perm_zpow (v : AbovePrime F p) (σ : Local v) (i : ℤ) :
    (perm F p ^ i) ⟨v,σ⟩ = ⟨v, (next v ^ i) σ⟩ := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one,
      Equiv.Perm.mul_apply, ih]
    rfl
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, ih]
    rfl

lemma fiber {σ τ : Axis F p} :
    σ.1 = τ.1 ↔ ∃ i : ℤ, (perm F p ^ i) σ = τ := by
  obtain ⟨v,σ⟩ := σ
  constructor
  · obtain ⟨w,τ⟩ := τ
    intro e
    change v = w at e
    subst w
    obtain ⟨i,h'⟩ := transitive h v σ τ
    exact ⟨i, by rw [perm_zpow,h']⟩
  · rintro ⟨i,rfl⟩
    rw [perm_zpow]

lemma period_axis (σ : Axis F p) : minimalPeriod (perm F p) σ = σ.1.1.inertiaDeg ℚ := by
  obtain ⟨v,σ⟩ := σ
  refine Eq.trans (b := minimalPeriod (next v) σ) ?_ ?_
  · apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro i
    have e := perm_zpow v σ i
    rw [zpow_natCast, zpow_natCast] at e
    change ((perm F p) ^ i) ⟨v,σ⟩ = _ ↔ (next v ^ i) σ = σ
    simp [e]
  · apply le_antisymm _ (period_lower v σ)
    change _ ≤ v.1.inertiaDeg ℚ
    rw [← orbit_card, ← size h]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive
