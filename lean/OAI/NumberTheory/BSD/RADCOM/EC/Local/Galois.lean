module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fix
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois and degree lemmas for our point fields
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM


namespace NF

theorem mem_fix_adjoin {S : Set KB} (h : S.Finite) (g : Gal(KB/ℚ)) :
    g ∈ (adjoin h).fix ↔ ∀ x ∈ S, g x = x := by
  rw [mem_fix]
  refine ⟨fun H x hx => H x (subset_adjoin h hx), ?_⟩
  intro H x hx
  change x ∈ IntermediateField.adjoin ℚ S at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem _ h => exact H _ h
  | algebraMap => exact g.commutes _
  | add _ _ _ _ h k => rw [map_add, h, k]
  | inv _ _ h => rw [map_inv₀, h]
  | mul _ _ _ _ h k => rw [map_mul, h, k]

theorem fix_normal_iff (F : NF) : F.fix.Normal ↔ IsGalois ℚ F :=
  InfiniteGalois.normal_iff_isGalois _

theorem restrict_eq_one (F : NF) [h : Normal ℚ F] (g : Gal(KB/ℚ)) :
    AlgEquiv.restrictNormalHom F g = 1 ↔ g ∈ F.fix :=
  (SetLike.ext_iff.mp (@IntermediateField.restrictNormalHom_ker _ _ _ _ _ F.field h)) g

theorem finrank_le_card (F : NF) [IsGalois ℚ F] {α : Type*} [Finite α]
    (f : Gal(KB/ℚ) → α) (sep : ∀ g h, f g = f h → g⁻¹ * h ∈ F.fix) :
    Module.finrank ℚ F ≤ Nat.card α := by
  rw [← IsGalois.card_aut_eq_finrank]
  choose t ht using AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F) KB
  refine Nat.card_le_card_of_injective (fun g => f (t g)) ?_
  intro g h H
  rw [← inv_mul_eq_one, ← ht g, ← ht h, ← map_inv, ← map_mul, F.restrict_eq_one]
  exact sep _ _ H

end NF

namespace Curve

variable (E : Curve)

theorem rational_iff_fix (F : NF) (P : E.Point KB) :
    P ∈ E.rational F ↔ ∀ g ∈ F.fix, E.gal g P = P := by
  rw [E.mem_rational, F.mem_iff_fix, F.mem_iff_fix]
  constructor
  · rintro ⟨hx, hy⟩ g hg
    exact Point.ext (by simp) (by rw [x_gal, hx g hg]) (by rw [y_gal, hy g hg])
  · intro h
    exact ⟨fun g hg => by rw [← E.x_gal, h g hg], fun g hg => by rw [← E.y_gal, h g hg]⟩

theorem rational_gal (F : NF) [IsGalois ℚ F] {P : E.Point KB}
    (hp : P ∈ E.rational F) (g : Gal(KB/ℚ)) :
    E.gal g P ∈ E.rational F := by
  rw [rational_iff_fix] at hp ⊢
  intro h hh
  have hn := (NF.fix_normal_iff F).mpr inferInstance
  have hf := hp _ (hn.conj_mem h hh g⁻¹)
  simpa [← E.gal_mul, ← mul_assoc] using congrArg (E.gal g) hf

theorem mem_fix_pointsField {S} (h : Set.Finite S) (g : Gal(KB/ℚ)) :
    g ∈ (E.pointsField h).fix ↔ ∀ P ∈ S, E.gal g P = P := by
  rw [pointsField, NF.mem_fix_adjoin]
  constructor
  · intro H P hp
    exact Point.ext (by simp)
      (by rw [x_gal]; exact H _ (.inl ⟨P,hp,rfl⟩))
      (by rw [y_gal]; exact H _ (.inr ⟨P,hp,rfl⟩))
  · rintro H _ (⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩)
    · rw [← E.x_gal, H P hp]
    · rw [← E.y_gal, H P hp]

theorem mem_fix_pointField (P : E.Point KB) (g : Gal(KB/ℚ)) :
    g ∈ (E.pointField P).fix ↔ E.gal g P = P := by
  rw [pointField, mem_fix_pointsField]; simp

theorem pointsField_galois {S} (h : Set.Finite S)
    (H : ∀ P ∈ S, ∀ g, E.gal g P ∈ E.rational (E.pointsField h)) :
    IsGalois ℚ (E.pointsField h) := by
  refine (NF.fix_normal_iff _).mp ⟨?_⟩
  intro g hg k
  rw [mem_fix_pointsField]
  intro P hp
  rw [mul_assoc, E.gal_mul, E.gal_mul, (E.rational_iff_fix ..).mp (H P hp k⁻¹) g hg,
    ← E.gal_mul, mul_inv_cancel, E.gal_one]

section Grid

variable (n : ℕ) [NeZero n]

theorem mem_fix_gridField (g : Gal(KB/ℚ)) :
    g ∈ (E.gridField n).fix ↔ ∀ P ∈ E.grid n, E.gal g P = P :=
  E.mem_fix_pointsField ..

instance : IsGalois ℚ (E.gridField n) :=
  E.pointsField_galois _ (fun P hp g => E.grid_le_rational n ((E.gal_grid g P).mpr hp))

theorem grid_gen : ∃ X ∈ E.grid n, ∃ Y ∈ E.grid n,
    ∀ P ∈ E.grid n, ∃ a b : ℕ, P = a • X + b • Y := by
  let f := E.gridPair n
  refine ⟨_, (f.symm (1,0)).property, _, (f.symm (0,1)).property, ?_⟩
  intro P hp
  let p : E.grid n := ⟨P,hp⟩
  have e : p = (f p).1.val • f.symm (1,0) + (f p).2.val • f.symm (0,1) := by
    apply f.injective
    rw [map_add, map_nsmul, map_nsmul, f.apply_symm_apply, f.apply_symm_apply]
    ext <;> simp [nsmul_eq_mul]
  exact ⟨_, _, congrArg Subtype.val e⟩

theorem gridField_degree :
    Module.finrank ℚ (E.gridField n) ≤ n ^ 4 := by
  obtain ⟨X,hX,Y,hY,gen⟩ := E.grid_gen n
  have H : Nat.card (E.grid n × E.grid n) = n ^ 4 := by
    rw [Nat.card_prod, nat_card_grid]
    ring
  rw [← H]
  refine NF.finrank_le_card _ (fun g => (⟨_, (E.gal_grid g X).mpr hX⟩,
    ⟨_, (E.gal_grid g Y).mpr hY⟩)) ?_
  intro g h e
  have x : E.gal g X = E.gal h X := congrArg (fun p => p.1.val) e
  have y : E.gal g Y = E.gal h Y := congrArg (fun p => p.2.val) e
  rw [mem_fix_gridField]
  intro P hp
  obtain ⟨a,b,rfl⟩ := gen P hp
  apply (E.gal g).injective
  rw [← gal_mul, mul_inv_cancel_left]
  simp only [map_add, map_nsmul, x, y]

end Grid

instance (k : ℕ) : IsGalois ℚ (E.dyadicField k) := by
  unfold dyadicField
  infer_instance

theorem dyadicField_degree (k : ℕ) :
    Module.finrank ℚ (E.dyadicField k) ≤ 2 ^ (4*k) := by
  rw [Nat.mul_comm, pow_mul]
  exact E.gridField_degree _

theorem eq_or_eq_neg_of_x_eq {F : Type*} [Field F] {P Q : E.Point F}
    (h : P = 0 ↔ Q = 0) (hx : P.x = Q.x) :
    P = Q ∨ P = -Q := by
  by_cases hp : P = 0
  · exact .inl (hp.trans (h.mp hp).symm)
  have hq : Q ≠ 0 := h.not.mp hp
  have hy : P.y ^ 2 = Q.y ^ 2 := by
    rw [Point.on hp, Point.on hq, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with y | y
  · exact .inl (Point.ext h hx y)
  · exact .inr (Point.ext (by simpa using h) (by simpa using hx) (by simpa using y))

theorem seed_conj (g : Gal(KB/ℚ)) :
    E.gal g E.seed = E.seed ∨ E.gal g E.seed = -E.seed := by
  obtain ⟨n, hn⟩ := E.seed_spec.2
  exact E.eq_or_eq_neg_of_x_eq (by simp) (by simp [hn])

instance : IsGalois ℚ E.seedField := by
  apply E.pointsField_galois (Set.finite_singleton _)
  rintro P (rfl : _ = _) g
  rcases E.seed_conj g with h|h <;> rw [h]
  · exact E.seed_rational
  · exact (E.rational _).neg_mem E.seed_rational

theorem seedField_degree : Module.finrank ℚ E.seedField ≤ 2 := by
  classical
  rw [show 2 = Nat.card Bool by simp]
  refine NF.finrank_le_card _ (fun g => decide (E.gal g E.seed = E.seed)) ?_
  intro g h e
  rw [seedField, mem_fix_pointField]
  apply (E.gal g).injective
  rw [← gal_mul, mul_inv_cancel_left]
  have t : E.gal g E.seed = E.seed ↔ E.gal h E.seed = E.seed := by simpa using e
  by_cases hg : E.gal g E.seed = E.seed
  · rw [t.mp hg, hg]
  · rw [(E.seed_conj g).resolve_left hg, (E.seed_conj h).resolve_left (t.not.mp hg)]

end Curve
end OAI.NumberTheory.BSD.RADCOM
