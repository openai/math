module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Minor
public import OAI.NumberTheory.HeckeWeil.T.Core.Shift

/-!
# Constraints preserved under extraction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
local notation "C" => k.tariff ht

/-- Upper bounds, cost inheritance and a burst rule: local extraction of
many disjoint identical copies yields a lower bound (at infinity the copies
pay a bonus reflecting the thermal Euclidean size). -/
structure Fair (p : Book E k.F) : Prop where
  upper {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    p.val L (k.emb ∘ T) ≤ H.val L T + (C).mass (k.emb ∘ T)
  inherit_bound {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {A a} (h : H.Cost L M A a) (T) :
    p.val M (mv (A.map k.emb) T) ≤ p.val L T + (a + (C).feeOp (A.map k.emb))
  burst {X Y I : Type} [Finite X] [Finite Y] [Fintype I] [Nonempty I]
      {L : Layout E X} {M : Layout E Y} (f : I → Y → X)
      (hf : ∀ i, M.Local L (f i))
      (inj : Function.Injective (Function.uncurry f))
      {T U} (eq : ∀ i, T ∘ f i = U) :
    p.val M U + ↑((C).c * Real.log (Fintype.card I)) ≤ p.val L T
  scalar {X : Type} [Finite X] (L : Layout E X) (a : k.F) (T) :
    p.val L (a • T) ≤ p.val L T + (C).scalar a

namespace Fair

open scoped Kronecker
variable {H k ht} {p : Book E k.F} (h : Fair H k ht p)
include h
variable {X Y : Type} [Finite X] [Finite Y]

lemma stable {L : Layout E X} {M : Layout E Y} {A a} (ha : H.Cost L M A a)
    {Z : Type} [Finite Z] [DecidableEq Z] (N : Layout E Z) (T) :
    p.val (M.prod N) (mv (A.map k.emb ⊗ₖ (1 : Matrix Z Z k.F)) T) ≤
      p.val (L.prod N) T + (a + (C).feeOp (A.map k.emb)) := by
  have b := h.inherit_bound (ha.kron_one N) T
  rw [show (A ⊗ₖ (1 : Matrix Z Z K)).map k.emb =
      A.map k.emb ⊗ₖ (1 : Matrix Z Z k.F) by ext; simp [Matrix.one_apply, apply_ite k.emb]] at b
  exact b.trans (add_le_add le_rfl (add_le_add le_rfl ((C).feeOp_kron_one _)))

lemma minor {w : ℝ} {q} (hq : Minor p w q) : Fair H k ht q where
  upper L T := (hq.le _ _).trans (h.upper L T)
  inherit_bound ha T := by
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    simpa only [mv_kron_tmul, one_mv, add_zero] using h.stable ha N (tmul T V)
  scalar L a T := by
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    rw [add_zero, show tmul (a • T) V = a • tmul T V from funext fun _ => mul_assoc ..]
    exact h.scalar ..
  burst := by
    intro X Y I _ _ _ _ L M f hf inj T U eq
    rw [← add_zero (q.val L T)]
    apply hq.lift
    intro Z _ N V
    rw [add_zero]
    refine h.burst (L := L.prod N) (M := M.prod N) (fun i yz => (f i yz.1, yz.2))
      (fun i _ _ _ e => ⟨hf i _ e.1, e.2⟩) ?_ ?_
    · rintro ⟨i, y, z⟩ ⟨j, y', z'⟩ he
      obtain ⟨g, rfl⟩ : f i y = f j y' ∧ z = z' := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (inj (a₁ := (i, y)) (a₂ := (j, y')) g)
      rfl
    · intro i
      rw [← eq i]; rfl

lemma pull {L : Layout E X} {M : Layout E Y} {f} (hf : M.Local L f)
    (inj : Function.Injective f) (T) :
    p.val M (T ∘ f) ≤ p.val L T := by
  simpa using h.burst (fun _ : Unit => f) (fun _ => hf)
    (fun _ _ e => Prod.ext (by subsingleton) (inj e)) (T := T) (fun _ => rfl)

lemma val_smul (L : Layout E X) (a : k.F) (T) :
    p.val L (a • T) = (C).scalar a + p.val L T := by
  rw [add_comm]
  apply le_antisymm (h.scalar ..)
  by_cases ha : a = 0
  · simp [ha]
  have g := add_le_add (h.scalar L a⁻¹ (a • T)) (le_refl ((C).scalar a))
  rwa [inv_smul_smul₀ ha, add_assoc, ← Tariff.scalar_mul, inv_mul_cancel₀ ha, Tariff.scalar_one,
    add_zero] at g

lemma val_zero (L : Layout E X) : p.val L 0 = ⊥ := by
  simpa using h.val_smul L 0 0

lemma eq_bot (hu : p.val (Layout.subsingle E Unit) 1 = 0) {L : Layout E X} {T} :
    p.val L T = ⊥ ↔ T = 0 := by
  refine ⟨fun hz => funext fun x => ?_, by rintro rfl; exact h.val_zero _⟩
  have le := h.pull ((Layout.subsingle E Unit).local_const L x)
    (Function.injective_of_subsingleton _) T
  rw [hz, show T ∘ (fun _ : Unit => x) = T x • (1 : Unit → k.F)
      from funext fun _ => (mul_one _).symm, h.val_smul, hu, add_zero] at le
  simpa using le

lemma free {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (ha : IsLocal L M A) (T) :
    p.val M (mv (A.map k.emb) T) ≤ p.val L T + (C).feeOp (A.map k.emb) := by
  simpa using h.inherit_bound (H.cost_free ha) T

lemma move (L : Layout E Y) (a b : E) (T) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X)) := by
  have e := h.inherit_bound (H.cost_move L a b) T
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mv] at e
  exact e.trans (add_le_add le_rfl (add_le_of_nonpos_right (C).feeOp_one))

end Fair

end OAI.NumberTheory.HeckeWeil.T
