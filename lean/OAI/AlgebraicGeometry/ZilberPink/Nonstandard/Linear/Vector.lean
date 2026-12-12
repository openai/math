module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.External
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Tactic

/-!
# Internal and external vectors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

/-- Evaluation rule. -/
@[linStar]
lemma asVec_apply [M : World] (K I : Type) [Nonempty K] [FrameIx I]
    (x : iVec K I) (a : I) :
    asVec K I x a = ☆(x ⬡(toIx I a)) := rfl

variable (K : Type)
section
variable [Nonempty K]

lemma asVec_injective : ∀ᵂ M, ∀ (I : Type) [FrameIx I], Injective (asVec K I) := by
  eventually M =>
  intro I _ x y h
  have h' : ∀ a : (ixOf I).E, ☆(x a) = ☆(y a) := by
    rintro a
    obtain ⟨b, rfl⟩ := (toIx I).surjective a
    exact congrFun h b
  transfer [h']
  exact funext h'

lemma asVec_eq : ∀ᵂ M, ∀ (I : Type) [FrameIx I] (x y : iVec K I),
    asVec K I x = asVec K I y ↔ x = y := by
  eventually M =>
  intro I _ x y
  exact (‡(asVec_injective K) I).eq_iff

lin_rule asVec_eq

lemma asVec_update : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I]
    (x : iVec K I) (a : I) (k : ★ K),
    update (asVec K I x) a k = asVec K I ☆(update x ⬡(toIx I a) k) := by
  eventually M =>
  intro I _ _ x a k
  ext b
  by_cases h : b = a
  · subst b
    rw [update_self]
    lin_transfer
    rw [update_self]
  · rw [update_of_ne h]
    lin_transfer [(toIx I).injective.ne h]
    exact fun h => (update_of_ne h ..).symm

lin_rule asVec_update

lemma asVec_interpolate :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] (f : I → ★ K) (s : Set I), s.Finite →
      ∃ x, Set.EqOn (asVec K I x) f s := by
  eventually M =>
  intro I _ f s hs
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨☆(fun _ => Classical.ofNonempty), Set.eqOn_empty ..⟩
  | @insert a s _ _ ih =>
    obtain ⟨x,hx⟩ := ih
    have h : Set.EqOn (update (asVec K I x) a (f a)) f (insert a s) := by
      intro b hb
      by_cases e : b = a
      · subst b; rw [update_self]
      · rw [update_of_ne e]
        exact hx (hb.resolve_left e)
    rw [‡(asVec_update K)] at h
    exact ⟨_, h⟩

lemma asVec_surjective :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I], Surjective (asVec K I) := by
  eventually M =>
  intro I _ _ f
  obtain ⟨x,h⟩ := ‡(asVec_interpolate K) I f _ Set.finite_univ
  exact ⟨x, funext fun _ => h (Set.mem_univ _)⟩

lemma forall_asVec : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I]
    (p : (I → ★ K) → Prop),
    (∀ x, p x) ↔ (∀ x, p (asVec K I x)) := by
  eventually M =>
  intro I _ _ p
  exact (‡(asVec_surjective K) I).forall

lemma exists_asVec : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I]
    (p : (I → ★ K) → Prop),
    (∃ x, p x) ↔ (∃ x, p (asVec K I x)) := by
  eventually M =>
  intro I _ _ p
  exact (‡(asVec_surjective K) I).exists

lin_bill forall_asVec
lin_bill exists_asVec

attribute [linStar↓] forall_asVec.linRule exists_asVec.linRule

end

lemma asVec_zero [Zero K] : ∀ᵂ M, ∀ (I : Type) [FrameIx I],
    (0 : I → ★ K) = asVec K I (☆0 : iVec K I) := by
  eventually M =>
  intro I _
  ext a
  change 0 = _
  lin_transfer
  rfl

lemma asVec_add [Nonempty K] [Add K] : ∀ᵂ M, ∀ (I : Type) [FrameIx I]
    (x y : iVec K I),
    asVec K I x + asVec K I y = asVec K I ☆(x + y) := by
  eventually M =>
  intro I _ x y
  ext a
  rw [Pi.add_apply]
  lin_transfer
  rfl

lin_rule asVec_zero, asVec_add

lemma asVec_neg [Nonempty K] [Neg K] : ∀ᵂ M, ∀ (I : Type) [FrameIx I]
    (x : iVec K I),
    -asVec K I x = asVec K I ✧(-x) := by
  eventually M =>
  intro I _ x
  ext a
  rw [Pi.neg_apply]
  lin_transfer
  rfl

lemma asVec_sub [Nonempty K] [Sub K] : ∀ᵂ M, ∀ (I : Type) [FrameIx I]
    (x y : iVec K I),
    asVec K I x - asVec K I y = asVec K I ✧(x - y) := by
  eventually M =>
  intro I _ x y
  ext a
  rw [Pi.sub_apply]
  lin_transfer
  rfl

lemma asVec_smul (R : Type) [Nonempty K] [SMul R K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] (a : ★ R) (x : iVec K I),
    a • asVec K I x = asVec K I ✧(a • x) := by
  eventually M =>
  intro I _ a x
  ext b
  rw [Pi.smul_apply]
  lin_transfer
  rfl

lin_rule asVec_neg, asVec_sub, asVec_smul

lemma asVec_single [Zero K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I] (a : I) (x : ★ K),
    Pi.single a x = asVec K I ✧(Pi.single ⬡(toIx I a) x) := by
  eventually M =>
  intro I _ _ a x
  change update (0 : I → ★ K) a x = _
  lin_transfer
  rfl

lin_rule asVec_single

lemma asVec_sum [AddCommMonoid K] :
    ∀ᵂ M, ∀ [HasAddCommMonoid M K] (I : Type) [FrameIx I] [Fintype I]
      (x : iVec K I), ∑ a, asVec K I x a = ☆(∑ a, x a) := by
  eventually M =>
  intro _ I _ _
  classical
  suffices ∀ f : I → ★ K, ∀ x, asVec K I x = f → ∑ a, f a = ☆(∑ a, x a) from
    fun x => this _ x rfl
  intro f
  induction f using Pi.single_induction with
  | zero =>
    intro x h
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    lin_transfer [h]
    rintro rfl
    simp
  | add f g ihf ihg =>
    intro x h
    have surj := ‡(asVec_surjective K) I
    obtain ⟨y,rfl⟩ := surj f
    obtain ⟨z,rfl⟩ := surj g
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [ihf y rfl, ihg z rfl]
    lin_transfer [h]
    rintro rfl
    simp [Finset.sum_add_distrib]
  | single a k =>
    intro x h
    rw [show (∑ b, (Pi.single a k : I → ★ K) b) = k by simp [Pi.single_apply]]
    lin_transfer [h]
    rintro rfl
    simp [Pi.single_apply]

lemma asVec_one [One K] : ∀ᵂ M, ∀ (I : Type) [FrameIx I],
    (1 : I → ★ K) = asVec K I (☆1 : iVec K I) := by
  eventually M =>
  intro I _
  ext a
  change 1 = _
  lin_transfer
  rfl

lemma asVec_mul [Nonempty K] [Mul K] : ∀ᵂ M, ∀ (I : Type) [FrameIx I]
    (x y : iVec K I),
    asVec K I x * asVec K I y = asVec K I ☆(x * y) := by
  eventually M =>
  intro I _ x y
  ext a
  rw [Pi.mul_apply]
  lin_transfer
  rfl

lin_rule asVec_one, asVec_mul

lemma asVec_mulSingle [One K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I] (a : I) (x : ★ K),
    Pi.mulSingle a x = asVec K I ✧(Pi.mulSingle ⬡(toIx I a) x) := by
  eventually M =>
  intro I _ _ a x
  change update (1 : I → ★ K) a x = _
  lin_transfer
  rfl

lin_rule asVec_mulSingle

lemma asVec_prod [CommMonoid K] :
    ∀ᵂ M, ∀ [HasCommMonoid M K] (I : Type) [FrameIx I] [Fintype I]
      (x : iVec K I), ∏ a, asVec K I x a = ☆(∏ a, x a) := by
  eventually M =>
  intro _ I _ _
  classical
  suffices ∀ f : I → ★ K, ∀ x, asVec K I x = f → ∏ a, f a = ☆(∏ a, x a) from
    fun x => this _ x rfl
  intro f
  induction f using Pi.mulSingle_induction with
  | one =>
    intro x h
    simp only [Pi.one_apply, Finset.prod_const_one]
    lin_transfer [h]
    rintro rfl
    simp
  | mul f g ihf ihg =>
    intro x h
    have surj := ‡(asVec_surjective K) I
    obtain ⟨y,rfl⟩ := surj f
    obtain ⟨z,rfl⟩ := surj g
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]
    rw [ihf y rfl, ihg z rfl]
    lin_transfer [h]
    rintro rfl
    simp [Finset.prod_mul_distrib]
  | mulSingle a k =>
    intro x h
    rw [show (∏ b, (Pi.mulSingle a k : I → ★ K) b) = k by simp [Pi.mulSingle_apply]]
    lin_transfer [h]
    rintro rfl
    simp [Pi.mulSingle_apply]

lin_bill asVec_sum
lin_bill asVec_prod
attribute [linStar↓] asVec_sum.linRule asVec_prod.linRule

lemma asVec_dot [AddCommMonoid K] [Mul K] :
    ∀ᵂ M, ∀ [HasAddCommMonoid M K] (I : Type) [FrameIx I] [Fintype I]
      (x y : iVec K I), asVec K I x ⬝ᵥ asVec K I y = ☆(x ⬝ᵥ y) := by
  eventually M =>
  intro _ I _ _ x y
  change Finset.sum Finset.univ (asVec K I x * asVec K I y) = _
  rw [‡(asVec_mul K)]
  lin_transfer
  rfl

lin_rule asVec_dot

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
