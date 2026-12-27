module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Nesbitt
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.Maschke


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug
noncomputable section

namespace Lift

open Module

variable {J X Y k : Type} [Group J] [Field k]
    (p : J →* Equiv.Perm X) (q : J →* Equiv.Perm Y)

variable (k)

def invariants : Submodule k (X → k) where
  carrier := {x | ∀ g, perm (p g) x = x}
  zero_mem' g := map_zero _
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  smul_mem' _ _ h g := by rw [map_smul, h g]

open MulAction in
lemma sum_fixed [Fintype J] [Fintype X] :
    ∑ g, (fixed (p g)).card = finrank k (invariants k p) * Fintype.card J := by
  classical
  let := MulAction.compHom X p
  let proj := Quotient.mk (orbitRel J X)
  -- Invariant vectors correspond to functions on the orbits.
  let f : (Quotient (orbitRel J X) → k) →ₗ[k] (invariants k p) := {
    toFun v := ⟨v ∘ proj, fun g => by
      funext i
      obtain ⟨j, rfl⟩ := (p g).surjective i
      rw [perm_at]
      have : proj (p g j) = proj j := Quotient.sound ⟨g, rfl⟩
      exact congrArg v this.symm⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have bij : Function.Bijective f := by
    constructor
    · intro v w e
      exact funext fun a => Quotient.inductionOn a
        (fun i => congrFun (congrArg Subtype.val e) i)
    · rintro ⟨x, hx⟩
      have hr : ∀ i j, orbitRel J X i j → x i = x j := by
        rintro _ j ⟨g, rfl⟩
        exact (congrFun (hx g).symm _).trans (perm_at _ _ _)
      exact ⟨Quotient.lift x hr, Subtype.ext rfl⟩
  rw [← (LinearEquiv.ofBijective f bij).finrank_eq, finrank_fintype_fun_eq_card,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (mem_fixed _))

variable {k}

lemma sum_eq [Fintype J] [Fintype X] [Fintype Y] (e : (X → k) ≃ₗ[k] (Y → k))
    (h : ∀ g x, e (perm (p g) x) = perm (q g) (e x)) :
    ∑ g, (fixed (p g)).card = ∑ g, (fixed (q g)).card := by
  have map : (invariants k p).map e.toLinearMap = invariants k q := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩ g
      exact (h _ _).symm.trans (congrArg e (hx g))
    · intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, fun g => e.injective ((h _ _).trans (hy g)), rfl⟩
  rw [sum_fixed k p, sum_fixed k q, (e.ofSubmodules _ _ map).finrank_eq]

lemma recover {ι : Type} [Fintype ι] (f g : ι → ℕ) (a : ι)
    (h : ∑ i, f i = ∑ i, g i)
    (d : ∀ i, f i = g i ∨ (f i = f a ∧ g i = g a)) : f a = g a := by
  rcases le_total (f a) (g a) with l | l
  · refine (Finset.sum_eq_sum_iff_of_le (fun i _ => ?_)).mp h a (Finset.mem_univ a)
    rcases d i with e | ⟨e₁, e₂⟩
    · exact e.le
    rwa [e₁, e₂]
  · refine ((Finset.sum_eq_sum_iff_of_le (fun i _ => ?_)).mp h.symm a (Finset.mem_univ a)).symm
    rcases d i with e | ⟨e₁, e₂⟩
    · exact e.ge
    rwa [e₁, e₂]

open Subgroup

lemma same [Fintype X] {a b : J} (h : zpowers a = zpowers b) :
    fixed (p a) = fixed (p b) := by
  ext x
  rw [mem_fixed, mem_fixed]
  have step {s t : J} (l : zpowers s ≤ zpowers t) (hx : p t x = x) : p s x = x := by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (zpowers_le.mp l)
    rw [map_zpow]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx n
  exact ⟨step h.ge, step h.le⟩

/-- Recover ordinary fixed-point counts in order of size of the cyclic subgroup.
The sums over the subgroup are equal. At non-generators the two terms agree
by induction. At generators the fixed points don't depend on the choice of
generator; hence these terms agree too. -/
lemma fixed_eq [Finite J] [Fintype X] [Fintype Y] (e : (X → k) ≃ₗ[k] (Y → k))
    (h : ∀ g x, e (perm (p g) x) = perm (q g) (e x)) (a : J) :
    (fixed (p a)).card = (fixed (q a)).card := by
  induction n : Nat.card (zpowers a) using Nat.strong_induction_on generalizing a with
  | h _ ih =>
    let := Fintype.ofFinite (zpowers a)
    refine recover (ι := zpowers a) (fun i => (fixed (p i)).card) (fun i => (fixed (q i)).card)
      ⟨a, mem_zpowers a⟩ (sum_eq (p.comp (zpowers a).subtype) (q.comp (zpowers a).subtype)
        e (fun g => h g)) ?_
    rintro ⟨b, hb⟩
    rcases lt_or_ge (Nat.card (zpowers b)) (Nat.card (zpowers a)) with l | l
    · exact Or.inl (ih _ (n ▸ l) b rfl)
    · have z := eq_of_le_of_card_ge (zpowers_le.mpr hb) l
      exact Or.inr ⟨congrArg Finset.card (same p z), congrArg Finset.card (same q z)⟩

def rep : Representation ℚ J (X → ℚ) where
  toFun g := perm (p g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

lemma rational [Finite J] [Fintype X] [Fintype Y] (e : (X → k) ≃ₗ[k] (Y → k))
    (h : ∀ g x, e (perm (p g) x) = perm (q g) (e x)) :
    Nonempty ((rep p).Equiv (rep q)) := by
  refine Representation.equiv_of_trace_eq (fun g => ?_)
  change LinearMap.trace ℚ _ (perm (p g)) = LinearMap.trace ℚ _ (perm (q g))
  rw [trace_perm, trace_perm, fixed_eq p q e h]

end Lift

/-- Isomorphism of permutation modules over any field implies isomorphism over ℚ.
No compatibility with the given isomorphism is asserted. -/
public lemma lift {J X Y k : Type} [Group J] [Finite X] [Finite Y] [Field k]
    (p : J →* Equiv.Perm X) (q : J →* Equiv.Perm Y)
    (e : (X → k) ≃ₗ[k] (Y → k)) (h : ∀ g x, e (perm (p g) x) = perm (q g) (e x)) :
    ∃ f : (X → ℚ) ≃ₗ[ℚ] (Y → ℚ), ∀ g x, f (perm (p g) x) = perm (q g) (f x) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let H := (p.prod q).range
  let p' := (MonoidHom.fst _ _).comp H.subtype
  let q' := (MonoidHom.snd _ _).comp H.subtype
  have h' : ∀ g x, e (perm (p' g) x) = perm (q' g) (e x) := by
    rintro ⟨_, a, rfl⟩ x
    exact h a x
  obtain ⟨f⟩ := Lift.rational p' q' e h'
  exact ⟨f.toLinearEquiv, fun g x => f.isIntertwining _ _ ((p.prod q).rangeRestrict g) x⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug
