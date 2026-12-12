module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum

/-!
# Pricing the revealed tensor as the twist

Connect the presentations of the tensor in Theorem `t:mirrorbound`: prices via the
views of the central labels, and the explicit raw tensor given by twisting. We work
in nats here.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Raw tensor after the reveal at site `b`. -/
public abbrev rawAfter (q : ℕ) [Fact q.Prime] (n : ℕ) (S K₁ : Finset Plane)
    (b : Plane) : Raw (ZMod q) Plane :=
  Twist.mirrorRaw (ZMod q) (Subtype.val : K₁ → Plane) b S (ZMod q) n

variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane}

local notation "word" => Fin n → ZMod q
local notation "perm" => Equiv.Perm (Fin n)

/-- Place the labels into the explicit tensor coordinates. -/
def place (S K₁ : Finset Plane) (p : word × perm) :
    (Option K₁ → word) × (S → perm) :=
  (fun i => i.elim (permuted p) (fun _ => p.1), fun _ => p.2)

omit [Fact q.Prime] in
/-- Equality at the origin already determines the whole label by shared controls. -/
lemma base_center (hs : 0 ∈ S) (hk : 0 ∈ K₁) :
    (baseView q n S K₁).center = baseView q n S K₁ :=
  sup_eq_left.mpr (by
    rintro s p p' ⟨hw, hp⟩ rfl
    exact Prod.ext (hw hk) (hp hs))

lemma place_view (b : Plane) :
    (rawAfter q n S K₁ b).lay.view.comap (place S K₁) =
    baseView q n S K₁ ⊔ View.copy b permuted := by
  ext s p p'
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨⟨fun h => hw (some ⟨s, h⟩) rfl, fun h => hp ⟨s, h⟩ rfl⟩, hw none⟩
  · rintro ⟨⟨hw, hp⟩, hb⟩
    constructor
    · rintro (_ | i) he
      · exact hb he
      · exact hw (he ▸ i.property)
    · intro i he
      exact hp (he ▸ i.property)

omit [Fact q.Prime] in
lemma place_eq (x : Option K₁ → word) (y : S → perm) (Y : word) (π : perm) :
    place S K₁ (Y, π) = (x, y) ↔
      Y = x none ∘ π ∧ (∀ i, x none ∘ π = x (some i)) ∧ y = (fun _ => π) := by
  constructor
  · intro h
    obtain rfl : (place S K₁ (Y, π)).1 = x := congrArg Prod.fst h
    obtain rfl : (place S K₁ (Y, π)).2 = y := congrArg Prod.snd h
    simp [place, permuted, Function.comp_assoc]
  · rintro ⟨rfl, hi, rfl⟩
    refine Prod.ext (funext ?_) rfl
    rintro (_ | i)
    · simp [place, permuted, Function.comp_assoc]
    exact hi i

/-- Pushforward of coefficients reproduces the sum over permutations exactly:
for fixed permutation, the original word is forced by the permuted one. -/
lemma push_place (b : Plane) :
    View.push (place S K₁) 1 = (rawAfter q n S K₁ b).val := by
  funext ⟨x, y⟩
  rw [View.push_apply, Fintype.sum_prod_type_right]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  simp only [place_eq, ite_and, Pi.one_apply, tmul_apply]
  rw [Fintype.sum_ite_eq']
  split_ifs <;> simp

/-- Price after reveal. -/
public theorem center_after (J : PlanePrice (trivAV (ZMod q)))
    (hs : 0 ∈ S) (hk : 0 ∈ K₁) (b : Plane) :
    J.center (baseView q n S K₁ ⊔ View.copy b permuted) =
    J.real (rawAfter q n S K₁ b).lay (rawAfter q n S K₁ b).val := by
  unfold Price.center FlexPrice.real
  rw [View.center_sup_left, base_center hs hk,
    J.cost_realize _ _ (place_view b), push_place b]

/-- Price before reveal. -/
public theorem center_base (J : PlanePrice (trivAV (ZMod q)))
    (hs : 0 ∈ S) (hk : 0 ∈ K₁) :
    J.center (baseView q n S K₁) =
    Flat.width K₁ * (n * Real.log q) + Flat.width S * Real.log (Nat.card perm) := by
  let Y := View.copies K₁ (id : word → word)
  let P := View.copies S (id : perm → perm)
  rw [Price.center, base_center hs hk]
  rw [show baseView q n S K₁ = Y.prod P by rfl, J.cost_prod_one Y P]
  rw [J.cost_copies ⟨0, hk⟩, J.cost_copies ⟨0, hs⟩, ← WithBot.coe_add, WithBot.unbotD_coe]
  simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
