module

public import Mathlib.GroupTheory.OrderOfElement
public import OAI.NumberTheory.Langlands.Duality.EulerBasic
public import OAI.NumberTheory.Langlands.FRep.Perm
public import OAI.NumberTheory.Langlands.FRep.Proj
import Mathlib.Algebra.CharP.Lemmas
import OAI.NumberTheory.Langlands.Duality.Nilpotent
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Reduction through cyclic subgroups

Multiply an arbitrary finite group set by the space of cosets of a cyclic subgroup C.
If p does not divide |C| the resulting permutation representation is projective.
If p does divide |C| replace C by the subgroup of index p, filtering by powers of the
nilpotent operator (generator of C acting on the right) − 1.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open FRep

variable {G : Type} [Group G] [Finite G]
variable (I : Type) [Finite I] [MulAction G I]


omit [Finite G] in
private theorem proj_mask {k : Type} [Field k] [Fintype G] (d : I → k)
    (hd : ∀ i, ∑ g : G, d (g⁻¹ • i) = 1) :
    ∃ t, transfer (perm k G I) (perm k G I) t = .id _ := by
  let t : (I → k) →ₗ[k] (I → k) := {
    toFun x i := d i * x i
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm]
  }
  refine ⟨t, ?_⟩
  apply DFunLike.ext
  intro x
  rw [transfer_apply]
  change (∑ g : G, fun i => d (g⁻¹ • i) * x ((g⁻¹)⁻¹ • g⁻¹ • i)) = x
  ext
  simp [← Finset.sum_mul, hd]


theorem proj_cosets {k : Type} [Field k] (C : Subgroup G) (hc : (Nat.card C : k) ≠ 0) :
    (perm k G ((G ⧸ C) × I)).Proj := by
  classical
  intro _
  let d (q : G ⧸ C) := if q = ↑(1 : G) then (Nat.card C : k)⁻¹ else 0
  apply proj_mask _ (fun x => d x.1)
  rintro ⟨q, i⟩
  change ∑ g : G, d (g⁻¹ • q) = 1
  induction q using QuotientGroup.induction_on with
  | H h =>
    calc
      _ = ∑ g : G, if g ∈ C then (Nat.card C : k)⁻¹ else 0 := by
        symm
        refine Fintype.sum_bijective _ (Group.mulLeft_bijective h) _ _ fun g => ?_
        change _ = d ↑((h*g)⁻¹ * h)
        simp [d, QuotientGroup.eq]
      _ = 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        exact mul_inv_cancel₀ hc


open Subgroup

private theorem descend (a : G) {Y : Type} (f : G → Y)
    (h : ∀ g, f (g * a) = f g) :
    ∃ d : G ⧸ zpowers a → Y, ∀ g : G, d ↑g = f g := by
  refine ⟨Quotient.lift f ?_, fun _ => rfl⟩
  intro g k hg
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (QuotientGroup.leftRel_apply.mp hg)
  change a ^ n = _ at hn
  have : k = g * a ^ n := by rw [hn, mul_inv_cancel_left]
  rw [this]
  clear this hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, h, ih]

variable (p : ℕ) [Fact p.Prime]

local notation "P" a:max => perm (ZMod p) G ((G ⧸ zpowers a) × I)

private theorem link (a b y : G) (h : (↑(a*y) : G ⧸ zpowers b) = ↑y) :
    ∃ u : (P b).Hom (P a), ∀ x (g : G) i, u x (↑g,i) = x (↑(g*y),i) := by
  obtain ⟨d, hd⟩ := descend a (fun g => (↑(g*y) : G ⧸ zpowers b))
    (fun g => by rw [mul_assoc]; exact congrArg (g • ·) h)
  let l : (P b) →ₗ[ZMod p] (P a) := {
    toFun x j := x (d j.1, j.2)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  refine ⟨Hom.mk' _ _ l ?_, ?_⟩
  · intro g x
    apply funext
    rintro ⟨q,i⟩
    induction q using QuotientGroup.induction_on with
    | H k =>
      change x (g⁻¹ • d ↑k, g⁻¹ • i) = x (d ↑(g⁻¹ * k),g⁻¹ • i)
      rw [hd, hd, mul_assoc]
      rfl
  · intro x g i
    change x (d ↑g, i) = _
    rw [hd]


omit [Finite G] in
private theorem nil {X : FRep (ZMod p) G} (R : X.Hom X) (h : R ^ p = 1) :
    (R - 1) ^ p = 0 := by
  nontriviality X.Hom X
  have : CharP (X.Hom X) p := ⟨fun n => by
    rw [← map_natCast (algebraMap (ZMod p) (X.Hom X)), map_eq_zero, CharP.cast_eq_zero_iff _ p]⟩
  have e := (add_pow_char_of_commute p (Commute.one_right (R - 1))).symm
  rw [sub_add_cancel, h, one_pow] at e
  exact add_right_cancel (e.trans (zero_add _).symm)


variable {p I}
variable {δ : FRep (ZMod p) G → ℤ}

private theorem test {a : G} (x y : P a)
    (h : ∀ (g : G) i, x (↑g,i) = y (↑g,i)) : x = y := by
  apply funext
  rintro ⟨q,i⟩
  exact QuotientGroup.induction_on q (fun g => h g i)

private theorem shift_pow (a : G) (R : (P (a^p)).Hom (P (a^p)))
    (hr : ∀ x (g : G) i, R x (↑g,i) = x (↑(g*a),i)) : R ^ p = 1 := by
  apply DFunLike.ext
  intro x
  refine test _ _ fun g i => ?_
  have eq (n : ℕ) (k : G) :
      (R ^ n) x (↑k,i) = x (↑(k*a^n),i) := by
    induction n generalizing k with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ n ih =>
      rw [pow_succ', Representation.IntertwiningMap.mul_apply, hr, ih, pow_succ', mul_assoc]
  rw [eq, QuotientGroup.mk_mul_of_mem _ (mem_zpowers _)]
  rfl


private theorem step (hδ : IsAdditive δ) (a : G)
    (hd : (P (a^p)).dim = p * (P a).dim) :
    δ (P (a^p)) = p * δ (P a) := by
  have hR : (↑(a^p*a) : G ⧸ zpowers (a^p)) = ↑a := by
    rw [← pow_succ, pow_succ']
    exact QuotientGroup.mk_mul_of_mem _ (mem_zpowers _)
  obtain ⟨R, hr⟩ := link I p _ _ _ hR
  have hj0 : (↑(a^p*1) : G ⧸ zpowers a) = ↑(1 : G) := by
    rw [mul_one, ← one_mul (a^p)]
    exact QuotientGroup.mk_mul_of_mem _ (pow_mem (mem_zpowers _) _)
  obtain ⟨j, hj⟩ := link I p _ _ _ hj0
  simp only [mul_one] at hj
  refine nilpotent hδ (R - 1) _ (nil _ _ (shift_pow a R hr)) j ?_ ?_ hd
  · intro x y h
    exact test _ _ (fun g i => by rw [← hj x, ← hj y, h])
  · intro x hx
    have hx' : R x = x := sub_eq_zero.mp hx
    obtain ⟨d, hd⟩ := descend a (fun g i => x (↑g,i))
      (fun g => funext fun i => by rw [← hr x, hx'])
    refine ⟨fun t => d t.1 t.2, test _ _ (fun g i => ?_)⟩
    rw [hj]
    exact congrFun (hd g) i


variable (I)

theorem cyclic (hδ : IsAdditive δ) (hproj : ∀ X, X.Proj → δ X = 0) (a : G) :
    δ (P a) = 0 := by
  induction h : orderOf a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    subst n
    by_cases hp : p ∣ orderOf a
    · have lt : orderOf (a^p) < orderOf a := by
        rw [orderOf_pow_of_dvd (NeZero.ne p) hp]
        exact Nat.div_lt_self (orderOf_pos _) (Fact.out (p := p.Prime)).one_lt
      have hd (x : G) : orderOf x * (P x).dim = Nat.card G * Nat.card I := by
        rw [← Nat.card_zpowers, dim_perm, Nat.card_prod, ← mul_assoc]
        exact congrArg (· * _) (card_mul_index _)
      have hdim : (P (a^p)).dim = p * (P a).dim := by
        refine Nat.eq_of_mul_eq_mul_left (orderOf_pos (a^p)) ?_
        rw [hd, ← mul_assoc, orderOf_pow_of_dvd (NeZero.ne p) hp,
            Nat.div_mul_cancel hp, hd]
      have hzero : δ (P (a^p)) = 0 := ih _ lt _ rfl
      rw [step hδ a hdim] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast NeZero.ne p)
    · refine hproj _ (proj_cosets _ _ ?_)
      rwa [Nat.card_zpowers, Ne, CharP.cast_eq_zero_iff _ p]

