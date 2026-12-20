module
public import OAI.NumberTheory.HeckeWeil.AR.WithTop
public import Mathlib.Order.Zorn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Monoid separation for price extension

If an additive submonoid of a commutative monoid avoids an additive
semigroup of bad values, extend it to have additively closed
complement. Applied to pricing on a monoid with ℝ coordinate
(declaring all negative prices bad), this gives an additive extended-real price, with witnesses.
-/

namespace Separation
open OAI.NumberTheory.HeckeWeil.AR Set

variable {M : Type*} [AddCommMonoid M]

section
variable {bad : Set M} {q : AddSubmonoid M}

def Avoids (bad : Set M) (q : AddSubmonoid M) : Prop := ∀ x ∈ q, x ∉ bad

lemma extend (h : Avoids bad q) :
    ∃ r, q ≤ r ∧ Maximal (Avoids bad) r := by
  refine zorn_le_nonempty₀ {r | Avoids bad r} ?_ q h
  intro c hc ch a ha
  refine ⟨sSup c, fun x hx => ?_, fun _ => le_sSup⟩
  obtain ⟨_, hb, hx⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨a, ha⟩ ch.directedOn).mp hx
  exact hc hb x hx

lemma witness (h : Maximal (Avoids bad) q) {x : M} (hx : x ∉ q) :
    ∃ (n : ℕ), 0 < n ∧ ∃ y ∈ q, n • x + y ∈ bad := by
  let r := AddSubmonoid.closure {x} ⊔ q
  have hr : ¬ Avoids bad r := fun hr =>
    hx (h.2 hr le_sup_right ((show AddSubmonoid.closure {x} ≤ r from le_sup_left)
      (AddSubmonoid.subset_closure rfl)))
  unfold Avoids at hr
  push Not at hr
  obtain ⟨z, hz, hb⟩ := hr
  obtain ⟨w, hw, y, hy, rfl⟩ := AddSubmonoid.mem_sup.mp hz
  obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw
  cases n with
  | zero =>
    rw [zero_smul, zero_add] at hb
    exact (h.1 _ hy hb).elim
  | succ n => exact ⟨_, Nat.succ_pos _, y, hy, hb⟩

lemma complement (h : Maximal (Avoids bad) q)
    (add : ∀ x ∈ bad, ∀ y ∈ bad, x + y ∈ bad)
    {x y : M} (hx : x ∉ q) (hy : y ∉ q) :
    x + y ∉ q := by
  intro hxy
  have scale (z : M) (hz : z ∈ bad) (k : ℕ) (hk : 0 < k) : k • z ∈ bad := by
    induction k, hk using Nat.le_induction with
    | base => rwa [Nat.succ_eq_add_one, zero_add, one_smul]
    | succ _ _ ih => rw [succ_nsmul]; exact add _ ih _ hz
  obtain ⟨m, hm, u, hu, hx'⟩ := witness h hx
  obtain ⟨n, hn, v, hv, hy'⟩ := witness h hy
  have hb := add _ (scale _ hx' n hn) _ (scale _ hy' m hm)
  rw [smul_add, smul_add, add_add_add_comm, ← mul_smul, ← mul_smul,
    Nat.mul_comm, ← smul_add] at hb
  exact h.1 _ (add_mem (nsmul_mem hxy _) (add_mem (nsmul_mem hu _) (nsmul_mem hv _))) hb

end

def price (q : AddSubmonoid (M × ℝ)) (x : M) : WithTop ℝ :=
  sInf {c | c = ⊤ ∨ ∃ a : ℝ, (x, a) ∈ q ∧ ↑a = c}

variable {q : AddSubmonoid (M × ℝ)}

lemma le_price {x : M} {d : WithTop ℝ} (h : ∀ a : ℝ, (x, a) ∈ q → d ≤ ↑a) :
    d ≤ price q x := by
  refine le_csInf ⟨_, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨a, ha, rfl⟩)
  · exact le_top
  · exact h a ha

structure Cut (q : AddSubmonoid (M × ℝ)) : Prop where
  nonneg {x a} : (x, a) ∈ q → 0 ≤ a
  complement {p r} : p ∉ q → r ∉ q → p + r ∉ q

namespace Cut
variable (h : Cut q) {x : M} {a : ℝ}
include h

lemma price_le (ha : (x, a) ∈ q) : price q x ≤ ↑a := by
  refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨a, ha, rfl⟩)
  rintro _ (rfl | ⟨_, hb, rfl⟩)
  · exact le_top
  · exact WithTop.coe_nonneg.mpr (h.nonneg hb)

lemma not_mem (ha : (a : WithTop ℝ) < price q x) : (x, a) ∉ q :=
  fun hx => ha.not_ge (h.price_le hx)

lemma lower (ha : (x, a) ∉ q) : (a : WithTop ℝ) ≤ price q x := by
  refine le_price fun b hb => WithTop.coe_le_coe.mpr (le_of_not_gt fun e => ?_)
  have hn : (0, b - a) ∉ q := fun hn => (sub_neg.mpr e).not_ge (h.nonneg hn)
  exact h.complement hn ha (by rwa [Prod.mk_add_mk, zero_add, sub_add_cancel])

lemma price_add (x y : M) : price q (x + y) = price q x + price q y := by
  apply le_antisymm
  · cases e : price q y with
    | top => rw [WithTop.add_top]; exact le_top
    | coe c =>
      rw [WT.le_slide]
      refine le_price fun a ha => WT.le_slide.mp ?_
      rw [add_comm (↑a : WithTop ℝ), ← e, WT.le_slide]
      refine le_price fun b hb => WT.le_slide.mp ?_
      rw [← WithTop.coe_add, add_comm b]
      exact h.price_le (add_mem ha hb)
  · exact WT.lower_add fun _ _ ha hb => h.lower (h.complement (h.not_mem ha) (h.not_mem hb))

end OAI.NumberTheory.HeckeWeil.G.Separation.Cut
