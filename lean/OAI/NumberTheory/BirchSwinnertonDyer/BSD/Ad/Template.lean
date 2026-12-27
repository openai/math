module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Output


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open CAT
variable {A B : Slot} [Live A] [Live B] {l u r s : ℝ}

namespace Ambient

variable (a : Ambient)

theorem admitted_ghzGen (h : a.Rated A) (F : Fan) :
    (a.env.gen (a.ghzGen A F)).Admitted := by exact impl_admitted_ghzGen a h F

theorem ofProg_ghzGen (h : a.Rated A) (F : Fan) :
    Cloud.ofProg (a.env.gen (a.ghzGen A F)) = (a.ghz A F.lo F.hi).val := by exact impl_ofProg_ghzGen a h F

theorem admitted_qGen (h : a.Rated A) (t : ℝ) :
    (a.env.gen (a.qGen A t)).Admitted := by exact impl_admitted_qGen a h t

theorem ofProg_qGen (h : a.Rated A) (t : ℝ) :
    Cloud.ofProg (a.env.gen (a.qGen A t)) = (a.q A t).val := by exact impl_ofProg_qGen a h t

/-- Closed half-plane metric. -/
theorem dist_ghz_sq (A : Slot) [Live A] (h : l ≤ u) (k : r ≤ s) :
    dist (a.ghz A l u) (a.ghz A r s) ^ 2 =
      a.rate A / 2 * ((l - r) ^ 2 + (u - s) ^ 2) := by exact impl_dist_ghz_sq a A h k

@[simp] theorem perm_ghz (σ : Reindex A B) (l u : ℝ) :
    σ ◂ₛ (a.ghz A l u) = a.ghz B l u := by exact impl_perm_ghz a σ l u

theorem ten_ghz (h : a.Rated A) (k : a.Rated B) (l u : ℝ) :
    a.ghz A l u ⊗ₛ a.ghz B l u = a.ghz (A * B) l u := by exact impl_ten_ghz a h k l u

theorem unitary_q (g : Gate a.env A A) (hg : g.change.Unitary) (t : ℝ) :
    (a.q A t).act g = a.q A t := by exact impl_unitary_q a g hg t

end Ambient

namespace Core.Taps

variable {a : Ambient} {x : Core a.env A}

/-- Any diagonal phase on the label preserves the template product. -/
theorem diagonal (h : x.Taps l u)
    (g : Gate a.env A A) (hg : g.change.Unitary)
    (hd : ∀ i a b, a ≠ b → g.mat i a b = 0) :
    x.act g = x := by exact impl_diagonal h g hg hd

/-- Use tapped labels to control permutations of target template. -/
theorem control (h : x.Taps l u) (hb : a.Rated B)
    (σ : Reindex (A * B) (A * B)) (hσ : ∀ i p, (σ i p).1 = p.1) :
    σ ◂ₛ (x ⊗ₛ a.ghz B l u) = x ⊗ₛ a.ghz B l u := by exact impl_control h hb σ hσ

/-- Use tapped labels to control unitaries of target wire. -/
theorem wire (h : x.Taps l l) (hb : a.Rated B)
    (g : Gate a.env (A * B) (A * B)) (hg : g.change.Unitary)
    (hc : ∀ i (p q : (A * B) i), p.1 ≠ q.1 → g.mat i p q = 0) :
    (x ⊗ₛ a.q B l).act g = x ⊗ₛ a.q B l := by exact impl_wire h hb g hg hc

theorem controlL (h : x.Taps l u) (hb : a.Rated B)
    (σ : Reindex (B * A) (B * A)) (hσ : ∀ i p, (σ i p).2 = p.2) :
    σ ◂ₛ (a.ghz B l u ⊗ₛ x) = a.ghz B l u ⊗ₛ x := by
  apply (isometry_perm (.swap B A)).injective
  rw [ten_swap, ← ten_swap x, ← perm_trans, ← perm_trans]
  exact h.control hb _ (fun i p => hσ i (p.2,p.1))

theorem wireL (h : x.Taps l l) (hb : a.Rated B)
    (g : Gate a.env (B * A) (B * A)) (hg : g.change.Unitary)
    (hc : ∀ i (p q : (B * A) i), p.2 ≠ q.2 → g.mat i p q = 0) :
    (a.q B l ⊗ₛ x).act g = a.q B l ⊗ₛ x := by
  apply (isometry_perm (.swap B A)).injective
  rw [ten_swap, ← ten_swap x, Core.perm, Core.perm, ← act_trans, ← act_trans]
  apply h.wire hb
  · simp only [Gate.trans_change, Gate.perm_change]
    repeat' first | apply BasisChange.Unitary.mul | exact .perm _ | assumption
  intro i p q ne
  simp
  exact hc i _ _ ne

end Core.Taps

namespace Ambient

variable (a : Ambient)

theorem dist_q_sq (A : Slot) [Live A] (t u : ℝ) :
    dist (a.q A t) (a.q A u) ^ 2 = a.rate A * (t-u)^2 := by
  rw [q,q,dist_ghz_sq _ _ le_rfl le_rfl]; ring

theorem mix_ghz (A : Slot) [Live A] (h : l ≤ u) (k : r ≤ s) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    mix t (a.ghz A l u) (a.ghz A r s) = a.ghz A ((1-t)*l+t*r) ((1-t)*u+t*s) := by
  have t0 := ht.1
  have t1 := sub_nonneg.mpr ht.2
  have o : (1-t)*l+t*r ≤ (1-t)*u+t*s := by gcongr
  refine (IsMix.eq_mix ⟨?_,?_⟩ ht).symm <;>
    apply le_of_sq_le_sq _ (mul_nonneg (by assumption) dist_nonneg)
  · rw [mul_pow, dist_ghz_sq _ _ h o, dist_ghz_sq _ _ h k]
    exact le_of_eq (by ring)
  · rw [mul_pow, dist_ghz_sq _ _ o k, dist_ghz_sq _ _ h k]
    exact le_of_eq (by ring)

theorem mix_q (A : Slot) [Live A] (r s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    mix t (a.q A r) (a.q A s) = a.q A ((1-t)*r+t*s) :=
  mix_ghz _ _ le_rfl le_rfl ht

theorem ten_q (h : a.Rated A) (k : a.Rated B) (t : ℝ) :
    a.q A t ⊗ₛ a.q B t = a.q (A * B) t :=
  a.ten_ghz h k t t

@[simp] theorem perm_q (σ : Reindex A B) (t : ℝ) :
    σ ◂ₛ (a.q A t) = a.q B t := a.perm_ghz σ t t

@[simp] theorem q_zero (A : Slot) [Live A] : a.q A 0 = 0 := by
  by_cases h : a.Rated A
  · apply Core.ext
    rw [← a.ofProg_qGen h, qGen_zero]
    exact Cloud.ofProg_zero
  · simp [q,ghz,h]

theorem dist_q_ghz_sq (A : Slot) [Live A] (t l u : ℝ) :
    dist (a.q A t) (a.ghz A l u) ^ 2 =
      a.rate A / 2 * ((t - l) ^ 2 + (t - u) ^ 2) := by
  rw [q]
  rcases le_total l u with h|h
  · rw [dist_ghz_sq _ _ le_rfl h]
  · rw [ghz_comm _ _ l u, dist_ghz_sq _ _ le_rfl h, add_comm]

theorem ghz_of_rate_zero (h : a.rate A = 0) (l u : ℝ) : a.ghz A l u = 0 := by
  have := a.dist_q_ghz_sq A 0 l u
  simp [h] at this
  exact this.symm

@[simp] theorem ghz_one (l u : ℝ) : a.ghz 1 l u = 0 :=
  ghz_of_rate_zero _ (by simp) l u

@[simp] theorem q_one (t : ℝ) : a.q 1 t = 0 := a.ghz_one _ _

theorem control_ghz (ha : a.Rated A) (hb : a.Rated B)
    (hl : l ≤ r) (h : r ≤ s) (hu : s ≤ u)
    (σ : Reindex (A * B) (A * B)) (hσ : ∀ i p, (σ i p).1 = p.1) :
    σ ◂ₛ (a.ghz A l u ⊗ₛ a.ghz B r s) =
      a.ghz A l u ⊗ₛ a.ghz B r s :=
  ((Core.Taps.ghz ha ((hl.trans h).trans hu)).sub hl h hu).control hb σ hσ

theorem control_ghzL (ha : a.Rated A) (hb : a.Rated B)
    (hl : l ≤ r) (h : r ≤ s) (hu : s ≤ u)
    (σ : Reindex (B * A) (B * A)) (hσ : ∀ i p, (σ i p).2 = p.2) :
    σ ◂ₛ (a.ghz B r s ⊗ₛ a.ghz A l u) =
      a.ghz B r s ⊗ₛ a.ghz A l u :=
  ((Core.Taps.ghz ha ((hl.trans h).trans hu)).sub hl h hu).controlL hb σ hσ

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
