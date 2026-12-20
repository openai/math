module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.DeriveFintype

/-!
# Parameters and indices for the finite commutation lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical BigOperators

/-- The four corners of the readout square. -/
inductive Pin where
| x | y | r | s
deriving DecidableEq, Fintype

inductive Side where
| c | d | u | v
deriving DecidableEq, Fintype

/-- Eight measurements: a site-link at each corner and an external
edge on each side. -/
inductive Tag where
| link : Pin → Tag
| side : Side → Tag
deriving DecidableEq, Fintype

/-- Local signal: two links (one per copy) and connector. -/
abbrev Obs (L : Type) := L × L × L

/-- Various penalty rows, charged separately. -/
inductive Pen (L : Type) (d : ℕ) where
| fork : L → L → Pen L d
| chain : L → L → Pen L d
| join : L → L → Pen L d
| bad : Fin d → L → L → L → Pen L d
deriving Fintype

abbrev Sel (L : Type) (d : ℕ) := L ⊕ Pen L d

/-- Real cardinality. -/
def size (L : Type) [Fintype L] : ℝ := Fintype.card L

namespace size

variable (L : Type) [Fintype L]

lemma nn : 0 ≤ size L := Nat.cast_nonneg _
lemma pos [Nonempty L] : 0 < size L := by unfold size; positivity

lemma one_le [Nonempty L] : 1 ≤ size L := by
  unfold size; exact_mod_cast (Fintype.card_pos (α := L))

lemma sel (d : ℕ) : size (Sel L d) = size L + size (Pen L d) := by
  simp [size,Sel]

variable {L}

lemma sum_le {f : L → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) :
    ∑ i, f i ≤ size L * r :=
  (sum_le_sum fun i _ ↦ h i).trans_eq (by simp [size])

lemma mul_avg (f : L → ℝ) : size L * (𝔼 i, f i) = ∑ i, f i :=
  Fintype.card_mul_expect _

end size

variable {K : Type} [MetricSpace K]

/--
Choices after coarse grid `g` and fine alphabet `L`, before commutation
accuracy and number of sites.
-/
structure Tune (g : Grid K) (L : Type) [Fintype L] where
  τ : ℝ
  d : ℕ
  ξ : ℝ
  z : ℝ
  e : ℝ
  a : ℝ
  β : ℝ
  α : ℝ
  hξ : 0 < ξ
  hz : 0 < z
  he : 0 < e
  ha : 0 < a
  hβ : 0 < β
  hα : 0 < α
  web : ∀ (I : Type) [Fintype I] [Nonempty I], ∃ G : Web I d, G.Hits τ
  predict : Threshold τ ξ g.ρ d (Fintype.card (Obs L))
  fine : size (Sel L d) * ξ ≤ g.ρ
  floor : z ≤ ξ
  read : size (Tag → L) * ((size Tag)^2 + 1) * z ≤ ξ
  gap : size (Sel L d) * e ≤ z * ξ / 2
  condition : size L * e ≤ 1/4
  one : a ≤ e
  many : 4*d*a ≤ e
  external : β ≤ z
  localize : (2 * size L)^(8*d) * β ≤ a
  base : α ≤ β
  square : size L * (4 * α) ≤ β

variable {g : Grid K} {L : Type} [Fintype L]

lemma Tune.exists_tune : Nonempty (Tune g L) := by
  obtain ⟨τ,hτ,h⟩ := threshold_exists g.hρ (Fintype.card (Obs L))
  obtain ⟨d,w⟩ := Web.exists_hits.{0} hτ
  obtain ⟨ξ,hξ,p,f⟩ :=
    ((h d).and (Tiny.mul (size (Sel L d)) g.hρ)).pick
  obtain ⟨z,hz,zf,zr⟩ :=
    ((Tiny.le hξ).and (Tiny.mul (size (Tag → L) * ((size Tag)^2+1)) hξ)).pick
  obtain ⟨e,he,eg,ec⟩ :=
    ((Tiny.mul (size (Sel L d)) (show 0 < z*ξ/2 by positivity)).and
      (Tiny.mul (size L) (show (0:ℝ) < 1/4 by norm_num))).pick
  obtain ⟨a,ha,o,m⟩ := ((Tiny.le he).and (Tiny.mul (4*d) he)).pick
  obtain ⟨β,hβ,ext,loc⟩ :=
    ((Tiny.le hz).and (Tiny.mul ((2*size L)^(8*d)) ha)).pick
  obtain ⟨α,hα,b,s⟩ := ((Tiny.le hβ).and (Tiny.mul (size L * 4) hβ)).pick
  rw [mul_assoc] at s
  exact ⟨⟨τ,d,ξ,z,e,a,β,α,hξ,hz,he,ha,hβ,hα,w,p,f,zf,zr,eg,ec,o,m,ext,loc,b,s⟩⟩

lemma Tune.xi_le [Nonempty L] (t : Tune g L) : t.ξ ≤ g.ρ :=
  (le_mul_of_one_le_left t.hξ.le (size.one_le _)).trans t.fine


structure Rule (g : Grid K) (L I : Type) where
  j : I
  q : K → Fin g.n
  close : ∀ x, dist x (g.v (q x)) ≤ g.ε / 10
  guess : I → Obs L → L → L → Fin g.n

variable {I : Type}

def Rule.error (D : Rule g L I) (k : L → K) (i : I) (x y : Obs L) : Prop :=
  D.guess i x y.2.1 y.2.2 ≠ D.q (k y.1)

variable [Group K]

def signal (k : L → K) (x : Obs L) := k x.1 * k x.2.2 * (k x.2.1)⁻¹

def Sync (g : Grid K) (k : L → K) (h : K) (x y : Obs L) : Prop :=
  dist (signal k x) (h * signal k y * h⁻¹) ≤ 6*g.δ

variable [Bi K] [Nonempty L] [LinearOrder I] [Fintype I] [Nonempty I]

theorem Tune.rule (t : Tune g L) {G : Web I t.d} (hits : G.Hits t.τ)
    (good : I → Prop) (hg : 𝔼 i, mark (¬good i) ≤ t.ξ)
    (P : Law (I → Obs L)) (k : L → K)
    (edge : ∀ i j, good i → good j → i < j → j ∈ G.nb i →
      ∃ h, 1 - t.ξ ≤ P.avg fun x ↦ mark (Sync g k h (x i) (x j))) :
    ∃ D : Rule g L I, good D.j ∧
      𝔼 i, (P.avg fun x ↦ mark (good i ∧ D.error k i (x i) (x D.j))) ≤ 2*g.ρ := by
  let bad j (x y : I → Obs L) :=
    ¬ dist (signal k (x j)) (signal k (y j)) ≤ 12*g.δ
  obtain ⟨j,hj,c,hc⟩ := P.predict hits t.hξ.le t.predict good hg (fun i x ↦ x i) bad (by
    intro i j hi hj hij
    rcases lt_trichotomy i j with h|rfl|h
    · obtain ⟨a,ha⟩ := edge i j hi hj h hij
      exact ⟨_,ha,fun x y hx hy he ↦ not_not.mpr ((Bi.jump hx hy).1 (congrArg _ he))⟩
    · refine ⟨fun _ ↦ True, ?_, fun x y _ _ he ↦ not_not.mpr ?_⟩
      · simp only [mark.one trivial, P.const]; linarith only [t.hξ]
      · rw [he, dist_self]; linarith only [g.hδ]
    · obtain ⟨a,ha⟩ := edge j i hj hi h (G.symm hij)
      exact ⟨_,ha,fun x y hx hy he ↦ not_not.mpr ((Bi.jump hx hy).2 (congrArg _ he))⟩)
  obtain ⟨q,hq,hb⟩ := g.classify P fun x ↦ k (x j).1
  let raw i x a v := signal k (c i x j) * k a * (k v)⁻¹
  let D : Rule g L I := ⟨j,q,hq,fun i x a v ↦ q (raw i x a v)⟩
  refine ⟨D,hj,?_⟩
  let fail (x : I → Obs L) := ∃ y,
    dist y (k (x j).1) ≤ 12*g.δ ∧ q y ≠ q (k (x j).1)
  have point i (x : I → Obs L) : mark (good i ∧ D.error k i (x i) (x D.j)) ≤
      mark (good i ∧ bad j (c i (x i)) x) + mark (fail x) := by
    refine mark.or fun ⟨hi,he⟩ ↦ ?_
    by_cases h : bad j (c i (x i)) x
    · exact Or.inl ⟨hi,h⟩
    refine Or.inr ⟨raw i (x i) (x j).2.1 (x j).2.2, ?_, he⟩
    unfold raw
    rw [show k (x j).1 = signal k (x j) * k (x j).2.1 * (k (x j).2.2)⁻¹ by
          simp [signal], Bi.right, Bi.right]
    exact not_not.mp h
  refine le_trans (expect_le_expect fun i _ ↦ P.mono (point i)) ?_
  simp only [P.add, expect_add_distrib, Fintype.expect_const]
  rw [two_mul]
  exact add_le_add hc hb

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
