module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Input
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Web
import Mathlib.Tactic.Linarith

/-!
# Penalty rows in the interpolation game
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set
open scoped BigOperators

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

structure Arena (E : Input t R) (G : Web I t.d) where
  label : I → I → K
  self (i) : label i i = 1

namespace Arena

variable (W : Arena E G)

def test (i j : I) (a c b : L) : Prop :=
  dist (E.k a * E.k c) (W.label i j * E.k b) ≤ 2*g.δ

variable [LinearOrder I]

open Classical in
def penalty (s : I → ℕ) (x y : ℕ) (i : I) : Pen L t.d → R
  | .fork a b => cm (E.p (s i) x a) (E.p (s i) y b)
  | .chain a c => cm (E.p (s i) x a) (E.p x y c)
  | .join b c => cm (E.p (s i) y b) (E.p x y c)
  | .bad o a c b =>
    let j := G.nbr i o
    if W.test i j a c b then 0 else
      E.p (s i) x a * E.p x y c * E.p (s j) y b

def row (s : I → ℕ) (x y : ℕ) (i : I) : Sel L t.d → R
  | .inl a => E.p (s i) x a
  | .inr c => W.penalty s x y i c

lemma on {s} {x y} {i} {r : Set ℕ} (hx : x ∈ r) (hy : y ∈ r)
    (h : G.patch s i ⊆ r) (k) :
    On r (W.row s x y i k) := by
  have hi := h (G.patch_self s i)
  cases k with
  | inl _ => exact E.on hi hx _
  | inr c =>
    cases c with
    | fork => exact (E.on hi hx _).cm (E.on hi hy _)
    | chain => exact (E.on hi hx _).cm (E.on hx hy _)
    | join => exact (E.on hi hy _).cm (E.on hx hy _)
    | bad o =>
      have hj := h ⟨_, (G.nbr_arc i o).2, rfl⟩
      simp only [row, penalty]
      split
      · exact Lab.on_zero _
      · exact ((E.on hi hx _).mul (E.on hx hy _)).mul (E.on hj hy _)

lemma ren_row (s x y i k) (σ : Equiv.Perm ℕ) :
    ren σ (W.row s x y i k) = W.row (σ ∘ s) (σ x) (σ y) i k := by
  cases k with
  | inl _ => exact E.rename ..
  | inr c =>
    cases c <;>
      simp [row, penalty, cm, E.rename, apply_ite (ren σ)]

/-- Site cost. Its excess above input mass simultaneously bounds
the ordinary leaks and penalty output ranks. -/
def cost (s : I → ℕ) (x y : ℕ) (U : Cut R) (i : I) :=
  ∑ k, out (W.row s x y i k) U

lemma cost_eq (s x y U i) :
    W.cost s x y U i =
      (∑ a, out (E.p (s i) x a) U) + ∑ c, out (W.penalty s x y i c) U := by
  rw [cost, Fintype.sum_sum_type]
  rfl

lemma ordinary (s x y U i) :
    ∑ a, out (E.p (s i) x a) U ≤ W.cost s x y U i := by
  rw [cost_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ out.nn ..)

lemma lower (s x y U i) : mass U ≤ W.cost s x y U i :=
  (mass_le_sum_out (E.meas _ _) U).trans (W.ordinary ..)

lemma leak_bound (s x y U i a) :
    leak (E.p (s i) x a) U ≤ W.cost s x y U i - mass U :=
  le_sub_iff_add_le.mpr ((leak.lower_excess (E.meas _ _) a U).trans (W.ordinary ..))

lemma pen_bound (s x y U i c) :
    out (W.penalty s x y i c) U ≤ W.cost s x y U i - mass U := by
  rw [cost_eq, le_sub_iff_add_le, add_comm _ (mass U)]
  refine add_le_add (mass_le_sum_out (E.meas _ _) U) ?_
  exact Finset.single_le_sum (f := fun c ↦ out (W.penalty s x y i c) U)
    (fun _ _ ↦ out.nn ..) (Finset.mem_univ _)

lemma move_cost (s x y U i) (σ : Equiv.Perm ℕ) :
    W.cost (σ ∘ s) (σ x) (σ y) (U.move σ) i = W.cost s x y U i := by
  simp only [cost, ← W.ren_row, out.move]

/-- Initial cut cost suffices to constrain optimization. -/
lemma feasible {s x y U i}
    (leaks : ∀ a, leak (E.p (s i) x a) U ≤ t.e * mass U)
    (pen : ∀ c, out (W.penalty s x y i c) U ≤ t.e * mass U) :
    W.cost s x y U i ≤ (1 + t.z * t.ξ / 2) * mass U := by
  rw [cost_eq]
  have h := leak.upper_excess (E.meas (s i) x).toOrthogonalIdempotents U
  have gap := mul_le_mul_of_nonneg_right t.gap (mass_nn U)
  rw [size.sel] at gap
  linarith only [h, gap, size.sum_le leaks, size.sum_le pen]

section
variable [Fintype I]

def rows (s : I → ℕ) (x y : ℕ) (k : I × Sel L t.d) :=
  W.row s x y k.1 k.2

def mean (s : I → ℕ) (x y : ℕ) (U : Cut R) :=
  𝔼 k, out (W.rows s x y k) U

lemma cost_mean (s x y U) :
    size (Sel L t.d) * W.mean s x y U = 𝔼 i, W.cost s x y U i := by
  rw [mean, pair_avg, Finset.mul_expect]
  simp only [size.mul_avg]
  rfl

lemma low [Nonempty I] (s x y U) :
    mass U ≤ size (Sel L t.d) * W.mean s x y U := by
  rw [W.cost_mean]
  exact Finset.le_expect Finset.univ_nonempty fun i _ ↦ W.lower ..

lemma high [Nonempty I] [Nonempty L] (s x y U) :
    W.mean s x y U ≤ mass U :=
  Finset.expect_le Finset.univ_nonempty fun _ _ ↦ out.le ..

end
end Arena

structure Away (r : Set ℕ) (x y : ℕ) : Prop where
  left : x ∉ r
  right : y ∉ r
  ne : x ≠ y

namespace Away
variable {r : Set ℕ} {x y : ℕ}

lemma mono (h : Away r x y) {r'} (sub : r' ⊆ r) : Away r' x y :=
  ⟨fun hx ↦ h.left (sub hx), fun hy ↦ h.right (sub hy), h.ne⟩

lemma disj (h : Away r x y) : Disjoint ({x,y} : Set ℕ) r :=
  disjoint_insert_left.mpr ⟨h.left, disjoint_singleton_left.mpr h.right⟩

lemma back {σ : Equiv.Perm ℕ} (h : Away (σ '' r) (σ x) (σ y)) : Away r x y :=
  ⟨fun hx ↦ h.left (mem_image_of_mem _ hx), fun hy ↦ h.right (mem_image_of_mem _ hy),
    fun he ↦ h.ne (congrArg _ he)⟩

lemma extend (hr : r.Finite) {x' y'} (h : Away r x y) (h' : Away r x' y') :
    ∃ σ : Equiv.Perm ℕ, EqOn σ id r ∧ σ x = x' ∧ σ y = y' := by
  let pair (x y : ℕ) (i : Bool) := if i then y else x
  have inj {x y} (h : Away r x y) : Function.Injective (pair x y) := by
    rintro (_|_) (_|_) <;> simp [pair,h.ne,h.ne.symm]
  have out {x y} (h : Away r x y) : ∀ i, pair x y i ∉ r
    | false => h.left
    | true => h.right
  obtain ⟨σ,hσ,he⟩ := Colors.extend hr (inj h) (inj h') (out h) (out h')
  exact ⟨σ,hσ,he false,he true⟩

lemma fresh (hr : r.Finite) : ∃ x y, Away r x y :=
  let ⟨_,inj,h⟩ := Colors.fresh hr Bool
  ⟨_, _, h false, h true, inj.ne (by decide)⟩

end Away
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
