module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
public import Mathlib.Data.Set.Card
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.DAG


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R]
variable {X Y Z X' Y' Z' : Raw R}
variable {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

/-- Kronecker matrix rule with unspecified coordinate relabelling. -/
@[expose]
def SplitsKron (h : Z ⟶ Z') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  ∃ (r : (X'.shape × Y'.shape) ≃ Z'.shape) (s : (X.shape × Y.shape) ≃ Z.shape),
    ∀ i j, h.matrix (r i) (s j) = f.matrix i.1 j.1 * g.matrix i.2 j.2

namespace Knot.Label

variable {K : Knot X Y Z} {K' : Knot X' Y' Z'}
variable (l : K.Label) (l' : K'.Label)
include l l'

/-- Knots with labels mean Kronecker. Supports for the two factors
may even overlap (e.g. sections using the same auxiliary support),
as long as projection factors can cross. -/
theorem splits_shared {S T S' T' U : Subring R}
    (c : Cross S T U) (c' : Cross S' T' U)
    (hx : X.over S) (hg : g.over T)
    (hf : f.over S') (hy : Y'.over T') :
    SplitsKron (K.map K' f g) f g := by
  refine ⟨l'.e, l.e, fun _ _ => ?_⟩
  erw [← l'.comp_inv, ← l.comp_hom, l.tight.hom_map_assoc K' c hx _ hg,
    l'.tight.hom_inv, grid_comp _ _ c' hf hy.id, Category.comp_id, Category.comp_id]
  rfl

theorem splits_kron {S T U : Subring R}
    (c : Cross S T U)
    (hx : X.over S) (hg : g.over T)
    (hf : f.over S) (hy : Y'.over T) :
    SplitsKron (K.map K' f g) f g :=
  l.splits_shared l' c c hx hg hf hy

end Knot.Label

section

/- Certificate: card bounds and a path list for each matrix entry. -/

private structure Expense {β : Type} (cost : ℝ) (d : β → R)
    (allowed : β → Prop) (h : Z ⟶ Z') (k : ℕ) : Prop where
  row : (Fintype.card Z'.shape : ℝ) ≤ Real.exp (cost * k)
  col : (Fintype.card Z.shape : ℝ) ≤ Real.exp (cost * k)
  path r s : ∃ p : List β,
    p.length = k ∧ (∀ x ∈ p, allowed x) ∧ (p.map d).prod = h.matrix r s

variable {β : Type} {cost : ℝ} {d : β → R} {allowed : β → Prop}

private theorem Expense.merge {k m : ℕ}
    (hf : Expense cost d allowed f k) (hg : Expense cost d allowed g m)
    (s : SplitsKron h f g) :
    Expense cost d allowed h (k + m) := by
  obtain ⟨r, c, a⟩ := s
  constructor
  · rw [← Fintype.card_congr r, Fintype.card_prod, Nat.cast_mul, Nat.cast_add,
      mul_add, Real.exp_add]
    exact mul_le_mul hf.row hg.row (by positivity) (by positivity)
  · rw [← Fintype.card_congr c, Fintype.card_prod, Nat.cast_mul, Nat.cast_add,
      mul_add, Real.exp_add]
    exact mul_le_mul hf.col hg.col (by positivity) (by positivity)
  · intro i j
    obtain ⟨i, rfl⟩ := r.surjective i
    obtain ⟨j, rfl⟩ := c.surjective j
    obtain ⟨p, l, a₁, e₁⟩ := hf.path i.1 j.1
    obtain ⟨q, m, a₂, e₂⟩ := hg.path i.2 j.2
    exact ⟨p ++ q, by simp [l, m], fun x hx => (List.mem_append.mp hx).elim (a₁ x) (a₂ x),
      by rw [List.map_append, List.prod_append, e₁, e₂, a]⟩

/-- Axis partition induction on Expense. -/
private theorem expense_axes {α : Type} (s : Set α) (hs : s.Finite)
    (goal : Set α → ℕ → Prop)
    (leaf : ∀ t, (s ∩ t).Subsingleton → goal t 1)
    (step : ∀ t u k m, goal (t ∩ u) k → goal (t ∩ uᶜ) m → goal t (k + m))
    (t : Set α) :
    goal t (max 1 (s ∩ t).ncard) := by
  induction t using (measure fun t => (s ∩ t).ncard).wf.induction with
  | h t ih =>
    have fm := hs.inter_of_left t
    by_cases h : (s ∩ t).ncard ≤ 1
    · rw [max_eq_left h]
      refine leaf t (fun _ ha _ hb => ?_)
      exact (Set.ncard_le_one_iff fm).mp h ha hb
    obtain ⟨x, hx⟩ := (Set.ncard_pos fm).mp (by omega)
    have e : (s ∩ (t ∩ {x}ᶜ)).ncard + 1 = (s ∩ t).ncard := by
      rw [← Set.inter_assoc]
      exact Set.ncard_sdiff_singleton_add_one hx fm
    rw [show max 1 (s ∩ t).ncard = 1 + max 1 (s ∩ (t ∩ {x}ᶜ)).ncard from by omega]
    refine step t {x} _ _ (leaf _ ?_) (ih _ ?_)
    · rw [← Set.inter_assoc, Set.inter_singleton_of_mem hx]
      exact Set.subsingleton_singleton
    · change (s ∩ (t ∩ {x}ᶜ)).ncard < (s ∩ t).ncard
      omega

end

variable {α I : Type}
variable {L : Plot R} {b : Budget I}

private theorem expense_good {A B : I → Raw R} {h : ∀ i, A i ⟶ B i}
    (cost : I → ℝ) (k : I → ℕ)
    (hc : Poly b.v (fun i => cost i / scale (b.T i))) (hk : Poly b.v (fun i => k i))
    {β : Type} (idx : β → I) {d : β → R} (hd : L.Tame (b.comp idx) d)
    (he : ∀ i, Expense (cost i) d (fun x => idx x = i) (h i) (k i)) :
    L.Good b (VP.matrices h) := by
  have ex : ScaledModerate b.v b.T (fun i => Real.exp (cost i * k i)) :=
    .of_exp ((hc.mul hk).congr (fun i => by ring))
  refine .test (ex.of_le' fun i => (abs_of_nonneg (by positivity)).trans_le (he i).row)
    (ex.of_le' fun i => (abs_of_nonneg (by positivity)).trans_le (he i).col) ?_
  intro J r u v
  choose p plen path e using fun j => (he (r j)).path (u j) (v j)
  refine (hd.path_prod p ?_ ?_).congr e
  · exact (hk.comp r).congr (fun j => congrArg (Nat.cast (R := ℝ)) (plen j).symm)
  · intro j x hx
    change |b.v (idx x)| ≤ |b.v (r j)| ∧ b.T (idx x) = b.T (r j)
    rw [path j x hx]
    exact ⟨le_rfl, rfl⟩

variable (s : I → Set α) (hs : ∀ i, (s i).Finite)
variable (hk : Poly b.v (fun i => (s i).ncard))
variable (A B : I → Set α → Raw R)
include hs hk

/-- Cost arrows assembled along finite sets of axes. Inputs:

* axis sets s i finite, sizes polynomially bounded
* goal predicate on arrows, indexed by subsets t (of interest is
  usually the intersection with s i)
* leaf estimate: after any reindex, can meet the goal with priced
  arrows on those subsets with at most one axis
* binary partition join: given arrows meeting the goal on each part,
  some arrow meets the goal on the union with matrix obtained by
  relabelling their Kronecker product

Conclusion: can meet the goal with priced arrows on the full set. -/
theorem Plot.grow_kron
    (goal : ∀ i t, (A i t ⟶ B i t) → Prop)
    (leaf : ∀ {J : Type} (r : J → I) (t : J → Set α),
      (∀ j, (s (r j) ∩ t j).Subsingleton) →
      ∃ f, (∀ j, goal (r j) (t j) (f j)) ∧ L.Good (b.comp r) (VP.matrices f))
    (join : ∀ i t u f g, goal i (t ∩ u) f → goal i (t ∩ uᶜ) g →
      ∃ h, goal i t h ∧ SplitsKron h f g) :
    ∃ f, (∀ i, goal i Set.univ (f i)) ∧ L.Good b (VP.matrices f) := by
  let J := {x : I × Set α // (s x.1 ∩ x.2).Subsingleton}
  let r (j : J) := j.val.1
  let t (j : J) := j.val.2
  obtain ⟨f, hf, gf⟩ := leaf r t (fun j => j.prop)
  obtain ⟨P, hP⟩ := (ScaledModerate.max gf.row gf.col).bound
  let cost i := scale (b.T i) * P |b.v i|
  let β := Σ j, (B (r j) (t j)).shape × (A (r j) (t j)).shape
  let idx (x : β) := r x.1
  let d (x : β) := (f x.1).matrix x.2.1 x.2.2
  have all (i : I) := expense_axes (s i) (hs i)
    (fun a k => ∃ h, goal i a h ∧ Expense (cost i) d (fun x => idx x = i) h k)
    (by
      intro a small
      let j : J := ⟨(i, a), small⟩
      have bound := (le_abs_self _).trans (hP j)
      refine ⟨f j, hf j, ?_, ?_, ?_⟩
      · rw [Nat.cast_one, mul_one]
        exact (le_max_left ..).trans bound
      · rw [Nat.cast_one, mul_one]
        exact (le_max_right ..).trans bound
      · intro x y
        refine ⟨[⟨j, x, y⟩], rfl, ?_, ?_⟩
        · rintro z hz; rw [List.mem_singleton.mp hz]
        · simp [d])
    (by
      rintro a u k m ⟨f, F, e⟩ ⟨g, G, e'⟩
      obtain ⟨h, H, spl⟩ := join i a u _ _ F G
      exact ⟨h, H, e.merge e' spl⟩)
    Set.univ
  simp only [Set.inter_univ] at all
  choose h H e using all
  refine ⟨h, H, expense_good cost _ ?_ ?_ idx gf.tame e⟩
  · exact ((Poly.refl _).abs.growth P).congr (fun i =>
      (mul_div_cancel_left₀ _ (scale_pos _).ne').symm)
  · exact ((Poly.const _ 1).max hk).congr (fun i => by simp)

variable {A B}

/-- Direct costing criterion for an arrow family respecting axis partitions. -/
theorem Plot.good_kron
    (f : ∀ i t, A i t ⟶ B i t)
    (leaf : ∀ {J : Type} (r : J → I) (t : J → Set α),
      (∀ j, (s (r j) ∩ t j).Subsingleton) →
      L.Good (b.comp r) (VP.matrices fun j => f (r j) (t j)))
    (join : ∀ i t u, SplitsKron (f i t) (f i (t ∩ u)) (f i (t ∩ uᶜ))) :
    L.Good b (VP.matrices fun i => f i Set.univ) := by
  obtain ⟨g, hg, pg⟩ := grow_kron (L := L) (b := b) s hs hk A B (fun i t g => g = f i t)
    (fun r t h => ⟨_, fun _ => rfl, leaf r t h⟩) (by
      rintro i t u _ _ rfl rfl
      exact ⟨_, rfl, join i t u⟩)
  exact funext hg ▸ pg

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
