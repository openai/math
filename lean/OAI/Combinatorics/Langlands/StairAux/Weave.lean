module

public import OAI.Combinatorics.Langlands.StairAux.Scene
import OAI.Combinatorics.Langlands.StairAux.Preamble
import OAI.Combinatorics.Langlands.StairAux.SceneCost
import OAI.NumberTheory.Langlands.Book.Book

/-!
# Weaving the staircase into any striped page
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.StairAux

open NumberTheory.Langlands

variable {Ω G ι : Type}

section Sum
variable {A B : Type}

private def join (s : Set A) (t : Set B) : Set (A ⊕ B) := Sum.elim s t

private theorem sub {s u : Set A} {t v : Set B} (h : s ⊆ u) (k : t ⊆ v) :
    join s t ⊆ join u v := by
  rintro (a | b) x
  · exact h x
  · exact k x

private theorem ind (s : Set A) (t : Set B) :
    (join s t).indicator (1 : A ⊕ B → ℝ) = Sum.elim (s.indicator 1) (t.indicator 1) := by
  ext (_ | _) <;> rfl

private theorem add (x x' : A → ℝ) (y y' : B → ℝ) :
    Sum.elim x y + Sum.elim x' y' = Sum.elim (x + x') (y + y') := by
  ext (_ | _) <;> rfl

end Sum

namespace Head

variable {S : Stripe Ω G} {P Q : Reading Ω}
variable [AddCommGroup G] [Fintype ι] {s : StairSide} {ys : ι → Set (AddSubgroup G)}
  {n : ℕ} {cost : ℝ} {z : Plan s ys n cost}

variable (h : Head S P Q) (r : Scene z)

private def leaf : Page Ω (Fin 4 ⊕ r.D) := (h.page.prod r.page).comap h.e

private theorem leaf_same (a : Set (Fin 4)) (v : Set r.D) (w w') :
    ((h.leaf r).part (join a v)).same w w' ↔
      ((h.page.part a).comap (fun x ↦ (h.e x).1)).same w w' ∧
        (r.page.part v).same (S.x w) (S.x w') := by
  change ((h.page.prod r.page).part (join a v)).same (h.e w) (h.e w') ↔ _
  rw [Page.part_prod, Partn.same_prod, h.x_eq, h.x_eq]
  rfl

private theorem leaf_left (a : Set (Fin 4)) :
    (h.leaf r).part (join a ∅) = (h.page.part a).comap (fun x ↦ (h.e x).1) := by
  ext
  rw [leaf_same, Page.part_empty]
  simp

private abbrev stair : Stair ι P Q S.base S.full (n + 4 : ℝ) where
  D := Fin 4 ⊕ r.D
  page := h.leaf r
  pS := join (Set.Iic 0) ∅
  qS := join (Set.Iic 1) ∅
  aS := join (Set.Iic 2) ∅
  bS := join (Set.Iic 2) Set.univ
  p_eq := (h.leaf_left ..).trans h.p_eq
  q_eq := (h.leaf_left ..).trans h.q_eq
  a_eq := (h.leaf_left ..).trans h.a_eq
  b_eq := by
    ext
    rw [leaf_same, Page.part_univ, h.a_eq, Stripe.full_same]
    rfl
  p_sub := sub (Set.Iic_subset_Iic.mpr (by decide)) (by rfl)
  q_sub := sub (Set.Iic_subset_Iic.mpr (by decide)) (by rfl)
  a_sub := sub (by rfl) (Set.empty_subset _)
  seat := Sum.elim (fun _ ↦ z.who 0) r.seat
  slope := Sum.elim 0 r.slope
  slope_nonneg := by
    rintro (_ | d)
    · exact le_rfl
    · exact (r.bounds d).1
  slope_supp := by
    rintro (_ | d) hd
    · rfl
    · exact (hd trivial).elim
  slope_le := by
    rintro (_ | d)
    · change 0 ≤ _
      positivity
    · exact (r.bounds d).2.trans (by linarith)

private theorem pre {u : Fin 4 ⊕ r.D → ℝ} (hu : (h.stair r).Pre u) :
    ∃ (x : Fin 4 → ℝ) (c : ℝ), u = Sum.elim x (fun _ ↦ c) := by
  refine ⟨fun a ↦ u (.inl a), ?_⟩
  obtain ⟨a, b, c, d, _, _, _, _, rfl⟩ := hu
  use d
  dsimp only [Stair.p, Stair.q, Stair.a, Stair.b, stair]
  ext (_ | j)
  · rfl
  · simp [ind]

private def head : Fin 4 → ℝ := (Set.Iic 2).indicator 1

private theorem mask (i : ι) :
    (h.stair r).mask s i = Sum.elim head (r.intent i) := by
  classical
  cases s <;> ext (a | d) <;>
    simp [Stair.mask, Stair.e, Stair.a, Stair.b, stair, ind, head]
  all_goals by_cases he : r.seat d = i <;> simp [Scene.intent, flip, he]

private theorem read [Finite G] [Finite Ω] {Y : AddSubgroup G} {u : Set r.D}
    (hu : Shows s r.page Y u) :
    (S.read (.coset Y)).point =
      (h.leaf r).point (Sum.elim head ((flip s u).indicator 1)) := by
  rw [head, ← ind, Page.point_indicator]
  congr 1
  apply Reading.ext
  ext
  rw [Stripe.read_same, Page.part_read, leaf_same, a_eq, hu]

variable (r' : Scene z) (x y : Fin 4 → ℝ) (a b : ℝ)

private theorem prefix_eq :
    (h.leaf r).point (Sum.elim x (fun _ ↦ a)) =
    (h.leaf r').point (Sum.elim x (fun _ ↦ a)) := by
  simp only [leaf, Page.point_comap, Page.point_prod, Page.point_const]

private theorem slope_eq :
    (h.leaf r).point (Sum.elim (0 : Fin 4 → ℝ) r.slope + Sum.elim y (fun _ ↦ b)) =
    (h.leaf r').point (Sum.elim (0 : Fin 4 → ℝ) r'.slope + Sum.elim y (fun _ ↦ b)) := by
  have eq (r : Scene z) : r.slope + (fun _ ↦ b) = (fun d ↦ r.slope d + b) := rfl
  simp only [add, eq, leaf, Page.point_comap, Page.point_prod, Page.point_shift]
  rw [r.slope_eq r']

private theorem score_eq (i : ι) :
    (h.leaf r).point (Sum.elim head (r.intent i) + Sum.elim x (fun _ ↦ a) +
      (Sum.elim (0 : Fin 4 → ℝ) r.slope + Sum.elim y (fun _ ↦ b))) =
    (h.leaf r').point (Sum.elim head (r'.intent i) + Sum.elim x (fun _ ↦ a) +
      (Sum.elim (0 : Fin 4 → ℝ) r'.slope + Sum.elim y (fun _ ↦ b))) := by
  have eq (r : Scene z) :
      r.intent i + (fun _ ↦ a) + (r.slope + fun _ ↦ b) =
        (fun d ↦ (r.intent i + r.slope) d + (a + b)) :=
    add_add_add_comm (r.intent i) (fun _ ↦ a) r.slope (fun _ ↦ b)
  simp only [add, eq, leaf, Page.point_comap, Page.point_prod, Page.point_shift]
  rw [r.intent_eq r' i]

private theorem diff (x y : r.D → ℝ) :
    (h.leaf r).dot (Sum.elim head x - Sum.elim head y) (Sum.elim head x - Sum.elim head y) =
      r.page.dot (x - y) (x - y) := by
  have e : Sum.elim head x - Sum.elim head y = Sum.elim (0 : Fin 4 → ℝ) (x - y) := by
    ext (_ | _) <;> simp
  simp [e, leaf, Page.dot_prod]

private theorem lands [Finite Ω] [Finite G] (i : ι) {Y : AddSubgroup G} (hY : Y ∈ ys i) :
    (h.stair r).Lands (S.read (.coset Y)).point ((h.stair r).mask s i) (2 * cost) := by
  obtain ⟨r', W, hW⟩ := Scene.exists_showing z Y
  intro X _ _ _ T u v hu hv
  obtain ⟨x, a, rfl⟩ := h.pre r hu
  obtain ⟨y, b, rfl⟩ := h.pre r hv
  rw [mask, h.read r' hW]
  dsimp only [stair]
  rw [h.score_eq r r', h.slope_eq r r', h.prefix_eq r r', ← T.map_point_add, ← T.map_point_add,
    T.dist_sq_point, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, diff]
  exact mul_le_mul_of_nonneg_left (r'.cost_le i hY hW) T.rate_nonneg

end Head

universe u

public theorem weave [AddCommGroup G] [Finite G] [Fintype ι] {s : StairSide}
    {ys : ι → Set (AddSubgroup G)} {n : ℕ} {cost : ℝ} (z : Plan s ys n cost)
    [Finite Ω] [Nonempty Ω] (S : Stripe Ω G) {P Q : Reading Ω} (pq : P ≤ Q) (qa : Q ≤ S.base) :
    ∃ d : Stair ι P Q S.base S.full (n + 4 : ℝ), ∀ i, ∀ Y ∈ ys i,
      d.Lands.{u} (S.read (.coset Y)).point (d.mask s i) (2 * cost) := by
  obtain ⟨h⟩ := exists_head S pq qa
  obtain ⟨r, -⟩ := Scene.exists_showing z ⊥
  exact ⟨h.stair r, fun i _ hY ↦ h.lands r i hY⟩

end OAI.Combinatorics.Langlands.StairAux
