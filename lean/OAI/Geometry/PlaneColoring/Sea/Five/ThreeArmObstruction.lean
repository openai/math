module

public import OAI.Geometry.PlaneColoring.Sea.Dual
public import OAI.Geometry.PlaneColoring.Sea.ProductCocycle

/-!
The three-arm obstruction. We show all finite obstructions to correcting the
crossing cochain vanish. Cap products give three chains of links in the
label triple, sharing a central term in their boundaries. Testing against
the product cocycle shows the total central parity must vanish.
-/

@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring.Sea.Five
open Finset CharTwo

variable {V : Type*} (G : Five V)

structure Face where
  a : V
  b : V
  c : V
  ab : G.link a b
  bc : G.link b c
  ac : G.link a c
  tab : G.T a → G.T b
  tbc : G.T b → G.T c

/-- Positions modified by collapsing complementary components. -/
structure Place where
  p : V → ℂ
  close : ∀ u, dist (G.pos u) (p u) ≤ 200
  same : ∀ u v, G.link u v → ¬ G.T u → ¬ G.T v → p u = p v

def far (u v : V) := G.link u v ∧ 4000 < ‖G.pos v‖

variable {G}

def Cycle (z : Finset G.Face) : Prop :=
  ∀ f : V → V → F₂, (∀ u v, G.far u v → f u v = 0) →
    ∑ t ∈ z, (f t.a t.b + f t.b t.c + f t.a t.c) = 0

namespace Place

variable (P : G.Place) {z : Finset G.Face}

def w (i : Fin 3) (u v : V) := cross i (sector (P.p u)) (sector (P.p v))

def q (t : G.Face) := P.w 0 t.a t.b + P.w 0 t.b t.c + P.w 0 t.a t.c

lemma dq (t : G.Face) (i : Fin 3) :
    P.w i t.a t.b + P.w i t.b t.c + P.w i t.a t.c = P.q t :=
  cross_sum i _ _ _

/-- Chain obtained by capping against crossing cochain i: traverses links
b→c with coefficient the crossing on (a,b). This lemma tests the
boundary against any function vanishing at remote crossings. -/
lemma cap (hz : Cycle z) (i : Fin 3) (g : V → F₂)
    (off : ∀ u v, G.far u v → P.w i u v ≠ 0 → g v = 0) :
    ∑ t ∈ z, P.w i t.a t.b * (g t.b + g t.c) =
      ∑ t ∈ z, P.q t * g t.c := by
  rw [← CharTwo.add_eq_zero, ← sum_add_distrib]
  let f u v := P.w i u v * g v
  have hc := hz f (fun u v h => by
    by_cases e : P.w i u v = 0
    · exact mul_eq_zero_of_left e _
    · exact mul_eq_zero_of_right _ (off _ _ h e))
  apply Eq.trans _ hc
  apply sum_congr rfl
  intro t _
  rw [← P.dq t i]
  unfold f
  grind only

/-- Cap chains use only the label triple due to collapsing
and ordering in each face. -/
lemma uses {t : G.Face} {i} (h : P.w i t.a t.b ≠ 0) :
    G.T t.b ∧ G.T t.c := by
  suffices G.T t.b from ⟨this,t.tbc this⟩
  by_contra hb
  apply h
  rw [w, P.same _ _ t.ab (mt t.tab hb) hb, cross_diag]

/-- Near the far part of one arm, no other arms or central charges. -/
lemma remote {i j} (d : i ≠ j) {u v} (e : G.far u v) (h : P.w i u v ≠ 0)
    (t : G.Face) {x} (xa : G.link x t.a) (xb : G.link x t.b) (xc : G.link x t.c)
    (bit : G.β x v ≠ 0) :
    P.w j t.a t.b = 0 ∧ P.q t = 0 := by
  obtain ⟨k,hk⟩ := missing (G.pos v) 2000 (by norm_num; exact e.2)
  have avoid : ∀ y, dist (G.pos v) (G.pos y) ≤ 200 → sector (P.p y) ≠ k := by
    intro y hy
    exact hk _ ((dist_triangle _ (G.pos y) _).trans
      ((add_le_add hy (P.close y)).trans (by norm_num)))
  have ki : k = i := by
    by_contra n
    exact h (cross_eq_zero _ _ _ _ n
      (avoid _ ((G.short (G.symm e.1)).trans (by norm_num)))
      (avoid _ (by simp)))
  have m {y} (l : G.link x y) : sector (P.p y) ≠ k := by
    apply avoid
    apply le_trans (dist_triangle _ (G.pos x) _)
    rw [dist_comm (G.pos v)]
    exact (add_le_add (G.local_bit bit).2 (G.short l)).trans (by norm_num)
  have z' {y z} (l : G.link x y) (l' : G.link x z) : P.w j y z = 0 :=
    cross_eq_zero k j _ _ (ki ▸ d) (m l) (m l')
  rw [← P.dq t j, z' xa xb, z' xb xc, z' xa xc]
  simp

/-- Total product cocycle step of arm i against the central 0-chain,
moving in the first (r=0) or second (r=1) coordinate. -/
def h (z : Finset G.Face) (i : Fin 3) (r : F₂) :=
  ∑ s ∈ z, ∑ t ∈ z,
    P.q s * (P.w i t.a t.b * G.step r t.b t.c s.c)

lemma against (hz : Cycle z) {i j} (d : i ≠ j) (r : F₂) :
    P.h z i r =
    ∑ t ∈ z, ∑ s ∈ z, P.w i t.a t.b * (P.w j s.a s.b *
      (G.step r t.b t.c s.b + G.step r t.b t.c s.c)) := by
  rw [h, sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases h : P.w i t.a t.b = 0
  · simp [h]
  rw [← mul_sum, P.cap hz j, mul_sum]
  · apply sum_congr rfl
    intro s _
    rw [mul_left_comm]
  · intro u v e k
    apply G.step_zero
    · by_contra n
      exact h (P.remote d.symm e k t (G.symm t.ab) (G.refl _) t.bc n).1
    · by_contra n
      exact h (P.remote d.symm e k t (G.symm t.ac) (G.symm t.bc) (G.refl _) n).1

lemma stokes (hz : Cycle z) {i j} (d : i ≠ j) :
    P.h z i 0 = P.h z j 1 := by
  rw [P.against hz d, P.against hz d.symm, sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  by_cases ht : P.w i t.a t.b = 0
  · simp [ht]
  by_cases hs : P.w j s.a s.b = 0
  · simp [hs]
  rw [G.square t.bc s.bc (P.uses ht).1 (P.uses ht).2 (P.uses hs).1 (P.uses hs).2, mul_left_comm]

lemma self (hz : Cycle z) (i : Fin 3) :
    P.h z i 0 + P.h z i 1 = ∑ t ∈ z, P.q t := by
  let f (s t : G.Face) := P.q s * (P.q t * G.β t.c s.c)
  have hf (s t : G.Face) : f s t = f t s := by
    unfold f
    rw [G.flip, mul_left_comm]
  calc
    _ = ∑ s ∈ z, ∑ t ∈ z, f s t := by
      rw [h, h, ← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      unfold f
      by_cases k : P.q s = 0
      · simp [k]
      have off (u v) (e : G.far u v) (w : P.w i u v ≠ 0) : G.β v s.c = 0 := by
        rw [G.flip]
        obtain ⟨j,d⟩ := exists_ne i
        by_contra n
        exact k (P.remote d.symm e w s (G.symm s.ac) (G.symm s.bc) (G.refl _) n).2
      simp only [← mul_sum]
      rw [← mul_add, ← sum_add_distrib, ← P.cap hz i (fun v => G.β v s.c) off]
      congr 1
      apply sum_congr rfl
      intro t _
      rw [← mul_add, G.step_flip]
    _ = _ := by
      rw [diagonal_sum _ _ hf]
      apply sum_congr rfl
      intro t _
      unfold f
      rw [G.diag]
      exact (show ∀ x : F₂, x * (x * 1) = x by decide) _

/-- No obstruction to correction. -/
lemma noObstruction (hz : Cycle z) : ∑ t ∈ z, P.q t = 0 := by
  rw [← P.self hz 0, P.stokes hz (show (0 : Fin 3) ≠ 1 by decide),
    ← P.stokes hz (show (2 : Fin 3) ≠ 1 by decide),
    P.stokes hz (show (2 : Fin 3) ≠ 0 by decide),
    CharTwo.add_self_eq_zero]
