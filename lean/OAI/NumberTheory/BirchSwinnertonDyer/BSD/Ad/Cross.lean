module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Plane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.ConvOn


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open CAT Cross

private theorem stitch {Z : Type*} [MetricSpace Z] [CAT0 Z]
    (f g : ℝ → Z) (s D c : ℝ) (hs : 0 ≤ s)
    (left : ∀ x y, x ≤ c → y ≤ c → dist (f x) (f y)^2 = s * (x-y)^2)
    (right : ∀ x y, c ≤ x → c ≤ y → dist (f x) (f y)^2 = s * (x-y)^2)
    (line : ∀ x y, dist (g x) (g y)^2 = s * (x-y)^2)
    (L : ∀ x y, x ≤ c → y ≤ c → dist (f x) (g y)^2 = s * (x-y)^2+D)
    (R : ∀ x y, c ≤ x → c ≤ y → dist (f x) (g y)^2 = s * (x-y)^2+D)
    (x y : ℝ) : dist (f x) (f y)^2 = s * (x-y)^2 := by
  have span (x y)
      (h : dist (f x) (g x)^2 = D)
      (k : dist (f x) (g (2*x-y))^2 = s * (x - (2*x-y)) ^ 2 + D) :
      s * (x-y)^2+D ≤ dist (f x) (g y)^2 := by
    have e : IsMix (1/2) (g (2*x-y)) (g y) (g x) := by
      constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
        rw [mul_pow,line,line] <;> exact le_of_eq (by ring)
    have z := e.dist_sq_le in_half (f x)
    rw [h,k,line] at z
    linarith only [z]
  have both (x y) (hx : x ≤ c) (hy : c ≤ y) :
      dist (f x) (f y)^2 = s * (x-y)^2 := by
    apply le_antisymm
    · have sq (a b) (hab : a ≤ b) :
          √(s * (a-b)^2) = √s * (b-a) := by
        rw [Real.sqrt_mul hs, Real.sqrt_sq_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hab)]
      have T := dist_triangle (f x) (f c) (f y)
      rw [← Real.sqrt_sq (dist_nonneg (x:=f x) (y:=f c)),
          ← Real.sqrt_sq (dist_nonneg (x:=f c) (y:=f y)), left _ _ hx le_rfl, right _ _ le_rfl hy,
          sq _ _ hx, sq _ _ hy] at T
      apply (Real.le_sqrt dist_nonneg (by positivity)).mp
      rw [sq _ _ (hx.trans hy)]
      linarith only [T]
    · have dx : dist (f x) (g x)^2 = D := by simp [L _ _ hx hx]
      have dy : dist (f y) (g y)^2 = D := by simp [R _ _ hy hy]
      have q := (le_add_of_nonneg_right (by positivity)).trans
        (quad_strong (f x) (g x) (g y) (f y))
      rw [dx, line, dist_comm (g x) (f y),dist_comm (g y) (f y),dy,dist_comm (f y) (f x)] at q
      linarith only [q, span x y dx (L _ _ hx (by linarith)), span y x dy (R _ _ hy (by linarith))]
  rcases le_total x c with hx|hx <;> rcases le_total y c with hy|hy
  · exact left _ _ hx hy
  · exact both _ _ hx hy
  · rw [dist_comm,both _ _ hy hx]; ring
  · exact right _ _ hx hy

namespace Ambient

variable (a : Ambient) (A : Slot) [Live A] [∀ i, AddCommGroup (A i)]

/-- Ad Fcross first path, a,b,c = l,m,n. Continue through all h. -/
def crossTop (l m n h : ℝ) : Core a.env (A * A) :=
  if h ≤ n then
    a.plane A l h ⊗ₛ a.plane A m n
  else
    XP A ◂ₛ (a.plane A l n ⊗ₛ a.plane A m h)

/-- Ad Fcross second path, a,c,d = l,m,n. Continue through all h. -/
def crossBot (l m n h : ℝ) : Core a.env (A * A) :=
  if l ≤ h then
    a.plane A l m ⊗ₛ a.plane A h n
  else
    PY A ◂ₛ (a.plane A h m ⊗ₛ a.plane A l n)

variable {l m n h : ℝ}

theorem crossTop_left (hh : h ≤ n) :
    a.crossTop A l m n h = a.plane A l h ⊗ₛ a.plane A m n :=
  _root_.ite_eq_left hh

theorem crossBot_right (hh : l ≤ h) :
    a.crossBot A l m n h = a.plane A l m ⊗ₛ a.plane A h n :=
  _root_.ite_eq_left hh

variable {A}

theorem crossTop_right (r : a.Rated A) (p : l ≤ m) (q : m ≤ n) (hh : n ≤ h) :
    a.crossTop A l m n h = XP A ◂ₛ (a.plane A l n ⊗ₛ a.plane A m h) := by
  rcases hh.eq_or_lt with rfl|hh
  · rw [crossTop_left _ _ le_rfl, plane_of_le _ (p.trans q), plane_of_le _ q]
    exact (a.control_ghz r r p q le_rfl _ (fun _ _ => rfl)).symm
  · exact _root_.ite_eq_right hh.not_ge

theorem crossBot_left (r : a.Rated A) (p : l ≤ m) (q : m ≤ n) (hh : h ≤ l) :
    a.crossBot A l m n h = PY A ◂ₛ (a.plane A h m ⊗ₛ a.plane A l n) := by
  rcases hh.eq_or_lt with rfl|hh
  · rw [crossBot_right _ _ le_rfl, plane_of_le _ p, plane_of_le _ (p.trans q)]
    exact (a.control_ghzL r r le_rfl p q _ (fun _ _ => rfl)).symm
  · exact _root_.ite_eq_right hh.not_ge

private theorem switch (r : a.Rated A) {p q : ℝ}
    (lo : l ≤ p) (mid : p ≤ q) (hi : q ≤ n) :
    XP A ◂ₛ (a.plane A p q ⊗ₛ a.plane A l n) =
      PY A ◂ₛ (a.plane A l n ⊗ₛ a.plane A p q) := by
  rw [plane_of_le _ mid, plane_of_le _ ((lo.trans mid).trans hi),
    ← Core.ten_swap (a.ghz A l n)]
  apply (Core.isometry_perm (PY A).symm).injective
  rw [Core.perm_symm_perm, ← Core.perm_trans, ← Core.perm_trans]
  apply a.control_ghz r r lo mid hi
  intro i p
  change p.1 + p.2 - p.2 = _
  exact add_sub_cancel_right ..

theorem crossTop_pure (r : a.Rated A) (p : l ≤ n) (h : ℝ) :
    a.crossTop A l l n h = PY A ◂ₛ (a.plane A l h ⊗ₛ a.plane A l n) := by
  rcases le_total h n with e|e
  · rw [crossTop_left _ _ e, plane_of_le _ p]
    symm
    rcases le_total h l with d|d
    · exact ((Core.Taps.ghz r p).atTemp le_rfl p).minusL r d le_rfl (fun _ y => y) _ (fun _ _ => rfl)
    · rw [plane_of_le _ d]
      exact a.control_ghzL r r le_rfl d e _ (fun _ _ => rfl)
  · rw [crossTop_right _ r le_rfl p e]
    exact a.switch r le_rfl p e

theorem crossBot_pure (r : a.Rated A) (p : l ≤ n) (h : ℝ) :
    a.crossBot A l n n h = XP A ◂ₛ (a.plane A l n ⊗ₛ a.plane A h n) := by
  rcases le_total l h with e|e
  · rw [crossBot_right _ _ e, plane_of_le _ p]
    symm
    rcases le_total n h with d|d
    · exact ((Core.Taps.ghz r p).atTemp p le_rfl).translation r le_rfl d
        (fun _ x => x) _ (fun _ _ => rfl)
    · rw [plane_of_le _ d]
      exact a.control_ghz r r e d le_rfl _ (fun _ _ => rfl)
  · rw [crossBot_left _ r p le_rfl e]
    exact (a.switch r e p le_rfl).symm

theorem dist_crossTop_sq (r : a.Rated A) (p : l ≤ m) (q : m ≤ n) (x y : ℝ) :
    dist (a.crossTop A l m n x) (a.crossTop A l m n y) ^ 2 =
      a.rate A / 2 * (x-y)^2 := by
  apply stitch _ (a.crossTop A l l n) _ (a.rate A / 2 * (l-m)^2) n
  · exact div_nonneg (a.rate_nonneg _) (by norm_num)
  · intros; rw [crossTop_left, crossTop_left, Core.dist_sq_ten, dist_plane_sq, dist_plane_sq] <;>
      first | assumption | ring
  · intros; rw [crossTop_right, crossTop_right, Core.dist_perm, Core.dist_sq_ten, dist_plane_sq,
      dist_plane_sq] <;> first | assumption | ring
  · intros; rw [a.crossTop_pure r (p.trans q), a.crossTop_pure r (p.trans q), Core.dist_perm,
      Core.dist_sq_ten, dist_plane_sq, dist_plane_sq]; ring
  · intros; rw [crossTop_left, crossTop_left, Core.dist_sq_ten, dist_plane_sq, dist_plane_sq] <;>
      first | assumption | ring
  · intros; rw [crossTop_right, crossTop_right _ r le_rfl (p.trans q), Core.dist_perm, Core.dist_sq_ten,
      dist_plane_sq, dist_plane_sq] <;> first | assumption | ring

theorem dist_crossBot_sq (r : a.Rated A) (p : l ≤ m) (q : m ≤ n) (x y : ℝ) :
    dist (a.crossBot A l m n x) (a.crossBot A l m n y) ^ 2 =
      a.rate A / 2 * (x-y)^2 := by
  apply stitch _ (a.crossBot A l n n) _ (a.rate A / 2 * (m-n)^2) l
  · exact div_nonneg (a.rate_nonneg _) (by norm_num)
  · intros; rw [crossBot_left, crossBot_left, Core.dist_perm, Core.dist_sq_ten, dist_plane_sq,
      dist_plane_sq] <;> first | assumption | ring
  · intros; rw [crossBot_right, crossBot_right, Core.dist_sq_ten, dist_plane_sq, dist_plane_sq] <;>
      first | assumption | ring
  · intros; rw [a.crossBot_pure r (p.trans q), a.crossBot_pure r (p.trans q), Core.dist_perm,
      Core.dist_sq_ten, dist_plane_sq, dist_plane_sq]; ring
  · intros; rw [crossBot_left, crossBot_left _ r (p.trans q) le_rfl, Core.dist_perm, Core.dist_sq_ten,
      dist_plane_sq, dist_plane_sq] <;> first | assumption | ring
  · intros; rw [crossBot_right, crossBot_right, Core.dist_sq_ten, dist_plane_sq, dist_plane_sq] <;>
      first | assumption | ring

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
