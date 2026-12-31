module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys

/-!
# Gluing along strings

A reusable acyclicity argument: cover an area by a chain of pieces
such that each overlap lies in every intervening piece. The difference
operator from the product on pieces to product on consecutive overlaps
has kernel the module on the whole, and for systems with surjective
shrink maps along the overlaps' right legs it's also surjective. Includes
ordinary subdivisions and exhaustion towers as well as the moving mesh.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open Function

/-- Cover by a string; only consecutive overlaps are specified. -/
structure Ribbon (A : Area) (B C : ℕ → Area) : Prop where
  part (n) : B n ≤ A
  cover : A ≤ ⨆ n, B n
  running {i j k} (p : i ≤ j) (q : j ≤ k) : B i ⊓ B k ≤ B j
  left (n) : C n ≤ B n
  right (n) : C n ≤ B (n+1)
  overlap (n) : B n ⊓ B (n+1) ≤ C n

namespace Ribbon

lemma tower {A : Area} {B : ℕ → Area} (b : ∀ n, B n ≤ A) (cov : A ≤ ⨆ n, B n)
    (m : Monotone B) : Ribbon A B B :=
  ⟨b, cov, fun p _ ↦ inf_le_left.trans (m p),
    fun _ ↦ le_rfl, fun _ ↦ m (Nat.le_succ _), fun _ ↦ inf_le_left⟩

def once {α : Type} (a b : α) : ℕ → α
  | 0 => a
  | _+1 => b

lemma pair {A B C D : Area} (b : B ≤ A) (c : C ≤ A) (cov : A ≤ B ⊔ C)
    (p : D ≤ B) (q : D ≤ C) (ov : B ⊓ C ≤ D) :
    Ribbon A (once B C) (once D C) where
  part n := by cases n; exact b; exact c
  cover := cov.trans (sup_le (le_iSup (once B C) 0) (le_iSup (once B C) 1))
  running {i j k} h k' := by
    cases j
    · have : i = 0 := by omega
      subst i; exact inf_le_left
    · cases k
      · omega
      · exact inf_le_right
  left n := by cases n; exact p; exact le_rfl
  right n := by cases n; exact q; exact le_rfl
  overlap n := by cases n; exact ov; exact inf_le_left

variable {A : Area} {B C : ℕ → Area}
variable {R : Type} [Ring R] (r : Ribbon A B C) (X : Sys R Area)

def parts : X.val A →ₗ[R] (∀ n, X.val (B n)) :=
  LinearMap.pi fun n ↦ X.res (r.part n)

def diff : (∀ n, X.val (B n)) →ₗ[R] (∀ n, X.val (C n)) :=
  LinearMap.pi fun n ↦
    (X.res (r.left n)).comp (LinearMap.proj n) -
    (X.res (r.right n)).comp (LinearMap.proj (n+1))

@[simp] lemma parts_apply (x) (n) : r.parts X x n = X.res (r.part n) x := rfl

@[simp] lemma diff_apply (x) (n) :
    r.diff X x n = X.res (r.left n) (x n) - X.res (r.right n) (x (n+1)) := rfl

variable {X}

lemma injective (xs : X.Sheaf) : Injective (r.parts X) :=
  fun _ _ h ↦ xs.unique r.part r.cover _ _ (congrFun h)

lemma matches_of_diff (x) (h : r.diff X x = 0) : X.Matches x := by
  have eq (i j) (e : i ≤ j) (U : Area) (p : U ≤ B i) (q : U ≤ B j) :
      X.res p (x i) = X.res q (x j) := by
    induction j, e using Nat.le_induction with
    | base => rfl
    | succ j e ih =>
      have mid := (le_inf p q).trans (r.running e (Nat.le_succ j))
      have ov := (le_inf mid q).trans (r.overlap j)
      have step := congrFun h j
      rw [diff_apply, Pi.zero_apply, sub_eq_zero] at step
      rw [ih mid]
      simpa only [X.res_res] using congrArg (X.res ov) step
  intro i j
  rcases le_total i j with e | e
  · exact eq i j e _ _ _
  · exact (eq j i e _ _ _).symm

lemma exact (xs : X.Sheaf) : Function.Exact (r.parts X) (r.diff X) := by
  intro x
  constructor
  · intro h
    obtain ⟨y,e⟩ := xs.glue r.part r.cover x (r.matches_of_diff x h)
    exact ⟨y, funext e⟩
  · rintro ⟨y,rfl⟩
    funext n
    simp

lemma solve (s : ∀ n, Surjective (X.res (r.right n)))
    (y) (x₀ : X.val (B 0)) :
    ∃ x, r.diff X x = y ∧ x 0 = x₀ := by
  let x : ∀ n, X.val (B n) :=
    Nat.rec x₀ (fun n a ↦ (s n (X.res (r.left n) a - y n)).choose)
  refine ⟨x, funext fun n ↦ ?_, rfl⟩
  rw [diff_apply, sub_eq_iff_eq_add']
  have e : X.res (r.right n) (x (n+1)) = _ :=
    (s n (X.res (r.left n) (x n) - y n)).choose_spec
  rw [e, sub_add_cancel]

lemma surjective (s : ∀ n, Surjective (X.res (r.right n))) :
    Surjective (r.diff X) := by
  intro y
  obtain ⟨x,h,-⟩ := r.solve s y 0
  exact ⟨x,h⟩

lemma surjective_res (xs : X.Sheaf) (s : ∀ n, Surjective (X.res (r.right n))) :
    Surjective (X.res (r.part 0)) := by
  intro x₀
  obtain ⟨x,h,e⟩ := r.solve s 0 x₀
  obtain ⟨a,rfl⟩ := (r.exact xs x).mp h
  exact ⟨a,e⟩

variable {Y Z : Sys R Area}

lemma map_diff (f : X.Hom Y) (x) (n) :
    f.app (C n) (r.diff X x n) =
    r.diff Y (fun i ↦ f.app (B i) (x i)) n := by
  simp

lemma ses (f : X.Hom Y) (g : Y.Hom Z)
    (xs : X.Sheaf) (ys : Y.Sheaf) (zs : Z.Sheaf)
    (b : ∀ n, SES (f.app (B n)) (g.app (B n))) (c : ∀ n, SES (f.app (C n)) (g.app (C n)))
    (s : ∀ n, Surjective (X.res (r.right n))) :
    SES (f.app A) (g.app A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x x' h
    apply r.injective xs
    funext n
    apply (b n).1
    rw [parts_apply, parts_apply, f.map_res, f.map_res, h]
  · intro y
    constructor
    · intro h
      have hy (n) : g.app (B n) (r.parts Y y n) = 0 := by simp [h]
      choose x e using fun n ↦ ((b n).ex _).mp (hy n)
      have hz : r.diff X x = 0 := by
        funext n
        apply (c n).1
        rw [map_diff, funext e, Pi.zero_apply, map_zero]
        simp
      obtain ⟨a,rfl⟩ := (r.exact xs x).mp hz
      refine ⟨a, r.injective ys (funext fun n ↦ ?_)⟩
      rw [← e, parts_apply, parts_apply, f.map_res]
    · rintro ⟨x,rfl⟩
      apply r.injective zs
      funext n
      rw [parts_apply, ← g.map_res, ← f.map_res, map_zero, Pi.zero_apply]
      exact ((b n).ex _).mpr ⟨_,rfl⟩
  · intro z
    choose y e using fun n ↦ (b n).surj (r.parts Z z n)
    have hy (n) : g.app (C n) (r.diff Y y n) = 0 := by
      rw [map_diff, funext e]
      simp
    choose d hd using fun n ↦ ((c n).ex _).mp (hy n)
    obtain ⟨x,rfl⟩ := r.surjective s d
    have hz : r.diff Y (y - fun n ↦ f.app (B n) (x n)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact funext fun n ↦ by rw [← map_diff, hd]
    obtain ⟨a,ha⟩ := (r.exact ys _).mp hz
    refine ⟨a, r.injective zs (funext fun n ↦ ?_)⟩
    have gf : g.app (B n) (f.app (B n) (x n)) = 0 := ((b n).ex _).mpr ⟨_,rfl⟩
    rw [parts_apply, ← g.map_res, ← r.parts_apply, ha, Pi.sub_apply, map_sub, gf, sub_zero, e]

end Ribbon

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
