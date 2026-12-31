module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cosimp
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Čech complexes of sets -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

structure W (I : Type) (n : ℕ) : Type 1 where
  fn : Fin n → I

variable {I J : Type} {n m : ℕ}

instance : CoeFun (W I n) (fun _ => Fin n → I) := ⟨W.fn⟩

@[ext] lemma W.ext {w w' : W I n} (h : ∀ i, w i = w' i) : w = w' := by
  cases w; cases w'; congr; exact funext h

instance [Finite I] : Finite (W I n) :=
  letI := Fintype.ofFinite I
  Finite.of_injective W.fn (fun _ _ e => W.ext (congrFun e))

def W.map (f : I → J) (w : W I n) : W J n := ⟨fun i => f (w i)⟩

def W.take (w : W I n) (f : Δ m n) : W I m := ⟨fun i => w (f i)⟩

def W.cons (a : I) (w : W I n) : W I (n+1) := ⟨Fin.cons a w.fn⟩

def W.nil : W I 0 := ⟨Fin.elim0⟩

instance : Subsingleton (W I 0) := ⟨fun _ _ => W.ext (fun i => i.elim0)⟩

@[simp] lemma W.cons_zero (a : I) (w : W I n) : cons a w 0 = a := rfl

@[simp] lemma W.cons_succ (a : I) (w : W I n) (i) : cons a w i.succ = w i := by
  simp [W.cons]

variable (I) (L : Type) [AddCommGroup L]

@[instance_reducible]
def raw : CoAb where
  X n := .of (W I n → L)
  map f := .mk' (fun x w => x (w.take f)) (fun _ _ => rfl)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

variable {I L}

def extra (a : I) : (raw I L).Extra where
  h n := .mk' (fun x w => x (w.cons a)) (fun _ _ => rfl)
  left n x := by
    funext w
    change x _ = x _
    exact congrArg x (W.ext fun i => W.cons_succ a w i)
  natural f x := by
    funext w
    change x ((w.cons a).take f.take) = x ((w.take f).cons a)
    apply congrArg x
    ext i
    cases i using Fin.cases
    · rfl
    · simp [W.take]

def diff : (W I n → L) →+ (W I (n+1) → L) := (raw I L).alt n

@[simp] lemma diff_diff (x : W I n → L) : diff (diff x) = 0 := (raw I L).alt_alt n x

lemma diff_at (x : W I n → L) (w) :
    diff x w = ∑ i ∈ Finset.range (n+1), sgn i • x (w.take (.δ n i)) := by
  rw [diff, CoAb.alt_apply]
  exact Finset.sum_apply ..

lemma diff_map (x : W J n → L) (f : I → J) (w) :
    diff (fun u => x (u.map f)) w = diff x (w.map f) := by
  rw [diff_at, diff_at]; rfl

lemma diff_cons {x : W I (n+1) → L} (hx : diff x = 0) (a : I) :
    diff (fun u => x (u.cons a)) = x := (extra a).exact n x hx

lemma diff_inj {x : W I 0 → L} (hx : diff x = 0) (a : I) : x = 0 := by
  funext u
  have h := congrFun hx (u.cons a)
  rw [diff_at] at h
  simpa [Subsingleton.elim ((u.cons a).take (.δ 0 0)) u] using h

lemma diff_comm (x : W I m → W J n → L) (u v) :
    diff (fun w => diff (x w) v) u = diff (fun w => diff (fun t => x t w) u) v := by
  simp only [diff_at, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

