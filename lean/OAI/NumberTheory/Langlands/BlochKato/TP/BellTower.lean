module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Data.PNat.Basic

/-!
# The simple inverse limit of a sequence of reductions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- A projective system over divisibility. -/
structure BellTower (E : Point) where
  V (m : ℕ) [NeZero m] : Ob E.R
  red {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) : V n →ₗ[E.R] V m
  red_self {m : ℕ} [NeZero m] (x : V m) : red (dvd_refl m) x = x
  red_red {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] (h : m ∣ n) (k : n ∣ l)
    (x : V l) : red h (red k x) = red (h.trans k) x

namespace BellTower

variable {E : Point} (T U : BellTower E)

attribute [simp] red_self red_red

private def sub : Submodule E.R (∀ m : ℕ+, T.V m) where
  carrier := {x | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), T.red h (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy m n h := (map_add ..).trans (congrArg₂ (· + ·) (hx m n h) (hy m n h))
  smul_mem' a _ hx m n h := (map_smul ..).trans (congrArg (a • ·) (hx m n h))

def fullOb : Ob E.R := .of _ (↥(sub T))

/-- Inverse limit module of the tower. -/
abbrev Full : Type := T.fullOb

def proj (m : ℕ) [NeZero m] : T.Full →ₗ[E.R] T.V m where
  toFun x := x.1 ⟨m, NeZero.pos m⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext {x y : T.Full} (h : ∀ m [NeZero m], T.proj m x = T.proj m y) : x = y :=
  Subtype.ext (funext fun m => h m)

@[simp] theorem red_proj {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : T.Full) :
    T.red h (T.proj n x) = T.proj m x :=
  x.2 ⟨m, NeZero.pos m⟩ ⟨n, NeZero.pos n⟩ h

def assemble (x : ∀ m [NeZero m], T.V m)
    (hx : ∀ {m n} [NeZero m] [NeZero n] (h : m ∣ n), T.red h (x n) = x m) : T.Full :=
  ⟨fun m => x m, fun _ _ h => hx h⟩

@[simp] theorem proj_assemble (x : ∀ m [NeZero m], T.V m) (hx) (m) [NeZero m] :
    T.proj m (T.assemble x hx) = x m := by rfl

/-- Criterion for a family of maps to give a map of towers. -/
structure Compat (f : ∀ m [NeZero m], T.V m →ₗ[E.R] U.V m) : Prop where
  sq {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : T.V n) :
    U.red h (f n x) = f m (T.red h x)

private def mkMap (f : ∀ m [NeZero m], T.V m →ₗ[E.R] U.V m) (hf : T.Compat U f) :
    T.Full →ₗ[E.R] U.Full where
  toFun x := U.assemble (fun m _ => f m (T.proj m x))
    (fun h => by rw [hf.sq h, red_proj])
  map_add' x y := U.ext fun m _ => by simp
  map_smul' a x := U.ext fun m _ => by simp

open Classical in
/-- Map of full modules, junk unless compatible. -/
def map (f : ∀ m [NeZero m], T.V m →ₗ[E.R] U.V m) :
    T.Full →ₗ[E.R] U.Full :=
  if h : T.Compat U f then mkMap T U f h else 0

theorem Compat.proj_map {T U : BellTower E} {f} (hf : T.Compat U f)
    (m) [NeZero m] (x) : U.proj m (T.map U f x) = f m (T.proj m x) := by
  rw [map, dite_eq_left hf]
  rfl

theorem stone (h : ∀ m [NeZero m], E.Stone (T.V m)) : E.Stone T.Full := by
  have xs : E.Stone (∀ m : ℕ+, T.V m) := Point.Stone.pi (fun _ => h _)
  have eq : (sub T : Set (∀ m : ℕ+, T.V m)) = ⋂ (m : ℕ+) (n : ℕ+) (d : (m : ℕ) ∣ n),
        {x | T.red d (x n) = x m} := Set.ext fun x => by
    change (∀ (m n : ℕ+) (d : (m : ℕ) ∣ n), T.red d (x n) = x m) ↔ _
    simp
  suffices E.Compact (sub T : Set (∀ m : ℕ+, T.V m)) from xs.submodule this
  rw [eq]
  refine xs.iInter fun m => xs.iInter fun n => xs.iInter fun d => ?_
  exact xs.equalizer (h _) (fun b x => (T.red d).map_smul (E.of b) (x n)) (fun _ _ => rfl)

end BellTower

end OAI.NumberTheory.Langlands.BlochKato.TP
