module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real

/-- Windows outside the leaves don't matter. The root should be in
the face when using the shape for reading. -/
@[ext] structure Shape where
  face : Finset ℝ
  root : ℝ
  w : ℝ → Window

namespace Shape
variable (T : Shape)

def leaves : Finset ℝ := T.face.erase T.root
def lag (t : ℝ → ℝ) (i : ℝ) := t i - t T.root

/-- Common units; raw (includes the arbitrary window at the root). -/
def height (t : ℝ → ℝ) (i : ℝ) := exp (t i) * T.w i (T.lag t i)

/-- Common units, setting zero at the root. -/
def high (t : ℝ → ℝ) (i : ℝ) := if i = T.root then 0 else T.height t i

def Pos (t : ℝ → ℝ) : Prop := ∀ i ∈ T.leaves, 0 < T.w i (T.lag t i)
def Short (L : ℝ) : Prop :=
  ∀ i ∈ T.leaves, ∃ a b, b - a < L ∧ ∀ x, 0 < T.w i x → x ∈ Set.Icc a b

/-- Path criterion for sending. -/
structure Path (U : Shape) : Prop where
  sub : T.face ⊆ U.face
  pays (t : ℝ → ℝ) (h : U.Pos t) : ∀ i ∈ T.leaves,
    U.high t T.root + U.high t i ≤ T.height t i

@[instance_reducible] def on (s : Finset ℝ) : Shape := { T with face := s }
@[instance_reducible] def atW (u : ℝ → Window) : Shape := { T with w := u }
@[instance_reducible] def set (i : ℝ) (l : Window) : Shape := T.atW (Function.update T.w i l)

def Over (u : ℝ → Window) : Prop := ∀ i ∈ T.leaves, u i ≤ T.w i

/-- Offsets pay the shared edge in combination. This also covers
the unchanged-root case: then it just means one offset pays its edge. -/
def Share (o : ℝ → Window) (U : Shape) : Prop :=
  ∃ a : ℝ → ℝ, (∀ i ∈ T.leaves, 0 ≤ a i) ∧ ∑ i ∈ T.leaves, a i = 1 ∧
    ∀ i ∈ T.leaves, 0 < a i → ∀ t, U.Pos t →
      a i * U.high t T.root + U.high t i ≤ (T.atW o).height t i

variable {T} {U P : Shape} {s s' : Finset ℝ} {t : ℝ → ℝ} {u v o : ℝ → Window}
  {i j : ℝ} {l p : Window} {d L : ℝ}

theorem mem_leaves : i ∈ T.leaves ↔ i ≠ T.root ∧ i ∈ T.face := Finset.mem_erase
theorem leaf_mem (h : i ∈ T.leaves) : i ∈ T.face := (mem_leaves.mp h).2
theorem leaf_ne (h : i ∈ T.leaves) : i ≠ T.root := (mem_leaves.mp h).1

variable (T t i) in
theorem height_nonneg : 0 ≤ T.height t i := mul_nonneg (exp_pos _).le (Window.nonneg ..)
variable (T t i) in
theorem high_nonneg : 0 ≤ T.high t i := by
  unfold high
  split
  · exact le_rfl
  · exact height_nonneg ..

@[simp] theorem high_root : T.high t T.root = 0 := _root_.ite_eq_left rfl
theorem high_eq (h : i ≠ T.root) : T.high t i = T.height t i := _root_.ite_eq_right h

theorem Pos.height_pos (e : T.Pos t) (h : i ∈ T.leaves) : 0 < T.height t i :=
  mul_pos (exp_pos _) (e i h)

theorem Pos.high_pos (e : T.Pos t) (h : i ∈ T.leaves) : 0 < T.high t i := by
  rw [high_eq (leaf_ne h)]
  exact e.height_pos h

@[simp] theorem on_face : (T.on s).face = s := rfl
@[simp] theorem on_root : (T.on s).root = T.root := rfl
@[simp] theorem on_w : (T.on s).w = T.w := rfl
@[simp] theorem on_lag : (T.on s).lag = T.lag := rfl
@[simp] theorem on_height : (T.on s).height = T.height := rfl
@[simp] theorem on_high : (T.on s).high = T.high := rfl
@[simp] theorem on_self : T.on T.face = T := rfl
@[simp] theorem on_on : (T.on s).on s' = T.on s' := rfl

@[simp] theorem atW_face : (T.atW u).face = T.face := rfl
@[simp] theorem atW_root : (T.atW u).root = T.root := rfl
@[simp] theorem atW_leaves : (T.atW u).leaves = T.leaves := rfl
@[simp] theorem atW_w : (T.atW u).w = u := rfl
@[simp] theorem atW_lag : (T.atW u).lag = T.lag := rfl
@[simp] theorem atW_self : T.atW T.w = T := rfl
@[simp] theorem atW_atW : (T.atW u).atW v = T.atW v := rfl

@[simp] theorem set_face : (T.set i l).face = T.face := rfl
@[simp] theorem set_root : (T.set i l).root = T.root := rfl
@[simp] theorem set_leaves : (T.set i l).leaves = T.leaves := rfl
@[simp] theorem set_w : (T.set i l).w = Function.update T.w i l := rfl
@[simp] theorem set_lag : (T.set i l).lag = T.lag := rfl
@[simp] theorem set_self : T.set i (T.w i) = T := by simp [set]
@[simp] theorem set_set : (T.set i l).set i p = T.set i p := by simp [set]

theorem Short.mono (h : T.Short d) (l : d ≤ L) : T.Short L :=
  fun i e => (h i e).imp fun _ => Exists.imp fun _ => And.imp_left (·.trans_le l)

theorem Short.shrink (h : T.Short d) (l : T.Over u) : (T.atW u).Short d :=
  fun i e => (h i e).imp fun _ => Exists.imp fun _ => And.imp_right fun f x p =>
    f x (p.trans_le (l i e x))

theorem leaves_mono (h : s ⊆ s') : (T.on s).leaves ⊆ (T.on s').leaves :=
  Finset.erase_subset_erase _ h

theorem leaves_on (h : s ⊆ T.face) : (T.on s).leaves ⊆ T.leaves :=
  leaves_mono (T := T) h

theorem Short.on (h : T.Short d) (e : s ⊆ T.face) : (T.on s).Short d :=
  fun i hi => h i (leaves_on e hi)

theorem Over.on (h : T.Over o) (e : s ⊆ T.face) : (T.on s).Over o :=
  fun i hi => h i (leaves_on e hi)

theorem over_self (T : Shape) : T.Over T.w := fun _ _ => le_rfl
theorem Over.trans (h : T.Over u) (k : (T.atW u).Over v) : T.Over v :=
  fun i hi => (k i hi).trans (h i hi)
theorem over_set (h : l ≤ T.w i) : T.Over (T.set i l).w := by
  intro j _
  obtain rfl|e := eq_or_ne j i
  · simpa
  simp [e]

namespace Path

theorem strict (h : T.face ⊆ U.face) (r : T.root = U.root) (o : T.Over U.w) : T.Path U :=
  ⟨h, fun t _ i hi => by
    rw [r, high_root, zero_add, high_eq (r ▸ leaf_ne hi)]
    unfold height lag
    rw [r]
    exact mul_le_mul_of_nonneg_left (o i hi _) (exp_pos _).le⟩

theorem refl (T : Shape) : T.Path T := strict (by rfl) rfl (over_self T)
theorem on (h : s ⊆ T.face) : (T.on s).Path T := strict h rfl (over_self (T.on s))
theorem shrink (h : T.Over u) : T.Path (T.atW u) := strict (by rfl) rfl h
theorem set (h : l ≤ T.w i) : T.Path (T.set i l) := shrink (over_set h)

theorem pos (h : T.Path U) (root : T.root ∈ T.face) (e : U.Pos t) : T.Pos t := by
  intro i hi
  suffices 0 < T.height t i from pos_of_mul_pos_right this (exp_pos _).le
  refine lt_of_lt_of_le ?_ (h.pays t e i hi)
  obtain rfl|n := eq_or_ne i U.root
  · rw [high_root, add_zero]
    exact e.high_pos (mem_leaves.mpr ⟨(leaf_ne hi).symm, h.sub root⟩)

  exact add_pos_of_nonneg_of_pos (high_nonneg ..)
    (e.high_pos (mem_leaves.mpr ⟨n, h.sub (leaf_mem hi)⟩))

theorem pair (h : T.Path U) (e : U.Pos t) (hi : i ∈ T.face) (hj : j ∈ T.face) (hne : i ≠ j) :
    U.high t i + U.high t j ≤ T.high t i + T.high t j := by
  obtain rfl|n := eq_or_ne i T.root
  · rw [high_root, zero_add, high_eq hne.symm]
    exact h.pays t e j (mem_leaves.mpr ⟨hne.symm,hj⟩)
  have x := h.pays t e i (mem_leaves.mpr ⟨n,hi⟩)
  rw [high_eq n]
  obtain rfl|m := eq_or_ne j T.root
  · rwa [add_comm, high_root, add_zero]
  rw [high_eq m]
  exact add_le_add ((le_add_of_nonneg_left (high_nonneg ..)).trans x)
    ((le_add_of_nonneg_left (high_nonneg ..)).trans (h.pays _ e _ (mem_leaves.mpr ⟨m,hj⟩)))

theorem trans (h : T.Path U) (k : U.Path P) (tr : T.root ∈ T.face) (ur : U.root ∈ U.face) :
    T.Path P :=
  ⟨h.sub.trans k.sub, fun _ e _ hi =>
    (k.pair e (h.sub tr) (h.sub (leaf_mem hi)) (leaf_ne hi).symm).trans
      (h.pays _ (k.pos ur e) _ hi)⟩

end Path
end Shape

/-- Polynomial control on a pool of windows.
For measured tests these are the small pieces or accumulated windows
used for subdivision. For full-depth tests one instead picks any finite
list. -/
structure Coaches {I : Type*} (n : I → ℕ) (pool : I → Set Window) : Prop where
  zero : ∀ i, 0 ∈ pool i
  bound : ∃ R, ∀ i, ∀ w ∈ pool i, ∀ x : ℝ, 0 < w x → |x| ≤ R
  smooth : ∀ k : ℕ, ∃ p : Bound.Growth, ∀ i, ∀ w ∈ pool i, ∀ x : ℝ,
    |iteratedDeriv k (w : ℝ → ℝ) x| ≤ p (n i)

theorem Coaches.finite {I : Type*} (n : I → ℕ) {s : Set Window} (h : s.Finite) (z : 0 ∈ s) :
    Coaches n (fun _ => s) where
  zero _ := z
  bound := by
    choose r hr using fun w : Window =>
      w.compact.isCompact.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨R,hR⟩ := (h.image r).exists_le
    exact ⟨R, fun _ w hw x p =>
      (hr w x (subset_tsupport _ p.ne')).trans (hR _ ⟨_,hw,rfl⟩)⟩
  smooth k := by
    have comp (w : Window) : HasCompactSupport (iteratedDeriv k (w : ℝ → ℝ)) := by
      induction k with
      | zero => simpa using w.compact
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    choose r hr using fun w : Window =>
      (comp w).exists_bound_of_continuous (w.smooth.continuous_iteratedDeriv _
        (WithTop.coe_le_coe.mpr (_root_.ENat.natCast_lt_top k).le))
    obtain ⟨R,hR⟩ := (h.image r).exists_le
    exact ⟨.const R, fun _ w hw x =>
      ((hr w x).trans (hR _ ⟨_,hw,rfl⟩)).trans (le_abs_self R)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
