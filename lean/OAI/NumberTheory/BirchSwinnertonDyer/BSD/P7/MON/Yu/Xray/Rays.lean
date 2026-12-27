module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Exceptional checker: the positive-root table
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray

open scoped RealInnerProductSpace
open Classical

def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i a => a && f i) n

@[simp] theorem every_iff (n f) : every n f ↔ ∀ i < n, f i := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (every n f && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact h i hlt
      · exact h'
    · exact fun h => ⟨fun i hi ↦ h i (by omega), h n (by omega)⟩

def tally (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i a => Nat.add a (f i)) n

lemma tally_fin (n f) : tally n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change tally n f + f n = _
    rw [ih]
    rfl

def lt (x y : ℕ) := !(Nat.ble y x)
def eqn (x y : ℕ) := Nat.beq x y

@[simp] theorem lt_iff (x y) : lt x y ↔ x < y := by
  rw [lt, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq, not_le]
@[simp] theorem eqn_iff (x y) : eqn x y ↔ x = y := by
  simp [eqn]

/-- Positive roots r < m, with simple-root coordinates. `perm r` acts by reflecting
in r and choosing the positive root of the resulting sign-pair. Table entries at
invalid indices don't matter. -/
structure Book where
  n : ℕ
  m : ℕ
  coord : ℕ → ℕ → ℕ
  perm : ℕ → ℕ → ℕ
  seed : ℕ → ℕ         -- simple root as a ray

  -- auxiliaries
  step : ℕ → ℕ         -- simple generator to use
  parent : ℕ → ℕ       -- ray from which generated
  weight : ℕ → ℕ       -- sorting form

namespace Book

variable (b : Book)

def dot (r : ℕ) (f : ℕ → ℕ) :=
  tally b.n (fun j => Nat.mul (b.coord r j) (f j))

def key (r : ℕ) := b.dot r b.weight

def sorted : Bool :=
  every b.m fun r => lt 0 (b.key r) &&
    (!lt (r+1) b.m || lt (b.key (r+1)) (b.key r))

def atom : Bool :=
  every b.n fun j =>
    lt (b.seed j) b.m &&
    every b.n (fun k => eqn (b.coord (b.seed j) k) (if j = k then 1 else 0))

def bounded : Bool :=
  every b.m fun r => every b.m fun t =>
    lt (b.perm r t) b.m

def adjacent (j k : ℕ) := if j = k then 0 else excEdge b.n j k

/-- Reflect t through simple j. -/
def up (j t : ℕ) := b.perm (b.seed j) t

def simple : Bool :=
  every b.n fun j => every b.m fun t =>
    let q := b.up j t
    (eqn t (b.seed j) && eqn q t) ||
    (eqn (Nat.add (b.coord q j) (b.coord t j)) (b.dot t (b.adjacent j)) &&
      every b.n fun k => eqn j k || eqn (b.coord q k) (b.coord t k))

def ascent : Bool :=
  every b.m fun r =>
    let j := b.step r
    let p := b.parent r
    lt j b.n &&
    (eqn r (b.seed j) ||
      (lt r p && (lt p b.m && (eqn (b.up j p) r &&
        every b.m fun t => eqn (b.perm r t) (b.up j (b.perm p (b.up j t)))))))

structure Valid : Prop where
  sorted : b.sorted
  atom : b.atom
  bounded : b.bounded
  simple : b.simple
  ascent : b.ascent

end Book

variable {b : Book}

theorem Book.Valid.bound (v : b.Valid) {r t} (h : r < b.m) (g : t < b.m) :
    b.perm r t < b.m := by
  have := v.bounded
  simp only [Book.bounded, every_iff, lt_iff] at this
  exact this r h t g

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S : Finset V} {x y z : V}

def PM (x y : V) : Prop := x = y ∨ x = -y

omit [InnerProductSpace ℝ V] in
theorem PM.trans (p : PM x y) (q : PM y z) : PM x z := by
  rcases p with rfl | rfl
  · exact q
  rcases q with rfl | rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

theorem PM.map (p : PM x y) (g : V ≃ₗᵢ[ℝ] V) : PM (g x) (g y) := by
  rcases p with rfl | rfl
  · exact .inl rfl
  · exact .inr (map_neg _ _)

theorem PM.mem (p : PM x y) (h : Roots S) : x ∈ S ↔ y ∈ S := by
  rcases p with rfl | rfl
  · rfl
  · exact ⟨fun hx => by simpa using h.neg hx, h.neg⟩

theorem PM.reflection (p : PM x y) : refl x = refl y := by
  rcases p with rfl | rfl
  · rfl
  ext z
  simp [refl_apply, cart, mul_neg, neg_div]

/-- Interpreting a valid book in the root system. -/
structure World (b : Book) (R : Finset V) where
  valid : b.Valid
  roots : Roots R
  a : Fin b.n → V
  shape : Exceptional R a

namespace World

variable (w : World b R)

def ray (r : ℕ) : V :=
  ∑ j : Fin b.n, (b.coord r j : ℝ) • w.a j

theorem realize [FiniteDimensional ℝ V] (f : ℕ → ℕ) :
    ∃ x : V, (∀ j, ⟪w.a j, x⟫ = (f j : ℝ)) ∧
      ∀ r, ⟪w.ray r, x⟫ = (b.dot r f : ℝ) := by
  let basis := Module.Basis.span w.shape.li
  obtain ⟨g, hg⟩ := (basis.constr ℝ (fun i => (f i : ℝ))).exists_extend
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let x := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap g)
  have hx (j) : ⟪w.a j, x⟫ = (f j : ℝ) := by
    rw [real_inner_comm]
    unfold x
    rw [InnerProductSpace.toDual_symm_apply]
    change g (w.a j) = _
    have hh := DFunLike.congr_fun hg (basis j)
    rw [basis.constr_basis] at hh
    simpa [basis] using hh
  refine ⟨x, hx, fun r => ?_⟩
  simp [ray, sum_inner, real_inner_smul_left, hx, Book.dot, tally_fin, Nat.mul_eq]

include w

theorem seed (j : Fin b.n) : b.seed j < b.m ∧ w.ray (b.seed j) = w.a j := by
  have := w.valid.atom
  simp only [Book.atom, every_iff, Bool.and_eq_true, lt_iff, eqn_iff] at this
  obtain ⟨h, h'⟩ := this j j.isLt
  refine ⟨h, ?_⟩
  simp [ray, fun k : Fin b.n => h' k k.isLt, Fin.val_inj]

theorem distinct [FiniteDimensional ℝ V] {r t} (hr : r < b.m) (ht : t < b.m) :
    (w.ray r = w.ray t → r = t) ∧ w.ray r ≠ -w.ray t := by
  have h : ∀ i < b.m, 0 < b.key i ∧ (i+1 < b.m → b.key (i+1) < b.key i) := by
    simpa only [Book.sorted, every_iff, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, or_iff_not_imp_left, not_not, lt_iff]
      using w.valid.sorted
  have lt {i j : ℕ} (hij : i < j) (hj : j < b.m) : b.key j < b.key i := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := (h j (by omega)).2 hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
      · exact this.trans (ih hlt (by omega))
      · exact this
  obtain ⟨x, _, hx⟩ := w.realize b.weight
  change ∀ r, _ = (b.key r : ℝ) at hx
  constructor
  · intro he
    have e : (b.key r : ℝ) = b.key t := by rw [← hx, ← hx, he]
    norm_cast at e
    exact le_antisymm (le_of_not_gt fun l => (lt l hr).ne e)
      (le_of_not_gt fun l => (lt l ht).ne e.symm)
  · intro he
    have e := hx r
    rw [he, inner_neg_left, hx] at e
    have : 0 < (b.key r : ℝ) := by exact_mod_cast (h r hr).1
    linarith [Nat.cast_nonneg (α := ℝ) (b.key t)]

theorem simple_cart (j : Fin b.n) (t : ℕ) :
    cart (w.a j) (w.ray t) =
      2 * b.coord t j - b.dot t (b.adjacent j) := by
  calc
    _ = ∑ k : Fin b.n, b.coord t k * cart (w.a j) (w.a k) := by
      rw [cart, ray, inner_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, cart]
      ring
    _ = ∑ k : Fin b.n,
        ((if j = k then 2 * (b.coord t k : ℝ) else 0) -
          (b.coord t k : ℝ) * b.adjacent j k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [w.shape.shape, Book.adjacent, Fin.val_inj]
      split <;> push_cast <;> ring
    _ = _ := by
      simp [Finset.sum_sub_distrib, Book.dot, tally_fin, Nat.mul_eq]

theorem simple (j : Fin b.n) {t} (ht : t < b.m) :
    PM (refl (w.a j) (w.ray t)) (w.ray (b.up j t)) := by
  have h := w.valid.simple
  simp only [Book.simple, every_iff, Bool.or_eq_true, Bool.and_eq_true,
    eqn_iff, Nat.add_eq] at h
  rcases h j j.isLt t ht with ⟨rfl, hq⟩ | ⟨hc, hag⟩
  · right; rw [hq, (w.seed j).2, refl_self]
  left; rw [refl_apply, simple_cart, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
  rw [ray, ray, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [← sub_smul, ← hc, Nat.cast_add]
    congr 1
    ring
  · intro k _ ne
    rw [(hag k k.isLt).resolve_left (mt Fin.ext (Ne.symm ne)), sub_self]
  · simp

theorem up_bound (j : Fin b.n) {t} (ht : t < b.m) : b.up j t < b.m :=
  w.valid.bound (w.seed j).1 ht

theorem exhaust : ∀ x ∈ R, ∃ r < b.m, PM x (w.ray r) := by
  apply w.shape.induction
  · exact fun j => ⟨_, (w.seed j).1, .inl (w.seed j).2.symm⟩
  · rintro j x _ ⟨t, ht, p⟩
    exact ⟨_, w.up_bound j ht, (p.map _).trans (w.simple j ht)⟩

theorem sound (r) : r < b.m →
    w.ray r ∈ R ∧ ∀ t < b.m, PM (refl (w.ray r) (w.ray t)) (w.ray (b.perm r t)) := by
  induction r using (measure (fun r => b.m - r)).wf.induction
  rename_i i ih
  intro hi
  have h := w.valid.ascent
  simp only [Book.ascent, every_iff, Bool.and_eq_true, Bool.or_eq_true, eqn_iff, lt_iff] at h
  obtain ⟨hj, hor⟩ := h i hi
  let j := (⟨b.step i, hj⟩ : Fin b.n)
  rcases hor with e | ⟨lt', hp, eq, perm⟩
  · change i = b.seed j at e
    rw [e, (w.seed j).2]
    exact ⟨w.shape.mem j, fun _ ht => w.simple j ht⟩
  let p := b.parent i
  have hw : b.m - b.parent i < b.m - i := by omega
  obtain ⟨hpR, href⟩ := ih p hw hp
  have st := w.simple j hp
  change b.up j (b.parent i) = i at eq
  rw [eq] at st
  constructor
  · exact (st.mem w.roots).mp (w.roots.reflect (w.shape.mem j) hpR)
  intro t ht
  rw [perm t ht, ← st.reflection, refl_map_eq, refl_inv]
  have hu := w.up_bound j ht
  have s := ((w.simple j ht).map (refl (w.ray p))).trans (href _ hu)
  exact (s.map (refl (w.a j))).trans (w.simple j (w.valid.bound hp hu))

theorem reflect {r t} (hr : r < b.m) (ht : t < b.m) :
    PM (refl (w.ray r) (w.ray t)) (w.ray (b.perm r t)) :=
  (w.sound r hr).2 t ht

end World

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray
