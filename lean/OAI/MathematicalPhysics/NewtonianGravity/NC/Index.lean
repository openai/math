module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bounds
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic

/-!
# Indexed lists

Complexity of indexed words (e.g., quasi-polynomial or exponential schedules
of gates). See also `IndexOps` for closure lemmas.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter

universe u
variable {α : Type u} {β : Type*}

/--
Uniform random access to a family of lists. Length is NC computable on the
parameters; so in particular it has polynomial bit length (but we do
*not* require it to be polynomial). Element queries are answerable in the
specified mode (`nc` or `rate`). As for `Each`, uniformity is expressed by
quantifying over contexts, which can in particular adjoin arbitrary
in-range indices as new input operands.
-/
@[nc_pred]
structure Index (m : Mode) (C : Ctx α) [Encode β] (w : α → List β) : Prop where
  length : Runs .nc C (fun x => (w x).length)
  query : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
    ∀ {i : δ → ℕ}, Runs .nc D i → Runs m D (fun y => (w (p y))[i y]?)

namespace Index
variable {m : Mode} {C : Ctx α} [Encode β] {w w' : α → List β}

theorem congr (hw : Index m C w) (h : w =ᶠ[C.l] w') : Index m C w' where
  length := hw.length.congr (h.mono fun _ => congrArg _)
  query e i hi := (hw.query e hi).congr ((e.tendsto.eventually h).mono
    fun y => congrArg (·[i y]?))

theorem each (hw : Index m C w) :
    Each m C (fun x => (w x).length) (fun x i => (w x)[i]?) :=
  fun e _ hi _ => hw.query e hi

end Index

/-! ## Substitution by fixed-width blocks -/

/-- Fit list to specified length, padding at end, truncating if necessary. -/
def fit (n : ℕ) (a : α) (xs : List α) : List α :=
  xs.take n ++ List.replicate (n - xs.length) a

@[simp]
theorem length_fit (n : ℕ) (a : α) (xs : List α) : (fit n a xs).length = n := by
  rw [fit, List.length_append, List.length_take, List.length_replicate]
  omega

theorem fit_of_le {n : ℕ} {a : α} {xs : List α} (h : xs.length ≤ n) :
    fit n a xs = xs ++ List.replicate (n - xs.length) a := by
  rw [fit, List.take_of_length_le h]

/-- All blocks have fixed width `k`. -/
def UniformBlocks (xs : List α) (f : α → List β) (k : ℕ) : Prop :=
  ∀ x ∈ xs, (f x).length = k

theorem UniformBlocks.fit (xs : List α) (f : α → List β) (k : ℕ) (b : β) :
    UniformBlocks xs (fun x => NC.fit k b (f x)) k :=
  fun _ _ => length_fit ..

namespace UniformBlocks
variable {xs : List α} {f : α → List β} {k i : ℕ}

theorem subset (h : UniformBlocks xs f k) {ys : List α} (hs : ys ⊆ xs) :
    UniformBlocks ys f k :=
  fun _ hy => h _ (hs hy)

theorem length (h : UniformBlocks xs f k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h _ List.mem_cons_self,
      ih (h.subset (List.subset_cons_self ..)), add_comm, ← Nat.succ_mul, List.length_cons]

theorem div_lt (h : UniformBlocks xs f k) (hi : i < (xs.flatMap f).length) :
    i / k < xs.length :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h.length]; exact hi)

theorem mod_lt (h : UniformBlocks xs f k) (hi : i < (xs.flatMap f).length) :
    i % k < (f (xs[i / k]'(h.div_lt hi))).length := by
  rw [h _ (List.getElem_mem _)]
  rw [h.length] at hi
  exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_le i |>.trans_lt hi))

private theorem located (h : UniformBlocks xs f k) (hi : i < (xs.flatMap f).length) :
    let ys := (xs.take (i / k)).flatMap f
    let b := f (xs[i / k]'(h.div_lt hi))
    (xs.flatMap f).take i = ys ++ b.take (i % k) ∧
      (xs.flatMap f)[i]? = b[i % k]? := by
  intro ys b
  have dec : xs.flatMap f = ys ++ (b ++ (xs.drop (i / k + 1)).flatMap f) := by
    conv => lhs; rw [← List.take_append_drop (i / k) xs, List.drop_eq_getElem_cons (h.div_lt hi)]
    rw [List.flatMap_append, List.flatMap_cons]
  have n : ys.length = k * (i / k) :=
    (h.subset (List.take_subset _ _)).length.trans
      (by rw [List.length_take_of_le (h.div_lt hi).le, mul_comm])
  have hn : ys.length ≤ i := n.le.trans (Nat.mul_div_le ..)
  have e : i - ys.length = i % k := by rw [n, ← Nat.mod_eq_sub_mul_div]
  rw [dec, List.take_append, List.take_of_length_le hn, List.getElem?_append_right hn, e,
    List.take_append_of_le_length (h.mod_lt hi).le, List.getElem?_append_left (h.mod_lt hi)]
  exact ⟨rfl, rfl⟩

theorem take (h : UniformBlocks xs f k) (hi : i < (xs.flatMap f).length) :
    (xs.flatMap f).take i = (xs.take (i / k)).flatMap f ++
      (f (xs[i / k]'(h.div_lt hi))).take (i % k) :=
  (h.located hi).1

theorem getElem (h : UniformBlocks xs f k) (hi : i < (xs.flatMap f).length) :
    (xs.flatMap f)[i] =
      (f (xs[i / k]'(h.div_lt hi)))[i % k]'(h.mod_lt hi) := by
  have t := (h.located hi).2
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h.mod_lt hi)] at t
  exact Option.some.inj t

theorem getElem? (h : UniformBlocks xs f k) (i : ℕ) :
    (xs.flatMap f)[i]? = (xs[i / k]?).bind fun a => (f a)[i % k]? := by
  rcases lt_or_ge i (xs.flatMap f).length with hi | hi
  · rw [List.getElem?_eq_getElem (h.div_lt hi)]
    exact (h.located hi).2
  rw [List.getElem?_eq_none hi]
  rcases lt_or_ge (i / k) xs.length with hi' | hi'
  · have hk : k ≤ 0 :=
      le_of_not_gt fun hk =>
        (Nat.div_lt_iff_lt_mul hk).mp hi' |>.not_ge (h.length.ge.trans hi)
    rw [List.getElem?_eq_getElem hi', Option.bind_some]
    exact (List.getElem?_eq_none ((h _ (List.getElem_mem _)).le.trans
      (hk.trans (Nat.zero_le _)))).symm
  · rw [List.getElem?_eq_none hi']
    rfl

end UniformBlocks

end OAI.MathematicalPhysics.NewtonianGravity.NC
