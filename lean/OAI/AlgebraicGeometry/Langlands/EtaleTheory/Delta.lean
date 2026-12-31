module

public import Mathlib.Data.Fin.Tuple.Basic

/-! # The category of finite ordinals (including the empty one) and order embeddings -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

structure Δ (m n : ℕ) where
  fn : Fin m → Fin n
  mono : StrictMono fn

namespace Δ

variable {l m n : ℕ}

instance : CoeFun (Δ m n) (fun _ => Fin m → Fin n) := ⟨fn⟩

@[ext]
lemma ext {f g : Δ m n} (h : ∀ i, f i = g i) : f = g := by
  cases f; cases g
  congr
  exact funext h

def id (n) : Δ n n := ⟨_, strictMono_id⟩

def comp (g : Δ m n) (f : Δ l m) : Δ l n := ⟨_, g.mono.comp f.mono⟩

def empty (n) : Δ 0 n := ⟨Fin.elim0, fun {i} => i.elim0⟩

instance (n) : Subsingleton (Δ 0 n) := ⟨fun _ _ => ext (fun i => i.elim0)⟩

@[simp] lemma id_fn (i : Fin n) : id n i = i := rfl
@[simp] lemma comp_fn (g : Δ m n) (f : Δ l m) (i) : g.comp f i = g (f i) := rfl

def front (h : m ≤ n) : Δ m n :=
  ⟨fun i => ⟨i, i.isLt.trans_le h⟩, fun _ _ e => e⟩

def back (h : m ≤ n) : Δ m n :=
  ⟨fun i => ⟨n-m+i, by omega⟩, fun _ _ e => Nat.add_lt_add_left e _⟩

@[simp] lemma front_val (h : m ≤ n) (i) : (front h i).val = i.val := rfl
@[simp] lemma back_val (h : m ≤ n) (i) : (back h i).val = n-m+i.val := rfl

@[simp] lemma front_self : front (le_refl m) = id m := rfl

@[simp] lemma back_self : back (le_refl m) = id m := by ext; simp

lemma front_comp (hm : m ≤ n) (hl : l ≤ m) :
    (front hm).comp (front hl) = front (hl.trans hm) := rfl

lemma back_comp (hm : m ≤ n) (hl : l ≤ m) :
    (back hm).comp (back hl) = back (hl.trans hm) := by ext; simp; omega

def δ (n i : ℕ) : Δ n (n+1) where
  fn j := ⟨if j.val < i then j.val else j.val + 1, by split <;> omega⟩
  mono _ _ h := Fin.mk_lt_mk.mpr (by split_ifs <;> omega)

lemma δ_val (i) (j) : (δ n i j).val = if j.val < i then j.val else j.val + 1 := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma δ_comp (i j : ℕ) (h : i ≤ j) :
    (δ (n+1) i).comp (δ n j) = (δ (n+1) (j+1)).comp (δ n i) := by
  ext
  simp only [comp_fn, δ_val]
  split_ifs <;> omega

lemma δ_front (e : m ≤ n) (i) :
    (δ n i).comp (front e) = (front (by omega)).comp (δ m i) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma δ_front_of_le (e : m ≤ n) (i) (hi : m ≤ i) :
    (δ n i).comp (front e) = front (by omega) := by
  ext
  simp only [comp_fn, δ_val, front_val]
  split <;> omega

set_option backward.isDefEq.respectTransparency.types false in
lemma δ_back_of_le (e : m ≤ n) (i) (hi : i ≤ n-m) :
    (δ n i).comp (back e) = back (by omega) := by
  ext
  simp only [comp_fn, δ_val, back_val]
  split <;> omega

set_option backward.isDefEq.respectTransparency.types false in
lemma δ_back (e : m ≤ n) (i j) (hi : i = n-m+j) :
    (δ n i).comp (back e) = (back (by omega)).comp (δ m j) := by
  ext
  simp only [comp_fn, δ_val, back_val]
  split_ifs <;> omega

lemma δ_zero : δ n 0 = back (by omega) := by
  ext
  simp only [δ_val, back_val]
  split <;> omega

lemma δ_last : δ n n = front (by omega) := by
  ext
  simp only [δ_val, front_val]
  split <;> omega

/-! ## Recursive decomposition -/

def skip (f : Δ m n) : Δ m (n+1) where
  fn i := (f i).succ
  mono _ _ h := Fin.succ_lt_succ_iff.mpr (f.mono h)

def take (f : Δ m n) : Δ (m+1) (n+1) where
  fn := Fin.cases 0 (fun i => (f i).succ)
  mono := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    exact fun h => f.mono h

@[simp] lemma skip_fn (f : Δ m n) (i) : f.skip i = (f i).succ := rfl
@[simp] lemma take_zero (f : Δ m n) : f.take 0 = 0 := rfl
@[simp] lemma take_succ (f : Δ m n) (i) : f.take i.succ = (f i).succ := by simp [take]

lemma take_id : (id n).take = id (n+1) := by
  apply ext; intro i; cases i using Fin.cases <;> simp

lemma skip_comp (g : Δ m n) (f : Δ l m) :
    g.skip.comp f = (g.comp f).skip := rfl

lemma take_comp_skip (g : Δ m n) (f : Δ l m) :
    g.take.comp f.skip = (g.comp f).skip := by ext; simp

lemma take_comp_take (g : Δ m n) (f : Δ l m) :
    g.take.comp f.take = (g.comp f).take := by
  apply ext; intro i; cases i using Fin.cases <;> simp

lemma δ_skip : δ n 0 = (id n).skip := by
  ext
  simp [δ_val]

lemma δ_take (i) : δ (n+1) (i+1) = (δ n i).take := by
  ext j
  cases j using Fin.cases
  · simp [δ_val]
  · simp [δ_val]; split <;> omega

def unskip (f : Δ m (n+1)) (h : ∀ i, f i ≠ 0) : Δ m n where
  fn i := (f i).pred (h i)
  mono _ _ e := Fin.pred_lt_pred_iff.mpr (f.mono e)

lemma skip_unskip (f : Δ m (n+1)) (h) : (f.unskip h).skip = f := by ext; simp [unskip]
lemma unskip_skip (f : Δ m n) (h) : f.skip.unskip h = f := by ext; simp [unskip]

def tail (f : Δ (m+1) (n+1)) : Δ m n :=
  (f.comp (id m).skip).unskip (fun i => ne_of_gt
    (lt_of_le_of_lt (Fin.zero_le (f 0)) (f.mono (Fin.succ_pos i))))

lemma take_tail (f : Δ (m+1) (n+1)) (h : f 0 = 0) : f.tail.take = f := by
  apply ext; intro i
  cases i using Fin.cases
  · exact h.symm
  · simp [tail, unskip]

lemma tail_take (f : Δ m n) : f.take.tail = f := by ext; simp [tail, unskip]

lemma all_ne (f : Δ (m+1) (n+1)) (h : f 0 ≠ 0) (i) : f i ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h) (f.mono.monotone (Fin.zero_le i)))

@[elab_as_elim]
lemma cases {P : ∀ {m}, Δ m (n+1) → Prop} (f : Δ m (n+1))
    (skip : ∀ {m} (g : Δ m n), P g.skip)
    (take : ∀ {m} (g : Δ m n), P g.take) : P f := by
  cases m with
  | zero => rw [Subsingleton.elim f (empty n).skip]; apply skip
  | succ m =>
    by_cases h : f 0 = 0
    · rw [← f.take_tail h]; apply take
    · rw [← f.skip_unskip (f.all_ne h)]; apply skip

@[elab_as_elim]
lemma induction {P : ∀ {m n}, Δ m n → Prop} (f : Δ m n)
    (zero : P (id 0))
    (skip : ∀ {m n} (g : Δ m n), P g → P g.skip)
    (take : ∀ {m n} (g : Δ m n), P g → P g.take) : P f := by
  induction n generalizing m with
  | zero =>
    cases m
    · rwa [Subsingleton.elim f (id 0)]
    · exact (f 0).elim0
  | succ n ih => exact Δ.cases f (fun g => skip g (ih g)) (fun g => take g (ih g))

variable (T : ℕ → ℕ → Sort*) (z : T 0 0)
  (s : ∀ {m n}, T m n → T m (n+1))
  (t : ∀ {m n}, T m n → T (m+1) (n+1))

def fold : {n m : ℕ} → Δ m n → T m n
  | 0, 0, _ => z
  | 0, _+1, f => (f 0).elim0
  | n+1, 0, _ => s (fold (empty n))
  | _+1, _+1, f =>
    if h : f 0 = 0 then t (fold f.tail)
    else s (fold (f.unskip (f.all_ne h)))

lemma fold_id_zero : fold T z s t (id 0) = z := by rw [fold]

lemma fold_skip (f : Δ m n) : fold T z s t f.skip = s (fold T z s t f) := by
  cases m with
  | zero => rw [fold, Subsingleton.elim f (empty n)]
  | succ m => rw [fold, dite_eq_right (by simp), unskip_skip]

lemma fold_take (f : Δ m n) : fold T z s t f.take = t (fold T z s t f) := by
  rw [fold, dite_eq_left (by simp), tail_take]

end Δ

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
