module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
import Mathlib.GroupTheory.FreeAbelianGroup

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Construction of the chain complex (low-level). Users see `Chain`. -/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

namespace Build

-- Genuine opacity at the chain group to facilitate kernel reuse.

structure Pack (S : Shape X) where
  G : Type
  [inst : AddCommGroup G]
  basic : {n : ℕ} → S.Cube n → G
  zero : ∀ {n} {c : S.Cube n}, Degen c → basic c = 0
  lift : ∀ {M : Type} [AddCommGroup M],
    (∀ n, S.Cube n → M) → G →+ M
  lift_basic : ∀ {M : Type} [AddCommGroup M]
    (f : ∀ n, S.Cube n → M) {n} (c : S.Cube n),
    (Degen c → f n c = 0) → lift f (basic c) = f n c
  ind : ∀ {P : G → Prop}, P 0 → (∀ n (c : S.Cube n), P (basic c)) →
    (∀ x, P x → P (-x)) → (∀ x y, P x → P y → P (x+y)) → ∀ x, P x

opaque pack (S : Shape X) : Pack S := by
  classical
  let α := Σ n, { c : S.Cube n // ¬ Degen c }
  refine {
    G := FreeAbelianGroup α
    basic := fun {n} c =>
      if h : Degen c then 0 else FreeAbelianGroup.of ⟨n,c,h⟩
    zero := by intros; simp [*]
    lift := fun f => FreeAbelianGroup.lift fun x => f x.1 x.2.1
    lift_basic := by
      intro M _ f n c h
      by_cases hc : Degen c
      · simpa [hc] using (h hc).symm
      · simp [hc]
    ind := ?_ }
  intro P z b neg add x
  refine FreeAbelianGroup.induction_on x z ?_ (fun _ => neg _) add
  rintro ⟨n,c,h⟩
  simpa [h] using b n c

abbrev G (S : Shape X) := (pack S).G

attribute [instance] Pack.inst

def cell (c : S.Cube n) : G S := (pack S).basic c

theorem cell_zero {c : S.Cube n} (h : Degen c) : cell c = 0 := (pack S).zero h

@[elab_as_elim]
theorem ind {P : G S → Prop} (x : G S) (zero : P 0)
    (basic : ∀ n (c : S.Cube n), P (cell c))
    (neg : ∀ x, P x → P (-x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  (pack S).ind zero basic neg add x

def push (hf : S.Map T f) : G S →+ G T :=
  (pack S).lift fun _ c => cell (c.map hf)

@[local simp] theorem push_cell (hf : S.Map T f) (c : S.Cube n) :
    push hf (cell c) = cell (c.map hf) :=
  (pack S).lift_basic _ _ fun h => cell_zero (h.comp f)

def P : G S.path →+ G S :=
  (pack S.path).lift fun _ c => cell c.prism

@[local simp] theorem P_cell (c : S.path.Cube n) : P (cell c) = cell c.prism :=
  (pack S.path).lift_basic _ _ fun h => cell_zero (c.degen_prism_iff.mpr (.inl h))

theorem push_P (hf : S.Map T f) (x : G S.path) :
    push hf (P x) = P (push hf.path x) := by
  induction x using ind <;> simp [*, Cube.map_prism]

theorem P_constPath (x : G S) : P (push .constPath x) = 0 := by
  induction x using ind <;> simp [*]
  exact cell_zero (Cube.degen_constPath_prism _)

def part (i : ℤ) : G S →+ G S :=
  (pack S).lift fun n c => if i = -n then cell c else 0

theorem part_cell (i : ℤ) (c : S.Cube n) :
    part i (cell c) = if i = -n then cell c else 0 :=
  (pack S).lift_basic _ _ fun h => by simp [cell_zero h]

theorem part_part (i j : ℤ) (x : G S) :
    part i (part j x) = if i = j then part i x else 0 := by
  induction x using ind with
  | zero => simp
  | basic n c =>
    by_cases hi : i = -n <;> by_cases hj : j = -n <;> simp [part_cell, hi, hj]
    exact fun e => (hj e.symm).elim
  | neg _ ih => simp [ih]; split <;> simp
  | add _ _ ih ih' => simp [ih, ih']; split <;> simp

theorem sum_part (x : G S) : ∃ s : Finset ℤ, ∀ t, s ⊆ t → ∑ i ∈ t, part i x = x := by
  induction x using ind with
  | zero => exact ⟨∅, by simp⟩
  | basic n c =>
    refine ⟨{-(n:ℤ)}, fun t ht => ?_⟩
    simp [part_cell, ht (Finset.mem_singleton_self _)]
  | neg _ ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s, fun t ht => by simp [h t ht]⟩
  | add _ _ ih ih' =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨s',h'⟩ := ih'
    refine ⟨s ∪ s', fun t ht => ?_⟩
    obtain ⟨a,b⟩ := Finset.union_subset_iff.mp ht
    simp [Finset.sum_add_distrib, h t a, h' t b]

theorem part_push (i : ℤ) (hf : S.Map T f) (x : G S) :
    part i (push hf x) = push hf (part i x) := by
  induction x using ind <;> simp [part_cell, *]
  split <;> simp

theorem part_P (i : ℤ) (x : G S.path) :
    part i (P x) = P (part (i+1) x) := by
  induction x using ind <;> simp [part_cell, *]
  split_ifs <;> first | omega | simp

-- Differential by prism recursion.

def faceDiff (c : S.path.Cube n) :=
  cell (c.map (.eval 1)) - cell (c.map (.eval 0))

def boundary {X : Type} {S : Shape X} : ∀ {n}, S.Cube n → G S
  | 0, _ => 0
  | _+1, c => faceDiff c.curry - P (boundary c.curry)

theorem boundary_prism (c : S.path.Cube n) :
    boundary c.prism = faceDiff c - P (boundary c) := by
  rw [boundary, Cube.curry_prism]

theorem boundary_map (hf : S.Map T f) (c : S.Cube n) :
    boundary (c.map hf) = push hf (boundary c) := by
  induction n generalizing X Y with
  | zero => simp [boundary]
  | succ n ih =>
    rw [boundary, boundary, Cube.curry_map, ih, map_sub, push_P]
    unfold faceDiff
    rw [map_sub, push_cell, push_cell]; rfl

theorem boundary_zero (c : S.Cube n) (hc : Degen c) : boundary c = 0 := by
  induction n generalizing X with
  | zero => rw [boundary]
  | succ n ih =>
    obtain ⟨c,rfl⟩ : ∃ b, b.prism = c := ⟨c.curry, by simp⟩
    rw [boundary_prism]
    unfold faceDiff
    rcases c.degen_prism_iff.mp hc with h | ⟨c,rfl⟩
    · rw [ih _ h, ← push_cell, ← push_cell, cell_zero h]
      simp
    · rw [boundary_map, P_constPath, sub_zero]
      exact sub_self _

def d : G S →+ G S := (pack S).lift fun _ => boundary

theorem d_cell (c : S.Cube n) : d (cell c) = boundary c :=
  (pack S).lift_basic _ _ (boundary_zero _)

theorem d_push (hf : S.Map T f) (x : G S) :
    d (push hf x) = push hf (d x) := by
  induction x using ind <;> simp [d_cell, boundary_map, *]

theorem d_zero (c : S.Cube 0) : d (cell c) = 0 := by rw [d_cell, boundary]

theorem d_P (x : G S.path) :
    d (P x) = push (.eval 1) x - push (.eval 0) x - P (d x) := by
  induction x using ind <;>
    simp [d_cell, boundary_prism, faceDiff, *] <;> abel

theorem d_d (x : G S) : d (d x) = 0 := by
  induction x using ind with
  | basic n c =>
    induction n generalizing X with
    | zero => simp [d_zero]
    | succ n ih =>
      rw [← c.prism_curry, ← P_cell]
      simp only [d_P, map_sub, d_push, ih]
      simp
  | _ => simp [*]

theorem part_d (i : ℤ) (x : G S) :
    part i (d x) = d (part (i-1) x) := by
  induction x using ind with
  | basic n c =>
    induction n generalizing X i with
    | zero =>
      rw [d_zero, part_cell]
      split <;> simp [d_zero]
    | succ n ih =>
      rw [← c.prism_curry, ← P_cell]
      simp only [part_P, d_P, map_sub, part_push, ih, add_sub_cancel_right,
        sub_add_cancel]
  | _ => simp [*]

end Build

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
