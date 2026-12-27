module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx

/-!
## Catalyst splicing interface

A splice connects catalysts in series with old rails along lines of a grid of
cells. It's used in the step combining a grid of cells into one new block.
Here we give the entire specification needed of this operation, without
depending on geometric implementation details. The existence theorem is
`Splice.existence`.

* Spatial dimension k.
* N = #Cell ⋅ #Slot old rails per axis; also N exterior rails.
* #CatSlot = ℓ ⋅ #Slot catalyst wires per cell per axis.
* #Cell = ℓ^k cells, arranged in a grid of side ℓ, spacing 2M.
* Each exterior rail runs through one line of ℓ catalysts, as well
  as the corresponding old rail in its owner cell. Imagine breaking the line
  open at that point; each half-line routes inward from the exterior via catalysts
  to an end of the old rail. This line includes a catalyst in the owner
  cell itself.
* We expose an internal summation state: one bit per catalyst, representing
  its outgoing value on the half-line. Therefore assignment of both ends of
  each catalyst and old rail is just by projections from interior and exterior
  bits. Contracting catalyst identities then simply exposes the old rails.
  This is a combinatorial property independent of lengths.
* Price: If all the layer contributions in each cell are cheap in their
  local frames (of radius M), then the spliced tensor is cheap at reduced
  cost in the exterior rail frame, per the formula in `Splice.Priced`. This
  uses Euclidean geometry: because we're going out far enough, rail lengths
  are dominated by axial displacements; and for catalysts we've already
  paid in cell prices.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section
open BSD.H

/-- Format for layer outputs: payload at origin, catalyst bits at frame tips. -/
def catFmt (Y : Type) (k : ℕ) (CatSlot : Type) (r : ℝ) :
    Format (Plane k) (Y × Rail k CatSlot) :=
  (Format.leg 0 Y).prod (railFmt k CatSlot r)

variable {Y : Type} {k : ℕ} {CatSlot : Type}

@[simp] theorem catFmt_agrees (r : ℝ) (p : Plane k) (x y : Y × Rail k CatSlot) :
    (catFmt Y k CatSlot r).agrees p x y ↔
      (0 = p → x.1 = y.1) ∧ ∀ i b, ray r i b = p → x.2 i b = y.2 i b := by
  simp [catFmt]

theorem Cheap.cat_sum [Finite Y] [Finite CatSlot] {b r : ℝ} (hr : 0 ≤ r)
    {ι : Type} [Fintype ι] {x : ι → (Y × Rail k CatSlot) → ℚ}
    {n : ℕ} (hc : Fintype.card ι ≤ 2^n)
    (h : ∀ i, Cheap (catFmt Y k CatSlot r) b (x i)) :
    Cheap (catFmt Y k CatSlot r) (b + n*(2*k*r)) (fun a => ∑ i, x i a) := by
  let s : Option (Fin k × Bool) → Plane k
  | none => 0
  | some (i,b) => ray r i b
  refine (Cheap.sum s 0 ?_ hc h).mono ?_
  · intro p hp x y
    rw [catFmt_agrees]
    exact ⟨fun e => (hp ⟨none, e⟩).elim, fun i b e => (hp ⟨some (i,b), e⟩).elim⟩
  simp [Fintype.sum_option, s, abs_of_nonneg hr, mul_comm]

/-- Reindex slots by precomposition. -/
def pullRail {S T : Type} (f : S → T) (x : Rail k T) : Rail k S :=
  fun i b s => x i b (f s)

theorem Cheap.pullRail {S T : Type} [Finite S] [Finite T]
    {x : Rail k S → ℚ} {c : ℝ} (h : RailCheap c x) (f : S → T) :
    RailCheap c (fun a => x (pullRail f a)) := by
  apply Cheap.pre h
  intro p a a'
  simp only [railFmt_agrees]
  exact fun ha i b hi => funext fun _ => congrFun (ha i b hi) _

namespace Splice

abbrev State (k : ℕ) (Cell CatSlot : Type) := (Fin k × Cell × CatSlot) → Bool

def Copies {Cell Slot : Type} (f : Rail k (Cell × Slot) → State k Cell CatSlot → Bool) : Prop :=
  (∃ i b t, ∀ x z, f x z = x i b t) ∨ ∃ j, ∀ x z, f x z = z j

end Splice

structure Splice (k : ℕ) (Cell Slot CatSlot : Type) where
  old : Rail k (Cell × Slot) → Splice.State k Cell CatSlot → Cell → Rail k Slot
  cat : Rail k (Cell × Slot) → Splice.State k Cell CatSlot → Cell → Rail k CatSlot
  old_proj (c i b t) : Splice.Copies (fun x z => old x z c i b t)
  cat_proj (c i b t) : Splice.Copies (fun x z => cat x z c i b t)
  closes (x) : ∃ z,
    (∀ z', (∀ c i, cat x z' c i false = cat x z' c i true) ↔ z' = z) ∧
    (∀ c, old x z c = pullRail (Prod.mk c) x)

namespace Splice

variable {Cell Slot : Type} [Fintype Cell] [DecidableEq Cell]
  [Fintype CatSlot] [DecidableEq CatSlot] [Fintype Y]

theorem card_state :
    Fintype.card (State k Cell CatSlot) =
      2^(k*Fintype.card Cell*Fintype.card CatSlot) := by
  simp [State, mul_assoc]

variable (s : Splice k Cell Slot CatSlot)
  (pmux : Cell → Rail k Slot → Y → ℚ)
  (layer : Cell → Y × Rail k CatSlot → ℚ)

def contract (x : Rail k (Cell × Slot)) : ℚ :=
  ∑ z : State k Cell CatSlot × (Cell → Y), ∏ c,
    pmux c (s.old x z.1 c) (z.2 c) * layer c (z.2 c, s.cat x z.1 c)

theorem contract_target (t : Cell → Y → ℚ) (x : Rail k (Cell × Slot)) :
    s.contract pmux (fun c a => t c a.1 * railId a.2) x =
      ∏ c, ∑ y, pmux c (pullRail (Prod.mk c) x) y * t c y := by
  obtain ⟨z,hz,hold⟩ := s.closes x
  simp only [contract, railId, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, hz]
  rw [Finset.sum_comm]
  simp [hold, Fintype.prod_sum]

theorem intVal_contract (hp : ∀ c a y, IntVal (pmux c a y))
    (hl : ∀ c a, IntVal (layer c a)) (x) :
    IntVal (s.contract pmux layer x) :=
  IntVal.sum fun _ => IntVal.prod fun _ => (hp ..).mul (hl ..)

theorem powBd_contract {u v : ℤ} {n : ℕ} (hy : Fintype.card Y ≤ 2^n)
    (hp : ∀ c a y, PowBd u (pmux c a y))
    (hl : ∀ c a, PowBd v (layer c a)) (x) :
    PowBd ((Fintype.card Cell : ℤ) * (u + v + k*Fintype.card CatSlot + n))
      (s.contract pmux layer x) := by
  unfold contract
  refine (PowBd.sum (n := k*Fintype.card Cell*Fintype.card CatSlot + n*Fintype.card Cell)
    ?_ fun _ => PowBd.prod fun _ => (hp ..).mul (hl ..)).mono ?_
  · rw [Fintype.card_prod, card_state, pow_add, Fintype.card_fun, pow_mul _ n]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

/-- Affine cost estimate. δ is the uniform saving when local prices p sum to at
most the catalyst cost 2kMℓN minus the target deficit ℓN/C₀ (for N slots).
Since the formula is additive, this can be accounted across many blocks.
-/
def budget (k M C₀ ℓ : ℕ) (δ γ N P : ℝ) : ℝ :=
  (2-δ)*k*N + γ * (P - 2*k*M*ℓ*N + ℓ*N/C₀)

theorem budget_sum {I : Type} [Fintype I] (k M C₀ ℓ : ℕ) (δ γ : ℝ) (N P : I → ℝ) :
    ∑ i, budget k M C₀ ℓ δ γ (N i) (P i) =
      budget k M C₀ ℓ δ γ (∑ i, N i) (∑ i, P i) := by
  simp only [budget, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    div_eq_mul_inv, ← Finset.sum_mul]

theorem budget_le {k M C₀ ℓ : ℕ} {δ γ N P : ℝ} (h : 0 ≤ γ)
    (hp : P ≤ (2 : ℝ)*k*M*ℓ*N - ℓ*N/C₀) :
    budget k M C₀ ℓ δ γ N P ≤ (2-δ)*k*N := by
  rw [budget, add_le_iff_nonpos_right]
  exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)

variable [Fintype Slot]

def Priced (M C₀ ℓ : ℕ) (δ γ : ℝ) : Prop :=
  ∀ {Y : Type} [Fintype Y] (pmux : Cell → Rail k Slot → Y → ℚ)
    {layer : Cell → Y × Rail k CatSlot → ℚ} {p : Cell → ℝ},
    (∀ c, Cheap (catFmt Y k CatSlot M) (p c) (layer c)) →
    RailCheap (budget k M C₀ ℓ δ γ (Fintype.card Cell * Fintype.card Slot) (∑ c, p c))
      (s.contract pmux layer)

/-- Existence for grids of side length ℓ. -/
def Ready (k M C₀ ℓ : ℕ) (δ γ : ℝ) : Prop :=
  ∀ (Cell Slot CatSlot : Type) [Fintype Cell] [DecidableEq Cell]
    [Fintype Slot] [Fintype CatSlot] [DecidableEq CatSlot],
    Fintype.card Cell = ℓ^k → Fintype.card CatSlot = ℓ * Fintype.card Slot →
    ∃ s : Splice k Cell Slot CatSlot, s.Priced M C₀ ℓ δ γ

end Splice
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
