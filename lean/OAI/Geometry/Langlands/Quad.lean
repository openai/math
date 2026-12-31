module

public import OAI.Geometry.Langlands.EF.Shrink.Tile
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-point tile
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape.Four

set_option backward.isDefEq.respectTransparency.types false in
inductive Node | A | B | C | D | E
deriving DecidableEq, Fintype

open Node

/-- CD; AE; 14 AB. -/
abbrev Dem := Option (Option (Fin 14))

def src : Dem → Node
  | none => C
  | some _ => A

def dst : Dem → Node
  | none => D
  | some none => E
  | some (some _) => B

set_option backward.isDefEq.respectTransparency.types false in
/-- Five blocks of supply edges; each has a certain multiplicity,
and is represented in both orientations. -/
inductive Block | AD | BD | AC | BC | AE
deriving DecidableEq, Fintype

open Block

def left : Block → Node
  | AD | AC | AE => A
  | BD | BC => B

def right : Block → Node
  | AD | BD => D
  | AC | BC => C
  | AE => E

def copies (m : ℕ) : Block → ℕ
  | AD | BD => m
  | AC | BC => 27*m
  | AE => 2*m

/-- C goes to A for placement false, B for true. -/
def survives (b : Bool) : Block → Bool
  | AD | BD | AE => true
  | AC => b
  | BC => !b

abbrev Supply (m : ℕ) := Σ i : Block, Bool × Fin (copies m i)

variable {m : ℕ}

def port (s : Supply m) (side : Bool) : Node :=
  if side = s.2.1 then left s.1 else right s.1

theorem meets (b : Bool) {T : Type*} (f : Node → T) (h : f C = if b then f B else f A)
    (s : Supply m) (hs : survives b s.1 = false) :
    f (port s false) = f (port s true) := by
  have hh : f (left s.1) = f (right s.1) := by
    generalize s.1 = i at *
    cases i <;> cases b <;> first | cases hs; exact h.symm | contradiction
  unfold port
  cases s.2.1
  · exact hh
  · exact hh.symm

theorem block_sum {T : Type*} [AddCommMonoid T] (f : Block → T) :
    (∑ i, f i) = f AD + (f BD + (f AC + (f BC + f AE))) := by
  rw [show Finset.univ = {AD, BD, AC, BC, AE} by decide]
  simp

theorem supply_sum {T : Type*} [AddCommMonoid T] (f : Block → Node → Node → T) :
    (∑ s : Supply m, f s.1 (port s false) (port s true)) =
      ∑ i, copies m i • (f i (left i) (right i) + f i (right i) (left i)) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp [port, nsmul_add]

set_option backward.isDefEq.respectTransparency.types false in
/-- Supply endpoint tally is exactly the stub credit: 2m times total
demand endpoint count *except* for CD's source at C. -/
theorem charge (b side : Bool) (f : Node → ℕ) (h : f C = if b then f B else f A) :
    (∑ s : Supply m, if survives b s.1 then f (port s side) else 0) =
    2 * m * ∑ i : Dem, ((if i.isSome then f (src i) else 0) + f (dst i)) := by
  have total :
      (∑ s : Supply m, if survives b s.1 then f (port s side) else 0) =
        ∑ i, copies m i * (if survives b i then f (left i) + f (right i) else 0) := by
    cases side
    · rw [supply_sum (fun i x _ => if survives b i then f x else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases survives b i <;> rfl
    · rw [supply_sum (fun i _ y => if survives b i then f y else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm]
      cases survives b i <;> rfl
  rw [total, block_sum, Fintype.sum_option, Fintype.sum_option]
  cases b <;> simp [copies, survives, src, dst, left, right, h] <;> ring

def prob : Block → ℝ
  | AD | BD | AE => 1
  | AC | BC => 1/2

set_option backward.isDefEq.respectTransparency.types false in
theorem demand_cost (g : Node → Node → ℝ) :
    (∑ e, g (src e) (dst e)) = 14 * g A B + g C D + g A E := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [src, dst]
  ring

def cost (g : Node → Node → ℝ) : ℝ :=
  2 * (g A D + g B D) + 108 * (g A C + g B C) + 4 * g A E

theorem supply_cost (g : Node → Node → ℝ) (hs : ∀ x y, g x y = g y x) :
    (∑ s : Supply m, g (port s false) (port s true) / prob s.1) = m * cost g := by
  rw [supply_sum (fun i x y => g x y / prob i)]
  conv_lhs =>
    arg 2
    ext i
    rw [hs (right i)]
  rw [block_sum]
  simp [prob, left, right, copies, cost]
  ring

variable [NeZero m]

theorem copies_pos (i : Block) : 0 < copies m i := by
  have := NeZero.pos m
  cases i <;> simp [copies, this]

theorem connected (f : Node → Bool)
    (h : ∀ s : Supply m, f (port s false) = f (port s true))
    (x y : Node) : f x = f y := by
  have g (i : Block) : f (left i) = f (right i) :=
    h ⟨i, false, ⟨0, copies_pos i⟩⟩
  have all (z : Node) : f A = f z := by
    cases z
    · rfl
    · exact (g AD).trans (g BD).symm
    · exact g AC
    · exact g AD
    · exact g AE
  exact (all x).symm.trans (all y)

abbrev tile (m : ℕ) [NeZero m] : Tile where
  Node := Node
  Dem := Dem
  Sup := Supply m
  nontrivialNode := ⟨A, B, by decide⟩
  nonemptySup := ⟨AD, false, ⟨0, copies_pos AD⟩⟩
  dport e b := if b then dst e else src e
  sport := port
  keep b s := survives b s.1
  ex_keep := by
    rintro ⟨i, b, n⟩
    cases i <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
  linked := connected

set_option backward.isDefEq.respectTransparency.types false in
theorem tile_prob (s : Supply m) : (tile m).prob s = prob s.1 := by
  rcases s with ⟨i, _⟩
  cases i <;> norm_num [Tile.prob, tile, survives, prob]

/-- The CAT(0) inequality we use. Applied to squared distances. -/
def Quad (g : Node → Node → ℝ) : Prop :=
  14 * g A B + g C D ≤
    (41/80) * (g A D + g B D) + (55/2) * (g A C + g B C)

theorem cost_bound (g : Node → Node → ℝ) (h : Quad g)
    (h₀ : ∀ x y, 0 ≤ g x y) {z : ℝ} (hz : 41/160 ≤ z) :
    14 * g A B + g C D + g A E ≤ z * cost g := by
  have gn : 0 ≤ cost g := by
    unfold cost
    linarith [h₀ A D, h₀ B D, h₀ A C, h₀ B C, h₀ A E]
  apply le_trans _ (mul_le_mul_of_nonneg_right hz gn)
  unfold Quad at h
  unfold cost
  linarith [h₀ A C, h₀ B C, h₀ A E]

theorem spectral (W : Distances) (ρ : ℝ) (le : 41/160 ≤ ρ * m)
    (hs : ∀ f, W Node f → ∀ x y, f x y = f y x)
    (h : ∀ f, W Node f → Quad (fun x y => f x y ^ 2)) :
    (tile m).Spectral W ρ := by
  intro f hf
  let g (x y : Node) := f x y ^ 2
  have gs (x y) : g x y = g y x := congrArg (· ^ 2) (hs f hf x y)
  simp only [tile_prob]
  change (∑ e, g (src e) (dst e)) ≤
    ρ * ∑ s : Supply m, g (port s false) (port s true) / prob s.1
  rw [demand_cost, supply_cost g gs, ← mul_assoc]
  exact cost_bound g (h f hf) (fun _ _ => sq_nonneg _) le

end Shape.Four

end OAI.Geometry.Langlands.EF.Shrink
