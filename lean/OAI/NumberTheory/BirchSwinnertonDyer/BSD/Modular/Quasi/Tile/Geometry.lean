module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
Parity edges and the additive crossing kernel. #Tile formula preliminaries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

abbrev Vec := Fin 2 → ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def left : Vec := ![1,0]
def right : Vec := ![0,1]

def Mixed (x : Vec) : Prop := Odd (x 0 + x 1)
def Solid (M : Mat) : Prop := ∀ i j, Odd (M i j)

def edge (x y : Vec) : Mat := Matrix.of fun i => ![x i,y i]

def side (v : Vec) : ℤ := if 0 < v 0 * v 1 then 1 else 0

def crossing (M : Mat) : ℤ := side (Mᵀ 0) - side (Mᵀ 1)

variable {x y z : Vec} {M : Mat}

instance : DecidablePred Solid := fun _ => by unfold Solid; infer_instance

theorem left_mix : Mixed left := odd_one
theorem right_mix : Mixed right := odd_one

theorem odd_ne {n : ℤ} (h : Odd n) : n ≠ 0 := by rw [Int.odd_iff] at h; omega

theorem edge_base : edge left right = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mul_edge (B : Mat) (x y : Vec) :
    B * edge x y = edge (B *ᵥ x) (B *ᵥ y) := by
  ext i j; fin_cases j <;> rfl

theorem Solid.mul_edge (h : Solid M) (hx : Mixed x) (hy : Mixed y) :
    Solid (M * edge x y) := by
  have g (v : Vec) (hv : Mixed v) (i) : Odd ((M *ᵥ v) i) := by
    simpa [Mixed, mulVec, dotProduct, Fin.sum_univ_two, Int.odd_add, ← Int.not_odd_iff_even,
      Int.odd_mul, h i] using hv
  rw [Tile.mul_edge]
  intro i j; fin_cases j
  · exact g _ hx _
  · exact g _ hy _

private theorem side_diff (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (if 0 < a then (1:ℤ) else 0) - (if 0 < b then 1 else 0) =
    if 0 < -(a*b) then a.sign else 0 := by
  simp only [neg_pos, mul_neg_iff]
  rcases lt_or_gt_of_ne ha with h|h
  · rw [Int.sign_eq_neg_one_of_neg h]; split_ifs <;> omega
  · rw [Int.sign_eq_one_of_pos h]; split_ifs <;> omega

theorem crossing_formula (h : Solid M) :
    crossing M =
    if 0 < (M 0 0 * M 1 1) * (M 1 0 * (-M 0 1)) then
      (M 0 0).sign * (M 1 0).sign else 0 := by
  rw [show (M 0 0 * M 1 1) * (M 1 0 * (-M 0 1)) =
        -((M 0 0 * M 1 0) * (M 0 1 * M 1 1)) by ring, ← Int.sign_mul]
  exact side_diff _ _ (odd_ne ((h ..).mul (h ..))) (odd_ne ((h ..).mul (h ..)))

theorem det_two (M : Mat) :
    M.det = M 0 0 * M 1 1 + M 1 0 * (-M 0 1) := by rw [det_fin_two]; ring

private theorem bound₁ {a b : ℤ} (h : a*b ≠ 0) :
    |a| ≤ |a*b| ∧ |b| ≤ |a*b| := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  rw [abs_mul]
  have ha := abs_pos.mpr ha
  have hb := abs_pos.mpr hb
  exact ⟨le_mul_of_one_le_right ha.le (by omega), le_mul_of_one_le_left hb.le (by omega)⟩

theorem crossing_lt (h : Solid M) (hx : crossing M ≠ 0) (i j) :
    |M i j| < |M.det| := by
  rw [crossing_formula h] at hx
  split at hx
  · rename_i hc
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hc.ne'
    obtain ⟨ha1,ha2⟩ := bound₁ ha
    obtain ⟨hb1,hb2⟩ := bound₁ hb
    rw [abs_neg] at hb2
    have e : ∀ a b : ℤ, 0 < a*b → |a+b| = |a|+|b| := by
      intro a b h
      rcases mul_pos_iff.mp h with h|h
      · simp [abs_of_pos h.1, abs_of_pos h.2, abs_of_pos (add_pos h.1 h.2)]
      · rw [abs_of_neg h.1, abs_of_neg h.2, abs_of_neg (add_neg h.1 h.2)]; ring
    rw [det_two, e _ _ hc]
    have ha := abs_pos.mpr ha
    have hb := abs_pos.mpr hb
    fin_cases i <;> fin_cases j
    · exact lt_add_of_le_of_pos ha1 hb
    · exact lt_add_of_pos_of_le ha hb2
    · exact lt_add_of_pos_of_le ha hb1
    · exact lt_add_of_le_of_pos ha2 hb
  · contradiction

theorem mul_right_inj {B : Mat} (h : B.det ≠ 0) : Function.Injective fun M => M*B := by
  intro M N e
  have := congrArg (· * B.adjugate) e
  rw [mul_assoc, mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one] at this
  ext i j
  exact mul_left_cancel₀ h (congrArg (fun M : Mat => M i j) this)

open Function

def label (x y : Vec) (d : ℤ) (M : Mat) : ℤ :=
  if Solid M ∧ M.det = d then crossing (M * edge x y) else 0

theorem label_ne {d : ℤ} (h : label x y d M ≠ 0) :
    Solid M ∧ M.det = d ∧ crossing (M * edge x y) ≠ 0 := by
  rw [label] at h
  split at h <;> exact ⟨(by tauto),(by tauto),(by tauto)⟩

theorem support_label (hx : Mixed x) (hy : Mixed y) (d : ℤ) :
    (support (label x y d)).Finite := by
  let B := edge x y
  let K := |d * B.det|
  let cube : Set Mat := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Ioo (-K) K
  have cubef : cube.Finite := Set.Finite.pi fun _ => .pi fun _ => Set.finite_Ioo ..
  have entry {M} (h : M ∈ support (label x y d)) : M*B ∈ cube := by
    obtain ⟨hS,he,hx'⟩ := label_ne h
    intro i _ j _
    have := crossing_lt (hS.mul_edge hx hy) hx' i j
    rw [det_mul, he, abs_lt] at this
    exact this
  by_cases hb : B.det = 0
  · apply Set.finite_empty.subset
    intro M h
    have t := entry h 0 trivial 0 trivial
    have hk : K = 0 := by simp [K,hb]
    simp [hk] at t
  · exact (cubef.preimage (mul_right_inj hb).injOn).subset (fun _ h => entry h)

variable {H H' : Type*} [AddCommGroup H] [AddCommGroup H']

def dot (w : Mat → H) (x y : Vec) (d : ℤ) (M : Mat) := label x y d M • w M

def ink (w : Mat → H) (x y : Vec) (d : ℤ) := ∑ᶠ M, dot w x y d M

def tile (w : Mat → H) (n : ℕ) := ink w left right (2*n)

theorem dot_support (w : Mat → H) (hx : Mixed x) (hy : Mixed y) (d : ℤ) :
    HasFiniteSupport (dot w x y d) := by
  apply (support_label hx hy d).subset
  intro M h e
  exact h (by rw [dot,e,zero_smul])

theorem tile_congr (w w' : Mat → H) (n : ℕ)
    (h : ∀ M : Mat, Solid M → M.det = 2*n → w M = w' M) :
    tile w n = tile w' n := by
  unfold tile ink
  apply finsum_congr
  intro M
  unfold dot label
  split
  · rename_i hM; rw [h _ hM.1 hM.2]
  · rw [zero_smul, zero_smul]

theorem tile_add (w w' : Mat → H) :
    tile (w+w') = tile w + tile w' := by
  funext n
  rw [Pi.add_apply]
  unfold tile ink
  rw [← finsum_add_distrib (dot_support w left_mix right_mix _)
    (dot_support w' left_mix right_mix _)]
  exact finsum_congr fun _ => smul_add ..

theorem tile_map (f : H →+ H') (w : Mat → H) (n : ℕ) :
    tile (fun M => f (w M)) n = f (tile w n) := by
  unfold tile ink
  rw [map_finsum f (dot_support w left_mix right_mix _)]
  exact finsum_congr fun _ => (map_zsmul ..).symm

theorem tile_smul {R : Type*} [DistribSMul R H] (c : R) (w : Mat → H) :
    tile (c • w) = c • tile w := by
  let f : H →+ H := ⟨⟨(c • ·), smul_zero _⟩, smul_add c⟩
  exact funext (tile_map f w)

theorem tile_zero : tile (0 : Mat → H) = 0 := by
  simpa using tile_add (0 : Mat → H) 0

/-- Constant term. -/
@[simp] theorem tile_const (w : Mat → H) : tile w 0 = 0 := by
  unfold tile ink
  apply finsum_eq_zero_of_forall_eq_zero
  intro M
  rw [dot]
  suffices label left right (2*(0:ℕ)) M = 0 by rw [this, zero_smul]
  by_contra h
  obtain ⟨hS,he,hc⟩ := label_ne h
  rw [edge_base, mul_one] at hc
  have := crossing_lt hS hc 0 0
  simp [he] at this
  exact this.not_ge (abs_nonneg _)

theorem crossing_edge (x y : Vec) :
    crossing (edge x y) = side x - side y := rfl

theorem ink_triangle (w : Mat → H) (hx : Mixed x) (hy : Mixed y) (hz : Mixed z) (d : ℤ) :
    ink w x y d + ink w y z d = ink w x z d := by
  unfold ink
  rw [← finsum_add_distrib (dot_support _ hx hy _) (dot_support _ hy hz _)]
  apply finsum_congr
  intro M
  rw [dot, dot, dot, ← add_smul]
  unfold label
  split
  · simp only [mul_edge, crossing_edge, sub_add_sub_cancel]
  · simp

theorem side_scale (x : Vec) {a : ℤ} (ha : a ≠ 0) : side (a • x) = side x := by
  have h : 0 < (a*x 0)*(a*x 1) ↔ 0 < x 0*x 1 := by
    rw [mul_mul_mul_comm, mul_pos_iff_of_pos_left (mul_self_pos.mpr ha)]
  unfold side
  simp [h]

theorem reindex {α β : Type*} {f : α → H} {g : β → H} (e : α → β) (he : Injective e)
    (hs : ∀ b, g b ≠ 0 → ∃ a, e a = b)
    (h : ∀ a, f a = g (e a)) :
    ∑ᶠ a, f a = ∑ᶠ b, g b := by
  rw [finsum_congr h, ← finsum_mem_range he]
  apply finsum_congr
  intro b
  by_cases hb : b ∈ Set.range e
  · simp [hb]
  · have : g b = 0 := by_contra fun h => hb (hs b h)
    simp [this]

abbrev Turns := Bool × Bool

def pm (b : Bool) : ℤ := if b then 1 else -1

def turn (b : Turns) : Mat := !![pm b.1, -pm b.2; pm b.2, pm b.1]

theorem turn_inj : Injective turn := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have i : Injective pm := by decide
  exact Prod.ext (i (congrArg (fun m => m 0 0) e)) (i (congrArg (fun m => m 1 0) e))

theorem turn_solid (b) : Solid (turn b) := by
  rintro i j
  rw [Int.odd_iff]
  obtain ⟨a,b⟩ := b
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> rfl

theorem turn_det (b) : (turn b).det = 2 := by
  rw [det_two]
  obtain ⟨a,b⟩ := b
  cases a <;> cases b <;> rfl

theorem crossing_turn (b) :
    crossing (turn b) = if b.1=b.2 then 1 else -1 := by
  obtain ⟨a,b⟩ := b
  cases a <;> cases b <;> rfl

theorem turn_surj (h : Solid M) (he : M.det = 2) (hx : crossing M ≠ 0) :
    ∃ b, turn b = M := by
  have t (i j) : ∃ b, pm b = M i j := by
    have hc := crossing_lt h hx i j
    rw [he, abs_of_pos (by decide : (0:ℤ) < 2), abs_lt] at hc
    have hn := odd_ne (h i j)
    rcases lt_or_gt_of_ne hn with hn|hn
    · exact ⟨false, by change -1 = _; omega⟩
    · exact ⟨true, by change 1 = _; omega⟩
  obtain ⟨a,ha⟩ := t 0 0
  obtain ⟨b,hb⟩ := t 1 0
  obtain ⟨c,hc⟩ := t 0 1
  obtain ⟨d,hd⟩ := t 1 1
  rw [det_two, ← ha, ← hb, ← hc, ← hd] at he
  have r : -pm b = pm c ∧ pm a = pm d := by
    revert he
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  refine ⟨(a,b), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact r.1.trans hc
  · exact hb
  · exact r.2.trans hd

theorem ink_base (w : Mat → H) :
    ink w left right 2 = ∑ b : Turns, crossing (turn b) • w (turn b) := by
  rw [← finsum_eq_sum_of_fintype]
  symm
  refine reindex turn turn_inj ?_ ?_
  · intro M h
    have : label left right 2 M ≠ 0 := fun e => h (by rw [dot,e,zero_smul])
    obtain ⟨hs,he,hc⟩ := label_ne this
    rw [edge_base, mul_one] at hc
    exact turn_surj hs he hc
  · intro b
    rw [dot,label, _root_.ite_eq_left ⟨turn_solid _, turn_det _⟩, edge_base, mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
