module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.BlockKit

/-!
# A grid for the Tanner graph

We use deterministic graphs; the clearance estimates for our purposes
can be weaker than the ones from random graphs used in ADS.

The five principal matchings on the bipartite vertex set are on
a checkerboard. Four of these matchings form the horizontal and
vertical cycles, which give good expansion on sufficiently small
sets. Two of them together form a tour of all the vertices (a
convenient shape for the tuning and pairing procedures).

This file builds the geometry and proves the expansion estimates,
without taking edge multiplicity into account.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Tile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Det ZoomCalc

/-! ## Cyclic steps -/

variable {n : ℕ}

theorem step_cast (i : Fin n) : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.2

def variation (z : Fin n → ℤ) := ∑ i, (z i - z (finRotate n i)).natAbs

theorem telescoping (z : Fin (n+1) → ℤ) (p : Fin (n+1)) :
    ∑ i, (if i < p then z i - z (finRotate _ i) else 0) = z 0 - z p := by
  induction p using Fin.induction with
  | zero => simp
  | succ p ih =>
    have h := Finset.sum_ite_eq' Finset.univ p.castSucc (fun i => z i - z (finRotate _ i))
    rw [ite_eq_left (Finset.mem_univ _), step_cast] at h
    rw [show z 0 - z p.succ = z 0 - z p.castSucc + (z p.castSucc - z p.succ) by abel,
      ← ih, ← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (p.succ : ℕ) = p.castSucc.val + 1 := rfl
    split_ifs <;> omega

theorem le_variation (z : Fin n → ℤ) (p q : Fin n) :
    2 * (z p - z q).natAbs ≤ variation z := by
  wlog hp : p ≤ q generalizing p q
  · rw [← Int.natAbs_neg, neg_sub]
    exact this _ _ (le_of_not_ge hp)
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    have cancel : ∑ i, (z i - z (finRotate _ i)) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]
    have h : (2 * (z p - z q)).natAbs ≤ variation z := by
      rw [show 2 * (z p - z q) = 2 * ((z 0 - z q) - (z 0 - z p)) - 0 by ring]
      rw [← telescoping z q, ← telescoping z p, ← Finset.sum_sub_distrib, Finset.mul_sum]
      conv_lhs => arg 1; rhs; rw [← cancel]
      rw [← Finset.sum_sub_distrib]
      refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs <;> omega
    rwa [Int.natAbs_mul] at h

theorem rotate_ofNat [NeZero n] (a : ℕ) :
    finRotate n (Fin.ofNat n a) = Fin.ofNat n (a+1) := by
  rw [finRotate_apply]
  exact Fin.ext (Nat.add_mod a 1 n).symm

theorem rotate_mod (i : Fin n) (h : 2 ∣ n) :
    (finRotate n i).val % 2 = (i.val+1) % 2 := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  nth_rw 1 [show i = Fin.ofNat n i.val from Fin.ext (Nat.mod_eq_of_lt i.2).symm, rotate_ofNat]
  exact Nat.mod_mod_of_dvd _ h

/-! ## The tour -/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

variable (s)

def width := horizon s + 2 * Book.limit s.storeCap + Fintype.card (Dock s) + 10

theorem width_pos : 0 < width s := by unfold width; omega

def cols := 2 * width s
def rows := 2 * (width s + 1)

abbrev X := Fin (cols s)
abbrev Y := Fin (rows s)

theorem wide : width s ≤ cols s := by unfold cols; omega
theorem tall : width s ≤ rows s := by unfold rows; omega
theorem evenX : 2 ∣ cols s := dvd_mul_right ..
theorem evenY : 2 ∣ rows s := dvd_mul_right ..

instance : NeZero (cols s) := ⟨((width_pos s).trans_le (wide s)).ne'⟩
instance : NeZero (rows s) := ⟨((width_pos s).trans_le (tall s)).ne'⟩

def half := (cols s).lcm (rows s)
def tree := 2 * half s - 1
abbrev size := tree s + 1
abbrev V := Fin (size s)

theorem col_half : cols s ∣ half s := Nat.dvd_lcm_left ..
theorem row_half : rows s ∣ half s := Nat.dvd_lcm_right ..
theorem even_half : 2 ∣ half s := (evenX s).trans (col_half s)

theorem twice_half : 2 * half s = cols s * rows s := by
  have h : (width s).Coprime (width s + 1) := Nat.coprime_self_add_right.mpr (by simp)
  unfold half cols rows
  rw [Nat.lcm_mul_left, h.lcm_eq_mul]
  ring

theorem half_pos : 0 < half s := by
  have h : 0 < 2 * half s := by
    rw [twice_half]
    exact Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  omega

theorem size_eq : size s = 2 * half s := by unfold size tree; have := half_pos s; omega
instance : NeZero (tree s) := ⟨by have := half_pos s; unfold tree; omega⟩

/-- The point after `n` steps (right, up, right, up, ...). -/
def walk (n : ℕ) : X s × Y s :=
  (Fin.ofNat _ (n / 2 + n % 2), Fin.ofNat _ (n/2))

theorem walk_parity (n) : ((walk s n).1.val + (walk s n).2.val) % 2 = n % 2 := by
  have a : (walk s n).1.val % 2 = (n / 2 + n % 2) % 2 :=
    Nat.mod_mod_of_dvd _ (evenX s)
  have b : (walk s n).2.val % 2 = (n/2) % 2 := Nat.mod_mod_of_dvd _ (evenY s)
  rw [Nat.add_mod, a, b, ← Nat.add_mod]
  omega

theorem walk_end : walk s (size s) = walk s 0 := by
  rw [size_eq, walk, walk, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right, add_zero]
  apply Prod.ext <;> apply Fin.ext
  · exact (Nat.mod_eq_zero_of_dvd (col_half s)).trans (Nat.zero_mod _).symm
  · exact (Nat.mod_eq_zero_of_dvd (row_half s)).trans (Nat.zero_mod _).symm

theorem walk_inj : Function.Injective (fun i : V s => walk s i) := by
  intro i j h
  change walk _ _ = walk _ _ at h
  have par : i.val % 2 = j.val % 2 := by rw [← walk_parity s, h, walk_parity]
  have hx : i.val/2 + i.val%2 ≡ j.val/2 + j.val%2 [MOD cols s] :=
    congrArg Fin.val (congrArg Prod.fst h)
  have hy : i.val/2 ≡ j.val/2 [MOD rows s] := congrArg Fin.val (congrArg Prod.snd h)
  rw [par] at hx

  have he : i.val/2 ≡ j.val/2 [MOD half s] := Nat.mod_lcm (Nat.ModEq.add_right_cancel' _ hx) hy
  have bound (x : V s) : x.val/2 < half s := by
    have := x.2
    have := size_eq s
    omega
  have := he.eq_of_lt_of_lt (bound i) (bound j)
  exact Fin.ext (by omega)

def grid : X s × Y s ≃ V s :=
  (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨walk_inj s, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact (size_eq s).trans (twice_half s)⟩)).symm

variable {s}

theorem walk_grid (i : X s × Y s) : walk s (grid s i) = i :=
  (grid s).symm_apply_apply i
theorem grid_walk (x : V s) : grid s (walk s x) = x :=
  (grid s).apply_symm_apply x

theorem walk_next (x : V s) :
    walk s (finRotate _ x) = walk s (x.val+1) := by
  cases x using Fin.lastCases with
  | last => rw [finRotate_last]; exact (walk_end s).symm
  | cast i => rw [step_cast]; rfl

theorem parity_grid (i : X s) (j : Y s) :
    (grid s (i,j)).val % 2 = (i.val + j.val) % 2 := by
  rw [← walk_parity s, walk_grid]

/-! ## Matchings -/

def shade (x : V s) : Bool := x.val % 2 != 0

def east (s : Stage) : Equiv.Perm (V s) :=
  (grid s).symm.trans (((finRotate _).prodCongr (.refl _)).trans (grid s))

def north (s : Stage) : Equiv.Perm (V s) :=
  (grid s).symm.trans (((Equiv.refl _).prodCongr (finRotate _)).trans (grid s))

theorem east_grid (i j) :
    east s (grid s (i,j)) = grid s (finRotate _ i,j) := by simp [east]
theorem north_grid (i j) :
    north s (grid s (i,j)) = grid s (i,finRotate _ j) := by simp [north]

theorem shade_east (x : V s) : shade (east s x) = !shade x := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (grid s).surjective x
  rw [east_grid, shade, shade, parity_grid, parity_grid]
  rw [Nat.add_mod, rotate_mod i (evenX s), ← Nat.add_mod]
  grind

theorem shade_north (x : V s) : shade (north s x) = !shade x := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (grid s).surjective x
  rw [north_grid, shade, shade, parity_grid, parity_grid]
  rw [Nat.add_mod, rotate_mod j (evenY s), ← Nat.add_mod]
  grind

abbrev Match := Fin 5

/-- A matching consists of the indicated steps starting at
vertices of the indicated shade. -/
def hop (s : Stage) : Match → Equiv.Perm (V s)
  | 0 | 1 => east s
  | 2 | 3 => north s
  | _ => (east s).trans ((east s).trans (east s))

def tail : Match → Bool
  | 1 | 2 => true
  | _ => false

theorem shade_hop (x : V s) (j) : shade (hop s j x) = !shade x := by
  fin_cases j
  · exact shade_east x
  · exact shade_east x
  · exact shade_north x
  · exact shade_north x
  · change shade (east _ (east _ (east _ x))) = _
    rw [shade_east, shade_east, shade_east, Bool.not_not]

def dir (x : V s) : Match := if shade x then 2 else 0

theorem dir_choice (x : V s) : dir x = 0 ∨ dir x = 2 := by unfold dir; split <;> simp

theorem tail_dir (x : V s) : tail (dir x) = shade x := by
  unfold dir; cases shade x <;> rfl

theorem hop_dir (x : V s) : hop s (dir x) x = finRotate _ x := by
  conv_rhs => rw [← grid_walk (finRotate _ x), walk_next]
  simp only [dir, shade, bne_iff_ne]
  split
  · change north s x = _
    conv_lhs => rw [← grid_walk x, walk, north_grid, rotate_ofNat]
    rw [walk, show (x.val+1)/2 + (x.val+1)%2 = x.val/2 + x.val%2 by omega,
      show (x.val+1)/2 = x.val/2+1 by omega]
  · change east s x = _
    conv_lhs => rw [← grid_walk x, walk, east_grid, rotate_ofNat]
    rw [walk, show (x.val+1)/2 + (x.val+1)%2 = x.val/2 + x.val%2 + 1 by omega,
      show (x.val+1)/2 = x.val/2 by omega]

/-! ### Antipodes, to pair steps of the tour -/

def opp (x : V s) : V s :=
  ⟨if x.val < half s then x.val + half s else x.val - half s, by
    have := x.isLt
    have := size_eq s
    split <;> omega⟩

theorem opp_opp (x : V s) : opp (opp x) = x := by
  have := x.isLt
  have := size_eq s
  apply Fin.ext
  simp only [opp]
  split_ifs <;> omega

theorem opp_ne (x : V s) : opp x ≠ x := by
  intro h
  have := half_pos s
  have h' := congrArg Fin.val h
  simp only [opp] at h'
  split at h' <;> omega

theorem shade_opp (x : V s) : shade (opp x) = shade x := by
  have := even_half s
  have h : (opp x).val % 2 = x.val % 2 := by simp only [opp]; split <;> omega
  rw [shade, shade, h]

theorem dir_opp (x : V s) : dir (opp x) = dir x := by rw [dir, dir, shade_opp]

/-! ## Expansion -/

variable (z : V s → ℤ)

def horizontal (j : Y s) := variation fun i => z (grid s (i,j))
def vertical (i : X s) := variation fun j => z (grid s (i,j))

def perimeter := ∑ i, vertical z i + ∑ j, horizontal z j

theorem perimeter_eq :
    perimeter z = ∑ x, ((z x - z (north s x)).natAbs + (z x - z (east s x)).natAbs) := by
  rw [← (grid s).sum_comp, Fintype.sum_prod_type, perimeter]
  simp only [north_grid, east_grid, Finset.sum_add_distrib, vertical, horizontal, variation]
  exact congrArg (_ + ·) Finset.sum_comm

def loadEdge (x) (j) := if shade x = tail j then (z x - z (hop s j x)).natAbs else 0

theorem perimeter_le : perimeter z ≤ ∑ x, ∑ j, loadEdge z x j := by
  have east' (x) : loadEdge z x 0 + loadEdge z x 1 = (z x - z (east s x)).natAbs := by
    unfold loadEdge
    cases shade x
    · exact add_zero _
    · exact zero_add _
  have north' (x) : loadEdge z x 2 + loadEdge z x 3 = (z x - z (north s x)).natAbs := by
    unfold loadEdge
    cases shade x
    · exact zero_add _
    · exact add_zero _
  rw [perimeter_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← east', ← north', Fin.sum_univ_five]
  omega

/-- Bounds around `a` as when it's attained in each column and row. -/
def Center (a : ℤ) : Prop :=
  ∀ i j, 2 * (z (grid s (i,j)) - a).natAbs ≤ vertical z i ∧
    2 * (z (grid s (i,j)) - a).natAbs ≤ horizontal z j

theorem center_of_lines {a} (v : ∀ i, ∃ j, z (grid s (i,j)) = a)
    (h : ∀ j, ∃ i, z (grid s (i,j)) = a) : Center z a := by
  intro i j
  constructor
  · obtain ⟨k,hk⟩ := v i
    rw [← hk]
    exact le_variation (fun j => z (grid s (i,j))) j k
  · obtain ⟨k,hk⟩ := h j
    rw [← hk]
    exact le_variation (fun i => z (grid s (i,j))) i k

omit [Zoom] [Request] [Design] [Forecast] in
theorem gap (f : Fin n → ℕ) (h : ∑ i, f i < n) : ∃ i, f i = 0 := by
  by_contra! hc
  have : ∑ _i : Fin n, 1 ≤ ∑ i, f i :=
    Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr (hc i)
  simp at this
  omega

theorem center_exists (h : perimeter z < width s) : ∃ a, Center z a := by
  unfold perimeter at h
  obtain ⟨i,hi⟩ := gap (vertical z)
    ((Nat.le_add_right ..).trans_lt (h.trans_le (wide s)))
  obtain ⟨j,hj⟩ := gap (horizontal z)
    ((Nat.le_add_left ..).trans_lt (h.trans_le (tall s)))
  refine ⟨z (grid s (i,j)), center_of_lines z ?_ ?_⟩
  · intro k
    have : 2 * (z (grid s (k,j)) - z (grid s (i,j))).natAbs ≤ horizontal z j :=
      le_variation (fun i => z (grid s (i,j))) k i
    exact ⟨j, by omega⟩
  · intro k
    have : 2 * (z (grid s (i,k)) - z (grid s (i,j))).natAbs ≤ vertical z i :=
      le_variation (fun j => z (grid s (i,j))) k j
    exact ⟨i, by omega⟩

omit [Zoom] [Request] [Design] [Forecast] in
theorem subsum {I J : Type*} [Fintype I] [Fintype J] {e : I → J}
    (he : Function.Injective e) (f : J → ℕ) : ∑ i, f (e i) ≤ ∑ j, f j := by
  classical
  rw [← Finset.sum_image he.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem center_zero (h : ∑ x, (z x).natAbs < width s) : Center z 0 := by
  have row {n} (e : Fin n → V s) (he : Function.Injective e) (hn : width s ≤ n) :
      ∃ k, z (e k) = 0 := by
    obtain ⟨k,hk⟩ := gap (fun k => (z (e k)).natAbs)
      ((subsum he (fun x => (z x).natAbs)).trans_lt (h.trans_le hn))
    exact ⟨k, Int.natAbs_eq_zero.mp hk⟩
  apply center_of_lines
  · intro i
    exact row _ (fun _ _ h => congrArg Prod.snd ((grid s).injective h)) (tall s)
  · intro j
    exact row _ (fun _ _ h => congrArg Prod.fst ((grid s).injective h)) (wide s)

variable {z}

omit [Zoom] [Request] [Design] [Forecast] in
theorem rect (a b : ℕ) : 4 * (a*b) ≤ (a+b)^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- Integer-valued BV bound for centered labels. In particular two
or more units of bulk force perimeter at least six. -/
theorem Center.volume {a} (h : Center z a) :
    16 * ∑ x, (z x - a).natAbs ≤ perimeter z ^ 2 := by
  refine le_trans ?_ (rect (∑ i, vertical z i) (∑ j, horizontal z j))
  rw [show 16 = 4*4 from rfl, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← (grid s).sum_comp, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (Nat.mul_le_mul (h i j).1 (h i j).2)
  generalize (z (grid s (i,j)) - a).natAbs = m
  cases m with
  | zero => simp
  | succ m => nlinarith

/-! ### Spreading out the boundary -/

def bay (s : Stage) : Dock s ↪ X s :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact le_trans (by unfold width; omega) (wide s)))

def park (s : Stage) : Dock s ↪ V s :=
  ⟨fun d => grid s (bay s d, 0),
    fun _ _ h => (bay s).injective (congrArg Prod.fst ((grid s).injective h))⟩

theorem Center.boundary {a} (h : Center z a) :
    ∑ d, (z (park s d) - a).natAbs ≤ perimeter z := by
  refine le_trans ?_ (le_trans (subsum (bay s).injective (vertical z)) (Nat.le_add_right ..))
  exact Finset.sum_le_sum fun d _ => le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (h (bay s d) 0).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Tile
