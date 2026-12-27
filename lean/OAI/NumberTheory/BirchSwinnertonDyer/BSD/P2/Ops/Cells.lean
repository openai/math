module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.OpsCover
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Mesh geometry

An address `a : d → ℤ` specifies a closed box of side `1/N`, with
lower corner `loc N a = a/N`. Usually we locate points by floor so
they lie strictly below all the right endpoints.

We also introduce `Filtration`: a commutative algebra filtered by boxes,
and `Step`, a system of translations on mesh scale `1/N`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

section

structure Filtration (d : Type) (R : Type*) [CommRing R] [Algebra ℚ R] where
  Has : R → Box d → Prop
  zero (B) : Has 0 B
  rat (q) : Has (algebraMap ℚ R q) 0
  add {x y B} : Has x B → Has y B → Has (x+y) B
  mul {x y B C} : Has x B → Has y C → Has (x*y) (B+C)
  mono {x B C} : Has x B → B ≤ C → Has x C
  clip {x B C} : Has x B → Has x C → Has x (B.clip C)

variable {d : Type} {R : Type*} [CommRing R] [Algebra ℚ R]

namespace Filtration

variable {f : Filtration d R} {x y : R} {B C : Box d}

lemma one (f : Filtration d R) : f.Has 1 0 := by simpa using f.rat 1

lemma Has.mono (h : f.Has x B) (hle : B ≤ C) : f.Has x C := f.mono h hle

lemma Has.add (h : f.Has x B) (h' : f.Has y B) : f.Has (x+y) B := f.add h h'

lemma Has.mul (h : f.Has x B) (h' : f.Has y C) : f.Has (x*y) (B+C) := f.mul h h'

lemma Has.smul (h : f.Has x B) (q : ℚ) : f.Has (q • x) B := by
  simpa [Algebra.smul_def] using (f.rat q).mul h

lemma Has.neg (h : f.Has x B) : f.Has (-x) B := by simpa using h.smul (-1)

lemma Has.sub (h : f.Has x B) (h' : f.Has y B) : f.Has (x-y) B := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Has.pow (h : f.Has x B) (n : ℕ) : f.Has (x^n) (n • B) := by
  induction n with
  | zero => simpa using f.one
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul h

lemma Has.clip (h : f.Has x B) (h' : f.Has x C) : f.Has x (B.clip C) := f.clip h h'

variable (f) {ι : Type*} {s : Finset ι} {g : ι → R}

lemma sum (h : ∀ i ∈ s, f.Has (g i) B) : f.Has (∑ i ∈ s, g i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using f.zero B
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact f.add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod {D : ι → Box d} (h : ∀ i ∈ s, f.Has (g i) (D i)) :
    f.Has (∏ i ∈ s, g i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using f.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact f.mul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Filtration

abbrev Addr (d : Type) := d → ℤ

/-- Location of mesh address. -/
def loc (N : ℕ) (a : Addr d) (i : d) : ℝ := a i / (N : ℝ)

@[simp] lemma loc_zero (N) : loc N (0 : Addr d) = 0 := by funext; simp [loc]
lemma loc_add (N) (a b : Addr d) : loc N (a+b) = loc N a + loc N b := by
  funext; simp [loc,add_div]
lemma loc_neg (N) (a : Addr d) : loc N (-a) = -loc N a := by funext; simp [loc, neg_div]

/-- Translation system on a mesh. -/
structure Step (f : Filtration d R) (N : ℕ) where
  z : Addr d → R
  z_zero : z 0 = 1
  z_add (a b) : z (a+b) = z a * z b
  has_z (a) : f.Has (z a) (pointBox (loc N a))

namespace Step

attribute [simp] z_zero

variable {f : Filtration d R} {N} (s : Step f N)

def zHom : Multiplicative (Addr d) →* R where
  toFun a := s.z a.toAdd
  map_one' := s.z_zero
  map_mul' a b := s.z_add a.toAdd b.toAdd

def unit (a : Addr d) : Rˣ where
  val := s.z a
  inv := s.z (-a)
  val_inv := by simp [← s.z_add]
  inv_val := by simp [← s.z_add]

@[simp] lemma val_unit (a) : (s.unit a : R) = s.z a := rfl
@[simp] lemma val_inv_unit (a) : ((s.unit a)⁻¹ : Rˣ).val = s.z (-a) := rfl

lemma isUnit (a) : IsUnit (s.z a) := (s.unit a).isUnit

end Step
end

open NonemptyInterval
variable {d : Type}

namespace Box
variable {x y : ℝ}

/-- Symmetric cube, for nonnegative radii. -/
def ball (x : ℝ) : Box d := fun _ => seg (-x) x

@[simp] lemma ball_zero : ball 0 = (0 : Box d) := by funext; simp [ball]

lemma le_ball (hx : 0 ≤ x) {B : Box d} :
    B ≤ ball x ↔ ∀ i, -x ≤ (B i).fst ∧ (B i).snd ≤ x :=
  forall_congr' fun _ => le_seg (neg_le_self hx)

lemma point_le_ball (hx : 0 ≤ x) {a : d → ℝ} :
    pointBox a ≤ ball x ↔ ∀ i, |a i| ≤ x := by simp only [le_ball hx, abs_le]; rfl

lemma ball_mono (hx : 0 ≤ x) (h : x ≤ y) : ball (d:=d) x ≤ ball y := by
  refine (le_ball (hx.trans h)).mpr fun i => ⟨neg_le_neg h,?_⟩
  exact max_le h ((neg_le_self hx).trans h)

lemma ball_nonneg (hx : 0 ≤ x) : 0 ≤ ball (d:=d) x :=
  ball_zero ▸ ball_mono le_rfl hx

lemma cube_le_ball (hx : 0 ≤ x) : cube (d:=d) x ≤ ball x :=
  (le_ball hx).mpr fun _ => ⟨neg_nonpos.mpr hx,max_le le_rfl hx⟩

lemma ball_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ball (d:=d) x + ball y = ball (x+y) := by
  funext i
  simp [ball,seg_add_seg (neg_le_self hx) (neg_le_self hy),add_comm]

lemma exists_le_ball [Finite d] (B : Box d) : ∃ m : ℕ, B ≤ ball m := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => max (-(B i).fst) (B i).snd)).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt r
  refine ⟨m,(le_ball (by positivity)).mpr fun i => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((hr (Set.mem_range_self i)).trans hm.le)
  exact ⟨neg_le.mp h₁,h₂⟩

end Box

/-- Window of radius m mesh units. -/
def window (N m : ℕ) : Box d := Box.ball ((m:ℝ)/N)

variable {N m n : ℕ}

lemma window_nonneg : 0 ≤ window (d:=d) N m := Box.ball_nonneg (by positivity)
lemma window_mono (h : m ≤ n) : window (d:=d) N m ≤ window N n :=
  Box.ball_mono (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

@[simp] lemma window_zero : window (d:=d) N 0 = 0 := by simp [window]

lemma window_add : window (d:=d) N m + window N n = window N (m+n) := by
  rw [window, window, window, Nat.cast_add, add_div, Box.ball_add] <;> positivity

lemma window_mul (hN : 0 < N) : window (d:=d) N (m*N) = Box.ball m := by
  have : (N:ℝ) ≠ 0 := by positivity
  simp [window,this]

lemma exists_le_window [Finite d] (hN : 0 < N) (B : Box d) :
    ∃ m, B ≤ window N m :=
  let ⟨m,hm⟩ := B.exists_le_ball
  ⟨m*N, by rwa [window_mul hN]⟩

/-- Address in window. -/
def SmallAddr (a : Addr d) (m : ℕ) : Prop := ∀ i, (a i).natAbs ≤ m

variable {a b : Addr d}

lemma loc_le_window (hN : 0 < N) :
    pointBox (loc N a) ≤ window N m ↔ SmallAddr a m := by
  rw [window,Box.point_le_ball (by positivity)]
  have : 0 < (N:ℝ) := by positivity
  refine forall_congr' fun i => ?_
  rw [loc,abs_div,abs_of_pos this,div_le_div_iff_of_pos_right this]
  norm_cast
  rw [← Int.natCast_natAbs, Int.ofNat_le]

lemma smallAddr_zero : SmallAddr (d:=d) 0 m := by simp [SmallAddr]

lemma SmallAddr.add (ha : SmallAddr a m) (hb : SmallAddr b n) :
    SmallAddr (a+b) (m+n) := fun i =>
  (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha i) (hb i))

lemma SmallAddr.neg (ha : SmallAddr a m) : SmallAddr (-a) m :=
  fun i => by simpa using ha i

lemma SmallAddr.mono (ha : SmallAddr a m) (h : m ≤ n) : SmallAddr a n :=
  fun i => (ha i).trans h

def slots (m : ℕ) : Finset ℤ := Finset.Icc (-m) m

@[simp] lemma mem_slots {j} : j ∈ slots m ↔ j.natAbs ≤ m := by
  rw [slots,Finset.mem_Icc]; omega

@[simp] lemma card_slots : (slots m).card = 2*m+1 := by rw [slots,Int.card_Icc]; omega

def addresses [Fintype d] (m : ℕ) : Finset (Addr d) := by
  classical exact Fintype.piFinset fun _ => slots m

@[simp] lemma mem_addresses [Fintype d] : a ∈ addresses m ↔ SmallAddr a m := by
  classical simp [addresses,SmallAddr]

def cell (N : ℕ) (i : ℤ) := seg ((i:ℝ)/N) (((i:ℝ)+1)/N)

@[simp] lemma cell_toProd (N) (i) :
    (cell N i).toProd = ((i:ℝ)/N,((i:ℝ)+1)/N) := by
  unfold cell
  rw [seg_toProd,max_eq_left]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

@[simp] lemma cell_zero : cell N 0 = seg 0 (1/N) := by simp [cell]

lemma cell_sep {i j} (h : i < j) : (cell N i).snd ≤ (cell N j).fst := by
  simp only [cell_toProd]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Int.add_one_le_iff.mpr h)) (by positivity)

def tile (N : ℕ) (a : Addr d) : Box d := fun i => cell N (a i)
@[simp] lemma tile_apply (i) : tile N a i = cell N (a i) := rfl

lemma tile_zero : tile (d:=d) N 0 = Box.cube (1/N) := by funext; simp

lemma tile_loc : tile N a = pointBox (loc N a) + tile N 0 := by
  funext i
  change cell N _ = NonemptyInterval.pure _ + cell N 0
  ext <;> simp only [cell_toProd,fst_add,snd_add,loc]
  all_goals simp [add_div]

lemma tile_sub_loc : tile N a + pointBox (loc N (-a)) = tile N 0 := by
  rw [tile_loc, add_right_comm, pointBox_add_pointBox, loc_neg, add_neg_cancel, pointBox_zero, zero_add]

lemma tile_zero_le : tile (d:=d) N 0 ≤ window N 1 := by
  rw [tile_zero,window,Nat.cast_one]
  exact Box.cube_le_ball (by positivity)

/-- Cell locator (floor). -/
def index (N : ℕ) (x : ℝ) : ℤ := ⌊x*N⌋

section
variable {x : ℝ} {i : ℤ}

@[simp] lemma index_zero : index N 0 = 0 := by simp [index]
lemma index_mono : Monotone (index N) :=
  fun _ _ h => Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

variable (hN : 0 < N)
include hN

lemma le_index : i ≤ index N x ↔ (i:ℝ)/N ≤ x := by
  rw [index, Int.le_floor, div_le_iff₀ (by positivity)]

lemma index_le : index N x ≤ i ↔ x < ((i:ℝ)+1)/N := by
  rw [← Int.lt_add_one_iff, ← not_le, le_index hN, not_le]; simp

lemma lt_cell_snd (x) : x < (cell N (index N x)).snd := by
  simpa using (index_le hN (x:=x)).mp le_rfl

lemma mem_cell (x) : x ∈ cell N (index N x) :=
  ⟨(le_index hN).mp le_rfl,(lt_cell_snd hN x).le⟩

lemma index_locate (i : ℤ) : index N ((i:ℝ)/N) = i := by
  unfold index
  rw [div_mul_cancel₀ _ (by positivity), Int.floor_intCast]

end

def rangeCells (N : ℕ) (s : NonemptyInterval ℝ) :=
  Finset.Icc (index N s.fst) (index N s.snd)

section
variable {s : NonemptyInterval ℝ} {x : ℝ} {i : ℤ}

lemma index_mem_range (hx : x ∈ s) : index N x ∈ rangeCells N s :=
  Finset.mem_Icc.mpr ⟨index_mono hx.1,index_mono hx.2⟩

variable (hN : 0 < N)
include hN

lemma mem_rangeCells : i ∈ rangeCells N s ↔ s.fst < (cell N i).snd ∧ (cell N i).fst ≤ s.snd := by
  rw [rangeCells,Finset.mem_Icc,le_index hN,index_le hN,cell_toProd]

lemma clipInto_cell_le (hi : i ∈ rangeCells N s) : clipInto s (cell N i) ≤ s := by
  obtain ⟨h,h'⟩ := (mem_rangeCells hN).mp hi
  rw [le_def,clipInto_eq h.le h']
  exact ⟨le_max_left ..,min_le_left ..⟩

lemma cell_near (hi : i ∈ rangeCells N s) :
    cell N i ≤ s + seg (-(1/N)) (1/N) := by
  obtain ⟨h,h'⟩ := (mem_rangeCells hN).mp hi
  rw [cell_toProd] at h h'
  dsimp at h h'
  rw [add_div] at h
  have : (0:ℝ) ≤ 1/N := by positivity
  rw [le_def,fst_add,snd_add,cell_toProd,seg_toProd,max_eq_left (neg_le_self this)]
  exact ⟨(add_neg_le_iff_le_add.mpr h.le), (add_div ..).trans_le (add_le_add_left h' _)⟩

omit hN in
lemma card_rangeCells : ((rangeCells N s).card:ℝ) ≤ s.length * N + 2 := by
  have he : index N s.fst ≤ index N s.snd + 1 :=
    le_trans (index_mono s.fst_le_snd) (by omega)
  rw [rangeCells,← Int.cast_natCast,Int.card_Icc_of_le _ _ he]
  simp only [index,length, Int.cast_sub, Int.cast_add, Int.cast_one, sub_mul]
  linarith only [Int.floor_le ((s.snd:ℝ)*N), Int.lt_floor_add_one ((s.fst:ℝ)*N)]

lemma rangeCells_slots (h : s ≤ seg (-(m/N:ℝ)) (m/N)) :
    rangeCells N s ⊆ slots m := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  rw [le_seg (neg_le_self (by positivity))] at h
  refine Finset.mem_Icc.mpr ⟨le_trans ?_ h₁, h₂.trans ?_⟩
  · rw [le_index hN]; simpa [neg_div] using h.1
  · simpa using (index_mono (N:=N) h.2).trans_eq (by simpa using index_locate hN m)

end

def idx (N : ℕ) (x : d → ℝ) : Addr d := fun i => index N (x i)

def rangeTiles [Fintype d] (N : ℕ) (B : Box d) : Finset (Addr d) := by
  classical exact Fintype.piFinset fun i => rangeCells N (B i)

lemma le_tile_idx (hN : 0 < N) (x : d → ℝ) : pointBox x ≤ tile N (idx N x) :=
  fun _ => mem_cell hN _

section
variable [Fintype d] {B : Box d}

lemma mem_rangeTiles : a ∈ rangeTiles N B ↔ ∀ i, a i ∈ rangeCells N (B i) := by
  classical simp [rangeTiles]

lemma idx_mem_range {x} (h : pointBox x ≤ B) : idx N x ∈ rangeTiles N B :=
  mem_rangeTiles.mpr fun i => index_mem_range (h i)

lemma card_rangeTiles :
    (rangeTiles N B).card = ∏ i, (rangeCells N (B i)).card := by
  classical simp [rangeTiles,Fintype.card_piFinset]

variable (hN : 0 < N)
include hN

lemma clip_tile_le (ha : a ∈ rangeTiles N B) : B.clip (tile N a) ≤ B :=
  fun i => clipInto_cell_le hN (mem_rangeTiles.mp ha i)

lemma tile_near (ha : a ∈ rangeTiles N B) : tile N a ≤ B + window N 1 := by
  rw [window,Nat.cast_one]
  exact fun i => cell_near hN (mem_rangeTiles.mp ha i)

lemma smallAddr_of_range (h : B ≤ window N m) (ha : a ∈ rangeTiles N B) :
    SmallAddr a m :=
  fun i => mem_slots.mp (rangeCells_slots hN (h i) (mem_rangeTiles.mp ha i))

end

namespace Board
variable [Fintype d] {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
variable (g : Board (d:=d) Finset.univ A L)

lemma W_tiles (hN : 0 < N) (B) :
    g.W B = (rangeTiles N B).sup (fun a => g.W (B.clip (tile N a))) := by
  refine le_antisymm (g.W_cover _ _ ?_) (Finset.sup_le fun _ ha => g.W_mono (clip_tile_le hN ha))
  intro x hx
  exact ⟨_,idx_mem_range hx,fun i => mem_clipInto (hx i) (le_tile_idx hN x i)⟩

lemma W_tile_sep (h : a ≠ b) : g.W (tile N a) ⊓ g.W (tile N b) = ⊥ := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp h
  rcases hi.lt_or_gt with h|h
  · exact g.W_separate (Finset.mem_univ i) (cell_sep h)
  · rw [inf_comm]
    exact g.W_separate (Finset.mem_univ i) (cell_sep h)

lemma W_window (hN : 0 < N) (m : ℕ) :
    g.W (tile N 0 + window N m) ≤
      (addresses m).sup (fun a => g.W (tile N a)) := by
  apply g.W_cover_open
  intro x hx
  refine ⟨idx N x, mem_addresses.mpr (fun i => ?_), fun i _ => mem_cell hN _⟩
  obtain ⟨h₁,h₂⟩ := hx i (Finset.mem_univ _)
  have : -(m/N:ℝ) ≤ m/N := neg_le_self (by positivity)
  simp only [window,Box.ball,Pi.add_apply,fst_add,snd_add,tile_apply,cell_toProd,
    seg_toProd,max_eq_left this, Pi.zero_apply,Int.cast_zero,zero_div,zero_add] at h₁ h₂
  rw [← mem_slots, slots, Finset.mem_Icc,idx]
  rw [le_index hN,index_le hN,add_div]
  simpa [neg_div,h₁.le,add_comm] using h₂

end Board
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
