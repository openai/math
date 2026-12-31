module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Axis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Micro
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# From template to synchronized junctions

Part of the directed junction proof of Paper 1.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

/-!
## Naturality of directed-junction step pairing
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac

variable {C : Ac.{0}} [SemTensor C] {o : Bool} {W U U' M M' V V' : C}

lemma pair_false (f : Mor (U ⊗ₒ W) M) (g : Mor M (V ⊗ₒ W)) :
    pair (W := W) false f g = f ≫ₐ g := rfl

lemma pair_true (f : Mor U (M ⊗ₒ W)) (g : Mor (M ⊗ₒ W) V) :
    pair (W := W) true f g = f ▷ₐ W ≫ₐ (tSwapRight M W W).hom ≫ₐ g ▷ₐ W := by
  change f ▷ₐ W ≫ₐ (tAssoc ..).hom ≫ₐ
    M ◁ₐ (tBraid W W).hom ≫ₐ (tAssoc ..).inv ≫ₐ g ▷ₐ W = _
  rw [← Mor.seq_assoc (tAssoc _ _ _).hom, ← tSwapRight_assoc]
  simp

lemma pair_add_left (f f' : Step W o U M) (g : Step W (!o) M V) :
    pair o (f + f') g = pair o f g + pair o f' g := by
  cases o
  · exact Mor.add_seq f f' g
  · erw [pair_true, pair_true, pair_true, add_tMap, Mor.add_seq]

lemma pair_add_right (f : Step W o U M) (g g' : Step W (!o) M V) :
    pair o f (g + g') = pair o f g + pair o f g' := by
  cases o
  · exact Mor.seq_add f g g'
  · erw [pair_true, pair_true, pair_true, add_tMap, Mor.seq_add, Mor.seq_add]

def pairLeft (U : C) (g : Step W (!o) M V) : Step W o U M →+ Channel W U V :=
  AddMonoidHom.mk' (fun f => pair o f g) (fun _ _ => pair_add_left _ _ _)

lemma pair_zero_left (g : Step W (!o) M V) :
    pair o (0 : Step W o U M) g = 0 :=
  map_zero (pairLeft U g)

lemma pair_neg_left (f : Step W o U M) (g : Step W (!o) M V) :
    pair o (-f) g = -pair o f g :=
  map_neg (pairLeft U g) f

lemma pair_sum_left {ι : Type} [Fintype ι]
    (f : ι → Step W o U M) (g : Step W (!o) M V) :
    pair o (∑ i, f i) g = ∑ i, pair o (f i) g :=
  map_sum (pairLeft U g) f Finset.univ

def pairRight (V : C) (f : Step W o U M) : Step W (!o) M V →+ Channel W U V :=
  AddMonoidHom.mk' (fun g => pair o f g) (fun _ _ => pair_add_right _ _ _)

lemma pair_zero_right (f : Step W o U M) :
    pair o f (0 : Step W (!o) M V) = 0 :=
  map_zero (pairRight V f)

lemma pair_neg_right (f : Step W o U M) (g : Step W (!o) M V) :
    pair o f (-g) = -pair o f g :=
  map_neg (pairRight V f) g

lemma pair_sum_right {ι : Type} [Fintype ι]
    (f : Step W o U M) (g : ι → Step W (!o) M V) :
    pair o f (∑ i, g i) = ∑ i, pair o f (g i) :=
  map_sum (pairRight V f) g Finset.univ

lemma pair_pre (a : Mor U U') (f : Step W o U' M) (g : Step W (!o) M V) :
    pair o ((carry W o).map a ≫ₐ f) g = a ▷ₐ W ≫ₐ pair o f g := by
  cases o
  · exact Mor.seq_assoc (a ▷ₐ W) f g
  · erw [pair_true, pair_true, wr_seq, Mor.seq_assoc]
    rfl

lemma pair_post (f : Step W o U M) (g : Step W (!o) M V') (a : Mor V' V) :
    pair o f (g ≫ₐ (carry W (!(!o))).map a) = pair o f g ≫ₐ a ▷ₐ W := by
  cases o
  · exact (Mor.seq_assoc f g (a ▷ₐ W)).symm
  · erw [pair_true, pair_true, wr_seq]
    rw [Mor.seq_assoc, Mor.seq_assoc]
    rfl

lemma pair_slide (f : Step W o U M) (a : Mor M M') (g : Step W (!o) M' V) :
    pair o (f ≫ₐ (carry W (!o)).map a) g = pair o f ((carry W (!o)).map a ≫ₐ g) := by
  cases o
  · exact Mor.seq_assoc f a g
  · erw [pair_true, pair_true, wr_seq, wr_seq, Mor.seq_assoc]
    erw [← Mor.seq_assoc _ (tSwapRight ..).hom, tSwapRight_nat a (aid W) (aid W),
      Mor.seq_assoc]
    rfl


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Matrices of steps in directed junctions
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac

variable {C : Ac.{0}} [SemTensor C] {o : Bool} {W : C}
variable {I J K : Type} {U : I → C} {M : J → C} {V : K → C}

/-- Insert a step at a matrix position. -/
def cell (P : BiproData U) (Q : BiproData M) (i j)
    (f : Step W o (U i) (M j)) : Step W o P.obj Q.obj :=
  (carry W o).map (P.proj i) ≫ₐ f ≫ₐ (carry W (!o)).map (Q.incl j)

/-- Insert a channel map at a matrix position. -/
def spot (W : C) (P : BiproData U) (R : BiproData V) (i k) :
    Channel W (U i) (V k) →+ Channel W P.obj R.obj :=
  AddMonoidHom.mk' (fun f => P.proj i ▷ₐ W ≫ₐ f ≫ₐ R.incl k ▷ₐ W)
    (by intros; rw [Mor.add_seq, Mor.seq_add])

variable (P : BiproData U) (Q : BiproData M) (R : BiproData V)

lemma pair_cell_diag (i j k) (f : Step W o (U i) (M j)) (g : Step W (!o) (M j) (V k)) :
    pair o (cell P Q i j f) (cell Q R j k g) = spot W P R i k (pair o f g) := by
  unfold cell
  rw [pair_pre, pair_slide, ← Mor.seq_assoc, ← AF.map_seq, Q.diag, AF.map_aid,
    Mor.aid_seq, pair_post]
  rfl

lemma pair_cell_off {j j' : J} (h : j ≠ j') (i k)
    (f : Step W o (U i) (M j)) (g : Step W (!o) (M j') (V k)) :
    pair o (cell P Q i j f) (cell Q R j' k g) = 0 := by
  unfold cell
  rw [pair_pre, pair_slide, ← Mor.seq_assoc, ← AF.map_seq, Q.off h, AF.map_zero,
    Mor.zero_seq, pair_zero_right, Mor.seq_zero]

variable [Fintype I] [Fintype J] [Fintype K]

def grid (f : ∀ i j, Step W o (U i) (M j)) : Step W o P.obj Q.obj :=
  ∑ i, ∑ j, cell P Q i j (f i j)

lemma pair_grid (f : ∀ i j, Step W o (U i) (M j)) (g : ∀ j k, Step W (!o) (M j) (V k)) :
    pair o (grid P Q f) (grid Q R g) =
      ∑ i, ∑ k, spot W P R i k (∑ j, pair o (f i j) (g j k)) := by
  unfold grid
  rw [pair_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun j k => cell Q R j k (g j k)), pair_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sum, pair_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_sum_right, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun _ _ h => pair_cell_off P Q R h.symm ..), pair_cell_diag]

variable {Y : I → C}

lemma spot_diag (W : C) (f : ∀ i, Mor (U i) (Y i)) :
    ∑ i, spot W (biproData U) (biproData Y) i i (f i ▷ₐ W) = bipro.map f ▷ₐ W := by
  have h : bipro.map f = ∑ i, bipro.proj U i ≫ₐ f i ≫ₐ bipro.incl Y i := by
    calc
      _ = (∑ i, bipro.proj U i ≫ₐ bipro.incl U i) ≫ₐ bipro.map f := by
        rw [bipro.total, Mor.aid_seq]
      _ = _ := by simp only [Mor.sum_seq, Mor.seq_assoc, bipro.incl_map]
  rw [h, sum_tMap]
  simp only [wr_seq]
  rfl

/-- The biproduct data for the given number of copies. -/
abbrev copies (I : Type) [Finite I] (X : C) := biproData (fun _ : I => X)

/-- Repeat the boundary bath diagonally. -/
abbrev Bath.repeat (b : Bath C) (I : Type) [Finite I] : Bath C where
  U := (copies I b.U).obj
  V := (copies I b.V).obj
  q := bipro.map (fun _ : I => b.q)

lemma Bath.spot_repeat (b : Bath C) (W : C) :
    ∑ i, spot W (copies I b.U) (copies I b.V) i i (b.q ▷ₐ W) =
      (b.repeat I).q ▷ₐ W :=
  spot_diag W (fun _ : I => b.q)


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Single-square template for a directed junction
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac

variable {C : Ac.{0}} [SemTensor C]

/-- Elementary directed-junction channel template. Forward insertions and
extractions at slots; the square comparing to a reverse-order route must
commute off-diagonal, with the reverse route allowed to depend on *both* slots.
On diagonal we require the plain connection. -/
structure Template (W : C) (m : Micro) where
  b : Bath C
  M : Bool → C
  insert : m.Slot → Step W false b.U (M false)
  emit : m.Slot → Step W (!false) (M false) b.V
  leave : m.Holes → Step W true b.U (M true)
  fill : m.Holes → Step W (!true) (M true) b.V
  square (ij) : pair true (leave ij) (fill ij) =
    pair false (insert ij.1) (emit ij.2.val)
  diag i : pair false (insert i) (emit i) = b.q ▷ₐ W

namespace Template

open Micro Classical

variable {W : C} {m : Micro} {d a c r : ℤ} (t : Template W m)

def first (x : m.End d) : (o : Bool) → m.Mid o c → Step W o t.b.U (t.M o)
  | false, z => if Enter x z then t.insert x.1 else 0
  | true, z => if Leave x z then t.leave z.1 else 0

def last (y : m.End a) : (o : Bool) → m.Mid o c → Step W (!o) (t.M o) t.b.V
  | false, z => if Enter y z then t.emit y.1 else 0
  | true, z => if Return z y then t.fill z.1 else 0

def transfer (x : m.End d) (y : m.End a) (o : Bool) (c : ℤ) : Channel W t.b.U t.b.V :=
  ∑ z : m.Mid o c, pair o (t.first x o z) (t.last y o z)

theorem transfer_sub (x : m.End d) (y : m.End a) (hr : c+r = d+a) (hm : c-d ∈ m.modes) :
    t.transfer x y false c - t.transfer x y true r =
    if Same x y then t.b.q ▷ₐ W else 0 := by
  apply path_sum x y hr hm _ _ (pair false (t.insert x.1) (t.emit y.1))
  · intro z h k
    rw [first, last, ite_eq_left h, ite_eq_left k]
  · intro z h
    rw [first, last]
    rcases not_and_or.mp h with h'|h'
    · rw [ite_eq_right h', pair_zero_left]
    · rw [ite_eq_right h', pair_zero_right]
  · intro z h k
    rw [first, last, ite_eq_left h, ite_eq_left k, t.square, k.1, h.1]
  · intro z h
    rw [first, last]
    rcases not_and_or.mp h with h'|h'
    · rw [ite_eq_right h', pair_zero_left]
    · rw [ite_eq_right h', pair_zero_right]
  · intro e
    rw [e, t.diag]

/-- A boundary block at a chosen weight indexed by the same-dimension type I.
Keeping the weight inside the structure eases the later reindexings. -/
structure Block (m : Micro) (I : Type) where
  wt : ℤ
  app : I → m.End wt

/-- A middle block. -/
structure Center (m : Micro) (o : Bool) (J : Type) where
  wt : ℤ
  app : J → m.Mid o wt

variable {I J : Type} [Fintype I] [Fintype J]
variable (x y : Block m I) {o : Bool}

/-- Channel between boundary blocks via a given middle weight. -/
def kernel (o : Bool) (c : ℤ) :
    Channel W (t.b.repeat I).U (t.b.repeat I).V :=
  ∑ i, ∑ j, spot W (copies I t.b.U) (copies I t.b.V) i j
    (t.transfer (x.app i) (y.app j) o c)

lemma kernel_sub (P : Prop) [Decidable P] (h : ∀ i j, Same (x.app i) (y.app j) ↔ P ∧ i=j)
    (hr : c+r = x.wt+y.wt) (hm : c-x.wt ∈ m.modes) :
    t.kernel x y false c - t.kernel x y true r =
    if P then (t.b.repeat I).q ▷ₐ W else 0 := by
  simp only [kernel, ← Finset.sum_sub_distrib, ← map_sub, transfer_sub t _ _ hr hm, h]
  by_cases p : P
  · simpa [p, apply_ite] using (t.b.spot_repeat (I := I) W)
  · simp [p]

def inStep (z : Center m o J) : Step W o (t.b.repeat I).U (copies J (t.M o)).obj :=
  grid (copies I t.b.U) (copies J (t.M o)) (fun i j => t.first (x.app i) o (z.app j))

def outStep (z : Center m o J) : Step W (!o) (copies J (t.M o)).obj (t.b.repeat I).V :=
  grid (copies J (t.M o)) (copies I t.b.V) (fun j k => t.last (x.app k) o (z.app j))

def piece (z : Center m o J) : Channel W (t.b.repeat I).U (t.b.repeat I).V :=
  pair o (t.inStep x z) (t.outStep y z)

lemma kernel_whole (o : Bool) (c : ℤ) :
    t.kernel x y o c = t.piece x y (⟨c, id⟩ : Center m o (m.Mid o c)) := by
  rw [piece, inStep, outStep, pair_grid]
  rfl

lemma kernel_split {L : Type} [Fintype L] (e : L × J ≃ m.Mid o c) :
    t.kernel x y o c = ∑ l, t.piece x y (⟨c, fun j => e (l,j)⟩ : Center m o J) := by
  symm
  simp only [piece, inStep, outStep, pair_grid, kernel]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_sum, transfer, ← e.sum_comp, Fintype.sum_prod_type]

end Template

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Marked routes through a directed junction and synchronized identity
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Axis

variable {C : Ac.{0}} [SemTensor C]

/-- Single junction ready for an axis. -/
structure Booth (s : Axis) (W : C) where
  m : Micro
  fit : s.radius ≤ m.R
  t : Template W m

namespace Booth

variable {s : Axis} {W : C} (p : Booth s W) (l : Bool)

lemma foot_bound : -(p.m.R:ℤ) ≤ s.foot l :=
  (neg_le_neg p.fit).trans (s.foot_bound l)

lemma floor_bound (o b) : -(p.m.R:ℤ) ≤ s.floor l o b :=
  (neg_le_neg p.fit).trans (s.floor_bound l o b)

abbrev I := p.m.End (s.foot l)

abbrev bath := p.t.b.repeat (p.I l)

abbrev Space := Channel W (p.bath l).U (p.bath l).V

def plain : p.Space l := (p.bath l).q ▷ₐ W

def target (d a : s.Label) : p.Space l :=
  if s.mark l d = s.mark l a then p.plain l else 0

def endEquiv (d : s.digit) : s.Part l d × p.I l ≃ p.m.End (s.weight l d) :=
  Classical.choice (p.m.equiv_exists none (p.foot_bound l) _ _ (s.depth_weight l d))

def block (d : s.Mark l) : Template.Block p.m (p.I l) :=
  ⟨s.weight l d.1, fun i => p.endEquiv l d.1 (d.2,i)⟩

lemma block_same (d a : s.Mark l) (i j) :
    Micro.Same ((p.block l d).app i) ((p.block l a).app j) ↔ d = a ∧ i = j := by
  constructor
  · intro h
    rcases d with ⟨d,d'⟩
    rcases a with ⟨a,a'⟩
    obtain rfl : d = a := s.weight_inj l h.weight
    change Micro.Same (p.endEquiv l d (d',i)) (p.endEquiv l d (a',j)) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((p.endEquiv l d).injective ((Micro.same_iff ..).mp h))
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def kernel (d a : s.Label) : Bool → ℤ → p.Space l :=
  p.t.kernel (p.block l (s.mark l d)) (p.block l (s.mark l a))

lemma kernel_sub_left (d a : s.Label) (u : ℤ) (h : u ∈ s.cut) :
    p.kernel false d a false (d.1.val + u) - p.kernel false d a true (a.1.val - u) =
      p.target false d a := by
  apply p.t.kernel_sub _ _ _ (p.block_same false _ _)
  · change _ = (d.1.val:ℤ) + a.1.val
    omega
  · obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h
    have hf := p.fit
    unfold Axis.radius at hf
    change (d.1.val:ℤ) + u - d.1.val ∈ _
    exact Finset.mem_Icc.mpr (by omega)

lemma kernel_sub_right (d a : s.Label) (u : ℤ) (lo : -s.reach ≤ u) (hi : u ≤ s.reach) :
    p.kernel true d a false (-(a.1.val:ℤ) + u) - p.kernel true d a true (-(d.1.val:ℤ) - u) =
      p.target true d a := by
  apply p.t.kernel_sub _ _ _ (p.block_same true _ _)
  · change _ = -(d.1.val:ℤ) + -(a.1.val:ℤ)
    omega
  · have hf := p.fit
    unfold Axis.radius at hf
    change -(a.1.val:ℤ) + u - -(d.1.val:ℤ) ∈ _
    exact Finset.mem_Icc.mpr (by omega)

variable (o : Bool) (b : Bin s.H)

abbrev way (l o : Bool) := cond l (!o) o

abbrev J := p.m.Mid (way l o) (s.floor l o b)

abbrev M := (copies (p.J l o b) (p.t.M (way l o))).obj

def midEquiv (e : s.digit) : s.Part l e × p.J l o b ≃ p.m.Mid (way l o) (s.loc l o b e) :=
  Classical.choice (p.m.equiv_exists (some (way l o)) (p.floor_bound l o b) _ _
    (s.depth_loc l o b e))

def center (e : s.Mark l) : Template.Center p.m (way l o) (p.J l o b) :=
  ⟨s.loc l o b e.1, fun i => p.midEquiv l o b e.1 (e.2,i)⟩

def piece (d a : s.Label) (e : s.Mark l) : p.Space l :=
  p.t.piece (p.block l (s.mark l d)) (p.block l (s.mark l a)) (p.center l o b e)

lemma piece_sum (d a : s.Label) (e : s.digit) :
    ∑ i, p.piece l o b d a ⟨e,i⟩ = p.kernel l d a (way l o) (s.loc l o b e) :=
  (p.t.kernel_split _ _ (p.midEquiv l o b e)).symm

def raw : Route s.Label (way l o) W (p.bath l).U (p.bath l).V where
  M := p.M l o b
  f d e := p.t.inStep (p.block l (s.mark l d)) (p.center l o b (s.mark l e))
  g e a := p.t.outStep (p.block l (s.mark l a)) (p.center l o b (s.mark l e))

lemma raw_map (d e a) :
    (p.raw l o b).map d e a = p.piece l o b d a (s.mark l e) := rfl

end Booth

variable {s : Axis} {W U V : C} {o : Bool}

def Route.stamp (r : Route s.Label o W U V) (b : Bin s.H) :
    Route s.Label o W U V where
  M := r.M
  f d e := cond o (r.f d e) (s.stamp d.1 d.1 o b.1 (s.pt b.2 e.1) (r.f d e))
  g e a := cond o (s.stamp a.1 a.1 o b.1 (s.pt b.2 e.1) (r.g e a)) (r.g e a)

lemma Route.stamp_map (r : Route s.Label o W U V) (b : Bin s.H) (d e a) :
    (r.stamp b).map d e a =
      s.stamp d.1 a.1 o b.1 (s.pt b.2 e.1) (r.map d e a) := by
  cases o
  · simp only [stamp, map, Axis.stamp, Bool.cond_false]
    split
    · unfold sign
      split
      · exact pair_neg_left ..
      · rfl
    · exact pair_zero_left ..

  · simp only [stamp, map, Axis.stamp, Bool.cond_true]
    split
    · unfold sign
      split
      · exact pair_neg_right ..
      · rfl
    · exact pair_zero_right ..

namespace Booth

variable {W₁ W₂ : C} (p : Booth s W₁) (q : Booth s W₂)

/-- Put the stamp on the first route. -/
def one (o : Bool) (b : Bin s.H) : Route s.Label o W₁ (p.bath false).U (p.bath false).V :=
  Route.stamp (p.raw false o b) b

def two (o : Bool) (b : Bin s.H) : Route s.Label (!o) W₂ (q.bath true).U (q.bath true).V :=
  q.raw true o b

def error (d a : s.Label) : q.Space true :=
  if s.mark false d = s.mark false a then s.edge d.1 a.1 (q.kernel true d a) else 0

def plan : Plan (Bin s.H) W₁ W₂ where
  D := s.Label
  b₁ := p.bath false
  b₂ := q.bath true
  r₁ := p.one
  r₂ := q.two
  err := q.error

variable {A : Type} [AddCommGroup A]
variable (T : p.Space false →+ q.Space true →+ A) (d a : s.Label)

lemma sum_maps :
    (∑ i : Bool × Bin s.H, ∑ e, T ((p.one i.1 i.2).map d e a) ((q.two i.1 i.2).map d e a)) =
      s.sync d.1 a.1 (fun o t c =>
        T (p.kernel false d a o c) (q.kernel true d a (!o) (shift o t - c))) := by
  apply Finset.sum_congr rfl
  rintro ⟨o,b⟩ _
  let f (e : s.Mark false) :=
    s.stamp d.1 a.1 o b.1 (s.pt b.2 e.1) (p.piece false o b d a e)
  let g := q.piece true o b d a
  calc
    _ = ∑ e, T (f (s.mark false e)) (g (s.mark true e)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [one, two, Route.stamp_map]
      rfl
    _ = _ := by
      rw [s.sum_label T f g]
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [f,g]
      rw [← s.stamp_sum, piece_sum, piece_sum, test_stamp]
      rfl

/-- Synchronization identity for the plan built from two single-junction templates. -/
theorem identity [Decidable (d = a)] :
    (if d = a then T (p.plain false) (q.plain true) else 0) =
      (∑ i : Bool × Bin s.H, ∑ e, T ((p.one i.1 i.2).map d e a) ((q.two i.1 i.2).map d e a))
        + T (p.plain false) (q.error d a) := by
  have h := s.telescope d.1 a.1 T _ _ (p.kernel_sub_left d a) (q.kernel_sub_right d a)
  rw [p.sum_maps, ← s.test_mark]
  change T (p.target false d a) (q.target true d a) = _
  rw [h]
  apply congrArg (_ + ·)
  unfold target error
  split
  · rfl
  · rw [test_zero_left, map_zero]

end Booth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
