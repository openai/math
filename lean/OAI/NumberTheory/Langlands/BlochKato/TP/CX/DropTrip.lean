module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathDrop

/-!
# Catalytic paths

This file handles one principal part at a time, including propagation
in a triangle. Joint paths are treated later.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

section
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

namespace Path
variable {X Y Z W : Node R D} {ι : Type}
  {p : Path X Y} {q : Path Y Z} {r : Path X W} {s : Path W Z}

theorem pow_pair (h : p ≫ₛ q = r ≫ₛ s) (ι : Type) :
    p.pow ι ≫ₛ q.pow ι = r.pow ι ≫ₛ s.pow ι := by
  rw [← seq_pow, h, seq_pow]

theorem square_join {V U : Node R D} {u : Path V X} {v : Path V U} {t : Path U W}
    (f : p ≫ₛ q = r ≫ₛ s) (g : u ≫ₛ r = v ≫ₛ t) :
    (u ≫ₛ p) ≫ₛ q = v ≫ₛ (t ≫ₛ s) := by rw [Path.seq_assoc, f, postSeq₂_eq _ g]

end Path

variable {F G : Fabric R D} {K L M : Set D} {a b c r : D} {ι κ : Type}

open Fabric.Op in
theorem Path.mat_drop [Fintype ι] (s : F.Pierce K L a) (t : G.Pierce K L a)
    (o : Matrix κ ι (F.Op G K r)) (i) :
    mat (mcut o s.sub) i ≫ₛ (drop G K L a i).pow κ =
    (drop F K L a i).pow ι ≫ₛ mat o (i+1) := by
  apply ((table_mat ..).left _).eq ((table_mat ..).right _) (by simp [add_comm])
  exact fun _ _ => op_drop s t _ i

open Fabric.Op in
theorem Path.push_mat_thick [Fintype ι] (s : F.Div K L M a b)
    (o : Matrix κ ι (F.Op F (insert (b+b) K) r)) (i) :
    (push F K L M a b i).pow ι ≫ₛ mat (mrestrict o s.doubleM) i =
    mat (mrestrict o s.doubleL) i ≫ₛ (push F K L M a b i).pow κ := by
  apply ((table_mat ..).right _).eq ((table_mat ..).left _) (by simp [add_comm])
  exact fun _ _ => push_op_thick s _ i

end

namespace Trip

variable {I : ℕ → Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R] {J D ι : Type} {F : Fabric R (HD I G)}
variable {can : Admit I G} {K K' L L' M M' : Set (HD I G)}
variable {x y z : ℕ} {a : Trip I G x y} {e : HD I G}

theorem atom_drop (w : Roll F MonoT) (s : F.Pierce K L e) (h : a.Board F K) (i : ℤ) :
    a.atom w L i ≫ₛ drop F K L e i = drop F K L e i ≫ₛ a.atom w K (i+1) := by
  rw [atom, ← a.restrict_bar w h (F.covers_subset s.sub)]
  exact op_drop s s _ _

theorem ride_drop [Fintype J] (r : Roll F J) (s : F.Pierce K L e) (h : a.Board F K) (i : ℤ) :
    a.ride r L i ≫ₛ (drop F K L e i).pow J =
    (drop F K L e i).pow J ≫ₛ a.ride r K (i+1) := by
  rw [ride, ← a.mrestrict_arr r h (F.covers_subset s.sub)]
  exact mat_drop s s _ _

theorem push_atom (w : Roll F MonoT) {d} (s : F.Div K L M d e) (h : a.Board F K) (i) :
    push F K L M d e i ≫ₛ a.atom w M i =
    a.atom w L i ≫ₛ push F K L M d e i := by
  unfold atom
  rw [← a.restrict_bar w h (F.covers_subset s.pb.sub),
    ← a.restrict_bar w h (F.covers_subset s.pa.sub)]
  exact push_op s s _ _

/-- Augment the cut set by one seam. -/
abbrev add (a : Trip I G x y) (K : Set (HD I G)) := insert a.flag K

theorem sub (a : Trip I G x y) (K : Set (HD I G)) : K ⊆ a.add K :=
  Set.subset_insert _ _

theorem add_mono (a : Trip I G x y) (h : K ⊆ K') : a.add K ⊆ a.add K' :=
  Set.insert_subset_insert h

theorem added (a : Trip I G x y) (F : Fabric R (HD I G)) (K) :
    a.Board F (a.add K) := board_of_mem (Set.mem_insert ..)

abbrev Clear (a : Trip I G x y) (F : Fabric R (HD I G)) (K) :=
  F.Pierce K (a.add K) a.flag

variable [Fintype ι]

def pop (a : Trip I G x y) (r : Roll F (D × ι)) (K) (i) :=
  a.give r (a.add K) i ≫ₛ (drop F K (a.add K) a.flag i).pow _

def dose (a : Trip I G x y) (w : Roll F MonoT) (K) (i) :=
  a.atom w (a.add K) i ≫ₛ drop F K (a.add K) a.flag i

@[simp] theorem pop_fee (a : Trip I G x y) (r : Roll F (D × ι)) (K) (i) :
    (a.pop r K i).fee = a.fee - a.flag := by simp [pop, sub_eq_add_neg]

@[simp] theorem dose_fee (a : Trip I G x y) (w : Roll F MonoT) (K) (i) :
    (a.dose w K i).fee = a.fee - a.flag := by simp [dose, sub_eq_add_neg]

theorem pop_cut (r : Roll F (D × ι)) (s : a.Clear F K) (t : a.Clear F L) (h : K ⊆ L) (i) :
    a.pop r K i ≫ₛ (cut F h (i+1)).pow _ =
    (cut F (a.add_mono h) i).pow ι ≫ₛ a.pop r L i :=
  square_join (pow_pair (cut_drop s t h (a.add_mono h) i).symm _)
    (a.cut_give r (a.added F K) (a.add_mono h) i).symm

theorem dose_cut (w : Roll F MonoT) (s : a.Clear F K) (t : a.Clear F L) (h : K ⊆ L) (i) :
    a.dose w K i ≫ₛ cut F h (i+1) =
    cut F (a.add_mono h) i ≫ₛ a.dose w L i :=
  square_join (cut_drop s t h (a.add_mono h) i).symm
    (a.cut_atom w (a.added F K) (a.add_mono h) i).symm

variable {r : Roll F (D × ι)} {w : Roll F MonoT}

theorem pop_op (o : F.Op F K e) (s : a.Clear F K) (c : a.Hush r (o.cut (a.sub K))) (i) :
    a.pop r K i ≫ₛ (op o (i+1)).pow _ =
    (op (o.cut (a.sub K)) i).pow ι ≫ₛ a.pop r K i :=
  square_join (pow_pair (op_drop s s o i).symm _) (c.give i)

theorem dose_op (o : F.Op F K e) (s : a.Clear F K) (c : a.Hush w (o.cut (a.sub K))) (i) :
    a.dose w K i ≫ₛ op o (i+1) =
    op (o.cut (a.sub K)) i ≫ₛ a.dose w K i :=
  square_join (op_drop s s o i).symm (c.atom i)

variable {x' y' : ℕ}

theorem pop_atom {b : Trip I G x' y'}
    (comm : r.Pass w can) (ca : a.Ok can) (cb : b.Ok can) (ne : a.pair ≠ b.pair)
    (s : a.Clear F K) (h : b.Board F K) (i) :
    a.pop r K i ≫ₛ (b.atom w K (i+1)).pow _ =
    (b.atom w (a.add K) i).pow ι ≫ₛ a.pop r K i :=
  square_join (pow_pair (atom_drop w s h i).symm _)
    ((pass comm ne ca cb (a.added F K) (h.trans (F.covers_subset (a.sub K)))).give i)

structure Thick (a : Trip I G x y) (can : Admit I G) : Prop where
  nonneg : 0 ≤ a.line
  ok : a.Ok can
  double : a.double.Ok can

theorem double_board (a : Trip I G x y) (F : Fabric R (HD I G)) (K) :
    a.double.Board F (insert (a.flag + a.flag) K) := by
  rw [← double_flag]
  exact a.double.added F K

abbrev slide (F : Fabric R (HD I G)) (K) (a : Trip I G x y) (b : Trip I G x' y') (i) :=
  push F K (a.add K) (b.add K) a.flag b.flag i

abbrev Slides (F : Fabric R (HD I G)) (K) (a : Trip I G x y) (b : Trip I G x' y') :=
  F.Div K (a.add K) (b.add K) a.flag b.flag

theorem new_board {b : Trip I G x' y'} (s : Slides F K a b) :
    b.Board F (a.add K) :=
  .singleton s.guard

private theorem slide_dose {b : Trip I G x' y'}
    (g : w.Glides can) (cb : b.Thick can) (s : Slides F K a b) (i) :
    slide F K a b i ≫ₛ b.dose w K i =
    b.atom w (a.add K) i ≫ₛ drop F K (a.add K) a.flag i := by
  have sq := push_op_thick s (b.double.bar w _) i
  rw [restrict_bar _ _ (b.double_board F K), restrict_bar _ _ (b.double_board F K),
    bar_double g cb.ok cb.double cb.nonneg (b.added F K),
    bar_double g cb.ok cb.double cb.nonneg (new_board s)] at sq
  rw [slide, dose, atom, atom, postSeq₂_eq _ sq, push_drop s]

private theorem slide_pop [Fintype D] [DecidableEq D] [DecidableEq ι] {b : Trip I G x' y'}
    (g : r.Glides can) (cb : b.Thick can) (s : Slides F K a b) (i) :
    (slide F K a b i).pow ι ≫ₛ b.pop r K i =
    b.give r (a.add K) i ≫ₛ (drop F K (a.add K) a.flag i).pow _ := by
  have sq := push_mat_thick s (b.double.raw r _) i
  rw [mrestrict_raw _ _ (b.double_board F K), mrestrict_raw _ _ (b.double_board F K),
    raw_double g cb.ok cb.double cb.nonneg (b.added F K),
    raw_double g cb.ok cb.double cb.nonneg (new_board s)] at sq
  rw [slide, pop, give, give, postSeq₂_eq _ sq, ← seq_pow, push_drop s]

/-- Slot mutation for an inverse-twisting step. Note triangle
traversal order is reversed. -/
theorem dose_mutate {f : Trip I G y z} {b : Trip I G x z}
    (g : w.Glides can) (pass : w.Pass w can) (ne : a.pair ≠ f.pair)
    (tri : w.Triangle can x y z a.line f.line b.line)
    (ca : a.Ok can) (cf : f.Ok can) (cb : b.Thick can)
    (le : b.fee ≤ f.fee + a.fee)
    (s : Slides F K a b) (h : f.Board F K) (i) :
    slide F K a b i ≫ₛ b.dose w K i ≤ a.dose w K i ≫ₛ f.atom w K (i+1) := by
  rw [slide_dose g cb s, dose, Path.seq_assoc, ← atom_drop w s.pa h, ← Path.seq_assoc]
  apply postSeq
  have j := a.added F K
  have k := h.trans (F.covers_subset s.pa.sub)
  exact (atom_triangle tri ca cf cb.ok j k le i).trans
    ((Trip.pass pass ne ca cf j k).atom i).ge

/-- Slot mutation for a catalytic step. -/
theorem pop_mutate [Fintype D] [DecidableEq D] [DecidableEq ι]
    {f : Trip I G z x} {b : Trip I G z y}
    (g : r.Glides can) (tri : r.Triangle can z x y f.line a.line b.line)
    (ca : a.Ok can) (cf : f.Ok can) (cb : b.Thick can)
    (le : b.fee ≤ a.fee + f.fee)
    (s : Slides F K a b) (h : f.Board F K) (i) :
    (slide F K a b i).pow ι ≫ₛ b.pop r K i ≤
    a.pop r K i ≫ₛ f.ride (r.right D) K (i+1) := by
  rw [slide_pop g cb s, pop, Path.seq_assoc, ← ride_drop _ s.pa h, ← Path.seq_assoc]
  apply postSeq
  exact give_triangle tri cf ca cb.ok
    (h.trans (F.covers_subset s.pa.sub)) (a.added F K) le i

theorem dose_push (w : Roll F MonoT) {d}
    (s : F.Div K L M d e)
    (t : F.Div (a.add K) (a.add L) (a.add M) d e)
    (l : a.Clear F L) (m : a.Clear F M) (i) :
    a.dose w L i ≫ₛ push F K L M d e (i+1) =
    push F (a.add K) (a.add L) (a.add M) d e i ≫ₛ a.dose w M i :=
  square_join (push_drop_cross s t l m (a.sub K) i).symm
    (push_atom w t (a.added F K) i).symm

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
