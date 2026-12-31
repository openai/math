module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Contest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Paired
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Roll active raw arrows together across a session
-/

open Filter
open scoped Ac Topology

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  {S : Store.{0}} {W : Stock A S} {w : W.F.Scales 1}
  {I : Type} {D : UFrame I} [Serre.Available.{0}]

abbrev Stack {I : Type} (D : UFrame I) (A : Ac.{0}) [Abel A] [Measured A] :=
  D.ranked fun _ => A

namespace Session

variable (s : Session D W w) (X Y Z : (Stack D A).cat)

def roll (f : ∀ i, W.arr (X.rep i) (Y.rep i)) : s.stock.arr X Y :=
  (Stack D W.C).map (s.stock.F X) (s.stock.F Y) f

theorem congr {f g : ∀ i, W.arr (X.rep i) (Y.rep i)} (h : ∀ i, f i = g i) :
    s.roll X Y f = s.roll X Y g := congrArg _ (funext h)

theorem roll_surj : Function.Surjective (s.roll X Y) :=
  s.map_surjective (s.stock.F X) (s.stock.F Y)

theorem roll_id : s.roll X X (fun _ => aid _) = aid _ :=
  (Stack D W.C).map_aid _

theorem roll_seq (f : ∀ i, W.arr (X.rep i) (Y.rep i))
    (g : ∀ i, W.arr (Y.rep i) (Z.rep i)) :
    s.roll X Z (fun i => f i ≫ₐ g i) = s.roll X Y f ≫ₐ s.roll Y Z g :=
  (Stack D W.C).map_seq (s.stock.F X) (s.stock.F Y) (s.stock.F Z) f g

variable (f g : ∀ i, W.arr (X.rep i) (Y.rep i))

theorem roll_add : s.roll X Y (fun i => f i + g i) = s.roll X Y f + s.roll X Y g :=
  (Stack D W.C).map_add (s.stock.F X) (s.stock.F Y) f g

theorem roll_sub : s.roll X Y (fun i => f i - g i) = s.roll X Y f - s.roll X Y g :=
  (Stack D W.C).map_sub (s.stock.F X) (s.stock.F Y) f g

theorem roll_zero : s.roll X Y (fun _ => 0) = 0 :=
  (Stack D W.C).map_zero (s.stock.F X) (s.stock.F Y)

theorem roll_sum {J : Type*} (a : Finset J) (x : J → ∀ i, W.arr (X.rep i) (Y.rep i)) :
    s.roll X Y (fun i => ∑ j ∈ a, x j i) = ∑ j ∈ a, s.roll X Y (x j) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [roll_zero]
  | @insert j a hj ih => simp only [Finset.sum_insert hj,roll_add,ih]

theorem roll_rank :
    Tendsto (fun i => (len W.C).rk (f i)) D.f (𝓝 ((len _).rk (s.roll X Y f))) :=
  (D.ranked_transfers _).rk (s.stock.F X) (s.stock.F Y) f

theorem roll_eq_iff :
    s.roll X Y f = s.roll X Y g ↔ Tendsto (fun i => (len W.C).rk (f i - g i)) D.f (𝓝 0) := by
  rw [← sub_eq_zero, ← (len_faithful _).rk_eq_zero, ← roll_sub]
  have hr := s.roll_rank X Y (fun i => f i - g i)
  exact ⟨fun h => h ▸ hr, fun h => tendsto_nhds_unique hr h⟩

theorem raw (x : ∀ i, Mor (X.rep i) (Y.rep i)) :
    s.stock.F.map ((Stack D A).map X Y x) = s.roll X Y (fun i => W.F.map (x i)) :=
  s.map X Y x

theorem wr :
    s.stock.A.wr (s.roll X Y f) Z =
      s.roll _ _ (fun i => W.A.wr (f i) (Z.rep i)) :=
  s.wr_map X Y Z f

theorem move (m : I → S.Move) :
    s.stock.stored.move (D.cls m) (s.roll X Y f) =
      s.roll X Y (fun i => W.stored.move (m i) (f i)) :=
  s.move_map m X Y f

theorem rank_eq : s.stock.rank X = len _ X := by
  rw [← s.stock.len_eq]
  exact s.scales.len_eq X

theorem entry_roll (x : I → Shelf W) :
    entry s x = s.roll (tUnit _) (tUnit _) x := rfl

theorem action_entry (x : I → Shelf W) :
    action s.stock (entry s x) X =
      s.roll X X (fun i => action W (x i) (X.rep i)) := by
  rw [action, entry_roll, wr,
    ← (Stack D A).map_tLUnit_hom, ← (Stack D A).map_tLUnit_inv,
    raw,raw, ← roll_seq, ← roll_seq]
  rfl

theorem line_entry {Λ : Type} (x : Λ → I → Shelf W) (p : List Λ) :
    line s.stock (fun l => entry s (x l)) X p =
      s.roll X X (fun i => line W (fun l => x l i) (X.rep i) p) := by
  induction p with
  | nil => simp only [line_nil]; exact (s.roll_id X).symm
  | cons l p ih =>
    rw [line_cons,action_entry,ih, ← roll_seq]
    simp only [line_cons]

end Session
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
