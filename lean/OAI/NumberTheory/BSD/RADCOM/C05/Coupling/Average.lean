module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Window
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.RackError
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Whisker
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Averaging cells across a finite window

Here we construct the system for a single window. In this file:
coherence for the wall part.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

theorem Rack.Moves.compare {C : Sheet} {ι : Type} {F : Finset ι}
    {s t u : Rack C F} {i j k} {f g h r}
    (a : s.Moves t i j f h) (b : s.Moves u i k g r) (e : h = r)
    (ht : t = u) (hj : j = k) :
    s.Match i f g := by
  subst u k; exact a.matchOf b e

namespace PairData

variable {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]

/-- Data ready to take one average. -/
structure Packet (a : PairData) (T : Tower) (Y : TensorWalls C) where
  w : a.Window
  V : HMat ℕ → Padded T C
  cells : a.Cells V Y w.scale
  tail : Padded.Trailing Y a.pad WallDom.rat

namespace Packet

variable {a : PairData} {T : Tower} {Y : TensorWalls C} (b : a.Packet T Y)

def rack (s : Finset ℕ) (A : HMat ℕ) : Rack C b.w.F :=
  .sample b.w.F fun I => (b.V I).X s A

def avg : Padded T C where
  wall s := {
    X A := (b.rack s A).total
    d p A := (b.rack s A).direct (b.rack s (A + p.wt)) fun I => (b.V I).d s p A
  }
  mul s t A B :=
    ((b.rack s A).tensor (Y.X t B)).direct (b.rack (s ∪ t) (A+B)) fun I => (b.V I).mul s t A B
  mark s H A x :=
    (b.rack s A).shift (b.rack s (A+H)) (· + H) fun I => (b.V I).mark s H A x

variable {s t : Finset ℕ} {A B I : HMat ℕ}

theorem d (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    {p : Wall ℤ} (hp : (a.finalDom s).Step p) :
    (b.rack s A).Moves (b.rack s (A+p.wt)) I I (b.avg.d s p A) ((b.V I).d s p A) := by
  simp only [TensorWalls.d, avg]
  exact Rack.moves_direct _ _ b.w.valid (fun _ j => (b.cells.wall j hs).on v hp) i

theorem mul (i : a.grade I) (hs : s ⊆ a.pad) (ht : t ⊆ a.pad) (e : Disjoint s t)
    (v : (a.finalDom s).Valid A) (w : (WallDom.rat t).Valid B) :
    ((b.rack s A).tensor (Y.X t B)).Moves (b.rack (s ∪ t) (A+B)) I I
      (b.avg.mul s t A B) ((b.V I).mul s t A B) := by
  simp only [avg]
  exact Rack.moves_direct _ _ b.w.valid (fun _ j => (b.cells.action j).on hs ht e v w) i

theorem wall (hs : s ⊆ a.pad) : (b.avg.wall s).Laws (a.finalDom s) where
  on v p := (b.d (a.frame.markClosed s).zero hs v p).total
  zero {A q} v p z := Rack.test (b.rack s A) b.w.ne fun I hI =>
    let i := b.w.valid I hI
    (b.d i hs v p).compare (.id ..) ((b.cells.wall i hs).zero v p z)
      (by rw [Wall.wt, z, zero_smul, add_zero]) rfl
  add {A _ _} v p q e := Rack.test (b.rack s A) b.w.ne fun I hI =>
    let i := b.w.valid I hI
    (b.d i hs v ((a.frame.base.closed s).step_add p q)).compare
      ((b.d i hs (a.frame.base.step v p) q).comp (b.d i hs v p))
      ((b.cells.wall i hs).add v p q e)
      (by rw [e.wt_add, add_assoc]) rfl
  comm {A _ _} v p q := Rack.test (b.rack s A) b.w.ne fun I hI =>
    let i := b.w.valid I hI
    ((b.d i hs (a.frame.base.step v p) q).comp (b.d i hs v p)).compare
      ((b.d i hs (a.frame.base.step v q) p).comp (b.d i hs v q))
      ((b.cells.wall i hs).comm v p q)
      (by rw [add_right_comm]) rfl

theorem action : b.avg.toTensorWalls.RightAction a.pad a.finalDom WallDom.rat Y where
  on hs ht e v w := (b.mul (a.frame.markClosed ∅).zero hs ht e v w).total
  iso hs ht e v w := by
    simp only [avg]
    exact Rack.direct_iso _ _
      (fun _ h => (b.cells.action (b.w.valid _ h)).on hs ht e v w)
      (fun _ h => (b.cells.action (b.w.valid _ h)).iso hs ht e v w)
  mul_unit {s A} hs v := by
    refine Rack.test (b.rack s A) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have m := b.mul i hs (Finset.empty_subset _) (by simp) v a.frame.pad.zero
    rw [b.tail.unit, Rack.tensor_one] at m
    exact m.compare (.id ..) ((b.cells.action i).mul_unit hs v) (by simp) rfl
  assoc {s t u A B H} hs ht hu st su tu v w z := by
    refine Rack.test (((b.rack s A).tensor (Y.X t B)).tensor (Y.X u H)) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have l := (b.mul i (Finset.union_subset hs ht) hu (Finset.disjoint_union_left.mpr ⟨su,tu⟩)
      (a.frame.add_union v w) z).comp ((b.mul i hs ht st v w).tensor_id _)
    have r := (b.mul i hs (Finset.union_subset ht hu) (Finset.disjoint_union_right.mpr ⟨st,su⟩)
      v (a.frame.pad.add_union w z)).comp
        ((Rack.Moves.id ..).tensor (b.tail.mul ht hu tu w z))
    rw [← Rack.tensor_assoc] at r
    exact l.compare r ((b.cells.action i).assoc hs ht hu st su tu v w z)
      (by rw [Finset.union_assoc, add_assoc]) rfl
  d_left {s t A B _} hs ht e v w p := by
    refine Rack.test ((b.rack s A).tensor (Y.X t B)) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have l := (b.mul i hs ht e (a.frame.base.step v p) w).comp ((b.d i hs v p).tensor_id _)
    have r := (b.d i (Finset.union_subset hs ht) (a.frame.add_union v w)
      (a.frame.step_left p)).comp (b.mul i hs ht e v w)
    exact l.compare r ((b.cells.action i).d_left hs ht e v w p) (by rw [add_right_comm]) rfl
  d_right {s t A B _} hs ht e v w p := by
    refine Rack.test ((b.rack s A).tensor (Y.X t B)) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have l := (b.mul i hs ht e v (a.frame.pad.step w p)).comp
      ((Rack.Moves.id ..).tensor (b.tail.d ht w p))
    have r := (b.d i (Finset.union_subset hs ht) (a.frame.add_union v w)
      (a.frame.step_right p)).comp (b.mul i hs ht e v w)
    exact l.compare r ((b.cells.action i).d_right hs ht e v w p) (by rw [add_assoc]) rfl

theorem piece_len (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    ∀ I ∈ b.w.F, ((b.rack s A).X I).rk = b.w.scale * a.volume s A :=
  fun _ h => b.cells.len (b.w.valid _ h) hs v

theorem len (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    (b.avg.X s A).rk = a.volume s A := by
  have ne : (b.w.F.card : ℝ) ≠ 0 := by exact_mod_cast b.w.ne.card_pos.ne'
  simp only [TensorWalls.X, avg]
  rw [(b.rack s A).length (b.piece_len hs v), Window.scale, mul_inv_cancel_left₀ ne]

open OAI.NumberTheory.HeckeWeil.AR

theorem cover [C.Ranked] (hs : s ⊆ a.pad) : (b.avg.wall s).Cover (a.finalDom s) := by
  intro A p q v hp hq e n
  have pos : a.volume s A ≠ 0 := by rw [← b.len hs v, Ne, Ob.rk_eq_zero]; exact n
  have vp := a.frame.base.step v hp
  have vq := a.frame.base.step v hq
  apply le_antisymm
  · have l := (b.wall hs).on vp hq
    have r := (b.wall hs).on vq hp
    rw [add_right_comm] at r
    exact sup_le (l.tgt ▸ Arr.im_le_full _) (r.tgt ▸ Arr.im_le_full _)
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg _ _)
  refine ((b.rack s _).bound (b.piece_len hs (a.frame.base.step vp hq)) (fun _ => False)
    (fun I h _ => ?_)).trans (by simp)
  have i := b.w.valid _ h
  have r := b.d i hs vq hp
  rw [add_right_comm] at r
  exact (b.d i hs vp hq).cover r (b.cells.cover i hs v hp hq e pos)

end Packet
end PairData
end OAI.NumberTheory.BSD.RADCOM.C05
