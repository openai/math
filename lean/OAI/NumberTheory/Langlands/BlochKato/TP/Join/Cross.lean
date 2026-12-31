module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridPlays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Due
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Binary product grid and actors
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Script Grid
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  {P Q : Type} [Lattice P] [Lattice Q] [Nonempty P] [Nonempty Q]
  (w : Grid C P) (v : Grid C Q)

@[expose, instance_reducible] def cross : Grid C (P × Q) where
  obj p := w.obj p.1 ⊗ₒ v.obj p.2
  inc h := w.inc h.1 ⊗ₐ v.inc h.2
  monic _ := by exact (w.monic _).tensor (v.monic _)
  trans _ _ := by rw [tMap_seq_tMap, Grid.trans, Grid.trans]

theorem cross_range {p q : P × Q} (h : p ≤ q) :
    ((cross w v).inc h).range = (w.inc h.1).range.tensor (v.inc h.2).range :=
  Mor.range_tensor ..

theorem cross_meet (hw : w.Meet) (hv : v.Meet) : (cross w v).Meet := by
  rw [meet_iff]
  intro p q r hp hq
  rw [cross_range, cross_range, ← tensor_inf, hw.range_inf, hv.range_inf, cross_range]

theorem cross_len (p) :
    len C ((cross w v).obj p) = len C (w.obj p.1) * len C (v.obj p.2) :=
  len_tObj ..

private def leftScore : Score w.Actor (cross w v) where
  edge a p q f := ∃ h : p.2 ≤ q.2,
    ∃ i : Mor (w.obj p.1) (w.obj q.1), a.Plays i ∧ f = i ⊗ₐ v.inc h
  total a p := by
    obtain ⟨q,h⟩ := a.exists_sends p.1
    exact ⟨(q,p.2), _, le_rfl, _, h.plays,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    rw [h.unique k]
  inc h := ⟨h.2,_,.inc h.1,rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨d,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨d,_,h.add k,(add_tMap ..).symm⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨d,_,h,rfl⟩ ⟨e,_,k,rfl⟩
    exact ⟨e.trans d,_,h.mul k,by rw [tMap_seq_tMap,Grid.trans]⟩

private def rightScore : Score v.Actor (cross w v) where
  edge a p q f := ∃ h : p.1 ≤ q.1,
    ∃ i : Mor (v.obj p.2) (v.obj q.2), a.Plays i ∧ f = w.inc h ⊗ₐ i
  total a p := by
    obtain ⟨q,h⟩ := a.exists_sends p.2
    exact ⟨(p.1,q), _, le_rfl, _, h.plays,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    rw [h.unique k]
  inc h := ⟨h.1,_,.inc h.2,rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨d,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨d,_,h.add k,(tMap_add ..).symm⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨d,_,h,rfl⟩ ⟨e,_,k,rfl⟩
    exact ⟨e.trans d,_,h.mul k,by rw [tMap_seq_tMap,Grid.trans]⟩

def crossL : w.Actor →+* (cross w v).Actor := (leftScore w v).play
def crossR : v.Actor →+* (cross w v).Actor := (rightScore w v).play

theorem crossL_plays {a : w.Actor} {p p' : P} {i : Mor (w.obj p) (w.obj p')}
    (h : a.Plays i) (q : Q) :
    (crossL w v a).Plays (p := (p,q)) (q := (p',q)) (i ▷ₐ _) :=
  (leftScore w v).plays ⟨le_rfl,_,h,by rw [Grid.inc_self]⟩

theorem crossR_plays {a : v.Actor} {q q' : Q} {i : Mor (v.obj q) (v.obj q')}
    (h : a.Plays i) (p : P) :
    (crossR w v a).Plays (p := (p,q)) (q := (p,q')) (_ ◁ₐ i) :=
  (rightScore w v).plays ⟨le_rfl,_,h,by rw [Grid.inc_self]⟩

theorem crossL_sends {a : w.Actor} {p p' : P} (h : a.Sends p p') (q : Q) :
    (crossL w v a).Sends (p,q) (p',q) :=
  (crossL_plays w v h.plays q).sends

theorem crossR_sends {a : v.Actor} {q q' : Q} (h : a.Sends q q') (p : P) :
    (crossR w v a).Sends (p,q) (p,q') :=
  (crossR_plays w v h.plays p).sends

theorem cross_commute (a b) : Commute (crossL w v a) (crossR w v b) := by
  apply Actor.ext_plays
  rintro ⟨p,q⟩
  obtain ⟨p',h⟩ := a.exists_sends p
  obtain ⟨q',k⟩ := b.exists_sends q
  have l := (crossL_plays w v h.plays q').mul (crossR_plays w v k.plays p)
  have r := (crossR_plays w v k.plays p').mul (crossL_plays w v h.plays q)
  rw [wl_seq_wr] at l
  rw [wr_seq_wl] at r
  exact ⟨_,_,l,r⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
