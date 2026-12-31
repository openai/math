module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Cable

/-!
# Tracking a paid slot map by its fee-forgotten ghost

For equalities of long composites we assign ghosts to each simple
factor (including restrictions and unary fee raises) then multiply.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {F G H : Fabric R (Paint K)} {k l m : Set (Paint K)} {a b c r : Paint K}

def Chirp (i : k ⊆ l) (f : F.slot k a ⟶d G.slot l b) (z : Ghost hush F G l) : Prop :=
  ∃ r, ∃ p : Op F G l r, ∃ h : a + r ≤ b,
    f = (p.map h).comp (F.res i a) ∧ z = p.whisper hush

namespace Chirp

variable {i : k ⊆ l} {f g : F.slot k a ⟶d G.slot l b} {z w : Ghost hush F G l}

theorem eq (hf : Chirp i f z) (hg : Chirp i g w) (sil : G.Silent l) (e : z = w) :
    f = g := by
  obtain ⟨_,p,h,rfl,rfl⟩ := hf
  obtain ⟨_,q,j,rfl,rfl⟩ := hg
  rw [(sil.matching e).map h j]


theorem comp {g : G.slot l b ⟶d H.slot m c} {w : Ghost hush G H m} {j : l ⊆ m}
    (hg : Chirp j g w) (hf : Chirp i f z) :
    Chirp (i.trans j) (g.comp f) (w.comp (z.cut j)) := by
  obtain ⟨_,p,h,rfl,rfl⟩ := hf
  obtain ⟨_,q,r,rfl,rfl⟩ := hg
  refine ⟨_, q.comp (p.cut j), (add_assoc ..).symm.le.trans ((add_le_add_left h _).trans r), ?_, rfl⟩
  rw [Op.comp_map _ _ h r]
  ext x
  simp only [DC.Hom.comp_f, LinearMap.comp_apply, ← Op.cut_res_apply]
  rw [show (F.res j a).f ((F.res i a).f x) = (F.res (i.trans j) a).f x from
    (F.covers_subset i).map_trans (F.covers_subset j) a x]

theorem post {g : G.slot l b ⟶d H.slot l c} {w : Ghost hush G H l}
    (hg : Chirp (Subset.refl l) g w) (hf : Chirp i f z) :
    Chirp i (g.comp f) (w.comp z) := by simpa using hg.comp hf

theorem map (p : Op F G k r) (h : a+r ≤ b) :
    Chirp (Subset.refl k) (p.map h) (p.whisper hush) := by
  refine ⟨_,p,h,?_,rfl⟩
  ext x
  exact congrArg (p.map h).f ((F.covers_subset (Subset.refl k)).map_self a x).symm

theorem diag (p : Op F G k 0) (a) :
    Chirp (Subset.refl k) (p.diag a) (p.whisper hush) :=
  map p _


theorem res (F : Fabric R (Paint K)) (i : k ⊆ l) (a) :
    Chirp i (F.res i a) (Ghost.id hush F l) := by
  refine ⟨_,Op.id _ _,(add_zero a).le,?_,rfl⟩
  ext x
  exact (F.up_self l a _).symm

theorem up (F : Fabric R (Paint K)) (k) (h : a ≤ b) :
    Chirp (Subset.refl k) (F.up k h) (Ghost.id hush F k) :=
  map (Op.id F k) ((add_zero a).le.trans h)

theorem send (p : Op F G k r) (h : a+r ≤ b) :
    Chirp (Subset.refl k) (dispatch p a b) (p.whisper hush) := by
  rw [dispatch_eq p h]; exact map ..

theorem lift (F : Fabric R (Paint K)) (k) (h : a ≤ b) :
    Chirp (Subset.refl k) (sendUp F k a b) (Ghost.id hush F k) := by
  rw [sendUp_eq _ _ h]; exact up ..

end Chirp


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
