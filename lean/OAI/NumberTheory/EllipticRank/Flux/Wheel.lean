module
public import OAI.NumberTheory.EllipticRank.Flux.Rotor
public import OAI.NumberTheory.EllipticRank.Flux.Sweep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

/-- Signed wheel. -/
@[internal] def wheelSpace (Ω I : NSA.Obj.{0}) (D : ℕˢ) : NSA.Obj.{0} := ★(Rotor Ω I D)

/-- Internal rotor. -/
abbrev Wheel (Ω I : NSA.Obj.{0}) (D : ℕˢ) := (wheelSpace Ω I D).El

namespace Wheel
variable {Ω I : NSA.Obj.{0}} {D : ℕˢ} (w : Wheel Ω I D)

@[internal] def mute (b : fixed Bool) (a : Ω) (i : I) : Prop := ★(w.mute b a i)
@[internal] def src (a : Ω) (i : I) : I := ★(w.src a i)
@[internal] def low (k : ℕˢ) (a : Ω) : Prop := ★(w.low k a)
@[internal] def mate (k : ℕˢ) (a : Ω) : Ω := ★(w.mate k a)
@[internal] def braid (g : Ω) (k : ℕˢ) (a : Ω) : Ω := ★(w.braid g k a)

theorem onto (a) (j) : ∃ i, w.src a i = j := by standardize; exact w.onto ..

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}
  [G.Small I] (V : C.Obj) (b : fixed Bool)

open Classical

/-- Signed permutation on one row. -/
def row (a : Ω) : V.pow I ⟶ₕ V.pow I :=
  Hom.pi (fun i => if w.mute b a i then -Hom.eval _ (w.src a i) else Hom.eval _ (w.src a i))

@[legal] theorem legal_row : Legal (w.row V b) := by unfold row; legal

def rowSpell (a : Ω) : Spell (w.row V b a) :=
  .pi (fun i => if h : w.mute b a i then
      ((Spell.eval _ (w.src a i)).neg).move (ite_eq_left h).symm
    else (Spell.eval _ (w.src a i)).move (ite_eq_right h).symm)

@[legal] theorem legal_rowSpell : Legal (w.rowSpell V b) := by unfold rowSpell; legal

theorem eval_row (a) (x : (V.pow I).El s) (i) :
    (w.row V b a x).eval i =
      if w.mute b a i then -x.eval (w.src a i) else x.eval (w.src a i) := by
  rw [row,Hom.eval_pi]
  split <;> simp

theorem inj_row (a) : (w.row V b a).Injective := by
  rw [Hom.injective_iff]
  intro x h
  ext j
  obtain ⟨i,rfl⟩ := w.onto a j
  have e := w.eval_row V b a x i
  rw [h] at e
  split at e <;> simpa using e.symm

theorem start_row (g a) :
    w.row V b (w.braid g 0 a) = (w.row V b g).comp (w.row V b a) := by
  ext x i
  have n : ¬w.mute b (w.braid g 0 a) i ↔ (w.mute b g i ↔ w.mute b a (w.src g i)) := by
    standardize; exact w.mute_start ..
  have e : w.src (w.braid g 0 a) i = w.src a (w.src g i) := by
    standardize; exact w.src_start ..
  rw [Hom.comp_apply,eval_row,e,eval_row,eval_row]
  split_ifs <;> simp_all

variable (Z : C.Obj)

/-- Symmetry acting on both rows (not on the bin). -/
def swing (a : Ω) :
    (V.pow I ×ₕ (V.pow I ×ₕ Z)) ⟶ₕ (V.pow I ×ₕ (V.pow I ×ₕ Z)) :=
  (w.row V (std false) a).prod ((w.row V (std true) a).prod (Hom.id Z))

@[legal] theorem legal_swing : Legal (w.swing V Z) := by unfold swing; legal

def swingSpell (a) : Spell (w.swing V Z a) :=
  ((w.rowSpell _ _ _).comp (.fst ..)).pair <|
    (((w.rowSpell _ _ _).comp (.fst ..)).pair ((Spell.id _).comp (.snd ..))).comp (.snd ..)

@[legal] theorem legal_swingSpell : Legal (w.swingSpell V Z) := by unfold swingSpell; legal

theorem inj_swing (a) : (w.swing V Z a).Injective := by
  intro s x y h
  simp [swing,HX.Obj.El.ext_iff,(w.inj_row V _ a).eq_iff] at h
  simpa only [HX.Obj.El.ext_iff]

theorem start_swing (g a) :
    w.swing V Z (w.braid g 0 a) = (w.swing V Z g).comp (w.swing V Z a) := by
  apply Hom.ext
  intro x
  simp [swing,start_row]

theorem row_woven (a) (U : V.Sub) :
    U.pow I ≤ (w.row V b a).preimage (U.pow I) := by
  rw [HX.Obj.Sub.le_iff]
  intro x hx
  rw [HX.Obj.Sub.mem_pi] at hx
  rw [Hom.mem_preimage,HX.Obj.Sub.mem_pi]
  intro i
  rw [eval_row]
  split <;> simp [hx]

theorem fixed_swing (U S : V.Sub) (T : Z.Sub) (a) :
    (w.swing V Z a).image ((U.pow I).prod ((S.pow I).prod T)) =
      (U.pow I).prod ((S.pow I).prod T) := by
  apply HX.Obj.Sub.eq_of_le_of_dim_ge _ ((w.inj_swing V Z a).dim_image _).ge
  rw [Hom.image_le]
  intro s x hx
  simp [swing] at hx ⊢
  exact ⟨Hom.mem_preimage.mp (w.row_woven V _ a U hx.1),
    Hom.mem_preimage.mp (w.row_woven V _ a S hx.2.1),hx.2.2⟩

end Wheel

/-- From rotor gadget to sweep on tray. -/
def Wheel.sweep {m : Mill z} {I : NSA.Obj.{0}} [z.G.Small I] {D : ℕˢ}
    (w : Wheel z.Ω I D) (V Z : m.C.Obj)
    (small : z.G.Mod D) (short : (D : ℝˢ) ≼ z.A) :
    Sweep (V.pow I ×ₕ (V.pow I ×ₕ Z)) where
  D := D
  small := small
  short := short
  s := w.swing V Z
  spell := w.swingSpell V Z
  inj := w.inj_swing V Z
  low := w.low
  mate := w.mate
  braid := w.braid
  start := w.start_swing V Z
  mate_low := by standardize; exact w.mate_low
  inv := by standardize; exact w.inv
  done := by standardize; exact w.done
  shift := by standardize; exact w.shift
  flips := by standardize; exact w.flips
  low_next := by standardize; exact w.low_next
  legal_s := by legal
  legal_spell := by legal
  legal_low := by legal
  legal_mate := by legal
  legal_braid := by legal
