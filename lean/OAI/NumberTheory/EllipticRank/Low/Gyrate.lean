module
public import OAI.NumberTheory.EllipticRank.Low.Layers
public import OAI.NumberTheory.EllipticRank.Low.Ruby

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

variable {p : b.P} {X : Band b.Q.H (core a)} {Y : Band b.Q.H (core c)}
  {x : Band b.H a} {y : Band b.H c}
variable (i : (b.ruby p).Lit X x) (j : (b.ruby p).Lit Y y)

open Classical

variable {W : X.obj.Sub} {w : x.obj.Sub} {T : b.G.R} {t : b.L.R}

theorem gate_roll (e : i.gate.Matches W w) (k : b.t.Fix T t) :
    i.gate.Matches (W.roll T) (w.roll t) := by
  replace e := i.test.mp e
  apply i.test.mpr
  refine ⟨i.has _,?_⟩
  have eq : b.glint p (W.roll T).zone =
      (b.glint p W.zone).roll T ⊔ b.glint p X.d := by
    refine Film.byFrame fun j => ?_
    rw [b.frame_glint (i.has _),Film.frame_sup,Film.frame_roll (h := b.hot),b.frame_glint e.has,
      b.frame_glint i.d.has,sup_assoc]
    split
    · subst p
      rw [sup_eq_right.mpr i.d.has.1]
      exact W.zone_roll T
    · let D := (b.amber (b.label j) a).d
      change D = D.roll T ⊔ (D ⊔ D)
      rw [sup_idem, sup_eq_right.mpr]
      intro s y h
      obtain ⟨_,g,rfl⟩ := Zone.mem_roll.mp h
      exact D.roll_mem T g
  change Screens (b.glint _ _) _
  rw [eq,Sub.zone_roll]
  exact (e.screens.roll k).sup i.d.screens

theorem gate_back (e : i.gate.Matches W w) (k : b.t.Fix T t) :
    i.gate.Matches (W.back T) (w.back t) := by
  replace e := i.test.mp e
  apply i.test.mpr
  refine ⟨i.has _,?_⟩
  have eq : b.glint p (W.back T).zone =
      b.glint p X.n ⊓ (b.glint p W.zone).back T := by
    refine Film.byFrame fun j => ?_
    rw [b.frame_glint (i.has _),Film.frame_inf_back (h := b.hot),b.frame_glint e.has,b.frame_glint i.n.has]
    split
    · rfl
    · ext
      rw [Zone.mem_rollPre]
      exact (and_iff_left_of_imp (Zone.roll_mem _ T)).symm
  change Screens (b.glint _ _) _
  rw [eq]
  exact i.n.screens.rollPre e.screens k

end Booth
