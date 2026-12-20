module
public import OAI.NumberTheory.EllipticRank.SAM.Strum
public import OAI.NumberTheory.EllipticRank.SAM.Twist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Hom Keys
variable {X Z : C.Obj} {I D : NSA.Obj.{0}} {c : Clock G}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

namespace Beat

variable {u : Beat c X} {v : Beat c Z} {f : X ⟶ₕ Z}

theorem stable_top (u : Beat c X) : u.Stable ⊤ := fun _ => le_top

theorem Stable.inf {U W} (a : u.Stable U) (b : u.Stable W) : u.Stable (U ⊓ W) :=
  fun t => le_inf ((image_mono _ inf_le_left).trans (a t))
    ((image_mono _ inf_le_right).trans (b t))

theorem Stable.preimage {W} (b : v.Stable W) (l : u.Locks v f) :
    u.Stable (f.preimage W) := by
  intro t
  rw [←image_le,←image_comp,l,image_comp]
  exact (image_mono _ (image_le.mpr le_rfl)).trans (b t)

theorem Locks.ker (l : u.Locks v f) : u.Stable f.ker :=
  Stable.preimage (W:=⊥) (fun _ => by simp) l

theorem Locks.comp {b : Beat c V} {g : Z ⟶ₕ V} (j : v.Locks b g) (l : u.Locks v f) :
    u.Locks b (g.comp f) := by
  intro; rw [Hom.comp_assoc,l,←Hom.comp_assoc,j,Hom.comp_assoc]

variable (u)

/-- Diagonal beat on a stage. -/
def pack (k : ℕˢ) [G.Small (HFin k)] : Beat c (Stage X k) where
  w a := block fun _ => u.w a
  legal_w := by legal

  zero := by ext; simp (disch := licit) [u.zero]
  add _ _ := by ext; simp (disch := licit) [u.add]
  period _ := by ext; simp (disch := licit) [u.period]
  half := by ext; simp (disch := licit) [u.half]
  two_ker := by
    rw [show Hom.id (Stage X k) + Hom.id _ = block (fun _ => Hom.id X + Hom.id X) by
      ext; simp (disch := licit), ker_block]
    simp [u.two_ker]

theorem eval_lock (j : HFin k) : (u.pack k).Locks u (eval _ j) := by
  intro; ext
  simp (disch := licit) [pack]

theorem key_lock (j : HFin k) : u.Locks (u.pack k) (key X j) := by
  classical
  intro; ext; simp (disch := licit) [key,pack,eval_single]

theorem stable_board (p) : (u.pack k).Stable ((board X).atSet p) := by
  intro
  simp only [pack,board]
  rw [image_block_pi]
  exact Sub.pi_mono (fun i => by split <;> simp)

theorem stable_left (i) : (u.pack k).Stable (left X i) := u.stable_board _

variable {u}

theorem strum_oak {F} (oak : (u.pack k).Oak F) : (u.pack k).Oak (strum c F) := by
  refine ⟨(axis c X).within oak.within, fun a => ((oak.via a).plus ?_).plus ?_⟩
  · intro t
    obtain ⟨p,e,-⟩ := (pitch c X (k:=k)).cut t
    rw [e]; exact u.stable_board p a
  · intro t
    obtain ⟨p,e,-⟩ := (bass c X (k:=k)).cut t
    rw [e]; exact u.stable_board p a

end Beat

theorem chord_ext {f g : Stage X k ⟶ₕ Stage Z m}
    (eq : ∀ i j, (eval _ i).comp (f.comp (key X j)) = (eval _ i).comp (g.comp (key X j))) :
    f = g :=
  pi_left_ext fun j => pi_ext fun i => eq i j

namespace Rig
variable (r : Rig I D c X Z) (M : Choir I D m)

theorem entry (i) (j : HFin k) :
    (Hom.eval _ i).comp ((r.run k M).comp (key X j)) = r.eval (M i (hval j)) := by
  rw [←Hom.comp_assoc,run,eval_comp_pi,key,copi_comp_single]

theorem eval_lock (a) : r.u.Locks r.v (r.eval a) := r.lock _ _ _

theorem run_lock : (r.u.pack k).Locks (r.v.pack m) (r.run k M) := by
  intro a
  refine chord_ext fun i j => ?_
  rw [Hom.comp_assoc, ←r.u.key_lock,←Hom.comp_assoc (r.run ..),←Hom.comp_assoc,entry,
      Hom.comp_assoc, ←Hom.comp_assoc, r.v.eval_lock, Hom.comp_assoc, entry, eval_lock]

end Rig
end OAI.NumberTheory.EllipticRank.SAM
