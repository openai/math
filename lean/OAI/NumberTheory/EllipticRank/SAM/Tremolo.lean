module
public import OAI.NumberTheory.EllipticRank.SAM.Chords

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Keys Hom Convolution
open scoped Clock
variable {X Z : C.Obj} {I D : NSA.Obj.{0}} {c : Clock G}
variable {m : ℕˢ}

/-- Add phase depending on column, universal in the number of columns. -/
@[internal]
def tremolo (M : Choir I D m) (z : c.Time) : Choir I D m :=
  ★[H := c.M](fun i j => ((M i j).1,fun y =>
    (M i j).2 y + (z.val:ℤ)*((H-(j+1):ℕ):ℤ)))

namespace Rig
variable (r : Rig I D c X Z) (M : Choir I D m)

theorem tremolo_eval (z : c.Time) (i j) :
    r.eval (tremolo M z i j) =
      (r.v.w (zval z * delay c j)).comp (r.eval (M i j)) := by
  rw [eval,eval,show ifst (tremolo M z i j) = ifst (M i j) by standardize; rfl]
  apply r.phase; intro b _
  standardize; rfl

variable {k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

def slot (j : HFin k) : Stage X k ⟶ₕ Stage Z m :=
  (r.run k M).comp ((key X j).comp (Hom.eval _ j))

@[legal] theorem legal_slot : Legal (r.slot (k:=k) M) := by unfold slot; legal

theorem sum_slot : (∑ₕ j, r.slot M j) = r.run k M := by
  unfold slot key; rw [←comp_sum, sum_single_eval _,comp_id]

theorem tuned_slot (z) :
    tuned c (r.v.pack m) (fun j => note c j) (r.slot M) z = r.run k (tremolo M z) := by
  rw [←sum_slot]
  apply Hom.sum_congr; intro j
  rw [slot,slot, ←Hom.comp_assoc (r.run k M),←Hom.comp_assoc,
      ←Hom.comp_assoc (r.run k (tremolo M z))]
  congr 1
  refine pi_ext fun i => ?_
  rw [entry,←Hom.comp_assoc,r.v.eval_lock,Hom.comp_assoc,entry,tremolo_eval]; simp

theorem good_slot : Good c (fun j => note c j) (r.slot M) (r.u.pack k) (r.v.pack m) :=
  ⟨fun j => (note_bound c j).trans (by xrtrop +cash),
    fun j => (r.run_lock M).comp ((r.u.key_lock j).comp (r.u.eval_lock j)),
    by legal,r.legal_slot M⟩

theorem sees_slot {P} {kappa : ℝˢ}
    (paint : (board X (k:=k)).Paint (fun j => kappa * note c j) P) :
    Sees (fun j => note c j) (r.slot M) P 0 kappa 0 := by
  intro j t
  rw [sub_zero, Flag.cut_zero]; split
  · exact le_top
  · next h =>
      obtain ⟨p,e,hp⟩ := paint.cut t
      have : j ∉ p := fun m => h (sub_nonpos.mpr ((hp j).mp m))
      rw [slot,image_comp,image_comp,e,image_eval,ite_eq_right this]; simp

/-- Apply twist with column parts and trivial output axis. Mean fill
pays fill at strum return modulo negligible. -/
theorem tremolo_fill (vol : (Stage X k).dim ≼ₐ[c.d] 1) {F} (oak : (r.u.pack k).Oak F) :
    fill (r.run k M) (strum c F) ≤ₐ[c.d] ravg fun z : c.Time => fill (r.run k (tremolo M z)) F := by
  have t := (r.good_slot M).twist (axis c X) (Flag.zero_plus _) (by rtrop) le_rfl (by trop)
    (r.sees_slot M (pitch c X)) (r.sees_slot M (bass c X)) vol oak
  simpa only [tuned_slot,sum_slot,strum] using t

end Rig
end OAI.NumberTheory.EllipticRank.SAM
