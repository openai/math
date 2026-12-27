module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Position
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout

/-!
# Evaluating window boxes of positioned sheet ribbons

Their twists and cuts are plain embeddings of the literal cabin formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open P4 P2 SharedCat
open LegTwist

variable {C : Context} (b : Cabin C)

def evalCut (p : Cut b.W.T) : Cut (TT b.I) :=
  (TMap.ofHom (evalHom _ ())).cut p

@[simp] lemma evalCut_coe (p) : (b.evalCut p).val = p.val.eval () := rfl

structure Plays (y : b.W.Box) (w : Wrd b.I) (x : Folio b.T) : Prop where
  word : y.w () = w
  cuts : y.ps.map b.evalCut = x.ps.map plainCut
  twist : y.d.eval () = plain x.d

lemma eval_pole (a : Spokes) (o) :
    (b.W.pole (b.axis a.root) o).eval () = plain (b.rise a (o ())) := by
  rw [WX.pole_apply, eval_unary]
  rfl

lemma evalCut_pin (a : Spokes) (v t) :
    b.evalCut (b.W.pin (b.axis a.root) v t) =
      plainCut (b.stamp a (mark (v ()) (t ()))) := by
  apply Subtype.ext
  rw [evalCut_coe, WX.coe_pin, eval_pole, coe_plainCut, stamp_mark]
  rfl

namespace Covers
variable {b} {D : Sheet C} {a : Spokes} (h : b.Covers D a) (w : Wrd Unit)

lemma evalCut_spoke {i : ℝ} (hi : i ∈ a.face.erase a.root) :
    b.evalCut ((h.lays w).cut (b.axis i)) =
      plainCut (b.seam a i) := by
  have e := b.k_axis (h.face (Finset.mem_erase.mp hi).2)
  have hi' : b.axis i ∈ h.pose.leaves := by
    rw [h.pose.mem_leaves]
    exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
  have s : (h.lays w).seam (b.axis i) () = (a.spoke i).seam :=
    ((h.lays w).seam_apply hi' ()).trans (congrArg (fun j => (a.spoke j).seam) e)
  apply Subtype.ext
  rw [evalCut_coe, WX.Pose.Lays.coe_cut, eval_pair, s]
  rfl

lemma plays :
    b.Plays (h.lays w).box (w.reaxis fun _ => b.axis a.root) (b.page D a) where
  word := rfl
  cuts := by
    change ((h.pose.nodes.map _).map _) = (b.spokes a).map _
    simp only [pose, spokes, List.map_map]
    exact List.map_congr_left (fun i hi => h.evalCut_spoke w (Finset.mem_toList.mp hi))
  twist := by
    rw [WX.Pose.Lays.box_d, WX.Sample.twist, eval_rectangle]
    rfl

lemma playsE (o) :
    b.Plays ((h.lays w).wireBox.boxE o)
      (w.reaxis fun _ => b.axis a.root) (b.upper D a (o ())) where
  word := rfl
  cuts := (h.plays w).cuts
  twist := by
    change ((h.lays w).box.d + b.W.pole (b.axis a.root) o).eval () =
      plain (b.rect D + b.rise a (o ()))
    rw [eval_add, (h.plays w).twist, eval_pole, map_add]
    rfl

lemma playsR (v o t) :
    b.Plays ((h.lays w).wireBox.boxR v o t)
      (w.reaxis fun _ => b.axis a.root)
      (b.marked D a (o ()) (mark (v ()) (t ()))) where
  word := rfl
  cuts := congrArg₂ List.cons (b.evalCut_pin a v t) (h.plays w).cuts
  twist := (h.playsE w o).twist

lemma playsB (v k l) :
    b.Plays ((h.lays w).wireBox.boxB v k l)
      (w.reaxis fun _ => b.axis a.root)
      (b.slice D a (v ()) (k ()) (l ())) :=
  h.playsR w v (v.single (-k)) (l-k)

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
