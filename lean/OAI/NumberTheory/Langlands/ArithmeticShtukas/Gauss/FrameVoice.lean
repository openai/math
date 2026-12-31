module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.VocalRoom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.CineCut.Frame

/-!
# Room operations on film frames
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}

variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)



namespace CineCut

variable (U)

lemma frame_move (X : CineCut R I A d) (hd : 0 < d) (e : Gate A B) :
    (X.move e).frame U = (venue g).move e (X.frame U) :=
  agree U hd _ ((venue g).rep_move (X.rep U hd) e) (fun _ => MC.tablet_act hd.le ..)

lemma frame_pair (X : CineCut R I A d) (Y : CineCut R I B e) (hd : 0 < d) (he : 0 < e) :
    (X.pair Y hd he).frame U = (venue g).pair (X.frame U) (Y.frame U) := by
  refine agree U (add_pos hd he) _ ((venue g).rep_pair (X.rep U hd) (Y.rep U he)) (fun i => ?_)
  rw [pair, box, MC.tablet_act (add_pos hd he).le, raise, raise,
    MC.tablet_tensor hd.le he.le]
  rfl

lemma frame_stale (X : CineCut R I A d) (B : Lab K) (hd : 0 < d) :
    (X.stale B).frame U = (venue g).pair (X.frame U) 0 := by
  refine agree U hd _ ((venue g).rep_pair (X.rep U hd) (Limit.Strong.zero _)) (fun i => ?_)
  rw [stale, box, still, MC.tablet_act hd.le, MC.tablet_whisker hd.le]
  rfl

end CineCut

lemma venue_pair_zero :
    (venue g).pair (U:=U) (A:=A) (B:=B) 0 0 = 0 := by
  have h := (venue g).rep_pair (U:=U) (A:=A) (B:=B)
    (Limit.Strong.zero _) (Limit.Strong.zero _)
  exact (h.congr (Eventually.of_forall fun i => show weave R 0 0 = 0 by
    rw [weave, MC.tensor_zero, MC.act_zero])).rep.unique (Mist.mist ..).rep_zero

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
