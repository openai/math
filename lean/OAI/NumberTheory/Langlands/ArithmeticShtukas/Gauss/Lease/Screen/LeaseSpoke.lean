module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.LeaseHub
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Lease.Screen

/-!
# A spoke for every screen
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


namespace Lease.Screen
variable [AptAPI.{0}] {L : Lease R U} (S : L.Screen V)

def cast : Mist U (R.space A) → Mist V (R.space A) := (S.exists_sends A).choose

lemma sends : S.Sends (S.cast (A:=A)) := (S.exists_sends A).choose_spec

lemma cast_static (x : R.space A) : S.cast (Mist.fog U x) = Mist.fog V x := by
  refine tablet_induct (P := fun y => S.cast (Mist.fog U y) = Mist.fog V y)
    (isClosed_eq (S.sends.lip.continuous.comp (Mist.fog_iso _).continuous)
      (Mist.fog_iso _).continuous) ?_ x
  intro d hd X b
  rw [Mist.fog_shift, Mist.fog_shift, ← CineCut.frame_still U hd, ← CineCut.frame_still V hd]
  exact S.sends.lands ⟨_,hd,_,_,S.still X hd,b,rfl,rfl⟩

lemma cast_graph {p : Mist U (R.space A)} (h : L.Bare p) : S.Graph p (S.cast p) := by
  obtain ⟨q,g⟩ := S.exists_graph h
  rwa [S.sends.lands g]

variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)



lemma cast_move (m : Gate A B) {p} (hp : (L.shore A).has p) :
    S.cast ((venue g).move m p) = (venue g).move m (S.cast p) := by
  refine land_induct hp (isClosed_eq
    (S.sends.lip.continuous.comp ((venue g).slide m).iso.continuous)
    (((venue g).slide m).iso.continuous.comp S.sends.lip.continuous)) ?_
  intro p hp
  obtain ⟨d,hd,X,Y,s,b,x,y⟩ := S.cast_graph hp
  simp only [Function.comp_apply]
  exact S.sends.lands ⟨_,hd,_,_,S.move hd m s,b,
    by rw [CineCut.frame_move _ g _ hd,x, ((venue g).slide m).turn],
    by rw [CineCut.frame_move _ g _ hd,y, ((venue g).slide m).turn]⟩

lemma cast_pair {p q} (hp : (L.shore A).has p) (hq : (L.shore B).has q) :
    S.cast ((venue g).pair p q) = (venue g).pair (S.cast p) (S.cast q) := by
  refine land_induct hp (isClosed_eq
    (S.sends.lip.continuous.comp ((venue g).hold _).iso.continuous)
    (((venue g).hold _).iso.continuous.comp S.sends.lip.continuous)) ?_
  intro p hp
  refine land_induct hq (isClosed_eq
    (S.sends.lip.continuous.comp ((venue g).keep _).iso.continuous)
    (((venue g).keep _).iso.continuous.comp S.sends.lip.continuous)) ?_
  intro q hq
  obtain ⟨d,hd,X,Y,s,b,x,y⟩ := S.cast_graph hp
  obtain ⟨e,he,W,Z,t,c,w,z⟩ := S.cast_graph hq
  simp only [Function.comp_apply]
  exact S.sends.lands ⟨_,add_pos hd he,_,_,S.pair hd he s t,b+c,
    by rw [CineCut.frame_pair _ g,x,w,Room.pair_shift],
    by rw [CineCut.frame_pair _ g,y,z,Room.pair_shift]⟩

def spoke : Spoke (L.hub g) V where
  sp := S.cast
  drift _ := S.sends.drift
  short _ _ := by simpa using S.sends.lip.dist_le_mul _ _
  static := S.cast_static
  move := S.cast_move g
  pair := S.cast_pair g

lemma spoke_frame (hd : 0 < d) {X : CineCut R I A d} {Y}
    (h : S.sp X Y) :
    (S.spoke g).sp (X.frame U) = Y.frame V :=
  S.sends.lands ⟨_,hd,X,Y,h,0,(shift_zero _).symm,(shift_zero _).symm⟩

end Lease.Screen
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
