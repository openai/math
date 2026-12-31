module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.FrameVoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.BareZone

/-!
# Availability on Voice Mist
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


omit [GenericKit] in
lemma Room.pair_shift (r : Room.{0} G)
    (x : r.air U A) (y : r.air U B) (a b) :
    r.pair (shift x a) (shift y b) = shift (r.pair x y) (a+b) := by
  calc
    _ = shift (r.pair (shift x a) y) b := (r.keep _).turn ..
    _ = shift (shift (r.pair x y) a) b := congrArg (shift · b) ((r.hold y).turn ..)
    _ = _ := shift_shift ..

namespace Lease

variable (L : Lease R U)

lemma stationary (x : R.space A) :
    (L.shore A).has (Mist.fog U x) := by
  refine tablet_induct (P := fun y => (L.shore A).has (Mist.fog U y))
    ((haven_closed _).preimage (Mist.fog_iso U).continuous) ?_ x
  intro d hd S b
  rw [Mist.fog_shift, ← CineCut.frame_still U hd]
  exact (L.shore A).shifted (land (bare hd (L.still S hd))) _

variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)



lemma strip (p : (venue g).air U A) (drop :
    ∀ ε : ℝ, 0 < ε → ∃ B q, (L.shore (A.prod B)).has q ∧
      dist ((venue g).pair p 0) q ≤ ε) :
    (L.shore A).has p := by
  refine (haven_closed _).mem_of_tendsto (tendsto_chop 0 p) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hd := add_pos ht ht
  have clips (A) (x : Mist U (R.space A)) := CineCut.exists_frame hd
    (p := shift (chop 0 x t) t)
    ⟨le_shift_iff.mpr (le_chop ..), by rw [← shift_shift]; exact shift_le_shift_iff.mpr (chop_le _ _ ht.le)⟩
  obtain ⟨X,x⟩ := clips _ p
  refine land ⟨_,hd,X,L.erase hd ?_, -t, by rw [x,shift_shift,add_neg_cancel,shift_zero]⟩
  intro ε hε
  obtain ⟨B,q,hq,c⟩ := drop ε hε
  obtain ⟨Y,y⟩ := clips _ q
  refine ⟨B,Y,L.has_of_shore hd ?_, ?_⟩
  · rw [y]
    let s := L.shore (A.prod B)
    have z : s.has 0 := land (L.bare_zero _)
    exact s.shifted (s.sup (s.inf hq (s.shifted z _)) (s.shifted z _)) _
  let f (x : (venue g).air U A) := (venue g).pair (B:=B) x 0
  have tr : Trace f := (venue g).hold _
  have o : f 0 = 0 := venue_pair_zero g
  have mass := (Mist.mass (U:=U)).trans ((venue g).mass (A.prod B))
  rw [CineCut.cost_frame U hd, CineCut.frame_stale _ g _ _ hd, x, y]
  change rdist (f _) _ ≤ ε
  rw [chop, tr.turn, tr.up, tr.down, tr.turn, tr.turn, o, ← chop, rdist_shift_shift]
  refine (BTMetric.rdist_le_dist ..).trans ?_
  rw [mass, Real.sqrt_one, one_mul]
  exact (BTMetric.dist_chop_le ..).trans c

def hub : Hub (venue g) U where
  zone := L.shore
  closed _ := haven_closed _
  static := L.stationary
  move e _ hp := by
    have tr := (venue g).slide (U:=U) e
    refine land_induct hp ((haven_closed _).preimage tr.iso.continuous) ?_
    rintro _ ⟨d,hd,X,hX,b,rfl⟩
    exact land ⟨_,hd,_, L.move hd e hX,b, by rw [CineCut.frame_move _ g _ hd, tr.turn]⟩
  pair hp hq := by
    refine land_induct hp ((haven_closed _).preimage ((venue g).hold _).iso.continuous) ?_
    rintro _ ⟨d,hd,X,hX,a,rfl⟩
    refine land_induct hq ((haven_closed _).preimage ((venue g).keep _).iso.continuous) ?_
    rintro _ ⟨e,he,Y,hY,b,rfl⟩
    exact land ⟨_, add_pos hd he, _, L.pair hd he hX hY,a+b, by
      rw [CineCut.frame_pair _ g]; exact Room.pair_shift ..⟩
  erase := L.strip g _

lemma hub_frame (hd : 0 < d) (X : CineCut R I A d) :
    (L.hub g).Has (X.frame U) ↔ L.Has X :=
  ⟨L.has_of_shore hd,fun h => land (bare hd h)⟩

end Lease
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
