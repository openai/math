module
public import OAI.NumberTheory.EllipticRank.Low.Sleet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

variable {p : b.P} {U : b.Q.H.Zone (core a)} {V : b.Q.H.Zone (core c)}

abbrev amber (p : b.P) (a : b.W) := b.bake p (b.room a)

theorem amber_n (p) (a c : b.W) :
    (b.amber p (Knobs.prod a c)).n = (b.amber p a).n.prod (b.amber p c).n := by
  change b.Q.red p (b.room _).n = _
  rw [b.n_prod]; exact b.Q.red_prod ..

theorem amber_d (p) (a c : b.W) :
    (b.amber p (Knobs.prod a c)).d = (b.amber p a).d.prod (b.amber p c).d := by
  change b.Q.red p (b.room _).d = _
  rw [b.d_prod]; exact b.Q.red_prod ..

def glint (p : b.P) (U : b.Q.H.Zone (core a)) :=
  b.emit p (fun _ => (b.lane a p).hull U) (by legal)

@[legal] theorem legal_glint : Legal (@glint b) := by unfold glint; legal

open Classical in
theorem frame_glint (k : (b.amber p a).Has U) (j) :
    (b.glint p U).frame j = if p = b.label j then U else (b.amber (b.label j) a).d := by
  rw [glint,frame_emit]
  split
  · exact Band.zone_hull k
  · rfl

theorem amber_pair (k : (b.amber p a).Has U) (w : (b.amber p c).Has V) :
    (b.amber p (Knobs.prod a c)).Has (U.prod V) :=
  ⟨by rw [amber_d]; exact Band.prod_mono k.1 w.1,
   by rw [amber_n]; exact Band.prod_mono k.2 w.2⟩

abbrev ruby (p : b.P) : Lamp b where
  h := b.hot
  s := Hot.spool b.q
  room := b.amber p
  prod_n := b.amber_n p
  prod_d := b.amber_d p
  desc f := b.descLane f p
  pad a := b.pad a p
  mono a := b.mono_pad a p
  natural f := b.shift_pad f p
  echo := b.glint p
  montage {a U} k := by
    rw [glint,montage_emit,show (b.lane a p).hull U = Band.box k from
      Sub.zone_injective (Band.zone_hull k)]
    rfl
  product k w := Film.byFrame (fun j => by
    rw [b.frame_glint (b.amber_pair k w),Film.frame_prod,b.frame_glint k,b.frame_glint w]
    split; rfl
    exact b.amber_d ..)

def melt (p : b.P) (U : b.Q.H.Zone (core a)) : b.H.Zone a :=
  b.q.showFilm b.t (b.glint p U)

theorem hit_melt (k : (b.amber p a).Has U) : (b.ruby p).Hit U (b.melt p U) :=
  ⟨k,b.q.screen ..⟩

@[legal] theorem legal_melt : Legal (@melt b) := by unfold melt; legal

theorem hit_red (p) {W : b.Q.C.Zone (core a)} {w : b.C.Zone a} (e : b.pale.Hit W w) :
    (b.ruby p).Hit (b.Q.red p W) (b.red p w) := by
  have k : (b.amber p a).Has (b.Q.red p W) := ⟨b.Q.red_mono p e.has.1,b.Q.red_mono p e.has.2⟩
  refine ⟨k,?_⟩
  have eq : (b.ruby p).echo (b.Q.red p W) = b.dye p (b.white W) := by
    change b.glint _ _ = _
    apply Film.byFrame
    intro j
    rw [b.frame_glint k,b.frame_dye,b.frame_white e.has]
  rw [eq]
  exact b.red_screen p e.screens

end Booth
