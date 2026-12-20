module
public import OAI.NumberTheory.EllipticRank.Low.Glaze
public import OAI.NumberTheory.EllipticRank.Low.Direct

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

abbrev room (a : b.W) : Band b.Q.C (core a) :=
  ⟨(bay a).num,(bay a).den,(bay a).le⟩

abbrev bake (p : b.P) {A : b.K.Wire} (X : Band b.Q.C A) : Band b.Q.H A :=
  ⟨_,_,b.Q.red_mono p X.le⟩

theorem n_prod (a c : b.W) :
    (b.room (Knobs.prod a c)).n = (b.room a).n.prod (b.room c).n :=
  prod_edge ..

theorem d_prod (a c : b.W) :
    (b.room (Knobs.prod a c)).d = (b.room a).d.prod (b.room c).d :=
  prod_edge ..

variable {U : b.Q.C.Zone (core a)} {V : b.Q.C.Zone (core c)}

def white (U : b.Q.C.Zone (core a)) : Film b.cold a :=
  ⟨fun _ => (bay a).hull U,by legal⟩

@[legal] theorem legal_white : Legal (@white b) := by unfold white; legal

theorem frame_white (k : (b.room a).Has U) (j) : (b.white U).frame j = U :=
  Band.zone_hull k

theorem has_pair (k : (b.room a).Has U) (w : (b.room c).Has V) :
    (b.room (Knobs.prod a c)).Has (U.prod V) :=
  ⟨by rw [d_prod]; exact Band.prod_mono k.1 w.1,
   by rw [n_prod]; exact Band.prod_mono k.2 w.2⟩

abbrev pale : Lamp b where
  h := b.cold
  s := b.s.spool
  room := b.room
  prod_n := b.n_prod
  prod_d := b.d_prod
  desc f := b.cold.desc f Classical.ofNonempty
  pad _ := Hom.id _
  mono _ := by intro _ _ _; simp
  natural f := by rw [Hom.comp_id,Hom.id_comp]; rfl
  echo := b.white
  montage {a U} k := by
    have img {X : b.Q.C.Obj} (V : X.Sub) : (Hom.id X).image V = V := by ext; simp [hx_mem]
    rw [img]
    unfold Tune.cell Film.montage
    have hk : (b.white U).still = fun _ => Band.box k := funext fun j =>
      Sub.zone_injective (b.frame_white k j)
    rw [hk]
  product k w := Film.byFrame (fun j => by
    rw [b.frame_white (b.has_pair k w),Film.frame_prod,b.frame_white k,b.frame_white w])

end Booth
