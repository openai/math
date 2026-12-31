module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Stitch
public import OAI.NumberTheory.Langlands.TempestBridge

/-!
# Installing vanes

A Mast fixes an alternate laboratory; every matched Vane yields
a Wind. Here both actors are fixed; views may still vary freely.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open LatticeModifications Costume Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S T : Script}
  {x : Costume E S} {y : Costume E T}
  {I : Type} {U : UFrame I}

structure Mast (x : Costume E S) where
  s : x.Spine
  cab : x.View → Cabin s.C x.B.S.Region
  c (v) : Gauge (s.cabin v) (cab v)

namespace Mast
variable (h : Mast x) (v : x.View) (j : Mast y) (w : I → y.View)

abbrev post {X : K} (p : Sb ((x.eye v).eval (x.wire X))) :
    (h.cab v).sys.pred (h.s.core X) :=
  (h.c v).send (((x.eye v).eval.map (h.s.through.app X).hom).pull p)

abbrev Kit := Vane h.s.core j.s.core (h.cab v) (fun i => j.cab (w i))

@[instance_reducible]
def bridge (g : h.Kit v j w) :
    Bridge h.s v (T := T.theme I) (y := fun _ => y) (fun _ => j.s) w :=
  ⟨_,_,h.c v,fun i => j.c (w i),fun i => (g.slot i).z,fun i => (g.slot i).sq,g.gust⟩

abbrev wind (g : h.Kit v j w) := (h.bridge v j w g).wind

variable (g : h.Kit v j w) (old : (h.c v).Good) (new : ∀ i, (j.c (w i)).Good)

include old new in
theorem valid_bridge (hg : g.gust.Valid U) : (h.bridge v j w g).Valid U :=
  ⟨old,.of_forall new,hg⟩

private theorem alongside (good : (h.c v).Good) {X : K}
    (p : Sb ((x.eye v).eval (x.wire X))) {Y : h.s.C} (a : Mor Y (h.s.core X)) :
    (h.c v).send (((x.eye v).eval.map (h.s.inc.map a ≫ₐ (h.s.through.app X).hom)).pull p) =
    (h.cab v).sys.pre a (h.post v p) := by
  rw [AF.map_seq,Mor.seq_pull]
  exact good.emb.app_pre a (((x.eye v).eval.map (h.s.through.app X).hom).pull p)

include new

theorem tracks (X : K) (p : Sb ((x.eye v).eval (x.wire X)))
    (q : ∀ i, Sb ((y.eye (w i)).eval (y.wire X))) :
    (h.wind v j w g).Tracks X p q ↔
    g.Line (h.post v p) (fun i => j.post (w i) (q i)) := by
  rw [wind, Bridge.tracks]
  refine iff_of_eq (congrArg (g.gust.rel _) (funext fun i => ?_))
  exact j.alongside _ (new i) (q i) ((g.slot i).sq.app X).hom

end Mast
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
