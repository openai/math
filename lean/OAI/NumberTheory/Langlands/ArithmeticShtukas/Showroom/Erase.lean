module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Backlight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.FilmNear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame

/-! # Erasing passive spectators -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac
open Filter Topology Low Display

variable {I J : Type} {U : UFrame I} {W : UFrame J}

lemma double_lim {f : I × J → ℝ} {g : I → ℝ} {x}
    (h : Tendsto g U.f (𝓝 x)) (k : ∀ i, Tendsto (fun j => f (i,j)) W.f (𝓝 (g i))) :
    Tendsto f (U.prod W).f (𝓝 x) := by
  rw [tendsto_nhds]
  intro s op sx
  exact U.eventually_prod.mpr ((h.eventually (op.mem_nhds sx)).mono fun i hi =>
    (k i).eventually (op.mem_nhds hi))

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] {B : Cloud} {d : ℝ}

lemma free_bsub {X} (p : U.RawCut (fun _ => B) d X)
    (hp : ∀ i, B.R.SupportsSb ⊥ (p i)) :
    (U.brew fun _ => B).R.SupportsSb ⊥ (U.bsub _ d X p) := by
  obtain ⟨m,n,h⟩ := B.S.split
  apply ((U.brew fun _ => B).R.storageSb d X).empty_iff (separate U h) _ |>.mpr
  rw [Wires.Running.storageSb_move,Wires.Running.storageSb_move,← U.bsub_move,← U.bsub_move]
  exact congrArg _ (funext fun i => ((B.R.storageSb d _).empty_iff h _).mp (hp i))

variable [Blend] [B.Central] {D : DiskChart} {R : Stage B}
  {M : Type} {V : UFrame M} {S : Slots B D V}

def glow (a : Band D) (hd : 0 < d) {X} (p : Reel D R d (U := U) X) :
    Sb ((World U B a).W.eval d ((U.tint B a.g).F X)) :=
  U.bsub _ d _ fun i => a.g.bsub _ d (a.g.bconst B (passT B U i X)) fun z => R.door.cut hd (p (i,z))

variable {a : Band D} {Dpy : Rig S a U} (T : Scene Dpy R)
  (br : R.Full) (hd : 0 < d) {X : Dpy.actor.N}

include br in
lemma glow_dist (p q : Reel D R d X) :
    dist (glow a hd p) (glow a hd q) = dist (T.double.stitch p) (T.double.stitch q) := by
  refine tendsto_nhds_unique ?_ (T.double.dist_lim p q)
  refine double_lim (dist_bsub ..) fun i => ?_
  refine Tendsto.congr ?_ (dist_bsub ..)
  exact fun z => (br hd (p (i,z))).pair.dist (br hd (q (i,z))).pair

lemma Scene.glow_cyl (p : Reel D R d X) (Y : Dpy.actor.N) (br : R.Full) :
    ∃ q : Reel D R d (X ⊗ₒ Y), T.double.stitch q =
        (gadget T.act.F hd).rectangle (T.double.stitch p) (⊤ : T.act.Cut d Y) ∧
      glow a hd q = (World U B a).R.cyl (Dpy.ambient.F Y) (glow a hd p) := by
  rw [← T.double.top,← T.double.rectangle]
  refine ⟨_,rfl,?_⟩
  unfold glow
  rw [← U.bsub_cyl]
  refine congrArg _ (funext fun i => ?_)
  refine Eq.trans ?_ (a.g.bsub_cyl _ _ (a.g.bconst B (passT B U i X)) _ (a.g.bconst B (passT B U i Y)))
  refine congrArg _ (funext fun z => ?_)
  have he : ((passT B U i).mul X Y).hom = aid _ := rfl
  dsimp only
  rw [he,AF.map_aid,Mor.aid_push]
  exact (R.door.cyl _ (br hd _).pair).cut

include br in
lemma Scene.erase [LengthComplete Dpy.actor.C] (u : T.act.Cut d X)
    (approx : ∀ ε > 0, ∃ Y : Dpy.actor.N, rank T.act.F Y = 1 ∧ ∃ v : T.act.Cut d (X ⊗ₒ Y),
      T.act.door.On hd v ∧
      dist v ((gadget T.act.F hd).rectangle u (⊤ : T.act.Cut d Y)) ≤ ε) :
    T.act.door.On hd u := by
  obtain ⟨p,rfl⟩ := T.double.onto u
  have free : (World U B a).R.SupportsSb ⊥ (glow a hd p) :=
    free_bsub _ fun i => free_bsub _ fun z => (br hd _).pair.free
  suffices ∃ q, Dpy.ambient.sub q = glow a hd p by
    obtain ⟨q,hq⟩ := this
    exact ((T.double_pair hd p q).mpr hq).on
  refine ambient_erase Dpy _ free fun ε hε => ?_
  obtain ⟨Y,hY,v,⟨q,hq⟩,hv⟩ := approx ε hε
  obtain ⟨w,rfl⟩ := T.double.onto v
  obtain ⟨c,hc,e⟩ := T.glow_cyl hd p Y br
  have eq : Dpy.ambient.sub q = glow a hd w := (T.double_pair hd w q).mp hq
  rw [T.act.door.rank_eq] at hY
  refine ⟨Y,hY,q,?_⟩
  rw [eq,← e,glow_dist T br,hc]
  exact hv

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
