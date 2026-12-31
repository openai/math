module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.PlacedUltra
import OAI.NumberTheory.Langlands.ArrayBasic
import OAI.NumberTheory.Langlands.RankUL.HeightULExists
import OAI.NumberTheory.Langlands.RankUL.WindowULExists
import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.PaysUL
import OAI.NumberTheory.Langlands.RawPP.Height.Pays.PaysRestr
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.ULExist

/-!
# Stabilization

Use cofinal UL and take the rank closure of the placed subsystem.
Take windows by restriction of their UL; no need to restrict their
destination. Likewise take heights by restriction; they are precisely
the relaxed heights by a recovery argument. This enables deriving
invariance and the rectangle identities by paired limits.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction
open Filter Topology

variable {K : WordKit} {S : RankPP Mat} (Q : RankPP.UL U (seq K) S)

theorem compat (W : K.Window) {V : S.Window}
    (R : Q.WindowUL (fun i => W (z i)) V)
    {X : Word} (e : X.Placement) :
    (W X).Compat V (put Q e) := by
  choose F hF h using fun i t => W.compat (arr e i t)
  let G := liftEmb R.toRankUL (fine e) (fun i t => ⟨F i t,hF i t⟩)
  refine ⟨G,G.len_app,?_⟩
  intro a p
  obtain ⟨q,hq,t⟩ := rep Q e p
  rw [hq, ← R.cls_sp]
  exact R.toRankUL.liftPartial_eq (fine e) F _ _ (.of_forall fun i hi => by rw [h,t])

theorem scale (W : K.Window) : Tendsto (fun i => (W (z i)).scale) U.f (𝓝 W.scale) := by
  simp

include Q in
theorem stabilization : Nonempty K.Stabilization := by
  let := Q.complete
  let D := (P Q).close_isDense
  let A := D.space
  let L : K.Placed A := (P Q).close
  let H : L.Good := D.good
  let J : A.Emb S := (P Q).incl

  choose k hk using fun h : K.Height => Q.exists_height (fun i => h (z i))
  have r (h : K.Height) : L.Relaxed h ((k h).comp J) := relaxed Q (hk h)

  let V (W : K.Window) := Q.window (fun i => W (z i))
  let R (W : K.Window) : Q.WindowUL (fun i => W (z i)) (V W) := Q.windowUL _ (scale W)
  let B (W : K.Window) : A.Window := (V W).restr J J.len_app
  have co (W : K.Window) {X : Word} (e : X.Placement) :
      (W X).Compat (B W) (L.put e) := by
    obtain ⟨g,hg,h⟩ := compat Q W (R W) e
    exact ⟨g,hg,h⟩

  refine ⟨{
    space := A
    put := fun e => L.put e
    put_cyl := L.put_cyl
    len_put := fun e => (L.put e).len_app
    smul_put := fun g e => H.smul g e
    dense := L.isDense_iff.mp H.dense
    gauge := fun h => (r h).gauge H
    upper := fun h => (r h).upper
    recover := fun h => (r h).recover
    window := B
    window_complete := fun W => (R W).complete
    scale_window := fun W => Q.window_scale _ (scale W)
    window_compat := co
    rect := fun {W} hr => H.rect hr _ (co W)
    depth := ?_
    pays := ?_ }⟩
  · intro W₁ W₂ W hw
    have d : (V W₁).Depth (V W₂) (V W) :=
      (R W₁).depth (R W₂) (R W) (.of_forall fun i => hw _)
    intro a
    exact d.restr (S := A) J J.len_app
  · intro h ι _ w W hw
    have h0 : (k h).Pays w (fun j => V (W j)) :=
      (hk h).pays (w := fun _ => w) (W := fun i j => W j (z i))
        (fun j => R _) (fun _ => tendsto_const_nhds) (.of_forall fun _ => hw _)
    intro a
    exact h0.restr (S := A) J J.len_app

public instance stabilize : Stabilize where
  build K := by
    have b : RankPP.Bdd U (seq K) := fun a =>
      ⟨_, .of_forall fun _ => ((K.sys _).len_top a).le⟩
    obtain ⟨S,⟨Q⟩⟩ := b.exists_ul
    exact stabilization Q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction
