module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Promo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon.Pocket
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide

section Local

variable {C : Context} {W : WX C}
variable {s : W.α → Set ℝ} (e : ∀ i, W.support i = C.model.spread (s i))
variable {X Y : W.α → Ribbon} {r t : W.Pose}
variable (hx : r.Lays X) (hy : t.Lays Y)
variable (v : W.Plc) (a b c d : W.Depth)
include e hx

private lemma promo_tr_local (p : c ≤ a) (q : d ≤ b) :
    Promo C W.b s (fun i => (((X i).wide C).band (v i)).tr (p i) (q i)) :=
  Promo.vp e (hx.strictB ..) (hx.strictB ..) (hx.records.tr v p q)

private lemma promo_split_local (p : a ≤ b) (q : b ≤ c) :
    ∃ w : ∀ i, Splitting ((((X i).wide C).band (v i)).tr (p i) le_rfl)
        ((((X i).wide C).band (v i)).tr le_rfl (q i)),
      Promo C W.b s (fun i => (w i).r) ∧ Promo C W.b s (fun i => (w i).s) := by
  obtain ⟨w⟩ := hx.records.splits_band v p q
  exact ⟨fun i => w.map (VP.eval i),
    Promo.vp e (hx.strictB ..) (hx.strictB ..) w.r,
    Promo.vp e (hx.strictB ..) (hx.strictB ..) w.s⟩

include hy in
private lemma promo_switch_local [Nonempty W.α] (w : ∀ i, Switch (X i) (Y i))
    (start : W.DepthPay (fun i => .switch (X i) (Y i)) v a c)
    (stop : W.DepthPay (fun i => .switch (X i) (Y i)) v b d) :
    let f := fun i => (res C (X i) (Y i)).localMap (v i)
    ∀ (p : ∀ i, (f i).Allows (a i) (c i)) (q : ∀ i, (f i).Allows (b i) (d i)),
      Promo C W.b s (fun i => (f i).app (p i) (q i)) := by
  obtain ⟨g,h⟩ := (hx.sail_go hy w).exists_onB start stop
  intro f p q
  exact Promo.vp e (hx.strictB ..) (hy.strictB ..) h.lifts.hom
end Local

private lemma regional_split {C : Context} {I : Type} {s : I → Set ℝ}
    {X Y Z : I → Raw C.R.A} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)
    (b : Budget I) :
    Regional (fun u =>
      ∃ w : ∀ j, Splitting (f (u j)) (g (u j)),
        Promo C (b.comp u) (s ∘ u) (fun j => (w j).r) ∧
        Promo C (b.comp u) (s ∘ u) (fun j => (w j).s)) := by
  apply Regional.witness (fun i => Splitting (f i) (g i))
  intro J u w
  exact (Promo.regional (b:=b.comp u) (s:=s ∘ u) (f:=fun j => (w j).r)).and
    (Promo.regional (b:=b.comp u) (s:=s ∘ u) (f:=fun j => (w j).s))

public section

variable {I : Type} {C : Context} {s : I → Set ℝ} {X Y : I → Ribbon}
variable {m : Budget I}
variable {v : I → Place ℚ}
variable (hx : Pocket C m s X) (hy : Pocket C m s Y)
variable (hv : ExpLin m.u (fun i => (v i).size))
variable {a b c d : I → ℝ}
include hx hv

lemma promo_tr (ha : ExpLin m.u a) (hb : ExpLin m.u b)
    (hc : ExpLin m.u c) (hd : ExpLin m.u d)
    (p : c ≤ a) (q : d ≤ b) :
    Promo C m s (fun i => (((X i).wide C).band (v i)).tr (p i) (q i)) := by
  refine Promo.locally (hx.locally ?_)
  intro V u W _ _ e r xr
  exact promo_tr_local e xr ⟨_,hv.comp u⟩ ⟨_,ha.comp u⟩ ⟨_,hb.comp u⟩
    ⟨_,hc.comp u⟩ ⟨_,hd.comp u⟩ (fun j => p (u j)) (fun j => q (u j))

lemma promo_split (ha : ExpLin m.u a) (hb : ExpLin m.u b) (hc : ExpLin m.u c)
    (p : a ≤ b) (q : b ≤ c) :
    ∃ w : ∀ i, Splitting ((((X i).wide C).band (v i)).tr (p i) le_rfl)
        ((((X i).wide C).band (v i)).tr le_rfl (q i)),
      Promo C m s (fun i => (w i).r) ∧ Promo C m s (fun i => (w i).s) := by
  refine (regional_split (s:=s)
    (fun i => (((X i).wide C).band (v i)).tr (p i) le_rfl)
    (fun i => (((X i).wide C).band (v i)).tr le_rfl (q i)) m).locally
    (hx.locally ?_)
  intro V u W _ _ e r xr
  exact promo_split_local e xr ⟨_,hv.comp u⟩ ⟨_,ha.comp u⟩
    ⟨_,hb.comp u⟩ ⟨_,hc.comp u⟩ (fun j => p (u j)) (fun j => q (u j))

include hy in
lemma promo_switch (w : ∀ i, Switch (X i) (Y i))
    (ha : ExpLin m.u a) (hd : ExpLin m.u d) :
    let f := fun i => (res C (X i) (Y i)).localMap (v i)
    ∃ b c, ExpLin m.u b ∧ ExpLin m.u c ∧
      ∃ (p : ∀ i, (f i).Allows (a i) (c i)) (q : ∀ i, (f i).Allows (b i) (d i)),
      Promo C m s (fun i => (f i).app (p i) (q i)) := by
  intro f
  let fee i := (X i).switchFee (Y i) (v i)
  let c i := (fee i).edge (a i)
  let b i := (fee i).far (d i)
  have ord i := (w i).star
  have hc : ExpLin m.u c := by
    have h := hx.toGeo.switchFee_pay hy.toGeo ord (PoleCtrl.single hv ha.neg)
    refine (h.eval v).neg.congr fun i => ?_
    simp [c,fee,Toll.edge]
  have hb : ExpLin m.u b := by
    have h := hx.toGeo.switchFee_back hy.toGeo ord (PoleCtrl.single hv hd.neg)
    refine (h.eval v).neg.congr fun i => ?_
    simp [b,fee,Toll.far]
  have fits i := (w i).fits (hx.valid i) (hy.valid i) (v i)
  refine ⟨b,c,hb,hc,fun i => fits i _,fun i => (fits i).allows (Toll.le_far ..),?_⟩
  have dpay i (x y) (h : y ≤ (fee i).edge x) :
      (Ration.switch (X i) (Y i)).depth (v i) x y :=
    (Ration.switch _ _).mono ((Ration.switch _ _).spec _ _) le_rfl
      (le_neg.mp h)
  refine Promo.locally (hx.locally₂ hy ?_)
  intro V u W _ _ e r t xr yt
  exact promo_switch_local e xr yt ⟨_,hv.comp u⟩
    ⟨_,ha.comp u⟩ ⟨_,hb.comp u⟩ ⟨_,hc.comp u⟩ ⟨_,hd.comp u⟩
    (fun j => w (u j)) (fun _ => dpay _ _ _ le_rfl)
    (fun _ => dpay _ _ _ (Toll.le_far ..))
    (fun j => fits (u j) _) (fun j => (fits (u j)).allows (Toll.le_far ..))

end
end BSD.P4.Ribbon.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
