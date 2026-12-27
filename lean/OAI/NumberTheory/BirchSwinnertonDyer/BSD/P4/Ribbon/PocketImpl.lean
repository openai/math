module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Tr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pocket.Tax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops

/-!
# Proofs: skinny transitions, sparse switches

Carve and pass to Pocket for Sparse (boundedly many active
leaves). For transitions the mirror reduces the general case to
no active leaves.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5

/-- Supported variant of the split field in BandBuy. -/
structure BandSplit {I : Type} (C : Context) (u : I → ℝ)
    (X : I → Wide.Band (Raw C.R.A)) : Prop where
  split {a b c} (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (h : a ≤ b) (k : b ≤ c) :
    ∃ f : ∀ i, Wide.Splitting ((X i).tr (h i) le_rfl) ((X i).tr le_rfl (k i)),
      Deal .lin u (fun i => (f i).r) ∧
      Deal .lin u (fun i => (f i).s) ∧
      (∀ i, (f i).r.over (C.inBlock C.model.axes)) ∧
      (∀ i, (f i).s.over (C.inBlock C.model.axes))

namespace Carve

variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}
variable {s : I → Set ℝ} {D : I → C.R.Rect}
variable (x : Carve C u s D X) (y : Carve C u s D Y)
variable {v : I → Place ℚ} (hv : ExpLin u (fun i => (v i).sizeR))

private lemma retax {g : I → ℝ} (h : ExpLin u g) : ExpLin (Budget.quick u).u g :=
  h.mono (Budget.quick_speed _)

private lemma map_tr (i) (w) {a b c d : ℝ} (p : c ≤ a) (q : d ≤ b) :
    x.map x i ((x.core i w).tr p q) = (x.whole i w).tr p q :=
  (x.more i).laws.tr w p q

private lemma knot_over (i w a b) :
    (x.knot i w a b).Over (C.inBlock C.model.axes) :=
  ((x.more i).overB ..).mono (C.inBlock_mono (x.more i).tgt.subset)

private lemma map_over (i : I) {w a b c d}
    {f : (x.core i w).B a b ⟶ (y.core i w).B c d}
    (h : f.over (C.inBlock (patchSet C s i))) :
    (x.map y i f).over (C.inBlock C.model.axes) :=
  (x.knot_over ..).map (y.knot_over ..)
    (fun _ _ => C.inBlock_mono (x.block i).subset (h ..))
    (fun _ _ => C.inBlock_mono (x.more i).plain.block.subset ((x.specOver i).id ..))

include hv

lemma bandSplit : BandSplit C u (fun i => x.whole i (v i)) where
  split {a b c} ha hb hc p q := by
    obtain ⟨w, hr, hs⟩ := x.pocket.promo_split (retax hv) (retax ha) (retax hb)
      (retax hc) p q

    have H := x.pocket.promo_tr (retax hv) (retax hb) (retax hc)
      (retax ha) (retax hc) p le_rfl
    have K := x.pocket.promo_tr (retax hv) (retax ha) (retax hc)
      (retax ha) (retax hb) le_rfl q
    exact ⟨(fun i => x.splitting x x i (x.map_tr ..) (x.map_tr ..)
        (H.over i) (K.over i) (w i) (hr.over i) (hs.over i)),
      x.promo x hv hb hc hr, x.promo x hv ha hc hs,
      fun i => x.map_over x i (hr.over i), fun i => x.map_over x i (hs.over i)⟩

lemma buy : BandBuy u (fun i => x.whole i (v i)) where
  size ha hb := x.toSkinny.size hv ha hb
  tr ha hb hc hd p q :=
    (x.promo x hv hc hd (x.pocket.promo_tr (retax hv) (retax ha) (retax hb)
      (retax hc) (retax hd) p q)).congr (fun i => x.map_tr i _ _ _)
  split ha hb hc p q :=
    let ⟨_,hr,hs,_⟩ := (x.bandSplit hv).split ha hb hc p q
    ⟨_,hr,hs⟩

lemma quick : QuickBand u (fun i => x.whole i (v i)) :=
  .of_buy fun f => (x.comp f).buy (hv.comp f)

include x y in
lemma paid (w : ∀ i, Switch (X i) (Y i)) :
    PaidBand .lin u (fun i => (res C (X i) (Y i)).localMap (v i)) := by
  refine PaidBand.probe (x.quick hv) (y.quick hv) fun ha hd => ?_
  have core (i) : Switch (trunk C X s i) (trunk C Y s i) := (w i).crop C _
  let e (i) := ((core i).moves_same (x.more i) (y.more i)).band (v i)
  obtain ⟨_,_,hb,hc,p,q,h⟩ := x.pocket.promo_switch y.pocket (retax hv) core (retax ha) (retax hd)
  have hc' := hc.mono (Budget.speed_quick _)
  exact ⟨_,_,hb.mono (Budget.speed_quick _),hc',fun i => (e i).allows (p i),
    fun i => (e i).allows (q i), (x.promo y hv hc' hd h).congr fun i => (e i).app (p i) (q i)⟩

end Carve

namespace Skinny
variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}
variable {v : I → Place ℚ} (hx : Skinny C u X)
include hx

lemma quickBand_aux (hv : ExpLin u (fun i => (v i).size)) :
    QuickBand u (fun i => ((X i).wide C).band (v i)) := by
  obtain ⟨_,_,x⟩ := (hx.mirror v).exists_carve (sparse_mirror_skinny X v)
  exact (x.quick hv).congr fun i => ((hx.valid i).mirror_eq (v i)).obj

lemma bandSplit (hv : ExpLin u (fun i => (v i).size)) :
    BandSplit C u (fun i => ((X i).wide C).band (v i)) := by
  obtain ⟨_,_,x⟩ := (hx.mirror v).exists_carve (sparse_mirror_skinny X v)
  have e := funext fun i => ((hx.valid i).mirror_eq (v i)).obj
  rw [← e]
  exact x.bandSplit hv

lemma paid_sparse_aux (sx : Sparse X) (hy : Skinny C u Y) (sy : Sparse Y)
    (hv : ExpLin u (fun i => (v i).size))
    (w : ∀ i, Switch (X i) (Y i))
    (b : BoundedCard (fun i => {j | (X i).base j ≠ (Y i).base j})) :
    PaidBand .lin u (fun i => (res C (X i) (Y i)).localMap (v i)) := by
  obtain ⟨_,_,x,y⟩ := hx.carve_pair sx hy sy b
  exact x.paid y hv w

end Skinny
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
