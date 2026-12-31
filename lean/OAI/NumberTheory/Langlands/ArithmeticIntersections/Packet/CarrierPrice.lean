module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CarrierOpt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Needle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Fresh-invariant regularization of seam carrier cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise in
lemma Apart.realize {α β : Type*} [MulAction Sym α] [MulAction Sym β]
    {x : α} {y : β} {g : Sym} (h : Apart x y) (k : Apart (g • x) y) :
    ∃ f : Sym, f • x = g • x ∧ f • y = y := by
  obtain ⟨s,t,ls,lt,sx,ty,d⟩ := h
  obtain ⟨u,v,lu,lv,ux,vy,d'⟩ := k
  have xx := ux.smul g⁻¹
  rw [inv_smul_smul] at xx
  have a := sx.inter xx ls (lu.smul _)
  have b := ty.inter vy lt lv
  obtain ⟨f,r,z⟩ := (ls.inter_left (g⁻¹ • u)).extend_fix (lt.inter_left v)
    (fun w => g • w.val) ((MulAction.injective g).comp Subtype.val_injective)
    (fun _ => rfl) (d.mono Set.inter_subset_left Set.inter_subset_left)
    (fun w hw => Set.disjoint_left.mp d' (Set.mem_inv_smul_set_iff.mp w.property.2) hw.2)
  exact ⟨f,a.smul_eq (fun w hw => r ⟨w,hw⟩),b f z⟩

namespace Slots

open Langlands

open _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R : Chart G ι} {F : MP G ι}
variable {W : Chart G ι → Cut S} {x y a : Cut S}

lemma Generated.price [Infinite ι] (h : A.Generated)
    (hw : A.Invariant P.width W) (hf : F.mass = Q.width) :
    ∃ c, A.CarrierCost P.width W Q c ∧
      ∀ i y, Apart P Q → Apart P y → c i y = A.toll W P Q F i y := by
  choose r hr using fun y : Cut S => P.supported.relocate (Q.supported.prod y.supported)
  let c := fun i y => A.toll W (r y • P) Q F i y
  have eq (i) {y} {g : Sym} (dq : Apart (g • P) Q) (dy : Apart (g • P) y) :
      c i y = A.toll W (g • P) Q F i y := by
    let k := g * (r y)⁻¹
    have kk : k • r y • P = g • P := by rw [show k = g * _ from rfl,mul_smul,inv_smul_smul]
    obtain ⟨f,hf',fix⟩ := (hr y).realize (kk.symm ▸ dq.prod dy)
    have fq : f • Q = Q := congrArg Prod.fst fix
    have fy : f • y = y := congrArg Prod.snd fix
    dsimp only [c]
    rw [h.mobile.toll_smul f (hw.smul (P.width_smul _) _), hf',kk,fq,fy]
  refine ⟨c,⟨fun _ _ _ => A.toll_nonneg ..,?_,?_,?_,?_⟩,?_⟩
  · intro i
    refine (LipschitzOnWith.of_le_add_mul
      ⟨max (P.width - F.mass) 0 / zMass i,div_nonneg (le_max_right ..) (zMass_pos i).le⟩
      ?_).continuousOn
    intro x hx y hy
    obtain ⟨g,d⟩ := P.supported.relocate (Q.supported.prod (x.supported.prod y.supported))
    rw [eq _ d.fst d.snd.fst, eq _ d.fst d.snd.snd]
    have t := h.toll_le d.fst hx hy d.snd.fst d.snd.snd W F i
    rw [Chart.width_smul] at t
    exact t
  · intro i x y hx hy
    obtain ⟨g,d⟩ := P.supported.relocate (Q.supported.prod (x.supported.prod y.supported))
    have u := d.snd.fst
    have v := d.snd.snd
    rw [eq _ d.fst (u.supK v),eq _ d.fst (u.infK v),eq _ d.fst u,eq _ d.fst v]
    exact h.mobile.toll_submod d.fst hx hy u v W F i
  · intro i k a ha x hx
    obtain ⟨g,d⟩ := P.supported.relocate (Q.supported.prod
      ((k • Q).supported.prod (a.supported.prod x.supported)))
    have t : A.Act (g • P) Q (k • Q) a := ⟨h,ha.horizontal,d.fst,d.snd.fst,d.snd.snd.fst⟩
    have dx := d.snd.snd.snd
    have dq := t.dr.smul k⁻¹
    have dy := (t.da.imageK dx).smul k⁻¹
    rw [← mul_smul,inv_smul_smul] at dq
    rw [← mul_smul] at dy
    symm
    rw [eq _ t.dp dx,t.toll_eq ha (hw.has (P.width_smul _))
          (hw.supports (P.width_smul _)) hx dx,
        h.mobile.toll_smul k⁻¹ (hw.smul (P.width_smul _) _),
        inv_smul_smul, ← mul_smul, eq _ dq dy]
  · intro x hx
    have d := hr x
    exact (h.carried_iff_toll d.fst.symm (hw.has (P.width_smul _)) hx.has).mp
      (hx.carried (Chart.apart_iff.mp d.fst) d.snd (P.width_smul _) hf)
  · intro i y
    simpa only [one_smul] using eq i (y := y) (g := 1)

lemma Generated.floating [Infinite ι] (h : A.Generated)
    (d : A.CGrid P.width W Q.width)
    (hw : A.Invariant P.width W) (hf : F.mass = Q.width) (dq : Apart P Q) :
    ∃ k, A.Inv Q k ∧ (∀ y, A.Carrier P.width W Q y → k ≤ y) ∧
      ∃ X : ZIdx → Cut S, (∀ i, A.Inv Q (X i)) ∧
        Tendsto (fun i => (X i).gap k) thinU.f (𝓝 0) ∧
        (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (W P)) ≤
          (A.zObj 1 Q).cyl (A.zObj 1 (P.cut F)) (zCut 1 X) := by
  obtain ⟨c,hc,eq⟩ := h.price hw hf
  obtain ⟨k,hk,kle,X,hx,cost,gap⟩ := hc.optimize h.mobile d
  refine ⟨k,hk,kle,X,hx,gap,?_⟩
  have q := A.zRep_zObj 1 Q
  have v := q.hi.of_le (.of_forall fun i => (hx i).has.2)
  refine (h.toll_iff dq.symm (hw.has rfl) v (q.has v (.of_forall fun i => (hx i).has))).mp ?_
  exact cost.congr (fun i => eq _ _ dq ((hx i).apart h.mds dq))

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
