module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Price
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# Pricing along witnessed arrows

Core exchange rule.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
open Ob

variable {C : Sheet} {X Y : C.Ob} {f : C.Arr} {x y : C.Cut}

private theorem graph_box (hf : f :ₒ X ⟶ Y) (hx : x ≤ X.full) (hy : y ≤ Y.full) :
    let a := f.graph ⊓ X.box Y x y
    let b := f.graph ⊔ X.box Y x y
    (X.fst Y).map a = x ⊓ f.comap y ∧ (X.inr Y).comap a = ⊥ ∧
    (X.fst Y).map b = X.full ∧ (X.inr Y).comap b = f.map x ⊔ y := by
  rcases hf with ⟨rfl,rfl⟩
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rwₒ [graph, ← map_comap, ← map_comp, fst_comp_pair, comap_pair_box, comap_id, map_id,
      inf_eq_left.mpr hx, inf_eq_left.mpr (inf_le_left.trans hx)]
  · rwₒ [graph_eq_ker, comap_inf, ← ker_comp, copair_inr, ker_neg, ker_id, bot_inf_eq]
  · rwₒ [map_sup, graph, ← im_comp, fst_comp_pair, im_id]
    exact sup_eq_left.mpr (map_le_full ..)
  · have e := comap_map (f.copair (-f.tgt.id)) (f.src.box f.tgt x y)
    rwₒ [src_copair, src_neg, src_id, inf_eq_left.mpr (box_le_full _ _ _ _), ← graph_eq_ker,
      map_copair_box, map_neg_arr, map_id, inf_eq_left.mpr hy] at e
    rwₒ [← e, ← comap_comp, copair_inr, comap_neg_arr, comap_id]
    exact inf_eq_left.mpr (sup_le (map_le_full ..) hy)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {f : D.G.Arr} {x y : D.G.Cut} {s t : ℝ}

omit [UPTheory] in
private theorem int_deg_graph {A B : D.C.Ob} (hf : D.Integral A B f) :
    D.deg (A ⊞ B) f.graph = D.d A :=
  (sub_eq_zero.mp hf.pole_zero).symm

theorem graph_price_iff :
    P.Graph Q f ↔ (f :ₒ P.base ⟶ Q.base) ∧ (P + Q).Price f.graph (D.d P.tgt) := by
  constructor
  · exact fun h => ⟨h.on, (int_deg_graph h.integral) ▸ h.wit.price⟩
  · rintro ⟨on,h⟩
    have hr : D.Rational P.tgt Q.tgt f := ⟨P.bundle,Q.bundle,on,h.reg⟩
    exact ⟨hr.pole_le_iff.mp (sub_nonpos.mpr h.le), h.wit (sub_nonneg.mp hr.pole_nonneg)⟩

theorem Graph.price_d (hf : P.Graph Q f) : (P + Q).Price f.graph (D.d P.tgt) :=
  (graph_price_iff.mp hf).2

variable [Pack.Laws F L]

theorem closed_graph (P Q : Pack F L) : IsClosed {f | P.Graph Q f} := by
  simp only [graph_price_iff, Set.ofPred_and]
  exact (Sheet.Arr.isClosed_on ..).inter ((P+Q).closed_price.preimage
    (Sheet.Arr.continuous_graph.prodMk continuous_const))

theorem graph_of_link {fs : ι → W.G.Arr}
    (arr : P.g.Arr Q.g (fun i => F.g.arr (fs i)) f)
    (iw : ∀ᶠ i in U, W.Integral (P.n i) (Q.n i) (fs i))
    (iv : ∀ᶠ i in U, V.Integral (P.src i) (Q.src i) (F.g.arr (fs i))) :
    P.Graph Q f := by
  refine graph_price_iff.mpr ⟨?_, Quote.price (xs := fun i => (fs i).graph) ?_⟩
  · exact ⟨arr.on.src.trans P.b.eta_tgt.symm, arr.on.tgt.trans Q.b.eta_tgt.symm⟩
  constructor
  · filter_upwards [iw,P.ae,Q.ae] with i h hp hq
    exact ⟨h.rational.graph, hp.1.plus hq.1, (int_deg_graph h).trans hp.1.eq⟩
  · simp only [Map.cut_graphT]
    exact iv.mono fun _ h => h.rational.graph
  · simp only [Map.cut_graphT]
    exact arr.graph
  · simp only [Map.cut_graphT]
    exact P.b.d.congr' (iv.mono fun _ h => (int_deg_graph h).symm)

variable [Price.Laws F L]

omit [Pack.Laws F L] in
theorem graph_price (hf : P.Graph Q f) (hx : P.Price x s) (hy : Q.Price y t) :
    ∃ u v, P.Price (x ⊓ f.comap y) u ∧ Q.Price (f.map x ⊔ y) v ∧ s + t ≤ u + v := by
  obtain ⟨a,b,pa,pb,h⟩ := hf.price_d.inf_sup (hx.box hy)
  obtain ⟨u,c,pu,pc,ha⟩ := pa.project
  obtain ⟨d,v,pd,pv,hb⟩ := pb.project
  obtain ⟨e1,e2,e3,e4⟩ := Sheet.Arr.graph_box hf.on hx.host hy.host
  rw [e1] at pu
  rw [e2] at pc
  rw [e3] at pd
  rw [e4] at pv
  have hc : c ≤ 0 := pc.le.trans Q.bundle.deg_bot.le
  have hd : d ≤ D.d P.tgt := pd.le.trans (D.deg_full _).le
  exact ⟨_, _, pu, pv, by linarith only [h,ha,hb,hc,hd]⟩

omit [Pack.Laws F L] in
theorem graph_exchange (hf : P.Graph Q f) (hx : P.Wit x) (hy : Q.Wit y)
    (le : D.deg P.tgt (x ⊓ f.comap y) + D.deg Q.tgt (f.map x ⊔ y) ≤
      D.deg P.tgt x + D.deg Q.tgt y) :
    P.Wit (x ⊓ f.comap y) ∧ Q.Wit (f.map x ⊔ y) :=
  let ⟨_,_,pu,pv,h⟩ := graph_price hf hx.price hy.price
  pu.wit_pair pv (le.trans h)

theorem Graph.price_map (hf : P.Graph Q f) (hx : P.Price x s) :
    Q.Price (f.map x) (s - D.deg P.tgt (x ⊓ f.ker)) := by
  obtain ⟨u,v,pu,pv,h⟩ := graph_price hf hx Q.price_bot
  rw [sup_bot_eq] at pv
  rw [add_zero] at h
  exact pv.mono (sub_le_iff_le_add'.mpr (h.trans (add_le_add pu.le le_rfl)))

theorem Graph.price_map_of_disjoint (hf : P.Graph Q f) (hx : P.Price x s) (hd : x ⊓ f.ker = ⊥) :
    Q.Price (f.map x) s := by
  simpa only [hd,P.bundle.deg_bot,sub_zero] using hf.price_map hx

theorem Graph.price_map_of_mono (hf : P.Graph Q f) (hx : P.Price x s) (hm : f.Mono) :
    Q.Price (f.map x) s :=
  hf.price_map_of_disjoint hx (by rw [hm.ker, inf_bot_eq])

theorem Graph.price_comap (hf : P.Graph Q f) (hy : Q.Price y t) :
    P.Price (f.comap y) (D.d P.tgt + t - D.deg Q.tgt (f.im ⊔ y)) := by
  obtain ⟨u,v,pu,pv,h⟩ := graph_price hf P.price_full hy
  rw [inf_eq_right.mpr (by rw [← hf.on.src]; exact f.comap_le_full y)] at pu
  rw [Sheet.Arr.map_full hf.on.src] at pv
  exact pu.mono (sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl pv.le)))

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack

end

/-!
# Compatible links

We do not assume every witnessed arrow admits a compatible
integral lift; instead establish this stronger property
for structural arrows. This is used to bootstrap composition
laws for witnessed arrows.
-/

set_option linter.unusedSectionVars false

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {R S : Pack F L}
variable {f g : D.G.Arr}

@[expose] def Linkable (P Q : Pack F L) (f : D.G.Arr) : Prop :=
  ∃ (xs : ι → W.G.Arr) (ys : ι → V.G.Arr), P.g.Arr Q.g ys f ∧
    ∀ᶠ i in U, W.Integral (P.n i) (Q.n i) (xs i) ∧
      V.Integral (P.src i) (Q.src i) (ys i) ∧ F.g.arr (xs i) = ys i

namespace Linkable

theorem pair (hf : P.Linkable Q f) (hg : P.Linkable S g) :
    P.Linkable (Q + S) (f.pair g) := by
  obtain ⟨x,_,a,ha⟩ := hf
  obtain ⟨y,_,b,hb⟩ := hg
  refine ⟨fun i => (x i).pair (y i),_,a.pair b,?_⟩
  filter_upwards [ha,hb] with i ha hb
  refine ⟨ha.1.pair hb.1,ha.2.1.pair hb.2.1,?_⟩
  rw [F.g.arr_pairT, ha.2.2, hb.2.2]
  exact ha.1.on.src.trans hb.1.on.src.symm

theorem copair (hf : P.Linkable Q f) (hg : R.Linkable Q g) :
    (P + R).Linkable Q (f.copair g) := by
  obtain ⟨x,_,a,ha⟩ := hf
  obtain ⟨y,_,b,hb⟩ := hg
  refine ⟨fun i => (x i).copair (y i),_,a.copair b,?_⟩
  filter_upwards [ha,hb] with i ha hb
  refine ⟨ha.1.copair hb.1,ha.2.1.copair hb.2.1,?_⟩
  rw [F.g.arr_copairT, ha.2.2, hb.2.2]
  exact ha.1.on.tgt.trans hb.1.on.tgt.symm

theorem plus (hf : P.Linkable Q f) (hg : R.Linkable S g) :
    (P + R).Linkable (Q + S) (f ⊞ g) := by
  obtain ⟨x,_,a,ha⟩ := hf
  obtain ⟨y,_,b,hb⟩ := hg
  refine ⟨fun i => x i ⊞ y i,_,a.plus b,?_⟩
  filter_upwards [ha,hb] with i ha hb
  refine ⟨ha.1.plus hb.1,ha.2.1.plus hb.2.1,?_⟩
  rw [F.g.arr_plusT, ha.2.2, hb.2.2]

theorem mul (hf : P.Linkable Q f) (hg : R.Linkable S g) :
    (P * R).Linkable (Q * S) (f * g) := by
  obtain ⟨x,_,a,ha⟩ := hf
  obtain ⟨y,_,b,hb⟩ := hg
  refine ⟨fun i => x i * y i,_,a.mul b,?_⟩
  filter_upwards [ha,hb] with i ha hb
  refine ⟨ha.1.mul hb.1,ha.2.1.mul hb.2.1,?_⟩
  rw [F.g.arr_mulT, ha.2.2, hb.2.2]

theorem neg (hf : P.Linkable Q f) : P.Linkable Q (-f) := by
  obtain ⟨x,_,a,h⟩ := hf
  refine ⟨fun i => -(x i),_,a.neg,?_⟩
  filter_upwards [h] with i h
  exact ⟨h.1.neg,h.2.1.neg,by rw [F.g.arr_negT,h.2.2]⟩

theorem smul {K : Type} [Field K] [W.Linear K] [V.Linear K] [D.Linear K]
    [F.Linear K] [L.Linear K] (hf : P.Linkable Q f) (k : K) : P.Linkable Q (k • f) := by
  obtain ⟨x,_,a,h⟩ := hf
  refine ⟨fun i => k • (x i),_,a.smul k,?_⟩
  filter_upwards [h] with i h
  exact ⟨h.1.smul k,h.2.1.smul k,by rw [F.g.arr_smulT,h.2.2]⟩

variable [Pack.Laws F L]

theorem graph (hf : P.Linkable Q f) : P.Graph Q f := by
  obtain ⟨x,_,a,h⟩ := hf
  refine graph_of_link (fs := x) (a.congr (h.mono fun _ h => h.2.2.symm)) (h.mono fun _ h => h.1) ?_
  filter_upwards [h] with i h
  rw [h.2.2]
  exact h.2.1

variable (P Q)

private theorem eq : P.base = P.g.tgt := P.b.eta_tgt

theorem id : P.Linkable P P.base.id := by
  rw [eq]
  refine ⟨fun i => (W.η.ob (P.n i)).id, _, .id _, ?_⟩
  filter_upwards [P.ae,P.b.bundle_src,P.b.eta_src] with i a b e
  rw [← e]
  exact ⟨W.integral_id a.1.bundle, V.integral_id b, by rw [a.2,F.g.arr_idT]⟩

theorem zero : P.Linkable Q (P.base.zero Q.base) := by
  rw [eq,eq]
  refine ⟨fun i => (W.η.ob (P.n i)).zero (W.η.ob (Q.n i)), _, .zero _ _, ?_⟩
  filter_upwards [P.ae,Q.ae,P.b.bundle_src,Q.b.bundle_src,P.b.eta_src,Q.b.eta_src]
    with i a a' b b' e e'
  rw [← e,← e']
  exact ⟨W.integral_zero a.1.bundle a'.1.bundle, V.integral_zero b b',
    by rw [a.2,a'.2,F.g.arr_zeroT]⟩

theorem swap : (P * Q).Linkable (Q * P) (P.base.swap Q.base) := by
  rw [eq,eq]
  refine ⟨fun i => (W.η.ob (P.n i)).swap (W.η.ob (Q.n i)), _, Map.UPLink.Arr.swap P.g Q.g, ?_⟩
  filter_upwards [P.ae,Q.ae,P.b.bundle_src,Q.b.bundle_src,P.b.eta_src,Q.b.eta_src]
    with i a a' b b' e e'
  rw [← e,← e']
  exact ⟨(W.isom_swap a.1.bundle a'.1.bundle).toIntegral, (V.isom_swap b b').toIntegral,
    by rw [a.2,a'.2,F.g.arr_swapT]⟩

open Sheet.Arr

theorem fst : (P + Q).Linkable P (P.base.fst Q.base) := by
  have h := (id P).copair (zero Q P)
  rwₒ [copair_zero_right,id_comp] at h
  exact h

theorem snd : (P + Q).Linkable Q (P.base.snd Q.base) := by
  have h := (zero P Q).copair (id Q)
  rwₒ [copair_zero_left,id_comp] at h
  exact h

theorem inl : P.Linkable (P + Q) (P.base.inl Q.base) := by
  have h := (id P).pair (zero P Q)
  rwₒ [pair_zero_right,comp_id] at h
  exact h

theorem inr : Q.Linkable (P + Q) (P.base.inr Q.base) := by
  have h := (zero Q P).pair (id Q)
  rwₒ [pair_zero_left,comp_id] at h
  exact h

theorem line_mono [Shifted L] {u v} (le : u ≤ v) :
    (line F L u).Linkable (line F L v) 1 := by
  refine ⟨fun _ => 1,fun _ => 1,Map.UPLink.Arr.one,Eventually.of_forall fun _ => ?_⟩
  have h := W.integral_id W.bundle_one
  have k := ((V.place none).mono le).toIntegral
  rw [W.η.ob_one, Ob.id_one] at h
  rw [((V.place none).isLine u).eta, Ob.id_one] at k
  exact ⟨h,k,F.g.arr_one⟩

end Linkable
end OAI.NumberTheory.BSD.RADCOM.Diag.Pack

end

/-!
# Witnessed graph operations

First biproduct of arrows: split the desired graph
into two pieces priced by the input witnesses.
Composition then follows by another application of the pricing
rule. Tensor products reduce to tensor by identity.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
open Ob

variable {C : Sheet} {X Y Z T : C.Ob} {f g : C.Arr}

private theorem graph_plus (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Z ⟶ T) :
    let a := (X.inl Z ⊞ Y.inl T).map f.graph
    let b := (X.inr Z ⊞ Y.inr T).map g.graph
    a ⊓ b = ⊥ ∧ a ⊔ b = (f ⊞ g).graph := by
  let p := (X ⊞ Z).id.pair (f ⊞ g)
  have m : p.Mono := (mono_id _).pair_left _
  have a : p.map (X.inl Z).im = (X.inl Z ⊞ Y.inl T).map f.graph := by
    dsimp [p]
    rwₒ [← im_comp,pair_comp,id_comp,plus_inl, hf.tgt,hg.tgt, graph, ← im_comp,plus_pair,comp_id]
  have b : p.map (X.inr Z).im = (X.inr Z ⊞ Y.inr T).map g.graph := by
    dsimp [p]
    rwₒ [← im_comp,pair_comp,id_comp,plus_inr, hf.tgt,hg.tgt, graph, ← im_comp,plus_pair,comp_id]
  dsimp only
  rw [← a,← b,← m.map_inf, disjoint_iff.mp (disjoint_im_inl_inr ..), map_bot,
    ← map_sup, sup_im_inl_inr, map_full (f := p) (by dsimp [p]), graph,src_plus,hf.src,hg.src]
  exact ⟨rfl,rfl⟩

private theorem On.pack_graph_comp_map (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z) :
    (X.id ⊞ g).map f.graph = (g ⊚ f).graph := by
  rwₒ [graph,← im_comp,plus_pair,id_comp,graph,src_comp]

private theorem graph_comp_disjoint (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Y ⟶ Z) :
    f.graph ⊓ (X.id ⊞ g).ker = ⊥ := by
  rwₒ [graph, ← map_comap, ← ker_comp, plus_pair, id_comp, ker_pair, ker_id, bot_inf_eq, map_bot]

variable [C.Tensor] [C.Rectangle]

private theorem graph_mul_id (hf : f :ₒ X ⟶ Y) (Z : C.Ob) :
    (X.plusMul Y Z).map (f.graph * Z.full) = (f * Z.id).graph := by
  rwₒ [graph, ← im_id, ← im_mul, ← im_comp, plusMul_pair, graph, src_mul, src_id, id_mul]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {R S : Pack F L}
variable [Pack.Laws F L] [Price.Laws F L]
variable {f g : D.G.Arr}

open Sheet.Arr

omit [Pack.Laws F L] in
public theorem Price.sup_of_disjoint {x y} {s t} (hx : P.Price x s) (hy : P.Price y t)
    (hd : x ⊓ y = ⊥) : P.Price (x ⊔ y) (s + t) := by
  obtain ⟨_,_,a,b,h⟩ := hx.inf_sup hy
  rw [hd] at a
  exact b.mono (h.trans (add_le_of_nonpos_left (a.le.trans P.bundle.deg_bot.le)))

private theorem graph_plus (hf : P.Graph Q f) (hg : R.Graph S g) :
    (P + R).Graph (Q + S) (f ⊞ g) := by
  obtain ⟨hd, h⟩ := Sheet.Arr.graph_plus hf.on hg.on
  rw [graph_price_iff, base_plus,base_plus,tgt_plus,D.d_plus]
  refine ⟨hf.on.plus hg.on, ?_⟩
  rw [← h]
  exact Price.sup_of_disjoint
    (((Linkable.inl P R).plus (Linkable.inl Q S)).graph.price_map_of_mono hf.price_d (by wt))
    (((Linkable.inr P R).plus (Linkable.inr Q S)).graph.price_map_of_mono hg.price_d (by wt)) hd

private theorem graph_comp (hg : Q.Graph R g) (hf : P.Graph Q f) :
    P.Graph R (g ⊚ f) := by
  rw [graph_price_iff,← hf.on.pack_graph_comp_map hg.on]
  exact ⟨hg.on.comp hf.on, (graph_plus (Linkable.id P).graph hg).price_map_of_disjoint
    hf.price_d (graph_comp_disjoint hf.on hg.on)⟩

private theorem graph_mul_id (hf : P.Graph Q f) (R : Pack F L) :
    (P * R).Graph (Q * R) (f * R.base.id) := by
  have pm : ((P + Q)*R).Graph (P*R + Q*R) (P.base.plusMul Q.base R.base) :=
    (((Linkable.fst P Q).mul (Linkable.id R)).pair
      ((Linkable.snd P Q).mul (Linkable.id R))).graph
  have h := pm.price_map_of_mono (hf.price_d.mul R.price_full) (by wt)
  rw [Sheet.Arr.graph_mul_id hf.on,len_graph,hf.on.src] at h
  rw [graph_price_iff,base_mul,base_mul,tgt_mul,D.d_mul P.bundle, add_comm (_ * D.d _)]
  exact ⟨hf.on.mul (by wt), h⟩

private theorem graph_id_mul (P : Pack F L) (hg : R.Graph S g) :
    (P * R).Graph (P * S) (P.base.id * g) := by
  have h := graph_comp (graph_comp (Linkable.swap S P).graph (graph_mul_id hg P))
    (Linkable.swap P R).graph
  have og := hg.on
  rwₒ [Ob.swap_nat_on og (show P.base.id :ₒ P.base ⟶ P.base by wt),
    comp_assoc, Ob.swap_swap,comp_id] at h
  exact h

private theorem graph_mul (hf : P.Graph Q f) (hg : R.Graph S g) :
    (P * R).Graph (Q * S) (f * g) := by
  have h := graph_comp (graph_mul_id hf S) (graph_id_mul P hg)
  rwa [← comp_mul_comp hf.on.src.symm hg.on.tgt, comp_id hf.on.src,id_comp hg.on.tgt] at h

private theorem graph_pair (hf : P.Graph Q f) (hg : P.Graph R g) :
    P.Graph (Q + R) (f.pair g) := by
  have h := graph_comp (graph_plus hf hg) ((Linkable.id P).pair (Linkable.id P)).graph
  have ofl := hf.on
  have og := hg.on
  rwₒ [plus_pair, comp_id,comp_id] at h
  exact h

private theorem graph_add (hf : P.Graph Q f) (hg : P.Graph Q g) :
    P.Graph Q (f + g) := by
  have h := graph_comp ((Linkable.id Q).copair (Linkable.id Q)).graph (graph_pair hf hg)
  rwa [copair_pair hf.on.tgt hg.on.tgt,id_comp hf.on.tgt,id_comp hg.on.tgt] at h

private theorem graph_neg (hf : P.Graph Q f) : P.Graph Q (-f) := by
  have h := graph_comp hf (Linkable.id P).neg.graph
  rwa [comp_neg, comp_id hf.on.src] at h

public theorem lawsGraph : Graph.Laws F L where
  price_iff := graph_price_iff
  closed := closed_graph
  of_link := graph_of_link
  price := graph_price
  exchange := graph_exchange
  id P := (Linkable.id P).graph
  zero P Q := (Linkable.zero P Q).graph
  one := by simpa only [base_one, Ob.id_one] using (Linkable.id (1 : Pack F L)).graph
  fst P Q := (Linkable.fst P Q).graph
  snd P Q := (Linkable.snd P Q).graph
  inl P Q := (Linkable.inl P Q).graph
  inr P Q := (Linkable.inr P Q).graph
  comp := graph_comp
  plus := graph_plus
  mul := graph_mul
  add := graph_add
  neg := graph_neg
  sub hf hg := graph_add hf (graph_neg hg)
  pair := graph_pair
  copair {P Q R f g} hf hg := by
    have h := graph_comp ((Linkable.id R).copair (Linkable.id R)).graph (graph_plus hf hg)
    rwa [copair_plus hf.on.tgt hg.on.tgt,id_comp hf.on.tgt,id_comp hg.on.tgt] at h
  smul {_ _ _ _ _ _ _ P _ _} hf k := by
    have h := graph_comp hf ((Linkable.id P).smul k).graph
    rwa [comp_smul, comp_id hf.on.src] at h
  shift hf u := by
    simpa only [base_line,Ob.id_one,one_mul,shift] using graph_id_mul (line F L u) hf
  line_mono le := (Linkable.line_mono le).graph

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
