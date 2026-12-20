module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Graph
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight

/-!
# Tight arrows, isometries, and `Same`

The pricing rule specializes to transport on the interval
from kernel to image. In particular, we have witnessed-arrow
cancellation analogous to the Chart calculus.
-/

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
open Sheet.Arr
variable {R S : Pack F L} {f g : D.G.Arr} {x y : D.G.Cut} {t : ℝ}

private theorem d_eq (A : D.C.Ob) : D.chart.d A = D.d A := D.deg_full _

variable [ChartTheory] [Pack.Laws F L] [Price.Laws F L] [Graph.Laws F L]

private theorem Graph.ci (h : P.Graph Q f) : D.chart.Integral P.tgt Q.tgt f :=
  D.chart_integral.mpr h.integral

section Tight

private theorem tight_id (P : Pack F L) : P.Tight P P.base.id :=
  ⟨.id P, (D.chart_law.isom_id P.bundle).toTight⟩

private theorem tight_plus (hf : P.Tight Q f) (hg : R.Tight S g) :
    (P + R).Tight (Q + S) (f ⊞ g) :=
  ⟨hf.graph.plus hg.graph, hf.tight.plus D.chart_law hg.tight⟩

private theorem tight_mul (hf : P.Tight Q f) (hg : R.Tight S g) :
    (P * R).Tight (Q * S) (f * g) := by
  obtain ⟨i,a⟩ := D.chart_tight.mp hf.tight
  obtain ⟨j,b⟩ := D.chart_tight.mp hg.tight
  refine ⟨hf.graph.mul hg.graph, D.chart_tight.mpr ⟨i.mul j, ?_⟩⟩
  rw [tgt_mul,tgt_mul,i.lift_mul j, im_mul]
  exact a.mul b Q.bundle S.bundle

private theorem price_comap (h : P.Tight Q f) (hy : y ≤ f.im) :
    P.Price (f.comap y) (D.deg P.tgt f.ker + t) ↔ Q.Price y t := by
  constructor
  · intro hx
    have a := h.graph.price_map hx
    rwa [map_comap_of_le hy, inf_eq_right.mpr (ker_le_comap ..), add_sub_cancel_left] at a
  · intro hy'
    have a := h.graph.price_comap hy'
    have e : D.deg P.tgt f.ker + D.deg Q.tgt f.im = D.d P.tgt :=
      h.tight.deg_ker_im.trans (d_eq _)
    rwa [sup_eq_left.mpr hy, ← e, add_right_comm, add_sub_cancel_right] at a

private theorem wit_comap (h : P.Tight Q f) (hy : y ≤ f.im) :
    P.Wit (f.comap y) ↔ Q.Wit y := by
  have e (hr : D.Reg Q.tgt y) :
      D.deg P.tgt (f.comap y) = D.deg P.tgt f.ker + D.deg Q.tgt y :=
    h.tight.deg_comap D.chart_law hr hy
  constructor
  · intro hx
    exact ⟨(price_comap h hy).mp (e ((h.tight.reg_comap_iff D.chart_law hy).mp hx.reg) ▸ hx.price)⟩
  · exact fun w => ⟨by rw [e w.reg, price_comap h hy]; exact w.price⟩

private theorem wit_map (h : P.Tight Q f) (m : f.Mono) (hx : x ≤ P.base.full) :
    Q.Wit (f.map x) ↔ P.Wit x := by
  rw [← wit_comap h (map_le_im ..), m.comap_map (by rw [h.on.src]; exact hx)]

private theorem le_im (h : P.Tight Q f) (e : f.Epi) (hy : y ≤ Q.base.full) : y ≤ f.im :=
  by rw [e.im,h.on.tgt]; exact hy

private theorem cancel_mono (hg : Q.Tight R g) (m : g.Mono)
    (on : f :ₒ P.base ⟶ Q.base) (h : P.Graph R (g ⊚ f)) : P.Graph Q f := by
  refine ⟨D.chart_integral.mp ((hg.tight.integral_post D.chart_law m on.tgt).mp h.ci), ?_⟩
  rw [← wit_map (tight_plus (tight_id P) hg) ((P.base.mono_id).plus m)
    (by rw [base_plus]; exact on.graph_le_full), ← hg.on.graph_comp_map on]
  exact h.wit

private theorem cancel_epi (hf : P.Tight Q f) (e : f.Epi)
    (on : g :ₒ Q.base ⟶ R.base) (h : P.Graph R (g ⊚ f)) : Q.Graph R g := by
  refine ⟨D.chart_integral.mp ((hf.tight.integral_pre D.chart_law e on.src).mp h.ci), ?_⟩
  have h' := tight_plus hf (tight_id R)
  rw [← wit_comap h' (le_im h' (e.plus R.base.epi_id)
    (by rw [base_plus]; exact on.graph_le_full)), ← on.graph_comp_comap hf.on]
  exact h.wit

public theorem lawsTight : Tight.Laws F L where
  ker h := (wit_comap h bot_le).mpr (wit_bot _)
  im h := by rw [← wit_comap h le_rfl, comap_im,h.on.src]; exact wit_full _
  price_map_iff {P _ _ _ _} h m hx := by
    rw [← price_comap h (map_le_im ..), m.comap_map (by rw [h.on.src]; exact hx),
      m.ker,P.bundle.deg_bot,zero_add]
  price_comap_iff h e hy := by rw [add_comm, price_comap h (le_im h e hy)]
  wit_map h m hx := (wit_map h m hx.le).mpr hx
  wit_comap h e hy := (wit_comap h (le_im h e hy.le)).mpr hy
  wit_map_iff := wit_map
  wit_comap_iff h e hy := wit_comap h (le_im h e hy)
  cancel_mono := cancel_mono
  cancel_epi := cancel_epi
  id := tight_id
  plus := tight_plus
  mul := tight_mul
  shift h u := by
    simpa only [base_line, Ob.id_one, one_mul, shift] using tight_mul (tight_id (line F L u)) h
  comp_of_mono hg hf m := ⟨hg.graph.comp hf.graph, hg.tight.comp_mono D.chart_law m hf.tight⟩
  comp_of_epi hg hf e := ⟨hg.graph.comp hf.graph, hg.tight.comp_epi D.chart_law hf.tight e⟩
  of_split_mono hf hg h := ⟨hf, hf.ci.tight_section D.chart_law hg.ci h⟩
  of_split_epi hf hg h := ⟨hf, hf.ci.tight_retraction D.chart_law hg.ci h⟩

end Tight

variable [Tight.Laws F L]

private theorem isom_id (P : Pack F L) : P.Isom P P.base.id :=
  ⟨.id _, P.base.iso_id⟩

private theorem of_chart (h : P.Graph Q f) (i : D.chart.Isom P.tgt Q.tgt f) :
    P.Isom Q f :=
  ⟨⟨h,i.toTight⟩, i.iso⟩

private theorem isom_inv (h : P.Isom Q f) : Q.Isom P f.inv := by
  refine of_chart (h.toTight.cancel_mono h.iso.mono (by have := h.on; wt) ?_) (h.isom.inv D.chart_law)
  rw [h.iso.comp_inv,h.on.tgt]; exact .id _

private theorem of_match (h : P.Graph Q f) (m : D.chart.Match P.tgt Q.tgt f) : P.Isom Q f :=
  of_chart h (h.ci.isom D.chart_law m.iso (m.d_eq D.chart_law).le)

public theorem lawsIsom : Isom.Laws F L where
  id := isom_id
  inv := isom_inv
  comp hg hf := of_chart (hg.graph.comp hf.graph) (hg.isom.comp D.chart_law hf.isom)
  plus h k := ⟨h.toTight.plus k.toTight,h.iso.plus k.iso⟩
  mul h k := ⟨h.toTight.mul k.toTight,h.iso.mul k.iso⟩
  shift h u := ⟨h.toTight.shift u,h.iso⟩
  of_le h i le := of_chart h (h.ci.isom D.chart_law i (by rwa [d_eq,d_eq]))
  one := by simpa only [base_one,Ob.id_one] using isom_id (1 : Pack F L)
  swap P Q := of_chart (Linkable.swap P Q).graph (D.chart_monoidal.swap P.bundle Q.bundle)
  plusSwap P Q := of_chart ((Graph.snd P Q).pair (.fst P Q)) (D.chart_law.isom_plusSwap P.bundle Q.bundle)
  plusAssoc P Q R := by
    apply of_chart _ (D.chart_law.isom_plusAssoc P.bundle Q.bundle R.bundle)
    have a := Graph.fst (P + Q) R
    have b := Graph.snd (P + Q) R
    rw [base_plus] at a b
    exact ((Graph.fst P Q).comp a).pair (((Graph.snd P Q).comp a).pair b)
  map_price h hx := h.graph.price_map_of_mono hx h.iso.mono
  map_wit h := h.toTight.wit_map h.iso.mono
  plusMul P Q R := of_match
    (((Graph.fst P Q).mul (.id R)).pair ((Graph.snd P Q).mul (.id R)))
    (D.chart_monoidal.plusMul P.bundle Q.bundle R.bundle)
  mulPlus P Q R := of_match
    (((Graph.id P).mul (.fst Q R)).pair ((Graph.id P).mul (.snd Q R)))
    (D.chart_monoidal.mulPlus P.bundle Q.bundle R.bundle)

variable [Isom.Laws F L]

section Same

private theorem same_isom (h : P.Same Q) : P.Isom Q P.base.id :=
  .of_le h.graph (Ob.iso_id _) (by rw [h.eq])

private theorem same_of (h : P.Isom Q P.base.id) : P.Same Q :=
  ⟨D.chart_isom_eq h.isom,h.graph⟩

private theorem same_symm (h : P.Same Q) : Q.Same P := by
  apply same_of
  have e : P.base.id.inv = P.base.id :=
    P.base.iso_id.inv_eq_of_left rfl (comp_id rfl)
  rw [← h.base,← e]
  exact (same_isom h).inv

private theorem same_mul (h : P.Same Q) (k : R.Same S) :
    (P*R).Same (Q*S) := by
  apply same_of
  rw [base_mul,Ob.id_mul]
  exact (same_isom h).mul (same_isom k)

private theorem same_trans (h : P.Same Q) (k : Q.Same R) : P.Same R := by
  have i := (same_isom k).comp (same_isom h)
  rw [id_comp h.base] at i
  exact same_of i

private theorem same_price (h : P.Same Q) (hx : P.Price x t) : Q.Price x t := by
  simpa only [Ob.map_id,inf_eq_left.mpr hx.host] using (same_isom h).map_price hx

private theorem same_wit (h : P.Same Q) (hx : P.Wit x) : Q.Wit x := by
  simpa only [Ob.map_id,inf_eq_left.mpr hx.le] using (same_isom h).map_wit hx

private theorem same_graph (h : P.Same R) (k : Q.Same S) (hf : P.Graph Q f) : R.Graph S f := by
  have i := (k.graph.comp hf).comp (same_symm h).graph
  rwa [id_comp hf.on.tgt, comp_id (hf.on.src.trans h.base)] at i

private theorem same_tight (h : P.Same R) (k : Q.Same S) (hf : P.Tight Q f) : R.Tight S f :=
  ⟨same_graph h k hf.graph, by rw [← h.eq,← k.eq]; exact hf.tight⟩

private theorem same_refl (P : Pack F L) : P.Same P := ⟨rfl,.id _⟩

private theorem same_move [Shifted L] (u) (P : Pack F L) :
    (line F L u * P).Same (P * line F L u) := by
  apply same_of
  simpa only [base_mul,base_line,one_mul,Ob.swap_one_left] using Isom.swap (line F L u) P

public theorem lawsSame : Same.Laws F L where
  refl := same_refl
  symm := same_symm
  trans := same_trans
  isom := same_isom
  of_isom := same_of
  of_graph h k := same_of ⟨.of_split_mono h k (id_comp rfl), Ob.iso_id _⟩
  price := same_price
  wit := same_wit
  price_iff h := ⟨same_price h,same_price (same_symm h)⟩
  wit_iff h := ⟨same_wit h,same_wit (same_symm h)⟩
  plus h k := by
    apply same_of
    rw [base_plus,← id_plus_id]
    exact (same_isom h).plus (same_isom k)
  mul := same_mul
  shift h _ := same_mul (same_refl _) h
  shift_mul P Q u v := by
    simpa only [shift,line_add,mul_assoc] using
      same_mul (same_refl (line F L u)) (same_mul (same_move v P) (same_refl Q))
  shift_plus P Q u := by
    apply same_of
    simpa only [shift,base_mul,base_line,base_plus,one_mul,Ob.one_mulPlus] using
      Isom.mulPlus (line F L u) P Q
  graph_congr := same_graph
  arr_congr h k hf := ⟨by rw [← h.eq,← k.eq]; exact hf.on, same_graph h k hf.graph⟩
  tight_congr := same_tight
  isom_congr h k hf := ⟨same_tight h k hf.toTight,hf.iso⟩

end Same

public theorem lawsArr : Arr.Laws F L where
  lift h := ⟨D.lift_on .., by rw [h.integral.eta_lift]; exact h⟩
  id P := ⟨by wt, by rw [D.η.arr_idT]; exact .id P⟩
  zero P Q := ⟨by wt, by rw [D.η.arr_zeroT]; exact .zero P Q⟩
  one := ⟨by rw [tgt_one]; wt, by rw [D.η.arr_one]; exact .one⟩
  comp hg hf := ⟨hg.on.comp hf.on, by
    rw [D.η.arr_compT (hf.on.tgt.trans hg.on.src.symm)]
    exact hg.graph.comp hf.graph⟩
  plus h k := ⟨h.on.plus k.on, by rw [D.η.arr_plusT]; exact h.graph.plus k.graph⟩
  mul h k := ⟨h.on.mul k.on, by rw [D.η.arr_mulT]; exact h.graph.mul k.graph⟩
  add h k := ⟨by have := h.on; wt, by rw [D.η.arr_addT (h.on.par k.on)]; exact h.graph.add k.graph⟩
  neg h := ⟨h.on.neg, by rw [D.η.arr_negT]; exact h.graph.neg⟩
  sub h k := ⟨by have := h.on; wt, by rw [D.η.arr_subT (h.on.par k.on)]; exact h.graph.sub k.graph⟩
  inv h i := ⟨by have := h.on; wt, by
    rw [D.η.arr_invT i]
    exact (Isom.of_le h.graph (D.η.iso_arrT i) (D.d_iso h.on i).ge).inv.graph⟩
  smul h k := ⟨h.on.smul k, by rw [D.η.arr_smulT]; exact h.graph.smul k⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
