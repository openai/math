module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Lift
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Sum
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Witness
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Display
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Arrows on lifts

Apply lift pricing to graphs to obtain integrality. Then check
surjectivity via joint spanning of two graphs.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR
universe u

/-! ## Spanning -/

def Spans {W : Coh} (A : W.C.Ob) (X Y : W.G.Cut) : Prop :=
  W.sat A X ⊔ W.sat A Y = A.full

section
variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut}

lemma spans_iff (x : W.Reg A X) (y : W.Reg A Y) :
    Spans A X Y ↔ X ⊔ Y = (W.η.ob A).full ∧ Loom.Equality A X Y := by
  unfold Spans Loom.Equality
  have v := W.charge.val (W.sat A X) (W.sat A Y)
  rw [← x.sat_inf y, W.charge_sat, W.charge_sat, W.charge_sat] at v
  constructor
  · intro h
    have u := x.eta_sup_sat y
    rw [h, W.η.cut_fullT] at u
    refine ⟨u.symm, ?_⟩
    rw [h] at v
    rw [← u, W.deg_full]
    exact v
  · rintro ⟨u,e⟩
    rw [u,W.deg_full] at e
    apply W.eq_of_charge_le (sup_le x.sat_le y.sat_le) le_rfl
    · rw [x.eta_sup_sat y, u, W.η.cut_fullT]
    · exact (add_left_cancel (e.trans v.symm)).le

lemma Spans.map (h : Spans A X Y) (x : W.Reg A X) (y : W.Reg A Y)
    {d} (i : W.Isom A B d) : Spans B (d.map X) (d.map Y) := by
  unfold Spans at *
  have j := W.lift_on A B d
  rw [← i.eta_lift, x.sat_map_of_iso j i.iso_lift,
    y.sat_map_of_iso j i.iso_lift, ← Arr.map_sup,
    h, Arr.map_full j.src, i.iso_lift.epi.im, j.tgt]

lemma epi_iff [W.Strict] {f : W.C.Arr} (hf : f :ₒ A ⟶ B) (b : W.Bundle B) :
    f.Epi ↔ Spans (A ⊞ B) (W.η.arr f).graph (W.η.arr (A.zero B)).graph := by
  rw [Spans, W.sat_graph hf b, W.sat_graph (f := A.zero B) (by wt) b]
  have m : (A.snd B).map f.graph = f.im := by
    rwₒ [Arr.graph, ← Arr.im_comp, Arr.snd_comp_pair]
  have k : (A.zero B).graph = (A.snd B).ker := by
    rwₒ [Arr.graph, Arr.pair_zero_right, Arr.comp_id]
    simp [Ob.ker_snd, Ob.im_inl]
  have e : (A.snd B).comap f.im = f.graph ⊔ (A.zero B).graph := by
    rw [← m, Arr.comap_map, Ob.src_snd, inf_eq_left.mpr hf.graph_le_full, k, sup_comm]
  rw [← e, ← show (A.snd B).comap B.full = (A ⊞ B).full by
      rw [Arr.comap_full (Ob.tgt_snd A B), Ob.src_snd],
    (A.epi_snd B).comap_inj (by wt) (by wt), Arr.Epi, hf.tgt]

end

/-! ## Graph through distributivity -/

lemma graph_dist {D : Coh} {X Y : D.G.Ob} (S : D.G.Ob)
    {f : D.G.Arr} (h : f :ₒ X ⟶ Y) :
    (S.mulPlus X Y).map (S.full * f.graph) = (S.id*f).graph := by
  rwₒ [Arr.graph, Arr.graph, ← Ob.im_id, ← Arr.im_mul, ← Arr.im_comp,
    Ob.mulPlus_pair, ← Ob.id_mul, Arr.src_mul, Ob.src_id]

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
local notation "ℓ" => p.loom Φ c S ρ P
local notation "s" => D.η.ob S
variable [D.Here] [Φ.Optimal] [Shifted L] [FreeUl U] [BareTheory.{u}]
variable {A A' : Part L} {B B' : ZSeq G ι → D.C.Ob} {X X' : D.C.Ob}
variable (hp : p.Valid Φ c S ρ P)
include hp

namespace Spool.Lifts

/-- Two cuts of exact price that span vertically also span on slot. -/
lemma spans (h : p.Lifts Φ c A B X) {x y : D.G.Cut}
    (hx : A.Wit x) (hy : A.Wit y)
    (rx : D.Reg (B 1) x) (ry : D.Reg (B 1) y)
    (dx : D.deg X ((s).full * x) = (ℓ).bill (len x) (D.deg (B 1) x))
    (dy : D.deg X ((s).full * y) = (ℓ).bill (len y) (D.deg (B 1) y))
    (e : Spans (B 1) x y) :
    Spans X ((s).full * x) ((s).full * y) := by
  obtain ⟨u,v⟩ := (spans_iff rx ry).mp e
  have su : (s).full * x ⊔ (s).full * y = (D.η.ob X).full := by
    rw [← Cut.mul_sup_cut, u, h.placed.eta, ← Ob.full_mul, h.eta hp]
  refine (spans_iff (h.lower hp hx rx).1 (h.lower hp hy ry).1).mpr ⟨su,?_⟩
  have w := h.degree_inf hp hx hy rx ry dx dy v
  have rank : len (x ⊓ y) + len (x ⊔ y) = len x + len y :=
    Length.toCharge.val ..
  rw [u] at rank
  change _ + D.r (B 1) = _ at rank
  rw [Loom.Equality, u, D.deg_full] at v
  rw [Loom.Equality, w, su, D.deg_full, dx, dy, h.degree hp]
  unfold Loom.bill
  rw [add_add_add_comm, ← add_mul, ← add_mul, rank, v, add_mul, add_mul, add_add_add_comm]

section
variable (hx : p.Lifts Φ c A B X) (hy : p.Lifts Φ c A' B' X')
variable {Z : D.C.Ob} {f : D.C.Arr}
include hx hy

/-- In the sum, graph cylinder has exact price. -/
lemma graph_price
    (hz : p.Lifts Φ c (A+A') (fun z => B z ⊞ B' z) Z)
    (iso : D.Isom Z (X ⊞ X') ((s).mulPlus A.base A'.base))
    (hf : Loom.Wired A B A' B' f) :
    let x := (D.η.arr f).graph
    D.Reg (B 1 ⊞ B' 1) x ∧
    D.Reg Z ((s).full * x) ∧
    D.deg Z ((s).full * x) = (ℓ).bill (len x) (D.deg (B 1 ⊞ B' 1) x) ∧
    D.Integral X X' ((s).id * D.η.arr f) := by
  have r := D.reg_graph hf.on (hx.placed.bundle 1) (hy.placed.bundle 1)
  obtain ⟨t,b⟩ := hz.lower hp hf.graph.wit r
  have u := iso.reg_map t
  have d := iso.deg_map t
  rw [graph_dist _ hf.graph.on] at u d
  have q : D.Rational X X' ((s).id * D.η.arr f) := by
    refine ⟨hx.bundle,hy.bundle,?_,u⟩
    rw [hx.eta hp, hy.eta hp]
    exact .mul (by wt) hf.graph.on
  have len_eq : len (D.η.arr f).graph = D.r (B 1) := by
    rwₒ [Arr.len_graph, D.η.src_arr]
    rw [hf.on.src]
    rfl
  refine ⟨r,t,le_antisymm ?_ b,?_⟩
  · rw [len_eq, D.deg_graph hf.on (hy.placed.bundle 1), ← hx.degree hp, ← d]
    exact sub_nonneg.mp q.pole_nonneg
  · apply q.pole_le_iff.mp
    rw [pole, d, sub_nonpos]
    rw [len_eq, D.deg_graph hf.on (hy.placed.bundle 1), ← hx.degree hp] at b
    exact b

public theorem wire (hf : Loom.Wired A B A' B' f) :
    D.Integral X X' ((s).id * D.η.arr f) := by
  obtain ⟨_, hz, iso⟩ := hx.sum hp hy
  exact (hx.graph_price hp hy hz iso hf).2.2.2

lemma epi_one (hf : Loom.Wired A B A' B' f) (ef : f.Epi)
    {F : D.C.Arr} (hF : (ℓ).Arrow X X' f F) : F.Epi := by
  have hg : Loom.Wired A B A' B' ((B 1).zero (B' 1)) := by
    refine ⟨by wt,?_⟩
    rwₒ [D.η.arr_zero]
    rw [hx.placed.eta, hy.placed.eta]
    exact .zero ..
  obtain ⟨Z,hz,iso⟩ := hx.sum hp hy
  obtain ⟨rx,tx,dx,_⟩ := hx.graph_price hp hy hz iso hf
  obtain ⟨ry,ty,dy,_⟩ := hx.graph_price hp hy hz iso hg
  have e := hz.spans hp hf.graph.wit hg.graph.wit rx ry dx dy
    ((epi_iff hf.on (hy.placed.bundle 1)).mp ef)
  have t := e.map tx ty iso
  rw [graph_dist _ hf.graph.on, graph_dist _ hg.graph.on] at t
  have zero : D.η.arr (X.zero X') = (s).id * D.η.arr ((B 1).zero (B' 1)) := by
    rwₒ [D.η.arr_zero, D.η.arr_zero, Arr.mul_zero_arr, Ob.src_id, Ob.tgt_id]
    rw [hx.placed.eta, hy.placed.eta, hx.eta hp, hy.eta hp]
  rw [epi_iff hF.on hy.bundle, hF.eta, zero]
  exact t

public theorem epi {g} (hf : Loom.Wired A B A' B' f) (hg : Loom.Wired A B A' B' g)
    (e : (f.copair g).Epi)
    {F G' : D.C.Arr} (hF : (ℓ).Arrow X X' f F) (hG : (ℓ).Arrow X X' g G') :
    (F.copair G').Epi := by
  obtain ⟨Z,hz,iso⟩ := hx.sum hp hx
  have hw : Loom.Wired (A+A) (fun z => B z ⊞ B z) A' B' (f.copair g) := by
    refine ⟨hf.on.copair hg.on, ?_⟩
    rw [D.η.arr_copairT (hf.on.tgt.trans hg.on.tgt.symm)]
    exact hf.graph.copair hg.graph
  obtain ⟨i,on,η⟩ := iso.lift
  have row := hF.on.copair hG.on
  have hr : (ℓ).Arrow Z X' (f.copair g) (F.copair G' ⊚ i) := by
    refine ⟨row.comp on, ?_⟩
    rw [D.η.arr_compT (on.tgt.trans row.src.symm),
      D.η.arr_copairT (hF.on.tgt.trans hG.on.tgt.symm),
      D.η.arr_copairT (hf.on.tgt.trans hg.on.tgt.symm), η, hF.eta, hG.eta]
    exact (Ob.mul_copair hf.graph.on.src hg.graph.on.src (Ob.src_id _)
      (hf.graph.on.tgt.trans hg.graph.on.tgt.symm)).symm
  exact (hz.epi_one hp hy hw e hr).of_comp

end
end Spool.Lifts
end OAI.NumberTheory.BSD.RADCOM.Renew
