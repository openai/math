module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Base
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic

/-!
# Direct pricing rules

The pair of outputs (in both the projection and supermodularity
rules) can be priced since their total is bounded below, and each
degree separately bounded above.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {x y : D.G.Cut} {s t : ℝ}

omit [D.Here] in
private theorem price_pair {xs ys : ι → W.G.Cut} {ts : ι → ℝ}
    (lim : Tendsto ts U (𝓝 s)) (hl : t ≤ s)
    (cutP : P.g.Cut (fun i => F.g.cut (xs i)) x)
    (cutQ : Q.g.Cut (fun i => F.g.cut (ys i)) y)
    (ev : ∀ᶠ i in U,
      W.Clear (P.n i) (xs i) ∧ W.Clear (Q.n i) (ys i) ∧
      V.Reg (P.src i) (F.g.cut (xs i)) ∧ V.Reg (Q.src i) (F.g.cut (ys i)) ∧
      ts i ≤ V.deg (P.src i) (F.g.cut (xs i)) + V.deg (Q.src i) (F.g.cut (ys i))) :
    ∃ u v, P.Price x u ∧ Q.Price y v ∧ t ≤ u + v := by
  obtain ⟨b,hb⟩ := Q.src_deg_bdd
  obtain ⟨u,hu⟩ := exists_quote_of_bound (P := P)
    (ev.mono fun _ h => h.1) (ev.mono fun _ h => h.2.2.1) cutP
    (B := s - 1 - b) (by
      filter_upwards [ev,hb,lim.eventually (lt_mem_nhds (sub_one_lt _))] with i h bnd lt
      exact sub_le_iff_le_add.mpr ((le_of_lt lt).trans
        (h.2.2.2.2.trans (add_le_add le_rfl (bnd _ h.2.2.2.1)))))
  refine ⟨u, s - u, hu.price, ?_, by simpa using hl⟩
  exact Price.of_le (ev.mono fun _ h => h.2.1) (ev.mono fun _ h => h.2.2.2.1)
    cutQ (lim.sub hu.lim) (ev.mono fun _ h => sub_le_iff_le_add'.mpr h.2.2.2.2)

omit [D.Here] in
private theorem price_inf_sup (hx : P.Price x s) (hy : P.Price y t) :
    ∃ u v, P.Price (x ⊓ y) u ∧ P.Price (x ⊔ y) v ∧ s + t ≤ u + v := by
  obtain ⟨xs,_,a,ha⟩ := hx.exists_quote
  obtain ⟨ys,_,b,hb⟩ := hy.exists_quote
  refine price_pair (xs := fun i => xs i ⊓ ys i) (ys := fun i => xs i ⊔ ys i)
    (a.lim.add b.lim) (add_le_add ha hb) ((a.cut.inf b.cut).congr ?_)
    ((a.cut.sup b.cut).congr ?_) ?_
  · filter_upwards [a.clear, b.clear] with _ i j using (F.g.cut_infT i.le j.le).symm
  · simp [Map.cut_sup]
  · filter_upwards [a.clear,b.clear,a.reg,b.reg] with i ac bc ar br
    rw [F.g.cut_infT ac.le bc.le, F.g.cut_sup]
    exact ⟨ac.inf bc, ac.sup bc, ar.inf br, ar.sup br, V.supermod ar br⟩

omit [D.Here] in
private theorem price_mul (hx : P.Price x s) (hy : Q.Price y t) :
    (P * Q).Price (x * y) (s * len y + len x * t) := by
  obtain ⟨xs,u,a,ha⟩ := hx.exists_quote
  obtain ⟨ys,v,b,hb⟩ := hy.exists_quote
  refine ⟨fun i => xs i * ys i, u * len y + len x * v, ?_,
    add_le_add (mul_le_mul_of_nonneg_right ha (Cut.len_nonneg y))
      (mul_le_mul_of_nonneg_left hb (Cut.len_nonneg x))⟩
  constructor
  · filter_upwards [a.clear, b.clear] with i ac bc
    exact ⟨ac.reg.mul bc.reg, ac.neutral.mul bc.neutral,
      (ac.reg.deg_mul bc.reg).trans (by rw [ac.eq,bc.eq,mul_zero,zero_mul,add_zero])⟩
  · filter_upwards [a.reg, b.reg] with i ar br
    rw [F.g.cut_mul]
    exact ar.mul br
  · simp only [Map.cut_mul]
    exact a.cut.mul b.cut
  · refine ((a.lim.mul b.cut.len).add (a.cut.len.mul b.lim)).congr' ?_
    filter_upwards [a.reg, b.reg] with i ar br
    rw [F.g.cut_mul]
    exact ((ar.deg_mul br).trans (add_comm _ _)).symm

variable [Laws F L]

private theorem price_box (hx : P.Price x s) (hy : Q.Price y t) :
    (P + Q).Price (P.base.box Q.base x y) (s+t) := by
  obtain ⟨xs,u,a,ha⟩ := hx.exists_quote
  obtain ⟨ys,v,b,hb⟩ := hy.exists_quote
  let z i := (W.η.ob (P.n i)).box (W.η.ob (Q.n i)) (xs i) (ys i)
  have ez : ∀ᶠ i in U, F.g.cut (z i) = (V.η.ob (P.src i)).box (V.η.ob (Q.src i))
      (F.g.cut (xs i)) (F.g.cut (ys i)) := by
    filter_upwards [a.clear, b.clear, P.ae, Q.ae] with i ac bc ap aq
    rw [ap.2, aq.2]
    exact F.g.cut_boxT ac.le bc.le
  refine ⟨z,u+v,?_,add_le_add ha hb⟩
  constructor
  · filter_upwards [a.clear, b.clear] with i ac bc
    exact ⟨ac.reg.box bc.reg, ac.neutral.plus bc.neutral,
      (ac.reg.deg_box bc.reg).trans (by rw [ac.eq,bc.eq,add_zero])⟩
  · filter_upwards [a.reg,b.reg,ez] with i ar br e
    rw [e]; exact ar.box br
  · rw [show P.base = P.g.tgt from P.b.eta_tgt, show Q.base = Q.g.tgt from Q.b.eta_tgt]
    refine (a.cut.box b.cut).congr ?_
    filter_upwards [ez,P.b.eta_src,Q.b.eta_src] with i e ep eq
    rw [e,ep,eq]
  · refine (a.lim.add b.lim).congr' ?_
    filter_upwards [a.reg,b.reg,ez] with i ar br e
    rw [e]; exact (ar.deg_box br).symm

omit [UPTheory] in
private theorem clear_project {A B : W.C.Ob} (ha : W.Neutral A) (hb : W.Neutral B)
    {x} (h : W.Clear (A ⊞ B) x) :
    W.Clear A (((W.η.ob A).fst (W.η.ob B)).map x) ∧
      W.Clear B (((W.η.ob A).inr (W.η.ob B)).comap x) := by
  have e := h.eq.ge.trans h.reg.deg_le_inr_fst
  exact ⟨h.reg.map_fst.clear_of_nonneg ha
      (e.trans (add_le_of_nonpos_left (hb.le h.reg.comap_inr))),
    h.reg.comap_inr.clear_of_nonneg hb
      (e.trans (add_le_of_nonpos_right (ha.le h.reg.map_fst)))⟩

private theorem price_project (hx : (P + Q).Price x s) :
    ∃ u v, P.Price ((P.base.fst Q.base).map x) u ∧
      Q.Price ((P.base.inr Q.base).comap x) v ∧ s ≤ u + v := by
  obtain ⟨zs,_,a,ha⟩ := hx.exists_quote
  have ac : ∀ᶠ i in U, W.Clear (P.n i ⊞ Q.n i) (zs i) := a.clear
  have ar : ∀ᶠ i in U, V.Reg (P.src i ⊞ Q.src i) (F.g.cut (zs i)) := a.reg
  let xs i := ((W.η.ob (P.n i)).fst (W.η.ob (Q.n i))).map (zs i)
  let ys i := ((W.η.ob (P.n i)).inr (W.η.ob (Q.n i))).comap (zs i)
  have ev : ∀ᶠ i in U,
      F.g.cut (xs i) = ((V.η.ob (P.src i)).fst (V.η.ob (Q.src i))).map (F.g.cut (zs i)) ∧
      F.g.cut (ys i) = ((V.η.ob (P.src i)).inr (V.η.ob (Q.src i))).comap (F.g.cut (zs i)) := by
    filter_upwards [ac,P.ae,Q.ae] with i c ep eq
    rw [ep.2,eq.2, ← F.g.arr_fstT, ← F.g.arr_inrT]
    exact ⟨F.g.cut_mapT c.reg.le_plus, F.g.cut_comapT c.reg.le_plus⟩
  rw [show P.base = P.g.tgt from P.b.eta_tgt, show Q.base = Q.g.tgt from Q.b.eta_tgt]
  refine price_pair (xs := xs) (ys := ys) a.lim ha ?_ ?_ ?_
  · refine ((Map.UPLink.Arr.fst P.g Q.g).map a.cut).congr ?_
    filter_upwards [ev,P.b.eta_src,Q.b.eta_src] with i e ep eq
    rw [e.1,ep,eq]
  · refine ((Map.UPLink.Arr.inr P.g Q.g).comap a.cut).congr ?_
    filter_upwards [ev,P.b.eta_src,Q.b.eta_src] with i e ep eq
    rw [e.2,ep,eq]
  · filter_upwards [ac,ar,P.ae,Q.ae,ev] with i c r ep eq e
    obtain ⟨cp,cq⟩ := clear_project ep.1 eq.1 c
    rw [e.1,e.2]
    exact ⟨cp,cq,r.map_fst,r.comap_inr,r.deg_le_inr_fst.trans_eq (add_comm _ _)⟩

private theorem price_shift [Shifted L] (hx : P.Price x s) (u) :
    (P.shift u).Price x (s + u * len x) := by
  have h : (line F L u).Price 1 u := by
    have hd : D.d (line F L u).tgt = u :=
      ((D.place none).d_line u).trans (by simp)
    simpa only [base_line, hd, Ob.full_one] using (line F L u).price_full
  rw [add_comm]
  simpa only [ProductLength.len_one, one_mul, shift] using price_mul h hx

public theorem lawsPrice : Price.Laws F L where
  box := price_box
  mul := price_mul
  inf_sup := price_inf_sup
  project := price_project
  shift := price_shift

omit [Laws F L] [D.Here] in
public theorem Price.wit_pair (hx : P.Price x s) (hy : Q.Price y t)
    (le : D.deg P.tgt x + D.deg Q.tgt y ≤ s + t) :
    P.Wit x ∧ Q.Wit y :=
  ⟨hx.wit (le_of_add_le_add_right
    (le.trans (add_le_add le_rfl hy.le))),
   hy.wit (le_of_add_le_add_left
    (le.trans (add_le_add hx.le le_rfl)))⟩

variable [Price.Laws F L]

omit [Laws F L] in
private theorem wit_box (hx : P.Wit x) (hy : Q.Wit y) :
    (P + Q).Wit (P.base.box Q.base x y) :=
  (hx.price.box hy.price).wit (hx.reg.deg_box hy.reg).le

omit [Laws F L] in
private theorem wit_mul (hx : P.Wit x) (hy : Q.Wit y) :
    (P * Q).Wit (x * y) :=
  (hx.price.mul hy.price).wit ((hx.reg.deg_mul hy.reg).trans (add_comm _ _)).le

private theorem wit_shift [Shifted L] (hx : P.Wit x) (u) :
    (P.shift u).Wit x := by
  simpa only [base_line, Ob.full_one, one_mul, shift] using wit_mul (line F L u).wit_full hx

public theorem lawsWit : Wit.Laws F L where
  box := wit_box
  mul := wit_mul
  inf_sup hx hy le :=
    let ⟨_,_,a,b,h⟩ := hx.price.inf_sup hy.price
    a.wit_pair b (le.trans h)
  project hx le :=
    let ⟨_,_,a,b,h⟩ := hx.price.project
    a.wit_pair b (le.trans h)
  box_iff hx hy := by
    refine ⟨fun h => ?_, fun ⟨a,b⟩ => wit_box a b⟩
    obtain ⟨_,_,a,b,h'⟩ := h.price.project
    rw [Ob.map_fst_box, inf_eq_left.mpr hx] at a
    rw [Ob.comap_inr_box, inf_eq_left.mpr hy] at b
    exact a.wit_pair b ((a.reg.deg_box b.reg).ge.trans h')
  shift := wit_shift
  shift_iff {inst P u x} := by
    refine ⟨fun h => ?_, fun h => wit_shift h u⟩
    simpa only [← shift_add, neg_add_cancel, shift_zero] using wit_shift h (-u)
end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
