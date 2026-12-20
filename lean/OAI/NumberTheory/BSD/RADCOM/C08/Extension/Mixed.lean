module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Anchor
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Probe.Escape
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag Probe OAI.NumberTheory.HeckeWeil.AR
universe w

section

variable [UPTheory] {ι : Type w} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here] [D.Here]
variable {T : Tower} {G : QGroup} {L : Joint U W D}

section
variable [Pack.Theory.{w}] [FreeUl U]

/-- Literal target form of BakeH. -/
theorem present {H : Pen T D.C} (h : BakeH (Strong.id W) L H) :
    ∃ P : HMat ℕ → Part L,
      (∀ {u}, u ∈ H.dom → H.obj u = (P u).tgt) ∧
      ∀ {u v s}, u ∈ H.dom → v ∈ H.dom → s ∈ T.H (v-u) →
        (P u).Graph (P v) (D.η.arr (H.map u v s)) := by
  obtain ⟨c,b,hb⟩ := h.lenses
  let i u := (b u).i 1
  let B u := (b u).pack
  let P u := (B u).transport (D.η.arr (i u))
  have on {u} (hu : u ∈ H.dom) : i u :ₒ (B u).tgt ⟶ H.obj u := by
    have fit := hb.fits hu
    have e : (b u).obj 1 = (B u).tgt := fit.valid 1
    rw [← e]
    exact fit.on 1
  have iso {u} (hu : u ∈ H.dom) : (i u).Iso := (hb.fits hu).iso 1
  have e {u} (hu : u ∈ H.dom) :=
    D.isom_eta (B u).bundle (on hu) (iso hu)
  have pi {u} (hu : u ∈ H.dom) : (B u).Isom (P u) (D.η.arr (i u)) :=
    (B u).isom_transport (e hu).on.src (e hu).iso
  refine ⟨P, ?_, ?_⟩
  · intro u hu
    unfold P
    rw [(B u).transport_tgt (e hu).on.src (e hu).iso, (e hu).transport_eq]
  · intro u v s hu hv hs
    obtain ⟨g,hg,eq⟩ := (hb.witness hu hv hs).seen
    have seen : D.η.arr ((i v).inv ⊚ (H.map u v s ⊚ i u)) = g := eq 1
    have mid : (i u).tgt = (H.map u v s).src := by rw [Pen.src_map, (on hu).tgt]
    have mid' : (H.map u v s ⊚ i u).tgt = (i v).inv.src := by simp [(on hv).tgt]
    have ag := (pi hv).toGraph.comp hg
    rw [← seen, ← D.η.arr_compT, ← Arr.comp_assoc, (iso hv).comp_inv,
      Arr.id_comp, D.η.arr_compT mid] at ag
    · have last := ag.comp (pi hu).inv.toGraph
      rw [Arr.comp_assoc, (e hu).iso.comp_inv, Arr.comp_id] at last
      · exact last
      · rw [D.η.src_arr, D.η.tgt_arr, mid]
    · rwa [Arr.src_inv] at mid'
    · simp

end

variable [T.Laws] [D.Linear KB] {x y : ℕ} {K : ZSeq G ι → Pen T D.C}
variable {A : HMat ℕ → Part L} {p : Loom L G} {F H : Pen T D.C} {g : Z G → ℝ}

omit [UPTheory] [T.Laws] in
theorem vStats (q : Plan T x y) {M : Pen T D.C} (h : Unary x M) :
    D.Reg (M.obj q.u * q.N D.C) (q.vCut M) ∧
    len (q.vCut M) = D.r (M.obj q.a) + D.r (M.obj q.a) ∧
    D.deg (M.obj q.u * q.N D.C) (q.vCut M) = D.d (M.obj q.a) + D.d (M.obj q.a) := by
  have f := q.satMono_f h
  rw [← D.r_plus, ← D.d_plus, ← (q.f_on M).src, ← (q.f_on M).tgt]
  exact ⟨f.reg, f.length, f.deg⟩

structure Meeting (x y : ℕ) (K : ZSeq G ι → Pen T D.C)
    (A : HMat ℕ → Part L) (p : Loom L G) (F H : Pen T D.C) (g : Z G → ℝ) : Prop where
  anchor : Anchor x K A
  sound : p.Sound
  seat : p.Seated x K A F
  pair : PairInput L x K y H g

namespace Meeting
variable (h : Meeting x y K A p F H g) (q : Plan T x y)
include h

section
omit [T.Laws]

omit [D.Here] in
theorem eta {u : HMat ℕ} (hu : u.Width {x}) (z) :
    D.η.ob ((K z).obj u) = (A u).base :=
  (h.anchor.placed hu).eta z

omit [D.Here] in
theorem seat_eta {u : HMat ℕ} (hu : u.Width {x}) :
    D.η.ob (F.obj u) = p.base * D.η.ob ((K 1).obj u) := by
  rw [h.eta hu]
  exact h.sound.eta (h.seat.lifts hu)

theorem fix (z) : q.vCut (K z) = q.vCut (K 1) :=
  q.vCut_congr _ _
    ((h.eta q.a_width z).trans (h.eta q.a_width 1).symm)
    ((h.eta q.u_width z).trans (h.eta q.u_width 1).symm)
    (fun _ hs => h.anchor.consistent q.a_width q.u_width hs z)

theorem cylinder : q.vCut F = p.base.full * q.vCut (K 1) :=
  q.vCut_cylinder _ _ _ (h.seat_eta q.a_width) (h.seat_eta q.u_width)
    (fun _ hs => h.seat.map q.a_width q.u_width hs)

omit [D.Here] in
theorem disjoint {M : Pen T D.C} (m : Unary x M) : Disjoint M.supp H.supp := by
  rw [m.supp, h.pair.unary.supp]
  simpa using h.pair.ne

omit [D.Here] in
theorem deg_seat {u : HMat ℕ} (hu : u.Width {x}) :
    D.d (F.obj u) = p.bill (D.r ((K 1).obj u)) (D.d ((K 1).obj u)) :=
  h.sound.degree (h.seat.lifts hu)

end

variable [Pen.FamilyService]

theorem trial {M : Pen T D.C} (m : Unary x M) : Plan.Trial x y M H (M.prod H) where
  ver := m
  hor := h.pair.unary
  prod := m.family.prod h.pair.unary.family (h.disjoint m)
  joint := (m.family.product h.pair.unary.family (h.disjoint m)).toJoint

theorem rank :
    D.r (((K 1).prod H).obj q.w) = 1 := by
  have k := h.anchor.unary 1
  have t := h.trial k
  rw [t.prod.r (t.mem q), k.family.rk_prod h.pair.unary.family (h.disjoint k),
    h.anchor.rank, h.pair.rank, one_mul]

/-- The cap computes an upper bound at any probe. -/
theorem upper [Pack.Theory.{w}] [FreeUl U]
    (b : Z G → ℝ) (cont : Continuous b)
    (agrees : ∀ z, D.d (((K z).prod H).obj q.w) = b (z.lim U)) :
    D.d ((F.prod H).obj q.w) ≤ p.invoice 1 b := by
  obtain ⟨P, tgt, graph⟩ := present h.pair.bake
  have vw := q.wit_vCut (K 1) (A q.a) (A q.u)
    (h.anchor.placed q.a_width).nl (h.anchor.placed q.u_width).nl
    (h.eta q.a_width 1) (h.eta q.u_width 1)
    (fun _ hs => h.anchor.graph q.a_width q.u_width hs)
  have hy := h.pair.unary
  have hw := q.wit_hCut H _ _ (tgt (hy.mem q.b_width)) (tgt (hy.mem q.v_width))
    (fun _ hs => graph (hy.mem q.b_width) (hy.mem q.v_width) hs) (q.epi_g hy)
  have cap := h.sound.cap (h.seat.lifts q.u_width)
    _ (P q.b) _ _ b q.nl_copies vw hw
  dsimp only at cap
  have base : (P q.b).base = D.η.ob (H.obj q.b) := by rw [tgt (hy.mem q.b_width)]
  rw [base, q.tgt_copies, ← tgt (hy.mem q.b_width), ← h.cylinder q] at cap
  have si := (h.trial h.seat.unary).incidence q
  have vi z := (h.trial (h.anchor.unary z)).incidence q
  dsimp only at si vi
  simp_rw [h.fix q, h.eta q.u_width] at vi
  have ss := vStats q h.seat.unary
  have vs z := vStats q (h.anchor.unary z)
  simp_rw [h.fix q] at vs
  rw [← si.2.2, ← h.rank q, ← (vi 1).2.1]
  refine cap (fun z => (vs z).1) ss.1 ?_ (fun z => (vi z).1) si.1 cont
    (fun z => (vi z).2.2.trans (agrees z))
  rw [ss.2.2, h.deg_seat q.a_width, (vs 1).2.2, (vs 1).2.1]
  unfold Loom.bill
  ring

theorem prod_zero {M : Pen T D.C} (m : Unary x M) :
    D.d ((M.prod H).obj 0) = D.d (M.obj 0) := by
  have rank : D.r (H.obj 0) = 1 := h.pair.rank
  rw [m.family.obj_prod_zero h.pair.unary.family (h.disjoint m),
    D.d_mul (m.bun m.family.zero_mem), rank, h.pair.deg, mul_one, mul_zero, zero_add]

omit [Pen.FamilyService] [T.Laws] [D.Here] in
theorem slot :
    D.d (F.obj 0) = D.d p.slot := by
  have z := h.anchor.unary 1
  have rank : D.r ((K 1).obj 0) = 1 := h.anchor.rank
  have width := z.mem_iff.mp z.family.zero_mem
  rw [h.deg_seat width, rank, h.anchor.d_zero, Loom.bill,
    zero_mul, add_zero, one_mul]

theorem both {M : Pen T D.C} (m : Unary x M)
    (q' : Plan T x y) (e : q'.w = -q.w) :
    D.d ((M.prod H).obj q'.w) = 2 * D.d (M.obj 0) - D.d ((M.prod H).obj q.w) := by
  have t := h.trial m
  rw [t.prod.d (t.mem q'), t.prod.d (t.mem q), h.prod_zero m, e, map_neg]
  ring

open MeasureTheory

theorem eq [Pack.Theory.{w}] [FreeUl U] :
    D.d ((F.prod H).obj (test x y)) =
      D.d (F.obj 0) + p.ρ * ∫ z, g z * p.profile z ∂kappa G := by
  obtain ⟨⟨q,e⟩,⟨q',e'⟩⟩ := plans T h.pair.ne h.pair.color
  rw [← e] at e' ⊢
  have plus z : D.d (((K z).prod H).obj q.w) = g (z.lim U) := e.symm ▸ h.pair.mixed z
  have minus z : D.d (((K z).prod H).obj q'.w) = -g (z.lim U) := by
    rw [h.both q (h.anchor.unary z) q' e', h.anchor.d_zero, plus, mul_zero, zero_sub]
  have hi := h.upper q g h.pair.cont plus
  have lo := h.upper q' (-g) h.pair.cont.neg minus
  rw [h.both q h.seat.unary q' e'] at lo
  rw [Loom.invoice, one_mul, ← h.slot] at hi lo
  simp only [Pi.neg_apply, neg_mul, integral_neg, mul_neg] at lo
  exact hi.antisymm (by linarith only [lo])

end Meeting

end

public theorem mixedTheory [Pen.FamilyService] [Pack.Theory.{w}] :
    MixedTheory.{w} where
  mixed h _ hp _ hf _ _ _ pair := Meeting.eq ⟨h,hp,hf,pair⟩

end OAI.NumberTheory.BSD.RADCOM.Renew
