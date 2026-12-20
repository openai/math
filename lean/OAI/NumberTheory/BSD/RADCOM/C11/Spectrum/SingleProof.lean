module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Single
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Proof of single column theorem

For a first-only line evaluation, use a presentation in that
column, together with purity in the second column test (e). Apply
transparency to find a common optimizer at two tests. Thus each of
two generating sets preserves the optimizer. So it is invariant,
and e-zero. Swap the problem with the columns exchanged; this forces
the optimizer flat.

Adding a second-only line is by an actor isometry, and does not
change scores on invariant cuts.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open AG C11EC Sheet Energy OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]

section
variable {W : C.Ob} {x : C.Cut}

omit [C.Ab] in
private theorem from_inv {s : Set W.End} {e} (h : FromInv s e) (hx : x ≤ W.full)
    (hs : ∀ a ∈ s, a.arr.map x ≤ x) : e.arr.map x ≤ x := by
  induction h with
  | of w => exact hs _ w
  | zero => simp
  | one => rw [Ob.Hom.arr_one, Ob.map_id]; exact inf_le_left
  | add _ _ a b => exact (Arr.map_add_le ..).trans (sup_le a b)
  | neg _ a => rw [Ob.Hom.arr_neg, Arr.map_neg_arr]; exact a
  | mul _ _ a b =>
    rw [Ob.Hom.arr_mul, Arr.map_comp]
    exact (Arr.map_mono _ b).trans a
  | inv u _ a =>
    have eq : (u : W.End).arr.map x = x :=
      eq_of_len_eq a (((Ob.Hom.isUnit_iff_iso _).mp u.isUnit).mono.len_map (by simpa))
    conv_lhs => rw [← eq]
    rw [← Arr.map_comp, ← Ob.Hom.arr_mul, Units.inv_mul, Ob.Hom.arr_one, Ob.map_id]
    exact inf_le_left

end

variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {x K : C.Cut} {r t : ℝ}

omit [C.Ab] [C.Complete] in
private lemma prize_mono {c : Chart S ℝ} {A B : S.F} {f : C.Arr}
    (law : c.Law) (int : c.Integral A B f) (mono : f.Mono)
    (hk : f.map K ≤ K) (hr : 0 ≤ r) (hx : c.Reg A x) :
    prize (c.D A) K r t x ≤ prize (c.D B) K r t (f.map x) := by
  have le : x ≤ f.src.full := int.on.src.symm ▸ law.le hx
  unfold prize Deg.score
  rw [mono.len_map le, ← mono.len_map ((inf_le_right (a := K)).trans le)]
  exact add_le_add (sub_le_sub (int.deg_map_mono law mono hx) le_rfl)
    (mul_le_mul_of_nonneg_left (len_mono (le_inf
      ((f.map_mono inf_le_left).trans hk) (f.map_mono inf_le_right))) hr)

namespace Scene

variable [C.Linear KB] (D : Scene S β I) (l : Lens I)

private lemma pure {p z : BVec} (hp : IsCoprime (p 0) (p 1)) (hz : p ⬝ᵥ z = 0) :
    D.op.Pure (D.lens l z) D.base (D.splitter.edge (fun _ => p)) := by
  have ort (y : QCol I) (i) :
      ∑ j, (p j : ℝ) * probeVec y z (i,j) = 0 := by
    simp only [probeVec, ← mul_assoc, ← Finset.sum_mul]
    rw [dotProduct] at hz
    exact mul_eq_zero_of_left (by exact_mod_cast hz) _
  intro a
  have pri y := D.purity (probePhase l.x) _ (u := fun _ => p) (fun _ => hp) (ort y) a
  have rr := (pri 0).toRational
  refine ⟨⟨rr.ok_src, rr.ok_tgt, rr.on, rr.reg⟩, ?_⟩
  rw [Chart.pole, sub_eq_zero, Chart.d_test, Chart.deg_test, l.dot, l.dot]
  simp only [← β.sq_dot, ← Chart.deg_test, ← Chart.d_test]
  exact congrArg₂ _ (pri _).deg_graph.symm (congrArg _ <| Finset.sum_congr rfl fun _ _ =>
    (pri _).deg_graph.symm)

variable {D l}

private lemma edge_stable {L z}
    (hk : D.Flat K) (hr : 0 ≤ r) (best : Best ((D.lens l z).D (D.line L)) K r t x)
    {p : BVec} (hp : IsCoprime (p 0) (p 1)) (hz : p ⬝ᵥ z = 0)
    {a} (ha : a ∈ (D.splitter.edge (fun _ => p)).units) :
    (D.op.act a).arr.map x ≤ x := by
  have pu := (D.pure l hp hz).twist
    (D.good _ (l.nonneg β z)) (D.op.lframe_spec L)
  have mono := ((Ob.Hom.isUnit_iff_iso _).mp
    ((Spot.Edge.units_are ha).map D.op.act)).mono
  obtain ⟨u, rfl⟩ := ha
  have int := pu u
  have law := D.law (probePhase l.x) (l.nonneg β z)
  exact best.greatest (int.map law best.reg)
    (prize_mono law int mono (hk.stable _) hr best.reg)

private lemma both_stable {B : BiDir} {L}
    (hk : D.Flat K) (hr : 0 ≤ r)
    (best : Best ((D.lens l B.z).D (D.line L)) K r t x)
    (next : Best ((D.lens l (B.slide 1).z).D (D.line L)) K r t x) :
    D.Invariant x := by
  have rx := (D.reg_line L).mp best.reg
  have lx : x ≤ D.W.full :=
    D.eta ▸ (D.setup 1).law.le rx
  have gen := D.splitter.gen (u := fun _ => B.r) (v := fun _ => (B.slide 1).r)
    (fun _ => by
      convert B.det_pr using 1
      simp only [BiDir.slide_r, one_smul, Pi.sub_apply]
      ring)
  refine ⟨rx, fun a => from_inv ((gen a).map D.op.act) lx ?_⟩
  rintro _ ⟨b,h|h,rfl⟩
  · exact edge_stable hk hr best B.swap.primitive_p B.rz h
  · exact edge_stable hk hr next (B.slide 1).swap.primitive_p (B.slide 1).rz h

section Presentation

variable [AmpleFacts]

/-- Presentation of a first-column line evaluation by tight mono into a
neutral amplification, tight epi to the evaluation. The middle frame
has degree zero at the second lens. Cf. `exhibits_pull` (Fam.Naturality)
for the presentation technique. -/
private lemma presentation (h : D.Centered) (l : Lens I) (B : BiDir) (U) :
    let q := probePhase l.x
    ∃ A M f g, Neutral (D.c.phase q) A ∧
      (D.test q 1).Tight M A f ∧ f.Mono ∧
      (D.test q 1).Tight M (D.line (onlyLine B.p U)) g ∧ g.Epi ∧
      (D.lens l B.w).d M = 0 := by
  intro q
  let e := D.splitter.edge (fun _ => B.p)
  let π := pick (fun _ : I => B.p)
  have hy := AmpleFacts.presentable I
  obtain ⟨R,r⟩ := hy (monoLine U).bundle
  let s := D.W.colsStack R.m
  let v := D.W.colsStack R.n
  let w := Stack.single D.W
  have hs (i) : s.part i = D.W := rfl
  have hv (i) : v.part i = D.W := rfl
  have hw (i) : w.part i = D.W := rfl
  have fe := e.spot.frame_spec R.U
  have fm := e.map.frame fe
  have fa := D.op.frame_free (ι := R.n)
  have fw := (D.op.lframe_spec ((monoLine U).pull π)).bundle
  have j := Bundle.comap_mem π r.model.mem
  have p := Bundle.comap_mem π r.mem
  rw [Bundle.pull_free] at j
  rw [Line.pull_bundle] at p
  have jm := Mat.SplitMono.map r.model.mono π.comap
  have pe := Mat.SplitEpi.map r.epi π.comap
  have good := D.good q Form.pd_one.nonneg
  refine ⟨_,_,_,_, (h q).amp (good.stable_free hv),
    good.tight_mono hs hv fm fa j jm, D.op.arr_mono hs hv fm fa j jm,
    good.tight_epi hs hw fm fw p pe, D.op.arr_epi (V := ((monoLine U).pull π).bundle)
      hs hw fm fw p pe, ?_⟩
  have iso := (D.good q (l.nonneg β B.w)).isom_pull hy
    (D.pure l B.primitive_p B.pw) hs fe
  have total := ((h q).amp (s := s)
    (good.full.amp good.law D.ok fun _ => D.eta.symm)).total
  refine (iso.d_eq (D.law q (l.nonneg β _))).symm.trans ?_
  rw [Chart.d_test, total, map_zero]

end Presentation

variable [AmpleFacts]

private lemma forget (D : Scene S β I) (l : Lens I) (B : BiDir) (U V) :
    ∃ a, (D.lens l B.z).Isom (D.line (B.pureLine U V)) (D.line (onlyLine B.p U))
      (D.op.act a).arr := by
  let e := D.splitter.edge (fun _ => B.r)
  have fr := e.spot.lframe_spec (monoLine V)
  have fu := D.op.lframe_spec (onlyLine B.p U)
  have fv := e.map.lframe fr
  have h := D.robust (probePhase l.x) (l.nonneg β B.z)
  have edge := D.pure l B.swap.primitive_p B.rz
  have i := (h.twist fu).good.isom_pull_line (AmpleFacts.presentable I)
    (edge.twist h.good fu) fr
  have j := h.isom_objL_twist fu fv
  have k := h.good.isom_change_line (D.op.lframe_spec (B.pureLine U V))
    (fu.mul fv)
  exact ⟨_, (k.change_tgt h.good.law (j.symm h.good.law)).change_tgt h.good.law i⟩

variable [MassTheorem]

omit [AmpleFacts] in
private lemma deg_z (hx : D.Invariant x) (l : Lens I) (B : BiDir) (U) :
    (D.lens l B.z).deg (D.line (onlyLine B.p U)) x =
    l.value (D.mass x) U + (D.lens l B.z).deg D.base x := by
  simpa [BiDir.pureLine] using hx.hasMass.lens B l U 0

omit [AmpleFacts] in
private lemma deg_w (hx : D.Invariant x) (l : Lens I) (B : BiDir) (U) :
    (D.lens l B.w).deg (D.line (onlyLine B.p U)) x = (D.lens l B.w).deg D.base x := by
  simpa [BiDir.pureLine, BiDir.swap] using hx.hasMass.lens B.swap l 0 U

private def firstDeg (D : Scene S β I) (l : Lens I) (B : BiDir) (U) :=
  (D.lens l B.z).D (D.line (onlyLine B.p U))

namespace Centered

variable [TransparencyTheorem]

private lemma optimum (h : D.Centered) (l : Lens I) (B : BiDir) (U)
    (hk : D.Flat K) (hr : 0 ≤ r) (t : ℝ) :
    ∃ x, D.Invariant x ∧ (D.lens l B.w).deg D.base x = 0 ∧
      Best (D.firstDeg l B U) K r t x := by
  obtain ⟨A,M,f,g,n,i,a,j,b,d⟩ := presentation h l B U
  have k := (D.reg_line (onlyLine B.p U)).mpr hk.reg
  have e : (D.lens l B.w).d (D.line (onlyLine B.p U)) = 0 := by
    rw [Chart.d, D.eta_line, deg_w h.full.toInvariant]
    exact h.full.test _ _
  obtain ⟨x,best,next,z⟩ := TransparencyTheorem.common (D.setup _)
    (l.nonneg β B.z) (l.nonneg β (B.slide 1).z) (l.nonneg β B.w)
    (l.pd β B) (l.pd β (B.slide 1))
    (fun _ hx hz => by
      simp only [BiDir.slide, one_smul]
      exact (l.dot_add_null hx hz _).symm)
    n i a j b d e k ((deg_w hk.toInvariant l B U).trans (hk.test ..)) hr t
  have hx := both_stable hk hr best next
  exact ⟨x, hx, (deg_w hx l B U).symm.trans z, best⟩

omit [AmpleFacts] [TransparencyTheorem] in
private lemma prize_swap (hx : D.Invariant x) (B : BiDir) (U)
    (ex : (D.lens l B.w).deg D.base x = 0) :
    prize (D.firstDeg l B U) K r t x =
    prize (D.firstDeg l B.swap U) K r t x + (D.lens l B.z).deg D.base x := by
  have p := deg_z hx l B.swap U
  have ee : B.swap.z = B.w := rfl
  rw [ee, ex] at p
  have q := deg_z hx l B U
  unfold Chart.deg at p q
  rw [prize, prize, Deg.score, Deg.score, firstDeg, firstDeg,
      ee, p, q]; ring

private lemma flat_first (h : D.Centered) (l : Lens I) (B : BiDir) (U)
    (hk : D.Flat K) (hr : 0 ≤ r) (t : ℝ) :
    ∃ x, D.Flat x ∧ Best (D.firstDeg l B U) K r t x := by
  obtain ⟨x,hx,ex,mx⟩ := h.optimum l B U hk hr t
  obtain ⟨y,hy,ey,my⟩ := h.optimum l B.swap U hk hr t
  have le : prize (D.firstDeg l B.swap U) K r t x ≤ prize (D.firstDeg l B U) K r t x :=
    calc
      _ ≤ prize (D.firstDeg l B.swap U) K r t y := my.max ((D.reg_line _).mpr hx.reg)
      _ ≤ prize (D.firstDeg l B U) K r t y := by
        rw [prize_swap hy B.swap U ey]
        exact add_le_of_nonpos_right (h.test_nonpos _ (l.nonneg β _) hy.reg)
      _ ≤ _ := mx.max ((D.reg_line _).mpr hy.reg)
  rw [prize_swap hx B U ex, le_add_iff_nonneg_right] at le
  refine ⟨x,h.flat (probePhase l.x) (l.pd β B) hx ?_,mx⟩
  rw [Chart.deg_test] at le ex ⊢
  rw [map_add, LinearMap.add_apply, ex, add_zero]
  exact le

private lemma finish (h : D.Centered) (l : Lens I) (B : BiDir) (U V)
    (hk : D.Flat K) (hr : 0 ≤ r) (t : ℝ) :
    let d := (D.lens l B.z).D (D.line (B.pureLine U V))
    ∃ x, D.Flat x ∧ ∀ y, D.c.Reg D.base y → prize d K r t y ≤ prize d K r t x := by
  obtain ⟨x,hx,mx⟩ := h.flat_first l B U hk hr t
  obtain ⟨a,i⟩ := D.forget l B U V
  exact ⟨x,hx,fun y hy => by
    have law := D.law (probePhase l.x) (l.nonneg β B.z)
    have e := (hx.toInvariant.hasMass.lens B l U V).trans (deg_z hx.toInvariant l B U).symm
    unfold Chart.deg at e
    exact (prize_mono law i.toIntegral i.iso.mono (hk.stable a) hr ((D.reg_line _).mpr hy)).trans
      ((mx.max (i.map law ((D.reg_line _).mpr hy))).trans_eq (by
        unfold prize Deg.score firstDeg
        rw [e]))⟩

end Centered
end Scene

public theorem singleTheorem [AmpleFacts] [MassTheorem] [TransparencyTheorem] :
    SingleTheorem where
  optimum h l B U V := by exact fun hk _ hr t => h.finish l B U V hk hr t

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
