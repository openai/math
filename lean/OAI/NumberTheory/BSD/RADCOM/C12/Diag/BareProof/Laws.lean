module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Witness
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSlope
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawWasserstein
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Properties of Bare families at every rotation

Once recovery is in hand, even strictness transports, by graph
criteria in the chart. We prove closure under arbitrary subobjects
and quotients when witnessed on the pack level (which, via
the multiplicative system argument, will yield the same closure
for ready families).
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
  {F : W.Strong V} {L : Joint U V D} {Φ : CoreAction W G}
variable {P : Pack F L} {c : ι → ℝ} {B : ZSeq G ι → D.C.Ob}
variable [Φ.Optimal]

lemma shift_dilate (S : SLaw) (t : ℝ) {r : ℝ} (h : 0 < r) :
    (S.dilate r).shift (r*t) = (S.shift t).dilate r := by
  refine SLaw.call_ext fun x => ?_
  rw [← mul_inv_cancel_left₀ h.ne' x, SLaw.call_shift, ← mul_sub,
    SLaw.call_dilate _ h.le, SLaw.call_dilate _ h.le, SLaw.call_shift]

lemma bare_slope (b : Bare Φ c P B) (z) :
    D.slope (B z) = (D.slope (B 1)).dilate (z.lim U).R := by
  obtain ⟨s, h⟩ := b.exists_slide
  rw [← h.tgt z, ← h.tgt 1]
  refine tendsto_nhds_unique (s.link z).slope
    (((s.link 1).slope.slDilate (z.tendsto_R U)).congr' ?_)
  filter_upwards [h.sat 1, h.sat z, h.src 1, h.src z, slopeInterval h z]
    with i a b e f k
  rw [e, f, Slide.terms, Slide.terms, rotated, rotated,
    F.slope (a.obj.shift ..), F.slope (b.obj.shift ..),
    Place.slope_shift _ _ a.obj, Place.slope_shift _ _ b.obj,
    k, ZSeq.one_apply, Z.R_one]
  simp [shift_dilate _ _ (z i).R_pos]

variable {Q : Pack F L} {C : ZSeq G ι → D.C.Ob}
  [FreeUl U] [Pack.Family F L] [SlideOps F L Φ] [ChartTheory]
  {z : ZSeq G ι} {f : D.G.Arr} {x : D.G.Cut}

lemma plus (a : Bare Φ c P B) (b : Bare Φ c Q C) :
    Bare Φ c (P+Q) (fun z => B z ⊞ C z) := by
  obtain ⟨_, h⟩ := a.exists_slide
  obtain ⟨_, k⟩ := b.exists_slide
  exact (h.plus k).bare

lemma price (a : Bare Φ c P B) (hx : P.Wit x) (rx : D.Reg (B z) x) (w) :
    D.chart.deg (B w) x = (w.lim U).R / (z.lim U).R * D.chart.deg (B z) x := by
  rw [chart_deg, div_mul_eq_mul_div, mul_div_assoc,
    (cost a hx rx w).2, mul_div_cancel₀ _ (w.lim U).R_pos.ne']

lemma price_d (a : Bare Φ c P B) (z w) :
    D.chart.d (B w) = (w.lim U).R / (z.lim U).R * D.chart.d (B z) := by
  rw [Chart.d, Chart.d, shell_eta, a.eta z, a.eta w]
  exact price a P.wit_full ((a.eta z) ▸ D.chart_law.full (a.bundle z)) w

lemma integral (a : Bare Φ c P B) (b : Bare Φ c Q C) (g : P.Graph Q f)
    (i : D.chart.Integral (B z) (C z) f) (w) :
    D.chart.Integral (B w) (C w) f := by
  have r := (cost (plus a b) g.wit i.reg w).1
  refine ⟨⟨a.bundle w, b.bundle w, ?_, r⟩, ?_⟩
  · rw [shell_eta, a.eta, b.eta]
    exact g.on
  · rw [Chart.pole, shell_plus, price (plus a b) g.wit i.reg, price_d a z w, ← mul_sub]
    exact mul_eq_zero_of_right _ i.pole_eq

lemma tight (a : Bare Φ c P B) (b : Bare Φ c Q C) (g : P.Graph Q f)
    (i : D.chart.Tight (B z) (C z) f) (w) :
    D.chart.Tight (B w) (C w) f := by
  refine ⟨integral a b g i.toIntegral w, ?_⟩
  have t := a.nl.tight b.nl g
  rw [price a t.ker (i.ker D.chart_law), price b t.im (i.im D.chart_law), ← mul_add,
    i.deg_ker_im, price_d a z w]

lemma reflexive (a : Bare Φ c P B) (z) :
    D.chart.Isom (B z) (B z) P.base.id := by
  rw [← a.eta z]
  exact D.chart_law.isom_id (a.bundle z)

lemma unique (a : Bare Φ c P B) (b : Bare Φ c P C)
    (e : B z = C z) : B = C := by
  funext w
  have i : D.chart.Isom (B z) (C z) P.base.id := by
    rw [← e]
    exact reflexive a z
  apply D.chart_isom_eq
  rw [a.eta]
  exact ⟨tight a b (Pack.Isom.id P).graph i.toTight w, i.iso⟩

lemma replace (a : Bare Φ c P B) (f : ZSeq G ι → ZSeq G ι) (f₁ : f 1 = 1)
    (ae : ∀ z, ∀ᶠ i in U, f z i = z i) :
    Bare Φ c P (B ∘ f) := by
  obtain ⟨s, h⟩ := a.exists_slide
  have dance {v} (d : Dancing Φ U s.host v) :
      Dancing Φ U s.host (v ∘ f) := by
    refine ⟨fun z => d.code _, fun z => ?_⟩
    simp only [Function.comp_apply, f₁]
    filter_upwards [ae z, d.tr (f z)] with i e t
    rwa [← e]
  let t := { s with slice := s.slice ∘ f, link := s.link ∘ f }
  apply Slide.Shows.bare (s := t)
  refine {
    h with
    bundle := fun _ => h.bundle _
    eta := fun _ => h.eta _
    host := fun _ => h.host _
    sat := fun _ => h.sat _
    lo := dance h.lo
    hi := dance h.hi
    tgt := fun _ => h.tgt _
    align := fun _ => h.align _
    src := fun z => ?_
  }
  filter_upwards [ae z, h.src (f z)] with i e q
  unfold Slide.terms rotated
  rw [← e]
  exact q

lemma congruent (a : Bare Φ c P B) (w) (e : ∀ᶠ i in U, z i = w i) : B z = B w := by
  classical
  have aux (z w : ZSeq G ι) (e : ∀ᶠ i in U, z i = w i) (hz : 1 ≠ z) : B z = B w := by
    let f v := if v = z then w else v
    have f₁ : f 1 = 1 := ite_eq_right hz
    have ae (v) : ∀ᶠ i in U, f v i = v i := by
      by_cases h : v = z
      · simpa [f,h] using e.mono fun _ => Eq.symm
      · simp [f,h]
    have eq := unique (z := 1) a (replace a f f₁ ae) (by rw [Function.comp_apply, f₁])
    simpa [f] using congrFun eq z
  by_cases hz : 1 = z
  · by_cases hw : 1 = w
    · rw [← hz, ← hw]
    exact (aux w z (e.mono fun _ => Eq.symm) hw).symm
  exact aux z w e hz

public theorem laws : Bare.Laws F L Φ where
  reg a hx rx w := (cost a hx rx w).1
  deg a hx rx w := by simpa using price a hx rx w
  d a z := by
    rw [← (a.bundle z).slope_moment, bare_slope a, SLaw.moment_dilate, (a.bundle 1).slope_moment]
  slope := bare_slope
  integral a b g i w := D.chart_integral.mp (integral a b g (D.chart_integral.mpr i) w)
  tight := tight
  unique := unique
  eq_of_ae a e := congruent a _ e

lemma sat (a : Bare Φ c P B) (hx : P.Wit x) (rx : D.Reg (B 1) x) :
    Bare Φ c (P.pre x) (fun z => D.pre (B z) x) ∧
      Bare Φ c (P.post x) (fun z => D.post (B z) x) := by
  obtain ⟨s,h⟩ := a.exists_slide
  have : Slide.Shows.Laws F L Φ := witnessLaws
  obtain ⟨_,_,w⟩ := h.witness hx rx
  exact SlideOps.sat h hx w

lemma of_mono (a : Bare Φ c P B) (q : Q.NL) (g : Q.Graph P f)
    (m : f.Mono) (t : ∀ z, D.chart.Tight (C z) (B z) f) : Bare Φ c Q C := by
  have tg := q.tight a.nl g
  have w := tg.im
  have r z := (t z).im D.chart_law
  have b := (sat a w (r 1)).1
  let i := P.base.incl f.im
  have im : i.im = f.im := Ob.im_incl w.le
  have tgt := w.incl.on.tgt.trans g.on.tgt.symm
  have e := Arr.comp_into m tgt im.le
  have iso := Arr.iso_into (Ob.mono_incl ..) m tgt im
  have graph : (P.pre f.im).Graph Q (i.into f) :=
    tg.cancel_mono m
      ⟨(Arr.src_into ..).trans w.incl.on.src, (Arr.tgt_into ..).trans g.on.src⟩
      (by rw [e]; exact w.incl.graph)
  refine b.of_isom q ⟨b.nl.tight q graph, iso⟩ (fun z => ⟨?_, iso⟩)
  apply ((t z).tight_post D.chart_law m ((Arr.tgt_into ..).trans (t z).on.src)).mp
  rw [e]
  rw [← a.eta z]
  exact D.chart_full.incl (r z)

lemma of_epi (a : Bare Φ c P B) (q : Q.NL) (g : P.Graph Q f)
    (m : f.Epi) (t : ∀ z, D.chart.Tight (B z) (C z) f) : Bare Φ c Q C := by
  have w := (a.nl.tight q g).ker
  have r z := (t z).ker D.chart_law
  have b := (sat a w (r 1)).2
  let p := P.base.proj f.ker
  have epi : p.Epi := Ob.epi_proj ..
  have k : p.ker = f.ker := Ob.ker_proj w.le
  have src : f.src = p.src := g.on.src.trans w.proj.on.src.symm
  have e := Arr.outOf_comp epi src k.le
  have iso := Arr.iso_outOf m epi src k.symm
  have graph : (P.post f.ker).Graph Q (f.outOf p) :=
    w.proj.cancel_epi epi
      ⟨(Arr.src_outOf ..).trans w.proj.on.tgt, (Arr.tgt_outOf ..).trans g.on.tgt⟩
      (by rw [e]; exact g)
  refine b.of_isom q ⟨b.nl.tight q graph, iso⟩ (fun z => ⟨?_, iso⟩)
  have tp : D.chart.Tight (B z) (D.post (B z) f.ker) p := by
    unfold p
    rw [← a.eta z]
    exact D.chart_full.proj (r z)
  apply (tp.tight_pre D.chart_law epi ((Arr.src_outOf ..).trans tp.on.tgt)).mp
  rw [e]
  exact t z

public theorem closure : Bare.Closure F L Φ where
  plus := plus
  same a q e := a.of_isom q e.isom (reflexive a)
  of_mono := of_mono
  of_epi := of_epi
  pre a hx rx := (sat a hx rx).1
  post a hx rx := (sat a hx rx).2

end OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
