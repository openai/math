module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Graph
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSlope
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
Retargeting presentations and moving shifts.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter Topology
namespace Diag
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G}

public theorem pass_varying_infinity [Shifted L] {u : ι → ℝ} {r}
    (h : Tendsto u U (𝓝 r)) :
    L.Pass (fun i => (V.place none).line (u i)) 1 ((D.place none).line r) := by
  have ha : Adm U (fun _ => V) (fun i => (V.place none).line (u i)) := by
    refine ⟨.of_forall fun _ => Place.bundle_line ..,
      SLaw.UI.of_tendsto (a := (V.slope 1).shift r) ?_⟩
    refine (tendsto_const_nhds.slShift h).congr fun i => ?_
    simpa only [Place.shift, mul_one, V.place_weight, one_mul] using
      ((V.place none).slope_shift (u i) V.bundle_one).symm
  let a := L.mkBLink ha 1 (.of_forall fun _ => Place.eta_line ..)
  let b := (Shifted.lines (L := L)).line r
  have hd : D.d a.tgt = D.d b.tgt := by
    change _ = D.d ((D.place none).line r)
    rw [Place.d_line, D.place_weight, one_mul]
    refine tendsto_nhds_unique a.d (h.congr fun i => ?_)
    change u i = V.d ((V.place none).line _)
    rw [Place.d_line, V.place_weight, one_mul]
  have e : a.tgt = b.tgt := by
    by_cases ht : ∀ᶠ i in U, u i ≤ r
    · exact (a.below b rfl (ht.mono fun _ i => Place.mono _ i)).eq_of_d hd.ge
    · have he : ∀ᶠ i in U, ¬ u i ≤ r := Ultrafilter.eventually_not.mpr ht
      exact ((b.below a rfl (he.mono fun _ i => Place.mono _ (le_of_not_ge i))).eq_of_d hd.le).symm
  change L.Pass _ _ b.tgt
  rw [← e]
  exact a.pass

variable {s : Slide F L G} {c d : ι → ℝ} {P Q : Pack F L} {B C : ZSeq G ι → D.C.Ob}

public theorem Bare.moveDiag [Shifted L] [F.Here] (h : Bare Φ c P B) {r}
    (hl : Tendsto (d-c) U (𝓝 r)) :
    Bare Φ d P (fun z => (D.place none).shift ((z.lim U).R * r) (B z)) := by
  obtain ⟨s, hs⟩ := h.exists_slide
  let l (z : ZSeq G ι) : L.BLink :=
    ⟨_, _, _, pass_varying_infinity ((z.tendsto_R U).mul hl)⟩
  refine Slide.Shows.bare (s := { s with link z := l z * s.link z }) {
    hs with
    bundle := fun z => (Place.bundle_shift ..).mpr (hs.bundle z)
    eta := fun z => by rw [Place.eta_shift, hs.eta]
    src := ?_
    tgt := ?_
    align := ?_ }
  · intro z
    filter_upwards [hs.src z] with i hi
    change (V.place none).shift ((z i).R * (d i - c i)) ((s.link z).src i) =
      F.c.ob ((W.place none).shift ((z i).R * d i) ((s.slice z i).obj))
    rw [hi, Slide.terms, rotated,
      (F.place none).shift, (F.place none).shift, ← Place.shift_add, mul_sub, sub_add_cancel]
  · intro z
    change (D.place none).shift _ (s.link z).tgt = _
    rw [hs.tgt]
  · intro z
    change Endpt.Align (1 * (s.link z).g) _ _ _
    rw [one_mul]
    exact hs.align z

variable [FreeUl U] [Pack.Theory.{u}]

public theorem Pack.linkTightNL (hp : P.NL) (hq : Q.NL)
    {fs : ι → W.G.Arr} {f}
    (a : P.g.Arr Q.g (fun i => F.g.arr (fs i)) f)
    (h : ∀ᶠ i in U, W.Integral (P.n i) (Q.n i) (fs i)) :
    P.Tight Q f := by
  refine hp.tight hq (.of_link a h ?_)
  filter_upwards [hp.eq, hq.eq, h] with i h₁ h₂ h₃
  rw [h₁,h₂]
  exact F.integral h₃

public theorem Bare.isoDiag [ChartTheory] (h : Bare Φ c P B) (hq : Q.NL) {f}
    (hf : P.Isom Q f)
    (he : ∀ z, D.chart.Isom (B z) (C z) f) :
    Bare Φ c Q C := by
  obtain ⟨s, hs⟩ := h.exists_slide
  replace he := fun z => D.chart_isom.mp (he z)
  have sf : f :ₒ s.shadow.g.tgt ⟶ Q.base :=
    ⟨hf.on.src.trans (hs.shadow_same.base.symm.trans s.shadow.b.eta_tgt), hf.on.tgt⟩
  have zf z : f :ₒ (s.link z).g.tgt ⟶ Q.base := by
    rw [(hs.align z).eq]
    exact sf
  let q : Pack F L := { s.shadow with
    b := L.mkBLink s.shadow.b.adm (s.shadow.g.post sf hf.iso) s.shadow.b.eta_src }
  have qnl : q.NL := ⟨hs.shadow_nl.eq⟩
  let a (z) := L.mkBLink (s.link z).adm ((s.link z).g.post (zf z) hf.iso) (s.link z).eta_src
  have i : s.shadow.Isom q f := by
    refine ⟨Pack.linkTightNL hs.shadow_nl qnl
      (fs := fun j => (W.η.ob (s.shadow.n j)).id) ?_
      (s.shadow.termNeutral.mono fun _ h => W.integral_id h.bundle), hf.iso⟩
    refine (s.shadow.g.arr_post sf hf.iso).congr ?_
    filter_upwards [s.shadow.nSrc] with j ej
    rw [F.g.arr_id (by wt), ej]
  have u := (hs.shadow_same.symm.isom_congr (.refl _) hf).comp i.inv
  rw [hf.iso.comp_inv, i.on.tgt] at u
  refine Slide.Shows.bare (s := { s with shadow := q, link := a }) {
    hs with
    nl := hq
    bundle := fun z => (he z).right
    eta := fun z => (he z).on.tgt.symm.trans hf.on.tgt
    shadow_nl := qnl
    shadow_same := .of_isom u
    tgt := ?_
    align := fun z => (hs.align z).post (zf z) sf hf.iso }
  intro z
  have eq : (s.link z).g.cmp (a z).g = f := Map.UPLink.cmp_post _ (zf z) hf.iso
  change (a z).tgt = _
  rw [← Ultra.BLink.transport_cmp (a := s.link z) (b := a z)
    (.of_forall fun _ => rfl), eq, hs.tgt]
  exact (he z).transport_eq

end Diag
end OAI.NumberTheory.BSD.RADCOM
