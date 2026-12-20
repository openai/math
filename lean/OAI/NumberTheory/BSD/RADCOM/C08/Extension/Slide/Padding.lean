module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Pad
import OAI.NumberTheory.BSD.RADCOM.C08.Section.FocusTr
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSlope
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
Rank-one padding presentation via PadSupply.

In a fixed rank-one neutral, at each nonnegative termwise shift
choose a near-full subcode with small slope deviation (from the
negative of the shift). Translate, then shift back at infinity,
getting slope law tending to Dirac zero. The bundle limit exists,
along the link such that the inclusion (generically) passes to
the identity.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter Topology
namespace Diag
universe u

namespace Padding
section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G} [Φ.Optimal]

open OAI.NumberTheory.HeckeWeil.AR

/-- Along an inclusion becoming full-rank, construct generic link and
bundle limit for a family with near-neutral slopes. -/
theorem threading (l : L.g.UPLink) (hr : l.tgt.rk = 1)
    {A : ι → V.C.Ob} (ha : ∀ i, V.Bundle (A i))
    (hm : Tendsto (fun i => V.r (A i)) U (𝓝 1))
    (hd : Tendsto (fun i => (V.slope (A i)).dev 0) U (𝓝 0))
    {f : ι → V.G.Arr}
    (hf : ∀ᶠ i in U, f i :ₒ V.η.ob (A i) ⟶ l.src i)
    (hn : ∀ i, (f i).Mono) :
    ∃ a : L.BLink, a.src = A ∧ D.η.ob a.tgt = l.tgt ∧
      D.Neutral a.tgt ∧ a.g.Arr l f l.tgt.id := by
  have hU := l.cut_self (A := fun i => (f i).im) (hf.mono (by intros; wt))
  have e : l.cut (fun i => (f i).im) = l.tgt.full := by
    refine eq_of_len_eq (by wt) (tendsto_nhds_unique hU.len ?_)
    rw [show len l.tgt.full = 1 from hr]
    apply hm.congr'
    filter_upwards [hf] with i hi
    rw [Arr.len_im, (hn i).len_eq, hi.src]; rfl
  obtain ⟨m,ms,mt,ma⟩ := l.exists_mono hf (a := l.tgt.id) (x := l.tgt) (by wt)
    (.of_forall hn) (by wt) (by rw [e]; simp)
  have hslope := SLaw.tendsto_dirac (hm.congr (fun i => (ha i).slope_mass.symm)) hd
  let a := L.mkBLink ⟨.of_forall ha, .of_tendsto hslope⟩ m
    (.of_forall fun i => congrFun ms.symm i)
  refine ⟨a, rfl, a.eta_tgt.trans mt, a.bundle_tgt.semi_iff.mpr ?_, ma⟩
  rw [tendsto_nhds_unique a.slope hslope, SLaw.lower_dirac_iff, SLaw.upper_dirac_iff]
  exact ⟨le_rfl, le_rfl⟩

theorem realize {P : Pack F L} (hp : P.NL) (hr : D.r P.tgt = 1)
    (c : ι → ℝ) (x : ι → W.G.Cut)
    (hx : ∀ i, Φ.Code (P.n i) (x i))
    (hlen : Tendsto (fun i => len (x i)) U (𝓝 1))
    (hdev : Tendsto (fun i => (W.slope (W.pre (P.n i) (x i))).dev (-c i)) U (𝓝 0)) :
    ∃ B p, Seed.Shows p Φ c P B ∧ ∀ z, D.Neutral (B z) := by
  let cut (z : ZSeq G ι) i := Φ.tr (P.n i) (x i) (z i)
  have dance : Dancing Φ U P.n cut := by
    refine ⟨fun z => .of_forall fun i => (hx i).tr _, fun z => .of_forall fun i => ?_⟩
    simp only [cut, ZSeq.one_apply, (hx i).core.tr_one]
  let A (z : ZSeq G ι) i := (W.place none).shift ((z i).R * c i) (W.pre (P.n i) (cut z i))
  have hh (z : ZSeq G ι) : ∃ a : L.BLink, a.src = (fun i => F.c.ob (A z i)) ∧
      D.η.ob a.tgt = P.base ∧ D.Neutral a.tgt ∧
      a.g.Arr P.g (fun i => F.g.arr ((W.η.ob (P.n i)).incl (cut z i))) P.base.id := by
    rw [show P.base = P.g.tgt from P.b.eta_tgt]
    have hh (i) : W.Reg (P.n i) (cut z i) := ((hx i).tr _).reg
    have hb (i) : W.Bundle (A z i) := (Place.bundle_shift ..).mpr (hh i).bundle_pre
    refine threading P.g ?_ (fun i => F.bundle (hb i)) ?_ ?_ ?_ (by intro i; wt)
    · rw [← P.b.eta_tgt]; exact hr
    · refine hlen.congr fun i => ?_
      rw [F.r]
      unfold A
      rw [Place.r_shift, (hh i).r_pre]
      exact ((hx i).core.len_tr _).symm
    · have hz := ((z.tendsto_R U).abs).mul hdev
      rw [mul_zero] at hz
      refine hz.congr fun i => ?_
      rw [F.slope (hb i)]
      unfold A
      rw [Place.slope_shift _ _ (hh i).bundle_pre,
        W.place_weight, one_mul]
      unfold cut
      rw [(hx i).slope_tr_pre, SLaw.dev_shift,
        zero_sub, ← mul_neg, SLaw.dev_dilate]
    · filter_upwards [P.b.eta_src, hp.eq] with i hi hi'
      change P.b.src i = _ at hi'
      unfold A
      rw [← hi, hi', F.eta_ob, F.eta_ob, Place.eta_shift, (hh i).eta_pre]
      exact F.g.arr_on (Ob.incl_on ..)
  choose a src tgt hn ha using hh
  refine ⟨fun z => (a z).tgt, ⟨cut, a⟩,
    ⟨⟨hp, fun z => (a z).bundle_tgt, tgt⟩, dance,
      fun z => .of_forall fun i => congrFun (src z) i, fun _ => rfl, ha⟩, hn⟩

end

open OAI.NumberTheory.HeckeWeil.AR

public theorem padTheory : PadTheory.{u} where
  exists_pads := by
    intro _ ι _ U _ W V D _ _ _ F L G Φ _ supply
    obtain ⟨A, hA, hr, hx⟩ := supply
    let P : Pack F L :=
      ⟨L.bLink (.const U (F.bundle hA.bundle)), fun _ => A,
       .of_ae (.of_forall fun _ => ⟨hA, F.eta_ob _⟩)⟩
    have hp : P.NL := ⟨.of_forall fun _ => rfl⟩
    have hpr : D.r P.tgt = 1 :=
      tendsto_nhds_unique P.b.r
        (tendsto_const_nhds.congr fun _ => ((F.r A).trans hr).symm)
    refine ⟨P, hp, .of_forall fun _ => hr, hpr, fun c hc => ?_⟩
    obtain ⟨n, hn⟩ := FreeUl.exists_tendsto (U := U)
    let ε i := 1 / ((n i : ℝ)+1)
    have he : Tendsto ε U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
    choose x hx hl hd using fun i => hx (c i) (hc i) (ε i) (by unfold ε; positivity)
    exact realize hp hpr c x hx
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using (tendsto_const_nhds (x := 1)).sub he)
        tendsto_const_nhds
        (fun i => (hl i).le) (fun i => (len_mono (hx i).reg.le).trans_eq hr))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun _ => SLaw.dev_nonneg ..)
        (fun i => (SLaw.call_add_put ..).symm.trans_le (hd i)))

end Padding
end Diag

end OAI.NumberTheory.BSD.RADCOM
