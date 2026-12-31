module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarModel
import OAI.ArithmeticGeometry.Langlands.Marker.Tag.AmpBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Station
public import OAI.NumberTheory.Langlands.MatchesPath
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI

/-!
# Campus billing via stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open _root_.MeasureTheory _root_.Filter _root_.Finset Marker
open ArithmeticIntersections Arith EN Mixed
open scoped Classical BigOperators

variable [HaveSun] [EvalRank] [EvalConvolution] {B : Base} [B.R.Full]
  {p : Nat.Primes} {F : GField}
  {ι : Type} [Fintype ι] {I : Type} [Fintype I]

namespace Station

variable {c : Campus B} (s : Station c p F) (W : Type) [AddCommGroup W] [Finite W]




variable (ι) [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [Price.SlotLossAPI]

abbrev sector := B.sector p s.e F

lemma priced (g : c.Good) (hw : 0 ≤ s.w) :
    (s.port ι W).Priced s.sector := by
  have h := Price.SlotLossAPI.lossSlots
    ((g.slots.holds hw).active (Set.mem_univ F)) p
  have ev := h.eval s.e
  have modl := (B.prime p).canSpec.prismEval_model s.e s.X
  have ps := ev.slotPrism h.toIsSlots modl
  refine ⟨B.p_sector .., h.rules s.e, h.mono,
    fun hf => (h.rk_slot_of_mass hf).trans (one_mul _), ?_, fun w => ev.cluster (modl w)⟩
  intro I _ f hf
  let : RankCC (s.e.Total s.X) := BTMetric.rankCC _
  refine ⟨ps.proper hf, (ps.loss (h.rules s.e) hf).trans (one_mul _), fun y => ?_⟩
  obtain ⟨w,capture⟩ := h.exists_capture hf
  let d : PosReal := ⟨max w.val y, w.prop.trans_le (le_max_left ..)⟩
  refine ⟨d,le_max_right ..,?_⟩
  have dc := (h.prism (.eval s.e)).captured_width (capture (.eval s.e))
    (show w ≤ d from le_max_left w.val y)
  exact ((modl.captured d _).mp dc).2

end Station

section
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

def _root_.OAI.NumberTheory.Langlands.Base.locator (T : PlaceTower) (e : (B.prime p).Eval) : Localizer p where
  base := algebraMap _ _
  bar := (B.path p e T).emb.toRingHom
  commutes x := DFunLike.congr_fun
    (show ((B.path p e T).emb.toRingHom).comp (algebraMap ℚ _) =
      (algebraMap _ _).comp (algebraMap ℚ ℚ_[p.val]) from Subsingleton.elim ..) x

omit [HaveSun] [EvalRank] [EvalConvolution] [B.R.Full] in
lemma locator_at (T : PlaceTower) (e : (B.prime p).Eval) (F : GField) :
    At (Base.locator T e) (B.sector p e F) := by
  refine ⟨B.p_sector .., fun x => ?_⟩
  obtain ⟨n,hn⟩ := T.cofinal F
  change ‖(B.path p e T).emb _‖ = _
  rw [← GField.emb_incl hn, PlaceTower.Path.norm_emb, ← B.restrict_sector p e hn]
  rw [FinPlace.abv_restrict]; rfl

end


variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

namespace Station

variable [B.R.Excess] {c : Campus B}

lemma ink (s : Station c p F) (g : c.Good) (ι : Type) [Fintype ι]
    {n : ℕ} (hn : 0 < n) (hm : 0 < s.copies) :
    (s.port ι (Word L n)).Ink := by
  have := g.sky
  have hr : HasRate c.N.gen 1 := g.screen.rate_eq
  have unit {u : Tag ι (Word L n)} (hu : u.Unit) :
      tagEnergy c.N s.copies u = 1 :=
    hu.dist_amp (denominator_pos hr hn hm)
  refine ⟨fun u y => Showroom.carries s.e c.G s.copies y (tagScore_clear c.G s.copies u),
    fun {u d} hu hs => ⟨_, tagScore_law c.G s.copies u,
      by
        have h := tagEnergy_le hr (M:=s.copies) hu hs
        rw [Real.coe_toNNReal _ h.1]
        exact h.2⟩,
    fun {u} hu => (tagScore_law c.G s.copies u).trans (by rw [unit hu,Real.toNNReal_one]),
    fun hu hy he => (tagScore_cover c.G hu he).trans (unit hy),
    fun he => tagScore_cross c.G he⟩

end Station


class LineReady : Prop where
  whole (p : Nat.Primes) : ∃ S : Study (TiltK p), S.Domain Set.univ ∧ S.RegOn Set.univ id


variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [Price.SlotLossAPI]

omit [Price.SlotLossAPI] in
def Campus.Bright (c : Campus B) : Prop :=
  ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {ι : Type} [Fintype ι] {n} {p} {F} (s : Station c p F),
    0 < n → 0 < s.copies → 0 ≤ s.w →
    s.addr = (B.path p s.e c.T).choice F →
    (s.port ι (Word L n)).Light (Base.locator c.T s.e) s.sector s.w s.copies

lemma Campus.Good.bright [B.R.Excess] [Digit.API]
    [BoxBranchAPI] [BT.AptAPI.{0}] [WordRankLaw] [FruitLaw] [Request.PoleAPI] [LineReady]
    {c : Campus B} (g : c.Good) : c.Bright := by
  intro L _ _ _ ι _ n p F s hn hm hw ha
  obtain ⟨S,hd,hc⟩ := LineReady.whole p
  have hmch : B.Matches c.T s.e s.addr := Base.matches_iff.mpr ha
  exact ⟨⟨s.priced _ _ g hw,s.ink L g _ hn hm,s.serves _ _ g hmch hd hc⟩,
    (locator_at c.T s.e F).value,s.physical _ _ g,ha,rfl,rfl⟩


variable {L} {S : OpenSubgroup (AbsGal ℚ)} {n : ℕ}

namespace Fare

variable (j : Fare F S I (Tag ι (Word L n)))
  (c : Campus B) (w : ℝ) (M : ℕ)

def lane (hr : 0 < (c.s.X w).rank) (e : (B.prime j.q).Eval) :
    Station c j.q F :=
  ⟨e,w,hr,(B.path j.q e c.T).choice F,M⟩

def topSlot (t : Round) (i : I) := c.s.slot w F ((j.c i).leg j.l t.Q)

def cuts (θ : ℝ) (f : ℝ → ℝ) (i : I) :
    ((c.s.X w).tensor (tagRow c.G ι (Word L n) M).bdl).Cut :=
  ⨆ z, (Sb.pair _ _).rect (c.s.slot w F ((j.c i).leg j.l (θ+f z)))
    ((tagScore c.G M (j.c i).tag).ge z)

def total (θ : ℝ) (f : ℝ → ℝ) :=
  (B.prime j.q).canSpec.loss _ (j.cuts c w M θ f)

def localBill (e : (B.prime j.q).Eval) (θ : ℝ) (f : ℝ → ℝ) :=
  (B.prime j.q).canSpec.evalLoss e _ (j.cuts c w M θ f)


variable (t : Round) (rate ε : ℝ)

structure Trip : Prop extends j.Covered t rate ε w M where
  good : c.Good
  bright : c.Bright
  width : 0 < w
  copies : 0 < M
  tag : 0 < n

variable {j c w M t rate ε}

namespace Trip
variable (h : j.Trip c w M t rate ε)
include h

omit [Price.SlotLossAPI] in
lemma rank : 0 < (c.s.X w).rank := by
  have he := (h.good.slots.holds h.width.le).rank
  exact h.width.trans_eq ((one_mul w).symm.trans he.symm)

omit [Price.SlotLossAPI] in
lemma light (e : (B.prime j.q).Eval) :
    ((j.lane c w M h.rank e).port ι (Word L n)).Light (Base.locator c.T e)
      (B.sector j.q e F) w M :=
  h.bright L _ h.tag h.copies h.width.le rfl

omit [Price.SlotLossAPI] in
lemma local_eq (e : (B.prime j.q).Eval) (θ : ℝ) (f : ℝ → ℝ) :
    j.localBill c w M e θ f =
      ((j.lane c w M h.rank e).port ι (Word L n)).charge j.c j.l θ f := by
  let s := j.lane c w M h.rank e
  let : ∀ x, RankCC (e.Total x) := fun _ => BTMetric.rankCC _
  exact ((B.prime j.q).canSpec.prismEval_model e (s.X * s.Y ι (Word L n))).loss _


lemma collected {θ : ℝ} {f : ℝ → ℝ} (hf : ∀ z, θ + f z ≤ t.Q) :
    Avg (B.prime j.q).law (fun e => j.localBill c w M e θ f) (j.total c w M θ f) := by
  let sp := (B.prime j.q).canSpec
  have loss := Price.SlotLossAPI.lossSlots
    ((h.good.slots.holds h.width.le).active (Set.mem_univ F)) j.q
  obtain ⟨d,hd⟩ := loss.exists_capture (h.fit (v:=j.v) rfl).tuple
  have hc (e : (B.prime j.q).Eval) :
      sp.Captured e.len d _ (j.cuts c w M θ f) := by
    let s := j.lane c w M h.rank e
    let : ∀ x, RankCC (e.Total x) := fun _ => BTMetric.rankCC _
    have eq := (((sp.prismEval_model e s.X).captured d (j.topSlot c w t)).mp
      (hd (.eval e))).2
    obtain ⟨h1,h2⟩ := (h.safe (h.light e)).stable hf eq
    exact ((sp.prismEval_model e (s.X * s.Y ι (Word L n))).captured d _).mpr
      ⟨h1.finiteLoss,h2⟩
  exact ⟨sp.loss_integrable hc,sp.loss_integral hc⟩


omit [HaveSun] [EvalRank] [EvalConvolution] [Price.SlotLossAPI] h in
private lemma _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Avg.expect
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {x : ℕ → Ω → ℝ} {y : ℕ → ℝ}
    {s : Finset ℕ} (hg : ∀ k ∈ s, Avg μ (x k) (y k)) :
    Avg μ (fun ω => 𝔼 k ∈ s, x k ω) (𝔼 k ∈ s, y k) := by
  have i k hk := (hg k hk).int
  simp only [expect_eq_sum_div_card,div_eq_mul_inv]
  exact Avg.mul_right
    ⟨integrable_finsetSum _ i, by
      rw [integral_finsetSum _ i]
      exact sum_congr rfl fun k hk => (hg k hk).eqn⟩ _

lemma total_bound :
    𝔼 k ∈ t.steps, (j.total c w M (t.θ k) 0 - j.total c w M (t.θ k) t.f) ≤
      j.allowance t.f := by
  refine Avg.le (Avg.expect (fun k hk => Avg.sub
    (h.collected (θ := t.θ k) (f:=0) (by simpa using (h.fits.θ k hk).2))
    (h.collected fun z => (h.fits.age k hk z).2))) (Avg.const _) ?_
  intro e
  simp_rw [h.local_eq]
  exact h.bound (h.light e)

end Trip


variable (j c w M)

omit [EvalRank] [EvalConvolution] [Price.SlotLossAPI] [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
lemma total_eq (mark : S → Marker ι L) (hm : ∀ g, j.tag g = (mark g).tag n)
    (θ : ℝ) (f : ℝ → ℝ) :
    j.total c w M θ f =
      (Pressure.raw c.G mark n M).bill (c.s.X w) (c.s.slot w) F (B.prime j.q).canSpec
        j.s (j.s.age j.m j.r θ f) := by
  unfold Panel.bill total cuts Panel.slits
  simp_rw [j.leg_age]
  simp_rw [show ∀ i, (j.c i).tag = _ from fun _ => hm _]
  rfl

end Fare


theorem FairBound.bound {m : Probe.Modulation S} {π} {mark : S → Marker ι L}
    (h : FairBound m π mark) {c : Campus B} (g : c.Good) (bright : c.Bright) :
    Bound m π (panelCosts B c.s (raw c.G mark)) := by
  filter_upwards [h] with R hr
  intro n hn
  obtain ⟨η,he,hM⟩ := hr n hn
  refine ⟨η,he,?_⟩
  filter_upwards [hM,eventually_gt_atTop 0] with M h₀ hm
  intro F₀
  filter_upwards [h₀ F₀] with T ht
  filter_upwards [ht] with N hN
  obtain ⟨F,geF,hF⟩ := hN
  refine ⟨F,geF,fun v => ?_⟩
  obtain ⟨C,hp,hC⟩ := hF v
  refine ⟨C,hp,?_⟩
  rintro f hf r w hr hw I _ K rfl s hs hs'
  let j : Fare F S I _ := ⟨m,s,v,π v.p,fun g => (mark g).tag n,r⟩
  obtain ⟨rate,ε,hc⟩ := hC f hf r w hr hw I s hs hs'
  have ok : j.Trip c w M ⟨T,N,f⟩ rate ε :=
    ⟨hc,g,bright,(mul_pos hp hr).trans_le hw,hm,hn⟩
  have bd := ok.total_bound
  simp only [j.total_eq c w M mark (fun _ => rfl),expect_eq_sum_div_card,
    Round.steps,card_range] at bd
  exact bd

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
