module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Deck.Coat
public import OAI.NumberTheory.Langlands.BlochKato.TP.SectorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.NearDark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
public import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Eroding mixed negatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP



open ArithmeticIntersections FundamentalCurve Tower TimeGroup _root_.MeasureTheory Filter _root_.Topology

namespace Erode

section analytic
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  {p : Profile G} {ε : ℝ}

/-- A uniform erosion of a Jordan anchor. -/
lemma bump (hp : p.Jordan) (hε : 0 < ε) :
    ∃ b : Profile G, Continuous b ∧ b ≤ p ∧ p.mass - b.mass < ε ∧
      ∀ᶠ f in Profile.thin G, ∀ z, 0 < b z → ∀ a, 0 < f a →
        b z ≤ scale a * (p (a*z) - f a) := by
  obtain ⟨u,hu,up,-,d⟩ := Profile.exists_continuous_minorant
    (hp.mono fun _ h ↦ h.lowerSemicontinuousAt) (half_pos hε)
  obtain ⟨b,hb,bu,s,r⟩ := Profile.exists_continuous_minorant
    (Eventually.of_forall hu.lowerSemicontinuous) (half_pos hε)
  rw [Profile.dist_of_le up] at d
  rw [Profile.dist_of_le bu] at r
  refine ⟨_,hb,bu.trans up,by linarith, ?_⟩
  let N := {x : TimeGroup G × TimeGroup G × ℝ |
    b x.1 < scale x.2.1 * (u (x.2.1 * x.1) - x.2.2)}
  have openN : IsOpen N := isOpen_lt (by fun_prop) (by fun_prop)
  have core : tsupport b ×ˢ {(1,0)} ⊆ N := by
    rintro ⟨z,_⟩ ⟨hz,rfl⟩
    simpa [N] using s z hz
  obtain ⟨_,V,-,ov,sw,sv,tube⟩ :=
    generalized_tube_lemma b.hasCompactSupport isCompact_singleton openN core
  obtain ⟨U,hU,H,hH,h⟩ := mem_nhds_prod_iff.mp (ov.mem_nhds (Set.singleton_subset_iff.mp sv))
  obtain ⟨c,hc,pc⟩ := (frequently_gt_nhds (0 : ℝ)).and_eventually hH |>.exists
  refine Profile.eventually_thin.mpr ⟨U,hU,c,hc,fun f hf z hz a ha ↦ ?_⟩
  have t : (z,a,c) ∈ N :=
    tube ⟨sw (subset_closure hz.ne'), h ⟨(Profile.thin_one.mp hf).1 ha.ne', pc⟩⟩
  change b z < scale a * (u _ - c) at t
  exact t.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub (up _) (hf.2 a)) (scale_pos _).le)

end analytic

variable {B : Base} {T : Tower B} [SecondCountableTopology T.K]
  {q : LieQuotient T.K} {ε : ℝ}

variable [B.R.NeutralTensor] [B.Valid] [T.Valid] [KnobSectorAPI]

/-- Pressure for a fractional erosion. -/
lemma pin {p : Pin} (hp : 0 ≤ p) (on : p.Fits q) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ f in Profile.thin q.G, ∀ X : Deck q, f.mass ≤ X.w →
      X.source.Rational (X.label.kernel X.w f) →
      X.notch p ≤ X.source.sat (X.label.kernel X.w f) ⊔ X.blank (c • p) := by
  have s := KnobSectorAPI.sectors T
  have l := s.lie q on
  filter_upwards [l.pressure hp c hc' hc] with f hf X hx hr
  refine (s.sector X.valid).forward hp on (smul_nonneg hc.le hp) X.w f hx hr ?_
  intro i e
  have : (c • p).asEval e = c * p.asEval e := by
    obtain ⟨F,hF⟩ := p.eventually_through.exists
    rw [s.eval hF i e, s.eval (hF.smul c) i e]; rfl
  rw [this, ← l.natural]
  exact fun h ↦ hf _ (pos_of_mul_pos_right h hc.le)

variable [DeepDiagonalAPI] [SendAPI]

/-- Through for all the arithmetic decks after insertion. -/
def Melt (q : LieQuotient T.K) (p r : Pole T.K) (f : Profile q.G) : Prop :=
  ∀ {e : T.Active true} [e.Valid] (d : e.Diagonal) [d.Good]
    (X : Deck q) (hx : 0 ≤ X.w), f.mass ≤ X.w →
    X.source.Rational (X.label.kernel X.w f) →
    let Y := X.send e
    X.white e hx p ≤ Y.source.sat (Y.label.kernel Y.w f) ⊔
      Y.source.dark (Deck.coat d r)

/-- Uniform erosion of mixed negatives. -/
lemma uniform {p : Pole T.K} (hp : Pole.Valid q p) (hε : 0 < ε) :
    ∃ r : Pole T.K, Pole.Valid q r ∧ r ≤ p ∧ Pole.width p - Pole.width r < ε ∧
      ∀ᶠ f in Profile.thin q.G, Melt q p r f := by
  have slack : ∀ᶠ c in 𝓝 (1 : ℝ), Pin.width p.1 - c * Pin.width p.1 < ε/2 :=
    (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨c,hc',hc,hw⟩ :=
    ((frequently_lt_nhds (1 : ℝ)).and_eventually ((lt_mem_nhds one_pos).and slack)).exists
  have pd := hp.fits.depth
  obtain ⟨b,hb,le,hm,cross⟩ :=
    bump (pd.jordan_drop.mpr (Pole.depth_jordan p)) (half_pos hε)
  let r : Pole T.K := (c • p.1, Anchor.ofProfile (b.pull q.proj)
    ((jordan_pull b).mpr (Eventually.of_forall fun _ ↦ hb.continuousAt)) ⟨q,pull_onLevel b⟩)
  have pin0 : 0 ≤ p.1 := hp.nonneg.1
  have hr : 0 ≤ r := ⟨smul_nonneg hc.le pin0,(b.pull q.proj).nonneg⟩
  have rd : r.depth = b.pull q.proj :=
    Profile.ext fun z ↦ Pole.depth_apply hr z
  refine ⟨r, ⟨⟨(hp.fits.smul c).pin, pull_onLevel b⟩,hr⟩, ⟨?_,?_⟩, ?_, ?_⟩
  · exact smul_le_of_le_one_left pin0 hc'.le
  · intro z
    rw [← Pole.depth_apply hp.nonneg, ← pd.drop_apply]
    exact le _
  · rw [← Pole.width_add_mass_depth hp.nonneg, ← Pole.width_add_mass_depth hr,
      ← pd.mass_drop, rd, b.mass_pull _ q.proj_surjective,
      show r.1 = c • p.1 from rfl, map_smul, smul_eq_mul]
    linarith
  · filter_upwards [cross, pin pin0 hp.fits.fst hc hc'] with f h g e _ d _ X hx hw rat
    refine X.through d hx hp hr ?_ rat (g _ hw rat)
    rw [rd]
    exact Eventually.of_forall fun z ↦ h (TimeGroup.map q.proj z)

lemma near {e : T.Active true} [e.Valid] (d : e.Diagonal) [d.Good]
    (X : Deck q) (hx : 0 < X.w) {p : Pole T.K} (hp : Pole.Valid q p) :
    let k := (X.send e).label.source
    k.NearDark (k.focusing X.w 1) X.w (Deck.coat d p) (X.white e hx.le p) := by
  let := e.tower_valid
  intro k
  let Y := X.send e
  have hn := (X.bright_clear (e := e) hx.le hp).sat_neutral (Y.valid.tape.neutral hx.le)
  refine ⟨Deck.coat_nonpos d hp.nonneg, hn, ?_⟩
  intro ε hε
  obtain ⟨r,hr,le,hw,G⟩ := uniform hp hε
  have aim := k.aims_focusing X.w 1
  obtain ⟨U,hU,c,hc,g⟩ := Profile.eventually_thin.mp G
  filter_upwards [aim U hU c hc, aim.mass.eventually (gt_mem_nhds hx),
    aim.height_ne_top] with f hf hm ht
  refine ⟨_,_, Deck.coat_anti d hr.nonneg le, Deck.coat_nonpos d hr.nonneg, ?_,
    le_rfl,hn,by simpa using hε.le, ?_⟩
  · rw [Deck.coat_deg d hr.nonneg, Deck.coat_deg d hp.nonneg, neg_sub_neg]
    exact hw.le
  refine g f (Profile.thin_one.mpr ⟨hf.support,hf.le⟩) d X hx.le hm.le
    ((X.send_rational (e := e) f).mp (Arith.Bundle.d_ne_bot.mp ?_))
  exact (Y.valid.source_good.height_ne_top hx.le).mp ht

end Erode
end OAI.NumberTheory.Langlands.BlochKato.TP
