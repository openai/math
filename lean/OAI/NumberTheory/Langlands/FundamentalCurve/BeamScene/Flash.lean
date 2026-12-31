module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene.Little
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Shutter
public import OAI.NumberTheory.Langlands.StrandLamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene.Halo
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Bar shutters. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
open ArithmeticIntersections Arith Strand
open scoped Ac

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [Subsingleton G]
    {L : ℝ} {t : Tape B.P L} (l : t.Label G) {m : PrimeMotion B.P G}

def barMeter (x : m.Pt) (I : Zone) (u s : ℝ) : m.H.C → ℝ :=
  m.sample.band l x.toPoint (I.bar G u) (I.bar G (u+s))

def barFull (x : m.Pt) (I : Zone) (s : ℝ) (f : Gauge m.H) : Prop :=
  ∀ (z : TimeGroup G) J, Zone.Shift z.1.toAdd J I → ∀ u ≥ 0,
    barMeter l x J u (TimeGroup.scale z * s) ((m.D.translate false z).c f.U.quot) =
      (z.scale * s * J.span) * f.B.rank

variable {l} (h : BeamScene l m)
    (x : m.Pt) (I : Zone) {u s : ℝ}
include h

lemma barGood (hs : 0 ≤ s) {w} (hw : (I.bar G s).mass < w) :
    Good l w (I.bar G s) := ⟨h.prep.step (I.step G hs), hw⟩

lemma barOK (hs : 0 ≤ s) {w} (hw : (I.bar G s).mass < w) :
    l.SlotOK w (I.bar G s) := h.good_ok (h.barGood I hs hw)

lemma bargrade (hu : 0 ≤ u) (hs : 0 ≤ s) {w} (hw : (I.bar G (u+s)).mass < w) :
    l.slots.GOK w (I.bar G u) (I.bar G (u+s)) :=
  let le : I.bar G u ≤ I.bar G (u+s) := by rw [I.add G hu hs]; exact le_self_add
  ⟨h.barOK I hu ((Profile.mass_le_mass le).trans_lt hw),
    h.barOK I (add_nonneg hu hs) hw, le⟩

lemma meter (hu : 0 ≤ u) (hs : 0 ≤ s) :
    Gauge.Meter (barMeter l x I u s) (s * I.span) := by
  have g := h.bargrade I hu hs (lt_add_one _)
  refine ⟨?_, h.band.spectator g _⟩
  have e : (I.bar G (u+s)).mass - (I.bar G u).mass = s * I.span := by
    rw [I.add G hu hs, Profile.mass_add, add_sub_cancel_left, I.mass G hs]
  rw [← e]
  exact h.band.probe g _

lemma paid (hs : 0 ≤ s) : Gauge.Paid (barMeter l x I 0 s) (s * I.span) := by
  refine ⟨h.meter x I le_rfl hs, ?_⟩
  rw [barMeter, I.zero G, zero_add]
  exact h.band.paid (h.barOK I hs (lt_add_one _)) _

variable [SlotJetAPI]

/-- As in `Lit` (we don't require a whole Lantern). -/
private lemma bandBlend {w a b c}
    (ab : l.slots.GOK w a b) (bc : l.slots.GOK w b c) :
    Blend (m.sample.band l x.toPoint a c)
      (m.sample.band l x.toPoint a b) (m.sample.band l x.toPoint b c) := by
  let P := x.toPoint.rep
  let S := m.sample.plate
  let J d e := S.jet S l m.sample w d e
  let F d e := (J d e).c.seq P.F.toAF
  have ex d e : (F d e).RightExact := (J d e).exactC.rightExact.seq P.rightExact
  let i := (S.jetRes S l m.sample w b c a c).post P.F.toAF
  let p := (S.jetRes S l m.sample w a c a b).post P.F.toAF
  have j := h.setup.slotJets
  have v := j.horiz false (by simp)
  have u := j.all false (by simp)
  have short (X : S.H.C) [IsBundle X] : ShortExactA (i.app X) (p.app X) :=
    P.short ((j.exactJet v v.toValid).exact (u.gok ab) (u.gok bc) X)
  have e {d e} (g : l.slots.GOK w d e) :
      m.sample.band l x.toPoint d e = fun X => len _ (F d e X) / t.mult := by
    funext X
    rw [eq_div_iff h.toOrbitScene.mult_pos.ne', mul_comm, h.band.width g]
    exact (x.toPoint.len_rep _).symm
  rw [e (ab.trans bc), e ab, e bc]
  exact (Blend.of_short _ (ex ..) (ex ..) (ex ..) short).div h.toOrbitScene.mult_pos.le

lemma blend (hu : 0 ≤ u) (hs : 0 ≤ s) :
    Blend (barMeter l x I 0 (u+s)) (barMeter l x I 0 u) (barMeter l x I u s) := by
  simp only [barMeter, I.zero G, zero_add]
  have g := h.bargrade I hu hs (lt_add_one _)
  exact h.bandBlend x (h.band.zeroGrade g.left) g

omit h [SlotJetAPI] [Group G] [BorelSpace G] [IsCompactLie G] [Subsingleton G] in
private lemma apart {A C : Profile G} (d : Disjoint (tsupport A) (tsupport C)) : A ⊓ C = 0 := by
  ext x
  change min (A x) (C x) = 0
  refine le_antisymm ?_ (le_min (A.nonneg _) (C.nonneg _))
  by_contra! p
  exact Set.disjoint_left.mp d
    (subset_tsupport A (lt_min_iff.mp p).1.ne')
    (subset_tsupport C (lt_min_iff.mp p).2.ne')

variable [HaveTapeTransfer] [RectangleTheory] [B.Valid] [SingleLevelActionAPI]
    (wind : m.D.TranslateLaw false) (v : (m.horiz false).Valid false)
    (hx : OrbitScene.Roving l m x)
include wind v hx

theorem flash {ε} (hs : 0 < s) (he : 0 < ε) :
    ∃ f : Gauge m.H, barFull l x I s f ∧ f.mass ≤ s * I.span + ε := by
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_add_of_pos_right (s * I.span) he)
  have wp := (mul_pos hs I.pos).trans hw
  obtain ⟨C,A,b,d,hb,hd,ra,mc,rect⟩ := I.slightly G hs hw
  obtain ⟨c,p,cd,sm,ga,cost⟩ := h.little wp (sub_pos.mpr mc) hd (sub_pos.mpr hw') A ra
  have gc := h.barGood C hb.le mc
  have gr (z) : Good l w ((A.bar G c).right z) := by
    have e : ((A.bar G c).right z).mass < w := by simpa using ga.lt
    rw [A.right G p.le] at e ⊢
    exact h.barGood _ p.le e
  have ma : 0 < (A.bar G c).mass := by rw [A.mass G p.le]; exact mul_pos p A.pos
  obtain ⟨z₀,d₀⟩ := A.far G C p hb
  have ok : l.BraidOK w 0 ((A.bar G c).right z₀) (C.bar G b) :=
    ⟨h.prep.zero,(gr z₀).toRegularLsc,gc.toRegularLsc,apart d₀, by
      rw [zero_add, Profile.mass_add, Profile.mass_right]; linarith only [sm]⟩
  have n := h.neutral wp.le
  obtain ⟨f,r,q,rec'⟩ := h.lamp wind v hx ga gc ma ⟨z₀,ok,d₀⟩ n
  refine ⟨f,?_,(div_le_iff₀ f.pos).mpr ?_⟩
  · intro z J shift u hu
    have ps := (mul_pos (TimeGroup.scale_pos z) hs).le
    obtain ⟨_,av⟩ := exists_gt (max (J.bar G u).mass (J.bar G (u+z.scale*s)).mass)
    obtain ⟨au,av⟩ := max_lt_iff.mp av
    have gv := h.barGood J (add_nonneg hu ps) av
    rw [J.add G hu ps] at gv
    rw [barMeter, J.add G hu ps,
      h.halo (gr z) gc (h.barGood J hu au) gv (rect c p cd z J shift) x n (rec' z),
      J.mass G ps, Profile.mass_right, r]
  · rw [add_sub_cancel] at cost
    rw [r]
    exact q.trans cost

lemma shutter : Gauge.Shutter (barMeter l x I) I.span where
  pos := I.pos
  grade p q := h.meter x I p q.le
  paid p := h.paid x I p.le
  blend p q := h.blend x I p.le q.le
  shot hs he := by
    obtain ⟨f,k,c⟩ := h.flash x I wind v hx hs he
    refine ⟨f,fun u hu => ?_,c⟩
    have g := h.meter x I hu hs.le
    rw [Gauge.spent_iff g]
    refine (g.read.iso (wind.one.some.c.app f.U.quot)).symm.trans ?_
    simpa using! k 1 I (fun t p => by simpa using p) u hu

end OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
