module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Fee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GradeJet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Rectangle comparison with markers
-/

/-!
## Rectangle inequalities on slot-grade cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac



section

variable {C : Ac.{0}} [Abel C] [Tensor C] [TensorExact C]
    {X S B A D : C}

theorem cyl_pull {i : Mor D B} (hi : i.Monic) (V : Sb X) :
    (X ◁ₐ i).pull ((tRight B).sub V) = (tRight D).sub V := by
  simpa [Sb.boxPlus, Mor.pull_bot, hi.ker]
    using Sb.boxPlus_pullR V i ⊥

theorem cyl_push {p : Mor S B} (hp : p.Epic) (V : Sb X) :
    (X ◁ₐ p).push ((tRight S).sub V) = (tRight B).sub V := by
  rw [← Sb.tensor_top, Sb.push_tensor, Mor.aid_push, Mor.push_top, hp.range, Sb.tensor_top]

/-- Push comparison along port→slot and pull to grade. -/
theorem through {p : Mor S B} {i : Mor D B} {r : Mor B A}
    (hp : p.Epic) (hi : i.Monic) (z : i ≫ₐ r = 0) (Y : Sb (X ⊗ₒ S)) (V : Sb X) :
    let F := tLeft X
    let DA := F.sub (p ≫ₐ r).ker
    let DB := F.sub p.ker
    let layer := (X ◁ₐ i).pull ((X ◁ₐ p).push Y)
    (Y ⊓ DA ≤ (tRight S).sub V ⊔ DB → layer ≤ (tRight D).sub V) ∧
    ((tRight S).sub V ⊓ DA ≤ Y → (tRight D).sub V ≤ layer) := by
  dsimp only
  have ex := tLeft_exact X
  rw [ex.sub_ker, ex.sub_ker, AF.map_seq, Mor.ker_seq, ← cyl_pull hi]
  let F := tLeft X
  have key {P Q} (h : P ⊓ (F.map r).ker ≤ Q) :
      (F.map i).pull P ≤ (F.map i).pull Q := by
    apply le_trans _ ((F.map i).pull_mono h)
    rw [Mor.pull_inf, ← Mor.ker_seq, ← AF.map_seq, z, AF.map_zero, Mor.ker_zero, inf_top_eq]
  have eq : (F.map p).push ((tRight S).sub V) = _ := cyl_push hp V
  constructor
  · intro h
    rw [← Mor.pull_push, eq] at h
    apply key
    rw [← Mor.push_inf_pull]
    exact Mor.push_le_iff.mpr h
  · intro h
    apply key
    rw [← eq, ← Mor.push_inf_pull]
    exact Mor.push_mono _ h

end


open Jet

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {s : Sample P G}
  {L : ℝ} {t : Tape P L} {l : t.Label G} {w v : ℝ}

theorem port_ker (pkt : PacketLaws l) (hs : l.HasSlots)
    {p : Port L} {a} (ok : l.SlotOK w a) (hp : p.Broad w a) :
    (l.portG p w a).ker = p.F l w a := by
  rw [Tape.Label.portG, ← Bundle.fiber_ker, hs.portMap_ker _ ok hp]
  exact (pkt.rational hp.fits.valid ok.regular).fiber_sat

variable [T2Space G] [SecondCountableTopology G]
  [Ambient R] [RectangleTheory]

/-- Rectangle comparisons after descending to grade. -/
theorem rectCut (pkt : PacketLaws l) (hs : l.HasSlots) (h : Setup l s)
    {a b} (ok : l.slots.GOK w a b) (hv : 0 ≤ v) (A E : Profile G) :
    let j := l.gradeJet s w a b (t.T v) (l.kernel v A)
    let cyl := (tRight (l.slots.grade w a b).gen).sub (l.kernel v E)
    (FirstRect (b-a) A E → j ≤ cyl) ∧ (SecondRect (b-a) A E → cyl ≤ j) := by
  let p := Tape.Label.anyPort (L := L) w b
  have hp : p.Broad w b := (ok.right : l.SlotOK w b).anyPort_broad
  let Y := jet l s p w b (t.T v) (l.kernel v A)
  let r := (l.slots.slot w b).map (l.slots.slot w a) (l.slots.res w b a)
  let i := (l.slots.grade w a b).map (l.slots.slot w b) (l.slots.inc w a b)
  have hi : i.Monic := (Bundle.monic_map_iff ..).mpr (Sb.incl_monic _)
  have z : i ≫ₐ r = 0 := by
    rw [← Bundle.map_seq, Slots.inc, Mor.ker_incl_seq, Bundle.map_zero]
  have epi : (l.portG p w b).Epic := Bundle.epic_map _ _ (hs.portMap_epic p ok.right hp)
  have e : l.portG p w b ≫ₐ r = l.portG p w a := by
    rw [Tape.Label.portG, ← Bundle.map_seq, hs.portMap_res p ok hp]
    rfl
  have key := through epi hi z Y (l.kernel v E)
  rw [e, port_ker pkt hs ok.right hp, port_ker pkt hs ok.left (hp.mono ok.le)] at key
  have eq : a + (b-a) = b := by exact add_tsub_cancel_of_le ok.le
  have fit : p.Fits w (a+(b-a)) := by simpa only [eq] using hp.fits
  constructor
  · intro g
    exact key.1 (by simpa only [eq] using RectangleTheory.first h h fit hv g)
  · intro g
    exact key.2 (by simpa only [eq] using RectangleTheory.second h h fit hv g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

end
end

/-!
## Testing the displacement of marker isogenies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open ArithmeticIntersections Arith Tower Level
open scoped Ac

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
    {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

abbrev Sealed (l : t.Label q.G) (w : ℝ) (A C : Profile q.G)
    {v : B.R.Place} (e : v.Eval) (lo hi : ℝ) : Prop :=
  Seal (residual B.compact) (l.slots.slot w A).obj (l.mark w A C).quot v e lo hi

variable [Ambient B.R]

/-- Isogeny gains no residual and is bracketed in depth at this window. -/
abbrev Scores (L : T.Level) (u : L.H.Isogeny)
    {v : B.R.Place} (e : v.Eval) (lo hi : ℝ) : Prop :=
  Seal (residual B.compact) ((L.stage false).realize.c u.tgt.obj)
    ((L.stage false).realize.c u.loss) v e lo hi

variable [SlopeKit B.R] [TotalKit B.R] [HaveCompact]
variable [SecondCountableTopology T.K] [JetLevelAPI] [SlotJetAPI] [Jet.PacketAPI]
    [RectangleTheory]

/-- Mark and its jet are tightly controlled. -/
theorem booth (hl : (lie q).IsTape l) {w A C D V U} (hp : 0 < A.mass)
    (m : Marker l w A C) (d : Marker l w D V) (u : Marker l w D U)
    {x a b} (ok : l.slots.GOK x a b)
    (iso : (((lie q).stage false).realizeGrade l x a b).IsIso)
    (h₁ : SecondRect (b-a) A D) (h₂ : FirstRect (b-a) C V) (h₃ : SecondRect (b-a) C U) :
    ∃ g : (lie q).H.Isogeny, 0 < g.rank ∧ ∀ {v : B.R.Place} (e : v.Eval) (lo hi),
      (Sealed l w A C e lo hi → Scores (lie q) g e lo hi) ∧
      (Sealed l w D V e lo hi → Sealed l w D U e 0 hi →
        Scores (lie q) (((lie q).slotSweep l x a b).jet.isogeny g) e lo hi) := by
  have hw := (hp.trans m.ha).le
  have st := setup hl
  have hj := (exactJet hl).hasJet ((all hl).gok ok)
  have hw' := st.hasTape hw
  obtain ⟨p,he⟩ := (all hl) A w m.okA m.ha hw'
  obtain ⟨p',he'⟩ := (all hl) C w m.okC m.hc hw'
  let H := (lie q).stage false
  let X := WireClass.OK.inN hw'
  have wtn : CutShows (WireClass.all.ofN X) (H.realize.cut p) (H.realize.cut p')
      (l.slots.slot w A).obj (l.mark w A C).quot := by
    rw [he,he']
    exact m.shows
  have := m.torsion
  obtain ⟨g,hg,eq⟩ := wtn.lift (horiz hl).cutExact
  refine ⟨g, ?_, ?_⟩
  · rw [eq,m.size]; exact mul_pos (slotJets hl).ambient.valid.mult_pos hp
  intro v e lo hi
  have cost := (isBoundedSize_residual (HaveCompact.coprime B)).toIsTorsionSize
  refine ⟨(hg.based H.realize.toBasedAddMap).shows.transfer _ cost wtn.shows,
    fun z₁ z₂ => ?_⟩

  let j := ((lie q).slotSweep l x a b).jet
  have s := (hg.jet hj iso).iso (IsoA.refl ((H.realize.c).obj (j.isogeny g).tgt.obj))
    (H.realize.c.iso (g.mapLoss j).symm)
  rw [he,he'] at s

  let G := l.slots.grade x a b
  have := d.torsion
  have := u.torsion
  have lhs := d.shows.tensor G
  have rhs := u.shows.tensor G
  have cmp := rectCut st.packetLaws (slotJets hl).ambient st.toSetup ok hw
  exact s.shows.trap _ cost lhs.shows rhs.shows
    ((lhs.left.sat_le_sat s.left).2 ((cmp ..).2 h₁))
    ((rhs.left.sat_le_sat s.left).2 ((cmp ..).2 h₁))
    ((s.right.sat_le_sat lhs.right).2 ((cmp ..).1 h₂))
    ((rhs.right.sat_le_sat s.right).2 ((cmp ..).2 h₃))
    (z₁.tensor cost G) (z₂.tensor cost G)

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

end
end
