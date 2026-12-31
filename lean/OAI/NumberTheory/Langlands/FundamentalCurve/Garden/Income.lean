module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Earth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
public import OAI.NumberTheory.Langlands.LiftPennant
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Trip
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Radii
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic

/-! # Numbers and final assembly of the renewed system -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {d : Type} [Fintype d]
variable {D : Set (Width d)} {F : Parade P L G d}
local notation "here" => m.D.sub.stage false
local notation "tr" => m.D.translate false
local notation "mark" => m.D.sub.hvec s false

variable (turf : Terrain l m s)

lemma Terrain.fair (turf : Terrain l m s) : Fair l m := ⟨turf.toUnitPhase,turf.floor.ambient⟩

variable (h : Gardenia l m s D F)

variable [SetupPricesAPI] [RatesAPI] [PencilExtension.{0}]

include turf h

lemma prices (j : Lanes l m s D F) : Prices l m s D F := by
  let r := m.D.sub.realize_similarity turf.valid false
  have rk (w) {f} (hf : l.SlotOK 0 f) (W) :
      brank (F.slotH here w f W) = f.mass :=
    (r.rank _).symm.trans <| (brank_iso (j.slot_iso w hf W).iso).trans <|
      ((h.obj W).fair_slot turf.fair (hf.all_width _)).1
  have dg (w) {f} (hf : l.SlotOK 0 f) (W) :
      bdeg (F.slotH here w f W) = (l.slots.slot w f).deg + F.shift W * f.moment := by
    refine ((r.degree _).trans (one_mul _)).symm.trans <|
      (bdeg_iso (j.slot_iso w hf W).iso).trans <|
      ((h.obj W).fair_slot turf.fair (hf.all_width _)).2.trans ?_
    rw [turf.prices.deg (hf.all_width w)]
    change _ + (w + F.shift W - _) * _ = _
    ring
  have rkA {w f A} (hf : l.SlotOK 0 f) (ha : Bouquet m s D F w f A) :
      brank (A 0) = f.mass := (brank_iso (ha.iso.app h.zero).some).symm.trans (rk w hf 0)
  have horiz {w f A} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (ha : Bouquet m s D F w f A) :
      (m.scalar s false).Horizontal A := ⟨ha.pencil,(rkA hf ha).symm ▸ hp⟩
  refine {
    rates := fun W => ((h.obj W).fair_rates turf.fair).symm
    tape_rank := fun {_ W} hw =>
      ((h.obj W).tape.rank hw).trans (by rw [(h.obj W).mult, one_mul])
    neutral := fun {_ W} => (h.obj W).tape.neutral
    slot_rank := rk
    degree := dg
    horizontal := horiz
    bouquet := fun w _ hf => ?_
    gram := fun {w f _} hf hp ha {x} hx => ?_ }
  · obtain ⟨A,ha,hb⟩ := PencilExtension.lift turf.target (j.slot w hf)
    exact ⟨A,h.generates ▸ ha,hb⟩
  · refine ((horiz hf hp ha).gram_diag turf.scalar x).trans ?_
    rw [rkA hf ha, ← bdeg_iso (ha.iso.app hx).some, ← bdeg_iso (ha.iso.app h.zero).some,
      dg w hf, dg w hf, h.start, zero_mul, add_zero, add_sub_cancel_left]

variable [SlotsAPI] [Jet.SetupAPI]
variable [HaveTapeExact] [HaveTapeDepth]

lemma gala : Gala l m s D F := by
  have a W := staples ((h.obj W).fair turf.fair)
  have k W := turf.fair.liftKit (h.obj W) false (by simp)
  have j := lanes h k turf
  exact ⟨h,a,k,radii turf.toStaples h.toBadge a,prices turf h j,j,wander h k⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
