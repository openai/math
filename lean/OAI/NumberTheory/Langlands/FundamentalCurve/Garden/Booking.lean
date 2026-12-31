module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Bedding
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Cortege
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Inn
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # Ticket argument on real widths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac


open Voucher

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {I : Type} {U : UFrame I} {S : Arith}
variable {p : Passage U (fun _ => R) S} {φ : Map R S}
variable {Q : PrimePlaces S} {t' : Tape Q L}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {d : Type} [Fintype d]

open scoped ComplexOrder in
lemma score [S.Coherent] [PencilExtension.{0}]
    (hs : s'.Valid) {A : Diagram d S.B} (ha : s'.Horizontal A) (z : bdeg (A 0) = 0) :
    IsScore (fun W => bdeg (A W)) := by
  have h := ha.family hs
  constructor
  · refine ⟨h.isDegree.poly.diff 0,fun W => ?_⟩
    have u := h.degree_affine W.mat
    rw [z,Complex.ofReal_zero,zero_add,h.isDegree.eval (Set.mem_univ _)] at u
    exact u.symm
  · intro x
    have u := h.degree_mono 0 x
    rw [zero_add,h.isDegree.eval (Set.mem_univ _),h.isDegree.eval (Set.mem_univ _),z] at u
    exact u.1

variable {b : ScalarBallot p φ l m s l' m' s'}
variable [PencilExtension.{0}]
variable [RelAPI] [SetupPricesAPI] [EvalMPAPI] [RatesAPI]

variable {k : Kit l m}

lemma gardenia {n : Depot p k} {Y : I → RelDiagram d m.H}
    (c : n.Cortege b Y) {A} (ha : s'.Horizontal A) (i : c.A.IsoOn A realWidths) :
    Gardenia l' m' s' realWidths c.parade := by
  let := b.ambient
  have hp : IsPencil s'.target realWidths c.A :=
    (ha.pencil.mono real_domain (Set.subset_univ _)).iso b.right_valid.effective i.symm
  refine {
    obj := fun W => (c.x W).valid
    map := fun f => (c.x _).route_valid (c.x _) (c.lift f)
    domain := real_domain
    zero := real_zero
    generates := real_generates
    start := c.zero
    slot := fun w _ hg => c.slot hp w (b.fair_rates.slotOK.symm ▸ hg)
    tape := fun {w} hw => c.tape (hp.mono ?_ Set.inter_subset_left) Set.inter_subset_right }
  let r W := bdeg (A W)
  have eq {W} (h : W ∈ realWidths) : r W = c.parade.shift W :=
    (bdeg_iso (i.app h).some).symm.trans (c.degree W)
  have hr : IsScore r := score b.right_valid ha ((eq real_zero).trans c.zero)
  refine ⟨hw,?_⟩
  rintro W ⟨h,k⟩ x hx
  have v := real_domain.add_diag h x hx
  refine ⟨v,show 0 < w + c.parade.shift _ from ?_⟩
  rw [← eq v,hr.add,eq h,← add_assoc]
  exact add_pos_of_pos_of_nonneg k (hr.nonneg ((Width.nonneg_diag_iff x).mpr hx))

variable [BookingAPI] [DeviationAPI]
variable [U.CI] [LiftRules p]

lemma book (b : ScalarBallot p φ l m s l' m' s') (k : Kit l m)
    {X : Raise I m false d} (seed : Seed X p s') :
    ∃ F J, Gardenia l' m' s' realWidths F ∧ Set.EqOn F.shift X.r realWidths ∧
      Padding.Valid J p X.v ∧
      Nonempty (Seated p m false l l' (bed X J).c (bed X J).X F) := by
  let := b.ambient
  obtain ⟨n,h⟩ := BookingAPI.book k b.toBallot X.v X.c (fun W i => (clipped X).X i W)
  obtain ⟨C,a⟩ := seed.hatchery b.right_valid k.toDanceDeck n.valid
  obtain ⟨e⟩ := a.lands
  choose x eq using fun W => (h W).issue (e.bridge W) (a.firm W)
  let c : n.depot.Cortege b (bed X n.pad).X :=
    ⟨C,e,x,fun W => (a.firm W).deg.trans (eq W).symm,(eq 0).trans a.zero⟩
  obtain ⟨A,ha,i⟩ := a.parent
  refine ⟨_,_,gardenia c ha i,fun W hw => (eq W).trans ?_,n.valid,⟨c.seated⟩⟩
  rw [bed_score,clip_eq hw]

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
