module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Terrain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Seed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.ParadeStageFacts
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalPennantLiftAPI

/-! # The renewed system -/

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
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
variable {d : Type} [Fintype d]
variable (D : Set (Width d)) (F : Parade P L G d)

/-- A parade, with pencil properties on a domain `D` containing
`0` and generating all widths. -/
structure Gardenia : Prop extends F.Badge l m where
  domain : IsDomain D
  zero : 0 ∈ D
  generates : completed D = Set.univ
  start : F.shift 0 = 0
  tape {w} : (D ∩ F.domain w).Nonempty →
    IsPencil s.target (D ∩ F.domain w) (F.T w)
  slot (w) {f} : l.SlotOK 0 f → IsPencil s.target D (F.slot w f)

variable [R.NeutralTensor]
local notation "here" => m.D.sub.stage false
local notation "tr" => m.D.translate false
local notation "mark" => m.D.sub.hvec s false

/-- Completion of a horizontal slot to the full elliptic family.
The stage here is code intervals (uncompleted horizontal). -/
structure Bouquet (w : ℝ) (f : Profile G) (A : Diagram d (here).H.B) : Prop where
  pencil : IsPencil (m.scalar s false).target Set.univ A
  iso : (F.slotH here w f).IsoOn A D

/-- Numbers in the renewed system. -/
structure Prices : Prop where
  rates W : SameRates l (F W).label
  tape_rank {w W} : 0 ≤ w + F.shift W → ((F W).T w).rank = w + F.shift W
  neutral {w W} : 0 ≤ w + F.shift W → ((F W).T w).Neutral
  slot_rank (w) {f} (hf : l.SlotOK 0 f) (W) :
    brank (F.slotH here w f W) = f.mass
  degree (w) {f} (hf : l.SlotOK 0 f) (W) :
    bdeg (F.slotH here w f W) = (l.slots.slot w f).deg + F.shift W * f.moment
  bouquet (w) {f} (hf : l.SlotOK 0 f) : ∃ A, Bouquet m s D F w f A
  horizontal {w f A} : l.SlotOK 0 f → 0 < f.mass →
    Bouquet m s D F w f A → (m.scalar s false).Horizontal A
  gram {w f A} (hf : l.SlotOK 0 f) (hp : 0 < f.mass)
      (ha : Bouquet m s D F w f A) {x}
      (hx : Width.sq x ∈ D) :
    gram A (asVector x) (asVector x) =
      ((F.shift (Width.sq x) * f.moment / f.mass : ℝ) : ℂ)

/-- Horizontal compatibility. -/
structure Lanes : Prop where
  tape {w} : (D ∩ F.domain w).Nonempty →
    IsPencil (m.scalar s false).target (D ∩ F.domain w) (F.TH here w)
  slot (w) {f} : l.SlotOK 0 f →
    IsPencil (m.scalar s false).target D (F.slotH here w f)
  eval (w) {f} : l.SlotOK 0 f →
    (F.TH here w).Natural (F.slotH here w f) (F.domain w) (F.evalH here w f)
  res (w) {f g} : l.SlotOK 0 f → l.SlotOK 0 g → g ≤ f →
    (F.slotH here w f).Natural (F.slotH here w g) Set.univ (F.resH here w f g)
  rad {p u w f} : p ∈ t.uses → u ≤ w → l.SlotOK 0 f →
    (F.slotH here u f).Natural (F.slotH here w f) Set.univ (F.radH here p u w f)
  tape_iso {w W} : W ∈ F.domain w → (F.TCmp here w W).IsIso
  tape_cmp (w) :
    ((F.TH here w).post (here).realize.bundleAF).Natural
      (F.T w) (F.domain w) (F.TCmp here w)
  slot_iso (w) {f} (hf : l.SlotOK 0 f) (W) : (F.slotCmp here w f W).IsIso
  slot_cmp (w) {f} (hf : l.SlotOK 0 f) :
    ((F.slotH here w f).post (here).realize.bundleAF).Natural
      (F.slot w f) Set.univ (F.slotCmp here w f)
  eval_cmp (w) {f} (hf : l.SlotOK 0 f) {W} (hw : W ∈ F.domain w) :
    (here).realize.bundleAF.Covers (F.TCmp here w W) (F.slotCmp here w f W)
      (F.evalH here w f W) (F.eval w f W)

/-- Canonical isomorphism fixing constants under translation. -/
def tapeMove (z : TimeGroup G) (w) (W) :
    Mor ((F.TH here w).post (tr z).bundleAF W) (F.TH here w W) :=
  ((tr z).iso.app (F.Twires w W)).hom

abbrev slotMove (z : TimeGroup G) (w : ℝ) (f : Profile G) :=
  F.slotMove here here (tr z) w f (f.right z)

/-- Translation carries the slots and evaluations to those on the
right-translated profile, fixing tapes. -/
structure Wander : Prop where
  tape_iso (z w W) : (tapeMove m F z w W).IsIso
  tape (z w) :
    ((F.TH here w).post (tr z).bundleAF).Natural
      (F.TH here w) Set.univ (tapeMove m F z w)
  slot_iso (z w) {f} (hf : l.SlotOK 0 f) (W) :
    (slotMove m F z w f W).IsIso
  slot (z w) {f} (hf : l.SlotOK 0 f) :
    ((F.slotH here w f).post (tr z).bundleAF).Natural
      (F.slotH here w (f.right z)) Set.univ (slotMove m F z w f)
  eval (z w) {f} (hf : l.SlotOK 0 f) {W} (hw : W ∈ F.domain w) :
    (tr z).bundleAF.Covers (tapeMove m F z w W) (slotMove m F z w f W)
      (F.evalH here w f W) (F.evalH here w (f.right z) W)
  res (z w) {f g} (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (le : g ≤ f) (W) :
    (tr z).bundleAF.Covers (slotMove m F z w f W) (slotMove m F z w g W)
      (F.resH here w f g W) (F.resH here w (f.right z) (g.right z) W)

/-- Renewed system with convenience facts. -/
structure Gala : Prop extends Gardenia l m s D F where
  staples (W) : Staples (F W).label m
  kit (W) : (F W).LiftKit l m false
  tape_rad {p u w} : p ∈ t.uses → u ≤ w →
    (F.T u).Natural (F.T w) (F.domain u)
      (fun W => (F W).tape.radT p _ _)
  prices : Prices l m s D F
  lanes : Lanes l m s D F
  wander : Wander l m F

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
