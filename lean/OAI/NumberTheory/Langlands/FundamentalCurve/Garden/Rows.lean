module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Plots
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.PairLanding
import OAI.NumberTheory.Langlands.ED.PairHeight
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic
import OAI.NumberTheory.Langlands.EchoIso

/-! # Reading off at a mark -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable {d : Type}

/-! To apply renewal with partial-width landings but still evaluate
at all marks, write the mark as the sum of two available ones, then
use the direct sum of the corresponding diagrams as input to a
**single** mixing argument. (We have continuity of the reference
function for the sum, not separately.) -/

def noon (x : d → GaussRat) (i : d) : GaussRat := (x i).re
def night (x : d → GaussRat) (i : d) : GaussRat := (x i).im * GaussRat.I

private lemma night_real (x : d → GaussRat) : Width.sq (night x) ∈ realWidths := by
  intro i j
  simp [night]

private lemma join (x : d → GaussRat) :
    asVector (noon x) + asVector (night x) = asVector x := by
  funext i
  simp [asVector,noon,night,GaussRat.toComplex_apply]

variable [Division] [Fintype d]
variable {S : Arith}
variable {x : d → GaussRat}

lemma lands_row {I : Type} {U : UFrame I} {R : I → Arith} {p : Passage U R S}
    {Y : ∀ i, RelDiagram d (R i)} {A : Diagram d S.B}
    (h : Lands p Y A) (x : d → GaussRat) :
    Lands p (fun i => (Y i).subst (row x)) (A.subst (row x)) := by
  obtain ⟨b⟩ := h
  exact ⟨fun W => b.bridge (W.pull _),fun f => b.lifts (Division.pull _ f)⟩

def day (A : Diagram d S.B) (x : d → GaussRat) : Diagram Unit S.B :=
  (A.subst (row (noon x))).direct (A.subst (row (night x)))

def path (Y : RelDiagram d S) (x : d → GaussRat) : RelDiagram Unit S :=
  (Y.subst (row (noon x))).direct (Y.subst (row (night x)))

lemma lands_day {I : Type} {U : UFrame I} {R L : Arith} {p : Passage U (fun _ => R) S}
    [LiftRules p] {j : I → AddMap L R} {Y : I → RelDiagram d L} {A}
    (h : Lands p (fun i => (Y i).post (j i)) A) (x : d → GaussRat) :
    Lands p (fun i => (path (Y i) x).post (j i)) (day A x) :=
  Lands.direct_post (lands_row h _) (lands_row h _)

variable [Division.Laws] [PencilExtension.{0}]
variable {s : Scalar S}

lemma mark_component [S.Coherent] (hs : s.Valid) (hx : Width.sq x ∈ realWidths)
    {A B : Diagram d S.B} (ha : s.Horizontal A) (i : B.IsoOn A realWidths) :
    s.Horizontal (B.subst (row x)) ∧
    s.vec (B.subst (row x)) 1 = s.vec A (asVector x) := by
  have e := i.symm.subst (D := Set.univ) (fun W _ => real_pull hx W)
  have h := ha.subst hs (row x)
  exact ⟨h.of_isoOn hs e,by rw [← h.vec_isoOn hs e]; exact ha.vec_row hs x⟩

lemma day_mark [S.Coherent] (hs : s.Valid) (x : d → GaussRat)
    {A B : Diagram d S.B} (ha : s.Horizontal A) (i : B.IsoOn A realWidths) :
    s.Horizontal (day B x) ∧ s.vec (day B x) (asVector 2) = s.vec A (asVector x) := by
  obtain ⟨n,u⟩ := mark_component hs (x := noon x) (real_square _) ha i
  obtain ⟨m,v⟩ := mark_component hs (night_real x) ha i
  refine ⟨n.direct m hs,?_⟩
  unfold day
  have two : asVector (2 : Unit → GaussRat) = (2 : ℂ) • 1 := by
    funext
    simp [asVector]
    exact map_ofNat _ _
  rw [two,map_smul,n.vec_direct m hs,u,v,← map_add,join]
  simp [Diagram.subst]

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {P : PrimePlaces S} {t : Tape P L} [S.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {F : Parade P L G d}

local notation "here" => m.D.sub.stage false
local notation "tr" => m.D.translate false
local notation "mark" => m.D.sub.hvec s false

lemma slot_mark (turf : Terrain l m s) (g : Gala l m s realWidths F)
    (x : d → GaussRat) {w f A}
    (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (b : Bouquet m s realWidths F w f A) :
    s.Horizontal (day (F.slot w f) x) ∧
    s.vec (day (F.slot w f) x) (asVector 2) = (mark A (asVector x)).val := by
  let := turf.floor.ambient
  have ha := g.prices.horizontal hf hp b
  rw [m.D.sub.coe_hvec s false ha]
  exact day_mark turf.valid x ((m.D.sub.realize_similarity turf.valid false).horiz ha)
    ((((g.lanes.slot_cmp w hf).isoOn (fun W _ => g.lanes.slot_iso w hf W)).symm.mono
      (Set.subset_univ _)).trans (b.iso.post _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
