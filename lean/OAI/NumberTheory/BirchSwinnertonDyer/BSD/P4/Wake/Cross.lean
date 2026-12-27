module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Emblem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gaff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Comparison

/-!
# Recurrence-side zigzag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4.Wake

/-!
## Marked reduction and its positive complex
-/

section

open Graph Canvas

open Roc
open Depth P3.Vol P3.Paired Rec

variable {P : Probe.{0}} [P.Saturated]
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete] [T.AllObj] [T.AllMap]
  {F : C ⥤ Lat P} [F.Additive] {p : IEmbed T (Lat.tameSys P) F} {S : Stack C}
  {q : Reactor (S.image (RCat.core T .H))} {L : Loft q} {ι : Type} [Fintype ι]
  {W : SCat T .H} {a : Roc ι W L}

local notation "send(" F ")" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {sl : Sleeve (a.seeds p)} (k : a.Pack p sl) (t : Tune p ι W)

abbrev reduced := score (t.rack.image (rational P)) (k.lead_cycle t)

theorem good_marks :
    GoodMarks k.K (k.lead t) ↔ (reduced k t).plus.Acyclic :=
  score_acyclic _ _ (𝟭 _) k.d_zero

variable {B : Type*} [Category* B] [Abelian B]
  (I : Ind (QForm P) ⥤ B) [I.Additive]

/-- Graph projection, discarding padding. -/
def project :
    altitude I L p ⟶ send(incline I).obj (CochainComplex.truncGE k.K 1) :=
  (k.fly I).hom ≫ send(incline I).map (CochainComplex.πTruncGE k.K 1)

/-- Compatible with the paint markers. -/
lemma tap_project (i : ι) :
    (Pack.melted t I).hom ≫ (altitude I L p).classOf 1 _ (a.ray_cycle I p i) ≫
      homologyMap (project k I) 1 =
        ((reduced k t).push (incline I)).tap i := by
  erw [← cancel_mono (((reduced k t).push (incline I)).K.lowerι 1),
    Emblem.tap_lower, CochainComplex.classOf_map, assoc,
    CochainComplex.classOf_lowerι, project, comp_f, ← assoc (a.ray ..), ← assoc, Pack.fly_wf]
  exact projected ..

variable [PreservesFiniteLimits I] [PreservesFiniteColimits I]

lemma qi_project (n : ℤ) (h : 0 < n) :
    QuasiIsoAt (project k I) n := by
  have := CochainComplex.quasiIsoAt_πTruncGE k.K 1 n (by omega)
  unfold project
  infer_instance

end

/-!
## Crossing: recurrence side
-/

section

open Graph Canvas SharedCat Rect Shore Rec P3.Vol Roc

variable {B : Basin} {p : Site} {M : Type} [Fintype M]

abbrev fuel (B : Basin) : B.seabed :=
  (B.R.W.evalA.obj (Nest.wick B)).toQ
abbrev fire (B : Basin) := B.flue.obj (fuel B)

def melt (B : Basin) : fire B ≅ B.heatMark :=
  Pack.melted (Nest.tune B Empty) PIP.const

variable (W : Swatch p M)
variable {s : Soundings} (h : B.Bout W.Y s p.S)

/-- Roc with the paint markings; cf. Quorum. -/
@[instance_reducible]
def assignments : Roc M (Nest.wick B).bulb ((B.song W.Y).motif.loft h.stable) where
  cost := (B.song W.Y).motif.outlay h.stable
  pot := (B.song W.Y).motif.potent
  mark i := h.paint (W.mark i)
  potent _ := h.potent_paint _
  cycle i := h.paint_d (W.extra i).good (Entry.unit _)

/-- The arithmetic reduction of a swatch. -/
abbrev Cargo := (assignments W h).Pack (index B.R.W_isControlled) (h.fit _)

lemma has_cargo : Nonempty (Cargo W h) :=
  ⟨((assignments W h).ready _ (B.light_flats W.Y _ h.stable.tidy)
    (B.light_stack W.Y _)).reduction _⟩

abbrev red (k : Cargo W h) : Emblem M (fuel B) :=
  reduced k (Nest.tune B M)

abbrev redHot (k : Cargo W h) : Emblem M (fire B) :=
  (red W h k).push B.flue

open Basin
open scoped TopWeight

def flare (B : Basin) (W : Swatch p M) :
    fire B ≅ (B.warm W).sketch.base :=
  melt B ≪≫ asIso (B.seaWax B.thermal W)

/-- Arithmetic side of the completion comparison. -/
abbrev port (B : Basin) (W : Swatch p M) : Emblem M (fire B) :=
  (banner (B.warm W).sketch (Set.range B.axis)).via (flare B W)

/-- Upstream arrow for this problem. -/
abbrev Ticket := Launch
    (B.heatCone W) (B.Signed B.thermal W)
    (altitude PIP.const ((B.song W.Y).motif.loft h.stable) (index B.R.W_isControlled))
    ((assignments W h).ray PIP.const (index B.R.W_isControlled))

lemma has_ticket : Nonempty (Ticket W h) := by
  let J := glaze (Air.lee B.thermal)
  suffices Nonempty (Launch (B.heatCone W) (B.Signed B.thermal W)
      (Scribe.ink h.vert J) (fun i => J.map (h.paint (W.mark i)))) from this
  obtain ⟨f,q,t⟩ := B.compares_leaf B.thermal W.main h
  exact ⟨f,q,fun i => t (W.mark i) (W.extra i) W.unit⟩

variable {W h}
variable (t : Ticket W h)

def toPort : (t.raised (melt B)).Stroke (port B W) :=
  t.direct (melt B) (banner (B.warm W).sketch (Set.range B.axis))
    (B.seaWax B.thermal W)
    ((B.stitching B.thermal p).line W.main).sew
    (fun n _ =>
      inferInstanceAs (QuasiIsoAt (((B.stitching B.thermal p).line W.main).sew) n))
    (B.sounding_signed B.thermal W)

def toRed (k : Cargo W h) :
    (t.raised (melt B)).Stroke (redHot W h k) :=
  t.via (melt B) (redHot W h k) (project k PIP.const)
    (qi_project k PIP.const)
    (fun i _ => tap_project k (Nest.tune B M) PIP.const i)

end

end BSD.P4.Wake

end OAI.NumberTheory.BirchSwinnertonDyer
