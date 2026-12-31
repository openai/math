module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Starlight

/-!
# UV climate at every near booking

The shallow depth `base` covers the residual tag;
booked depth `depth N` covers the lids, through a climate limit.
These two synchronizations serve different purposes: shallow for
lit pose issuance, booked for fleet promotion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {α : Preamble W}

namespace Preamble

open Supply Anchor

omit [Reamp] [VelocityKit]

lemma rate_w (α : Preamble W) (d j) :
    (α.origin j).w =
    g.clock.speed (g.clock.shift 0 (α.b.colors (α.flag d).left)) := by
  have e : α.b.colors (α.flag d).left = α.b.center := by
    cases d
    · exact α.b.colors_hub
    · exact α.b.twin.colors_hub
  rw [α.speed, g.clock.shift_zero, e]

variable {I : Type} {U : UFrame I} {x : α.Glow I} {t : α.Sky} {N : ℕ}

lemma fresh_color (x : α.Glow I) (c : Col) (i : I) :
    g.clock.shift (-x.visit.lag i) ((x.pal α.b).colors i c) = α.b.colors c :=
  congrArg (fun r => r.colors i c) (x.fold α.b)

lemma Cloud.paint (sky : α.Cloud U x t) (d) :
    ∀ c ∈ (α.pair d).face, t.colors c = α.b.colors c :=
  fun c hc => tendsto_nhds_unique (sky.2.colors c ((α.pair_face d).le hc))
    (tendsto_const_nhds.congr fun i => (fresh_color x c i).symm)

lemma Cloud.lid (sky : α.Cloud U x t) (late : x.Late U N) (d) :
    TagSynch (α.depth N) (t.venue.tag (α.pair d).x) (g.lids α.q.p) := by
  refine Cloud.synch sky late ?_
  rw [← α.pair_face d, (α.pair_good d).slots]
  exact Finset.mem_insert_self ..

lemma Cloud.shallow (sky : α.Cloud U x t) (good : x.Good U α.b) (d) :
    TagSynch α.base (t.venue.tag (α.pair d).x) (fun _ => Tag.residual _ _) :=
  ((Cloud.lid sky good.atZero d).mono (Sunup.deeper _ _)).trans (Sunup.shallow _ _)
