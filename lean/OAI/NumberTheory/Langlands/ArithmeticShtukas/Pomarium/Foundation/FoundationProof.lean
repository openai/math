module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyCalmAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation.FoundationBasis
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation.FoundationOptics
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Tree foundation on a ray: proof

Verify seed purity using station generators, then combine with
the studio optics and our basis criterion.
-/

public section

-- To reduce cost unifying nested categories.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation

open _root_.CategoryTheory DG
open LatticeModifications Cache Emission Shuttle Supply

/-- Heart lifts are pure in degree zero by integral pricing. -/
private theorem pure_of_iso {A : Heart} {D : Mint A} (h : D.Good 1)
    {X Y} (i : X ≅ D.up.obj Y) :
    D.metal.price.Icc 0 0 X :=
  let p := h.metal.integral.pure_iHeart (D.lift Y)
  ⟨fun _ lt => D.metal.price.high_iso (p.1 lt) i.symm, D.metal.price.low_iso p.2 i.symm⟩

variable [CanvasLaw] [CastLaw] [TicketLaw] [DayLaw]

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

private theorem positive {p₀ s d} (age : x.Age U p₀ s d F m)
    {H : F → ℚ} (pos : F.cone.Pos (Lab.qr H))
    {D : Stand.Gleaner x U m} (h : D.Good 1)
    (p : ℚ → (Stand.test x U F m).Packet)
    (label : ∀ r, (Stand.test x U F m).label (p r) = r • H)
    {y X} (r : ℚ) (seed : Seed x U F m H y X) (hy : 0 < y + (r : ℝ)) :
    (node x U F m H D p).Pure r X := by
  obtain ⟨a, width, rfl⟩ := seed
  let B := Stand.bill x U F m
  let v : B.seeds.Obj := (index a, 0)
  have live : B.roll.live v (p r) := by
    refine age.prod.toSetup.live F.plainHead_valid v (p r) ?_
    rw [label]
    intro i
    change 0 < _ + ((r * H i : ℚ) : ℝ)
    rw [Rat.cast_mul]
    apply lt_of_lt_of_le _ (add_le_add_left (width i) _)
    rw [← add_mul]
    exact mul_pos hy (pos i)
  obtain ⟨e⟩ : Nonempty (Stand.Draw x U F m D) := age.prod.valid.look_draws .direct h
  exact pure_of_iso h
    ((Stand.see x U F m D (p r)).mapIso (Graph.Rep.isoAt age.gift.read.some (index a)) ≪≫
      Stand.take e v (p r) live)

end

open Flight Probe

theorem proven [FundingAPI] [SkyAPI] [SkyCalmAPI] : FoundationLaw := by
  constructor
  intro _ I K _ T x U p₀ s d F m age H pos D h L
  let := h.metal.integral.iMeasured
  have good : F.cone.Pos (Lab.qr H) := fun i => Rat.cast_pos.mpr (pos i)
  have valid := age.prod.valid
  choose p label rank using fun r : ℚ => valid.rich.realize (r • H) 1 zero_le_one
  have ex (r) : TriCat.Exact ((node x U F m H D p).Γ r) :=
    (DMap.exact (Stand.look x U F m D)).comp
      ((Stand.test x U F m).atPacket _ _).exact
  obtain ⟨g, b, l⟩ := sufficient age pos h L p
    (optics valid good h p label rank) ex (positive age good h p label)
  exact ⟨p, g, label, rank, b, l⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
