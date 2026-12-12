module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitEpimorphism
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitFamily

/-!
# Uniform bounds for the meridian quotient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric

variable {b : NearbyMark B}

open Groups (FI)
open GrowthBounds
variable [Tangent.Current] {n : ℕ → FI} {T : ∀ m, LineCohomology.Line G (n m)}
  {W : ∀ m, PeriodVariation B (G.Index (n m))}
  {J : Hall} {k : Type} [DecidableEq k] [Fintype k]
  {V : Panel 2 J k} {j : Pass J B.D}

lemma ConvolutionFamily.buttons [CocycleExtension] (f : ConvolutionFamily D V j n T W)
    (a : SlitMarking D b) (c : ∀ m, BoundaryVariation b (W m)) :
    ∃ u : ∀ m, ((c m).panel.pull j).Map V, (∀ m, LimitEpi (u m)) ∧
      BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ ((u m).β,(u m).dR) t := by
  obtain ⟨d,hd⟩ := accent_exists f.geo.core j
  obtain ⟨L,h,l,idR,ib⟩ := f.beacon _ a.face_over
  let g : ∀ m, Band a (T m) j V := fun m => ⟨L m,h m,l m⟩
  let S : ∀ x, MarkedSector D (j.lift x) :=
    fun _ => Classical.choice (markedSector_exists f.geo _)
  refine ⟨fun m => (g m).key S (f.flight m) (c m) hd, fun m => (g m).limitEpi .., ?_⟩
  let R := S J.zero
  have ep := f.affordable.ext_shifts _ _ (a.funnel.overlaps (R.same R.init))
  have el := ib _ R.twinkle
  start_ticket
  intro m
  have p := f.affordable.prices.pay m
  change WithinBound _ ((g m).bet R,(g m).dR d) _
  unfold Band.bet Band.dR
  apply WithinBound.pair
  · apply WithinBound.matMul p.fst (show WithinBound _ ((g m).lam R) _ from el.pay m)
    apply WithinBound.mat
    intro i k
    exact (ep.pay m).entry (.inl i) (.inr k)
  · apply WithinBound.matMul p.fst
    · exact idR.pay m
    apply WithinBound.matMul p.fst
    · apply WithinBound.mat
      intro i k
      have hi := p.snd.snd.snd.snd.fst.val.entry i k
      exact (farm_sale (go j)).run (hi.toFinsupp.amCoeff 0)
    · apply WithinBound.mat
      intro i k
      rw [introA,of_apply]
      apply WithinBound.ite
      · exact .fixed
      · exact .fixed
