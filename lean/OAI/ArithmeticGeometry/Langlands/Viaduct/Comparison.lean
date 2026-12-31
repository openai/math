module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Head
public import OAI.ArithmeticGeometry.Langlands.Viaduct.AddAPI
public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Statements: projection and comparison (Paper 5, §§8–9)

`Twice`: ret:additive (including extension to intervals);
can be used also for ret:tensorlevels.

`Joint.Bridge`: the theorem bridge:comparison,
also ret:mean and corollaries bridge:return and bridge:decision.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type} {Ω : Type} [TopologicalSpace Ω]

variable [H.Complete] [L.Complete]

section

variable [H.Independent] [L.Independent]

/-- Projection commutes with tensor sum on wires and on intervals:
both orientations. -/
structure Twice (i : H.Emb L) : Prop where
  wire : Additive i
  interval : Laminates i
  wireOp : Additive i.op
  intervalOp : Laminates i.op

end

namespace Joint

open MeasureTheory.Langlands

variable (J : Joint H L Ω)

/-- Projection from high to low, at every point, factors as projection
to M, moved by `g⁻¹` and sent to the low system. -/
def Pointwise [M.Complete] [Group K] (i : M.Emb H) (j : M.Emb L)
    (a : M.RightAct K) (g : Ω → K) : Prop :=
  ∀ (ω : Ω) ⦃X : W⦄ (F : Score (H.pred X)), F.L2 →
    proj (J.right ω) (((J.left ω).rankHom X).mapScore F) =
      seen j a (g ω)⁻¹ (proj i F)

variable [C.Complete] [MeasurableSpace Ω]

/-- Single projection bound. -/
def Single (i : C.Emb H) (j : C.Emb L) (v : Measure Ω) : Prop :=
  ∀ ⦃X : W⦄ (F : Score (H.pred X)) (G : Score (L.pred X)), F.Bounded → G.Bounded →
    (∫ ω, J.pair ω F G ∂v) ≤ ((j.rankHom X).mapScore (proj i F)).pair G

/-- Projection in mean from high to low equals scalar projection,
inserted on the low side. -/
def Mean (i : C.Emb H) (j : C.Emb L) (v : Measure Ω) : Prop :=
  ∀ ⦃X : W⦄ (F : Score (H.pred X)), F.Bounded →
    ∀ t, IsGreatest
      {y | ∀ z : L.pred X,
        (∫ ω, J.pair ω F (.ind z) ∂v) - t * rk z ≤
          (∫ ω, J.pair ω F (.ind y) ∂v) - t * rk y}
      (j ((proj i F).ge t))

variable [M.Complete]
variable [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- Comparison (and applications) in one direction. -/
structure Comparison (c : C.Emb M) (i : M.Emb H) (j : M.Emb L)
    (a : M.RightAct K) (g : Ω → K) (m : Measure Ω) : Prop where
  haar : MeasurePreserving g m (haarProb K)
  onto : Function.Surjective g
  pointwise : J.Pointwise i j a g
  criterion (v : Measure Ω) [IsProbabilityMeasure v] :
    J.Commutes (i.comp c) (j.comp c) v ↔ v.map g = m.map g
  mean (v : Measure Ω) [IsProbabilityMeasure v] :
    J.Mean (i.comp c) (j.comp c) v ↔ v.map g = m.map g
  single (v : Measure Ω) [IsProbabilityMeasure v] :
    v.map g = m.map g → J.Single (i.comp c) (j.comp c) v
  returns : J.Returns i j a g m
  decision : J.Decision g m

/-- The bridge theorem (and applications): both directions at once. -/
structure Bridge (c : C.Emb M) (i : M.Emb H) (j : M.Emb L)
    (a : M.RightAct K) (g : Ω → K) (m : Measure Ω) : Prop where
  forward : J.Comparison c i j a g m
  backward : J.swap.Comparison c j i a (fun ω => (g ω)⁻¹) m

end Joint
end OAI.ArithmeticGeometry.Langlands.Viaduct
