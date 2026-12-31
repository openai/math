module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.EchoRaysMarkDefs

/-!
# Wall tube seam

See ADS qpackwall and qecho (packet identification at the wall,
primitives, dependence on moving parameters).

The echo wave-front ansatz at the wall reduces, for a nonzero label,
to a single shot with the direct-packet tube conditions (ordinary
and possibly also extended). Consequently odd signals at the wall
are described by odd shots. And the tube characterization is helpful
for the wall-time primitive.

This file specifies `FaceWallTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Pack Wave Wave.Lab

namespace Echo

variable [Request] [Design] [Block] [Loom]

class FaceWallTheory : Prop where
  -- Brush

  brush_shot {P : Plan} {k} {ν f} :
    P.Brush ν f → P.Valid k → Lifts f → ν ≠ 0 → f ≠ 0 →
    ∃ i v, P.g.u i ≠ 0 ∧ (P.c i).Shot v ∧ ν = Phase.single i v
  iff_wTube {P : Plan} {k} {i : Site} {v : Word} {f} :
    P.Valid k → P.g.u i ≠ 0 → (P.c i).Shot v →
    (Lifts f ∧ P.Brush (Phase.single i v) f ↔
      (P.c i).WTube (P.useExt i) (P.g.q i) (P.g.u i) P.p v f)

  -- Coefficient operations

  signalCoeff_neg_label (ν : Phase) (p : WallTen) :
    signalCoeff (-ν) p = wconj (signalCoeff ν p)
  signalCoeff_wTime {p : WallTen} :
    SmoothW p → ∀ ν, signalCoeff ν (wTime p) = wdt (signalCoeff ν p)
  signalCoeff_wPrim {p : WallTen} :
    SmoothW p → ∀ ν, signalCoeff ν (wPrim p) = wprim (signalCoeff ν p)
  liftsOn_signalCoeff {X R : Type} [Reps X R] {p : X → WallTen} {s : Set X} :
    JointW p s →
    LiftsOn (fun x : X × Phase × KCyl => signalCoeff x.2.1 (p x.1) x.2.2) (s ×ˢ Set.univ)
  price_signalCoeff {p : WallTen} {w} :
    SmoothW p → Price w p → ∀ ν, Price w (signalCoeff ν p)
  arc_signalCoeff {X R : Type} [Reps X R] {F : Family X} {w} {p : X → WallTen} :
    F.Face w p → F.Valid → ∀ {μ f}, F.paths μ f →
    ∀ ν, Arc (fun t x => signalCoeff ν (p (μ t)) (Box.turnW (f t) x))
  regular_signalCoeff {P : Plan} {k} {p : WallTen} :
    P.Face k p → ∀ ν, RegularZ (2 * k) (signalCoeff ν p) Set.univ

  -- Forward coefficient characterization

  wEven {p : WallTen} : SignalW p → ∀ ν, Pack.wEven (signalCoeff ν p)
  coeff_zero {p : WallTen} : SignalW p → signalCoeff 0 p = 0
  shot {P : Plan} {k w} {p : WallTen} :
    P.Signal k w p → P.Valid k → ∀ {ν}, Phase.Label ν → signalCoeff ν p ≠ 0 →
    ∃ i v, P.g.u i ≠ 0 ∧ (P.c i).Shot v ∧ OddWord v ∧ ν = Phase.single i v
  single_shot {P : Plan} {k w} {p : WallTen} :
    P.Signal k w p → P.Valid k →
    ∀ {i v}, IntWord v → signalCoeff (Phase.single i v) p ≠ 0 →
    P.g.u i ≠ 0 ∧ (P.c i).Shot v ∧ OddWord v
  markTube {P : Plan} {k w} {p : WallTen} :
    P.Signal k w p → P.Valid k →
    ∀ {i v}, P.g.u i ≠ 0 → (P.c i).Shot v →
    MarkTube (P.g.q i) (P.g.u i) P.p ((P.c i).row false v) ((P.c i).row (P.useExt i) v)
      (signalCoeff (Phase.single i v) p)
  support {P : Plan} {k w} {p : WallTen} :
    P.Signal k w p → P.Valid k →
    ∀ {i v}, IntWord v → ∀ {x}, signalCoeff (Phase.single i v) p x ≠ 0 →
    Price 0 (K.sin (x.1 - K.pi / 2 - P.g.q i) / P.g.u i)

  price_of_signalCoeff {P : Plan} {k} {p : WallTen} :
    P.Face k p → P.Valid k →
    ∀ {w}, (∀ ν, Phase.Label ν → Price w (signalCoeff ν p)) → Price (w - 2 * Jj) p

  -- Converse

  of_signalCoeff {P : Plan} {k w} {p : WallTen} :
    P.Valid k →
    (∀ x, Phase.Per (fun θ => p θ x)) →
    Lifts (Function.uncurry p) →
    (∀ x, Phase.Spectral (fun θ => p θ x)) →
    (∀ ν, Phase.Label ν → signalCoeff ν p ≠ 0 →
      ∃ i v, P.g.u i ≠ 0 ∧ (P.c i).Shot v ∧ OddWord v ∧ ν = Phase.single i v ∧
        MarkTube (P.g.q i) (P.g.u i) P.p ((P.c i).row false v) ((P.c i).row (P.useExt i) v)
          (signalCoeff ν p) ∧
        Pack.wEven (signalCoeff ν p)) →
    Price w p →
    P.Signal k w p
  mk_signalCoeff {X R : Type} [Reps X R] {F : Family X} {w} {p : X → WallTen} :
    F.Valid →
    (∀ a ∈ F.dom, (F.plan a).Signal F.k w (p a)) →
    JointW p F.dom →
    (∀ {μ f}, F.paths μ f → ∀ ν, Phase.Label ν → ∀ x,
      Arc (fun t => signalCoeff ν (p (μ t)) (Box.turnW (f t) x))) →
    F.Signal w p

  -- Time primitive

  wTime_wPrim {p : WallTen} : SignalW p → wTime (wPrim p) = p
  wPrim_wTime {p : WallTen} : SignalW p → wPrim (wTime p) = p
  wPrim {X R : Type} [Reps X R] {F : Family X} {w} {p : X → WallTen} :
    F.Signal w p → F.Valid → F.Signal w (fun a => wPrim (p a))

variable [FaceWallTheory] {P : Plan} {k w : ℝ} {p : WallTen}

namespace Plan.Brush

export FaceWallTheory (iff_wTube)

theorem shot {ν f} (hf : P.Brush ν f) (hp : P.Valid k) (hl : Lifts f) (hn : ν ≠ 0) (hne : f ≠ 0) :
    ∃ i v, P.g.u i ≠ 0 ∧ (P.c i).Shot v ∧ ν = Phase.single i v :=
  FaceWallTheory.brush_shot hf hp hl hn hne

theorem of_wTube {i v f} (hp : P.Valid k) (hi : P.g.u i ≠ 0) (hv : (P.c i).Shot v)
    (h : (P.c i).WTube (P.useExt i) (P.g.q i) (P.g.u i) P.p v f) :
    P.Brush (Phase.single i v) f :=
  ((iff_wTube hp hi hv).mpr h).2

end Plan.Brush

namespace Plan.Face
export FaceWallTheory (regular_signalCoeff price_of_signalCoeff)
end Plan.Face

namespace Family.Face
export FaceWallTheory (arc_signalCoeff)
end Family.Face

namespace Family.Signal
export FaceWallTheory (wPrim mk_signalCoeff)
end Family.Signal

namespace Plan.Signal

export FaceWallTheory (shot single_shot markTube support of_signalCoeff)

theorem wPrim (h : P.Signal k w p) (hp : P.Valid k) : P.Signal k w (Lab.wPrim p) :=
  (h.single.wPrim (Family.valid_singleton.mpr hp)).eval () (Set.mem_univ _)

end Plan.Signal

end Echo

namespace Wave.Lab

export Echo.FaceWallTheory (signalCoeff_neg_label)

namespace SmoothW
export Echo.FaceWallTheory (signalCoeff_wPrim signalCoeff_wTime price_signalCoeff)
end SmoothW

namespace SignalW
export Echo.FaceWallTheory (wEven coeff_zero wTime_wPrim wPrim_wTime)
end SignalW

namespace JointW
export Echo.FaceWallTheory (liftsOn_signalCoeff)
end JointW

end Wave.Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
