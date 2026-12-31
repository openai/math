module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rig
public import OAI.NumberTheory.Langlands.BlochKato.SR.Solist

/-!
# Sky echoes

SR §§28,30 as used here. Interface for applying the gap echoes:

* axis: concavity of centered average, transfer of saturation between
  average and spots, to all-front rays, and (under the lines hypothesis)
  to compact ribbon rays;
* leg: all increments transfer to compact ribbon rays for price-eligible
  brushes at permitted temperatures.

Only positive temperatures are needed. Statements about spots and rays
are in terms of Watch.J, already centered (reading at the grove origin
is zero).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Brush

/-- Eligible for transfer from leg spot z at temperature s > 0. -/
def Eligible (t : Brush T (T.reg · a)) (o : Bool) (z : T.music.Time) (s M : ℝ) : Prop :=
  t.Cool M ∨ (M = 1 ∧ t.Bare o) ∨
    ∃ v, t.Masked o v M ∧ (if v then Age.u z * s else s) ≤ T.d

end Brush

namespace Sky

variable (Y : Sky T)

/-- Centered J at an axis spot. -/
abbrev arm (o b : Bool) (w : Y.stage.ArmSpot) :=
  (Y.stage.axis o b w).w.J ((Y.forest.over w).frame a)

/-- Centered J at a face spot. In this interface we only use ray 1
(to stay symmetric under the orientation flip). -/
abbrev face (o : Bool) {f} (w : Y.stage.FaceSpot f) :=
  (Y.stage.ray o 1 w).w.J ((Y.forest.over w).frame a)

abbrev leg (o : Bool) (w : Y.stage.LegSpot) :=
  (Y.stage.leg o w).w.J ((Y.forest.over w).frame a)

/-- Leg and ray-leg probes -/
abbrev legProbe (t : Brush T (T.reg · a)) (s : ℝ) (j : Y.stage.LegIx) :=
  s • t _ (Y.stage.record j.1 j.2)

abbrev faceProbe (r : Ribbon T.music) (t : Brush T (T.reg · a)) (s : ℝ)
    (j : Y.stage.FaceIx) :=
  s • t _ (Y.stage.record j.1 (Y.stage.pose r j.1 j.2))

variable (o : Bool) (t : ℕ → Brush T (T.reg · a))

abbrev armProbe (j : Y.stage.ArmIx) :=
  t j.1.1 _ (Y.stage.mark j.1 j.2)

abbrev frontProbe (j : Y.stage.FaceIx) :=
  t j.1.1 _ (Y.stage.mark j.1 j.2.1)

/-- Sky limit of centered axis scores. -/
def ember (x : Y.g.X a) : ℝ :=
  limUnder Y.U.f fun p => (Y.A p).axis o (t p) (Y.Z.rep _ x p)

def Priced {T : Screen B S} {a : T.R} (t : ℕ → Brush T (T.reg · a)) (α : ℝ) : Prop :=
  ∀ p, (t p).Warm (α^2) ∨ (t p).Cool (α^2)

/-- Arc where the compact (not just front) axis transfer applies. -/
structure Glow (α : ℝ) (l : ℝ → Y.g.X a) : Prop where
  metric (s t') : dist (l s) (l t') ^ 2 = (s-t')^2
  gain (s t') : Y.ember o t (l t') - Y.ember o t (l s) = α*(s-t')
  level (r) : 0 < r → ∀ s t', ((Y.G o).d a).v.M r (l s) =
    ((Y.G o).d a).v.M r (l t')
  fixed (r) : 0 < r → ∀ s t', dist (l s) (((Y.G o).d a).v.prox r (l t')) ^ 2 =
      dist (l t') (((Y.G o).d a).v.prox r (l t')) ^ 2 + (s-t')^2

/-- Axis transfer package -/
structure AzureArm (α : ℝ) : Prop where
  tends (x) :
    Tendsto (fun p => (Y.A p).axis o (t p) (Y.Z.rep _ x p)) Y.U.f
      (𝓝 (Y.ember o t x))
  lip (x y) : Y.ember o t y - Y.ember o t x ≤ α * dist x y
  concave (x y s) : 0 ≤ s → s ≤ 1 →
    (1-s)*Y.ember o t x + s*Y.ember o t y ≤ Y.ember o t (interp x y s)
  prox (x r) : 0 < r → Y.ember o t x ≤ Y.ember o t (((Y.G o).d a).v.prox r x)

  agrees {x y c} : (∀ w, Y.arm o false w (Y.armProbe t) y -
    Y.arm o false w (Y.armProbe t) x = c) → Y.ember o t y - Y.ember o t x = c
  saturated {x y} : α * dist x y ≤ Y.ember o t y - Y.ember o t x →
    ∀ w, α * dist x y ≤
      Y.arm o false w (Y.armProbe t) y - Y.arm o false w (Y.armProbe t) x
  front {x y} : α * dist x y ≤ Y.ember o t y - Y.ember o t x →
    ∀ w : Y.stage.FaceSpot none, α * dist x y ≤
      Y.face o w (Y.frontProbe t) y - Y.face o w (Y.frontProbe t) x
  compact {l} : Y.Glow o t α l →
    ∀ f (w : Y.stage.FaceSpot f) s t',
      Y.face o w (Y.frontProbe t) (l t') - Y.face o w (Y.frontProbe t) (l s) =
      α*(s-t')

/-- Ember and echo service -/
structure Azure : Prop where
  axis {a : T.R} (o : Bool) {t : ℕ → Brush T (T.reg · a)} {α} :
    0 < α → Priced t α → Y.AzureArm o t α
  peak : Y.Lead →
    ∀ o l α, 0 < α → Priced (fun p => (Y.A p).cantus o l α) α →
      Peak (fun x => Y.ember o (fun p => (Y.A p).cantus o l α) x / α)
        (Y.g.o (T.spotlight o l))
  leg {a : T.R} {o : Bool} {t : Brush T (T.reg · a)} {z s M} :
    t.Eligible o z s M → 0 < s →
    t.Strength M ∧
    ∀ {r : Ribbon T.music} {w v},
      z ∈ r.band → Y.stage.Focus r w v → Y.stage.Pitch v z → ∀ x,
        Y.face o w (Y.faceProbe r t (min 1 (Age.u z) * s)) x =
          min 1 (Age.u z) * Y.leg o v (Y.legProbe t s) x

end Sky

def Blue : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {Y : Sky T},
    Y.Ready → Y.Azure

end OAI.NumberTheory.Langlands.BlochKato.SR
