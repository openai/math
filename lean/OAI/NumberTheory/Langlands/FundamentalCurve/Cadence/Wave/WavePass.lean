module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.WaveUI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScalePass

/-! # Varying scales: limits -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

-- Varying-scale version of P1 ArithmeticIntersections.Arith.ScalePass (here for Wide).
-- Includes some of the same plumbing, for the same definitional behavior.
open Filter Topology

namespace Wave

variable {I : Type} {U : UFrame I} {R : I → Arith} {T : Arith}
  (w : Wave U)

section
variable [∀ i, Coherent (R i)]
variable (l : Wide U R T)

include l

theorem closed : UIClosed U (w.modulate R) where
  zero := w.up l.closed.zero
  unit := w.up l.closed.unit
  bip a b := w.up (l.closed.bip (w.down a) (w.down b))
  tensor a b := w.up (l.closed.tensor (w.down a) (w.down b))

@[implicit_reducible]
def src (X : UISeq (w.closed l)) : UISeq l.closed :=
  ⟨_, w.down (UISeq.ui X)⟩

@[implicit_reducible]
def srcMor {X Y : UISeq (w.closed l)} (f : Mor X Y) :
    Mor (w.src l X) (w.src l Y) := f

@[implicit_reducible]
def scaleB : TFun (UISeq (w.closed l)) (T.scale w.r).B where
  obj X := Bundle.scale (l.b (w.src l X)) w.r
  map {X Y} f := l.b.map (X := w.src l X) (Y := w.src l Y) f
  map_aid X := l.b.map_aid (w.src l X)
  map_seq f g := l.b.map_seq (w.srcMor l f) (w.srcMor l g)
  map_add f g := l.b.map_add (w.srcMor l f) (w.srcMor l g)
  mul X Y := ALimData.bundleIso w.r _ _ (l.b.mul (w.src l X) (w.src l Y))
  mul_nat f g := l.b.mul_nat (w.srcMor l f) (w.srcMor l g)
  assoc X Y Z := l.b.assoc (w.src l X) (w.src l Y) (w.src l Z)
  braid X Y := l.b.braid (w.src l X) (w.src l Y)
  unit := ALimData.bundleIso w.r _ _ l.b.unit
  lunit X := l.b.lunit (w.src l X)
  runit X := l.b.runit (w.src l X)

@[implicit_reducible]
def boost : ALimData U (w.modulate R) (.id (T.scale w.r)) where
  closed := w.closed l
  g := l.g
  b := w.scaleB l
  fiber :=
    { app := fun X => l.fiber.app (w.src l X)
      natural := fun f => l.fiber.natural (w.srcMor l f)
      mul := fun X Y => l.fiber.mul (w.src l X) (w.src l Y)
      unit := l.fiber.unit }

end

theorem amplify {f : I → EReal} {x : EReal} (t : Tendsto f U.f (𝓝 x)) :
    Tendsto (fun i => scaleE (w.c i) (f i)) U.f (𝓝 (scaleE w.r x)) := by
  apply EReal.Tendsto.mul (EReal.tendsto_coe.mpr w.converges) t <;>
    (left; simp [w.r.property.ne'])

private theorem d_unscale {c : {x : ℝ // 0 < x}} (A : (T.scale c).Bundle) (X : A.Cut) :
    A.d X = scaleE c (A.unscale.d X) :=
  A.unscale.scale_d c X

variable [∀ i, Coherent (R i)]

set_option backward.isDefEq.respectTransparency.types false in
def wide (l : Wide U R T) : Wide U (w.modulate R) (T.scale w.r) where
  toALimData := w.boost l
  reg_src i := (l.reg_src i).scale (w.c i)
  reg := l.reg.scale w.r
  reg_wide := l.reg_wide.scale w.r
  exact := l.exact
  rank := l.rank
  eso := l.eso
  cuts := l.cuts
  strong := l.strong.scale w.r
  same := l.same
  deg u := w.converges.mul (l.deg (w.down u))
  upper u X := by
    intro r hr
    rw [d_unscale, ← (scaleE w.r).symm_apply_le]
    apply l.upper (w.down u) X
    refine (w.inverse.amplify hr).congr fun i => ?_
    rw [d_unscale]
    exact (scaleE (w.c i)).symm_apply_apply _
  lower u Y := by
    obtain ⟨X, h, t⟩ := l.lower (w.down u) Y
    refine ⟨X, h, ?_⟩
    simp_rw [d_unscale]
    exact w.amplify t
  cover Y :=
    let ⟨X, ⟨e⟩⟩ := l.cover (Bundle.unscale Y)
    ⟨⟨_, w.up (UISeq.ui X)⟩, ⟨ALimData.bundleIso w.r _ _ e⟩⟩

def climb {l : Wide U R T} {A : ∀ i, (R i).Bundle} {B : T.Bundle}
    (b : Bridge l.pass A B) :
    Bridge (w.wide l).pass (fun i => (A i).scale (w.c i)) (B.scale w.r) :=
  ⟨w.up b.ui, b.iso⟩

end Wave
end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
