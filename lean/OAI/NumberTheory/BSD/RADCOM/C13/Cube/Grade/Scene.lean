module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade

/-!
# Bundled assumptions of Grade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

structure Scene where
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  [bridge : T.Bridge]
  W : Coh
  D : Coh
  [cw : W.Coords]
  [cd : D.Coords]
  [tw' : W.TorComplete]
  [td : D.TorComplete]
  [sw : W.Scaled]
  [sd : D.Scaled]
  Ps : GoodSet
  [rw' : W.RRegular Ps]
  [rd : D.RRegular Ps]
  G : QGroup
  i : W.Strong D
  [ci : i.Coords]
  Q : Tests T W.N
  R : Rotation (W.evalBase Ps) G
  K : ℝ
  n : ℕ
  M : Mix T D n
  [core : M.Core]
  [energy : M.Energy]
  j : Fin n
  o : Renew.Output W D Ps G T
  d : ℕ
  v : PhaseV T W Ps G
  V : Vertical T D
  Q' : Tests T D.N
  s : PhaseV T D Ps G
  p : Fin d → Post n
  B : Box
  ta : ℚ
  tw : ℚ
  A : Pen T D.C
  F : Pen T D.C
  g : HMat ℕ → D.G.Arr
  axis : Axis i Q R K M j o (d := d) v V Q' s
  ok : PostsOK p j
  ta_pos : 0 < ta
  tw_pos : 0 < tw
  bh : 0 < B.h
  panel : Panel M (V.pen B B.mass) p ta tw A F
  relay : Relay s M o.J p B ta tw A g

attribute [scoped instance] Scene.laws Scene.levels Scene.bridge Scene.cw Scene.cd Scene.tw'
    Scene.td Scene.sw Scene.sd Scene.rw' Scene.rd Scene.ci Scene.core Scene.energy

namespace Scene

variable (s : Scene)

abbrev m := marks s.p
abbrev H := refs s.M s.p
abbrev Cov := (refFrame s.p).qinc.cov
abbrev P := source s.s s.p s.B s.ta s.tw
abbrev cut := seedCut s.s s.p s.B
abbrev lifts := Lift s.A s.H s.F
abbrev fromP := From s.p s.o.J s.ta s.tw s.g

/-- Profile uniformly a test. -/
structure Test (f : Profile s.G) : Prop where
  lsc : f.Lsc
  le : f ≤ s.B.profile
  old {a : HMat ℕ} : a.DP (Y s.d) → (s.v.phase a).Test f
  new {a : HMat ℕ} : a.DP (Y s.d) → (s.s.phase a).Test f

end Scene

open scoped Quaternion

def Close {G : QGroup} (f₀ f₁ : Profile G) (ε : ℝ) (q : ℍ) : Prop :=
  0 ≤ ε ∧ ∀ z, f₀ z < f₁ z → ‖z.s - q‖ ≤ ε

structure Tiling (s : Scene) (ε : ℝ) where
  n : ℕ
  f : ℕ → Profile s.G
  q : ℕ → Fin 4 → ℚ
  test (k) : s.Test (f k)
  mono : Monotone f
  initial : f 0 = 0
  final : f n = s.B.profile
  lower : ∀ k < n, s.B.nuLo ≤ ‖quat (q k)‖ ^ 2
  close (k) : Close (f k) (f (k+1)) ε (quat (q k))

class TilingTheory : Prop where
  tiles (s : Scene) {ε : ℝ} : 0 < ε → Nonempty (Tiling s ε)

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
