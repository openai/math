module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.WidthAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Tuning

/-! # Width law for TP solution spaces -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

open Studio Gait
attribute [local instance] ACloud.real

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J] {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E) (r : Echo.Radar K J) (S : Finset (Place ℚ))

/--
Width law; also preserving an operation on solutions given by a real
matrix (useful particularly for complex structures).
-/
structure Curtain : Prop where
  law : Law (fun d => d.orchestra B T r) D.b S
  rotary (M : Matrix J J ℝ) (f : Spin (fun d => d.orchestra B T r) D.b S) :
    (∀ (d : Desk K) A hd, Palace.Tuning (d.chord B T r A) (d.chord B T r A) M (f d A hd)) → Rotary f

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum
