module

public import OAI.NumberTheory.Langlands.Low.Door.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.Cloud.CloudLamp

/-!
# Low doors on centered clouds give windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

set_option autoImplicit false

namespace Cloud

/-- Reuse width one when nonpositive. -/
def normalize (d : ℝ) : {x : ℝ // 0 < x} :=
  if h : 0 < d then ⟨d,h⟩ else ⟨1,one_pos⟩

lemma normalize_pos {d : ℝ} (h : 0 < d) : normalize d = ⟨d,h⟩ := dite_eq_left h

end Cloud

namespace Low.Door

open CategoryTheory.Langlands

open LatticeModifications Lander Cloud

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  (L : Door A.center F)
  (d e : {x : ℝ // 0 < x})

@[instance_reducible]
def locker : Lander.Locker A.armor.B where
  C := C
  g := (gear F e.property).g
  shelf := L.shelf e.property

@[instance_reducible]
def pay : (L.locker e).Pay where
  lamp := A.lamp d e
  width := d
  pos := d.property
  alpha := A.scalar e
  showCut p := ((A.widen e).symm (A.widen_surjective e)).sb (L.cut e.property p)

@[instance_reducible]
def window : Lander.Window A.armor where
  view := Cloud.normalize
  locker e := L.locker (Cloud.normalize e)
  pay d e := L.pay (Cloud.normalize d) (Cloud.normalize e)

end Low.Door

end OAI.NumberTheory.Langlands
