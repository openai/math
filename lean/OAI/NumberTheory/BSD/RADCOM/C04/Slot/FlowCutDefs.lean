module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Ops

/-!
# Saturated sub and quotient tables; box speed package
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

variable {W : Coh}

section Table
variable {N : Net} (X : W.C.Table N) (x : N.V → W.G.Cut)

def sat (i : N.V) : W.C.Cut := W.sat (X.obj i) (x i)

/-- Valid as subtable if all edges respect the saturation. -/
def pre : W.C.Table N := X.sub (X.sat x)

/-- Valid as quotient if all edges respect the saturation. -/
def post : W.C.Table N := X.quot (X.sat x)

@[simp] theorem sat_apply (i) : X.sat x i = W.sat (X.obj i) (x i) := rfl

@[simp] theorem obj_pre (i) : (X.pre x).obj i = W.pre (X.obj i) (x i) := rfl
@[simp] theorem obj_post (i) : (X.post x).obj i = W.post (X.obj i) (x i) := rfl

theorem arr_pre (e) :
    (X.pre x).arr e = (X.arr e).subMap (X.sat x (N.src e)) (X.sat x (N.tgt e)) := rfl
theorem arr_post (e) :
    (X.post x).arr e = (X.arr e).quotMap (X.sat x (N.src e)) (X.sat x (N.tgt e)) := rfl

end Table

variable [W.Here]

/-- A flow attaining the depths for a box. -/
structure FlowsIn (X : W.C.Radial) (Q : Set Nat.Primes) (B : Box) : Prop extends
    X.IsFlow Q where
  sharp {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.place p).Sharp (X.obj u) (X.obj v) (X.rad p u v)
      (B.lowDepth p (v - u)) (B.highDepth p (v - u))

theorem SharpRF.flowsIn {F : W.C.RF} {P : GoodSet} (h : F.SharpRF P) (B : Box) :
    (F.slot B).FlowsIn P B :=
  ⟨h.flow B, h.sharp B⟩

theorem FlowsIn.mono {X : W.C.Radial} {Q Q' : Set Nat.Primes} {B}
    (h : X.FlowsIn Q B) (hle : Q' ⊆ Q) (two : Q'.Nontrivial) :
    X.FlowsIn Q' B :=
  ⟨h.toIsFlow.mono hle two, fun hp ↦ h.sharp (hle hp)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
