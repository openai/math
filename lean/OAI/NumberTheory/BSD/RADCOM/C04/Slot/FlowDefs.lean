module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

/-!
# Flows and stable cuts

Work on raw radial diagrams. A flow has commuting actions by at least
two primes, each sharp isogenies of some finite depths. Other shifts are
typed but irrelevant.

A stable cut is a rational cut given at every width, invariant under
the indicated primes. We use the *primal* orientation: `X.rate x`
is the slope in width of the degree of the primal cut; `X.qrate x`
for its quotient (i.e. cost of the annihilator in dual terminology).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

variable {W : Coh}

structure IsFlow [W.Here] (X : W.C.Radial) (Q : Set Nat.Primes) : Prop where
  valid : X.Valid
  two : Q.Nontrivial
  rad_self {p : Nat.Primes} (hp : p ∈ Q) (u : ℝ) :
    X.rad p u u = (X.obj u).id
  rad_comp {p : Nat.Primes} (hp : p ∈ Q) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    X.rad p v w ⊚ X.rad p u v = X.rad p u w
  rad_comm {p q : Nat.Primes} (hp : p ∈ Q) (hq : q ∈ Q)
      {u v v' w : ℝ} (hu : u ≤ v) (hu' : u ≤ v') (h : v - u = w - v') :
    X.rad q v w ⊚ X.rad p u v = X.rad p v' w ⊚ X.rad q u v'
  isSharp {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.place p).IsSharp (X.obj u) (X.obj v) (X.rad p u v)

structure Stable (X : W.C.Radial) (Q : Set Nat.Primes) (x : ℝ → W.G.Cut) : Prop where
  reg (w : ℝ) : W.Reg (X.obj w) (x w)
  map_eq {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.η.arr (X.rad p u v)).map (x u) = x v

/-- Rate for the whole flow. -/
def speed (X : W.C.Radial) : ℝ :=
  W.d (X.obj 1) - W.d (X.obj 0)

def rate (X : W.C.Radial) (x : ℝ → W.G.Cut) : ℝ :=
  W.deg (X.obj 1) (x 1) - W.deg (X.obj 0) (x 0)

def qrate (X : W.C.Radial) (x : ℝ → W.G.Cut) : ℝ :=
  W.qdeg (X.obj 1) (x 1) - W.qdeg (X.obj 0) (x 0)

theorem qrate_eq (X : W.C.Radial) (x : ℝ → W.G.Cut) :
    X.qrate x = X.speed - X.rate x := by
  unfold qrate rate speed Coh.qdeg
  ring

variable {X : W.C.Radial} {Q Q' : Set Nat.Primes}

theorem Stable.mono {x} (h : X.Stable Q x) (hle : Q' ⊆ Q) : X.Stable Q' x :=
  ⟨h.reg, fun hp ↦ h.map_eq (hle hp)⟩

variable [W.Here]

namespace IsFlow

variable (h : X.IsFlow Q)
include h

theorem mono (hle : Q' ⊆ Q) (two : Q'.Nontrivial) : X.IsFlow Q' where
  valid := h.valid
  two := two
  rad_self hp := h.rad_self (hle hp)
  rad_comp hp := h.rad_comp (hle hp)
  rad_comm hp hq := h.rad_comm (hle hp) (hle hq)
  isSharp hp := h.isSharp (hle hp)

theorem isogeny {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    W.Isogeny (X.obj u) (X.obj v) (X.rad p u v) :=
  let ⟨_,_,hs⟩ := h.isSharp hp hu
  hs.toIsogeny

theorem bundle (w : ℝ) : W.Bundle (X.obj w) :=
  let ⟨_,hp⟩ := h.two.nonempty
  (h.isogeny hp (le_refl w)).source

end IsFlow

theorem SharpRF.flow {F : W.C.RF} {P : GoodSet} (h : F.SharpRF P) (B : Box) :
    (F.slot B).IsFlow P where
  valid := h.valid.slot _
  two := P.exists_pair
  rad_self hp := (h.slot_laws B).rad_self hp
  rad_comp _ := (h.slot_laws B).rad_comp _
  rad_comm _ _ _ _ _ _ _ _ := (h.slot_laws B).rad_comm _ _
  isSharp hp _ _ hu := (h.sharp B hp hu).isSharp

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
