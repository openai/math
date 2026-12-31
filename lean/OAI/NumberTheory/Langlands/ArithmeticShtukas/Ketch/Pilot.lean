module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Milk
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
A picking device Ferry for the old active system through a
month prefix. Supports the Thin legacy year.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open scoped Ac
open LatticeModifications Filter Display Showroom WireSys Low Diagonal RX

variable {B : Backdrop}
variable {G : WireSys B.N}

variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {A : Stock B.N.op S} {L : WireSys B.N.op}
variable {Θ : Type}

/-- Statically picked vessel. -/
structure Ferry (O L : WireSys B.N.op) (A : Stock B.N.op S) (Θ : Type) where
  sea : UFrame Θ
  inc : L.Emb A.sys
  res : A.sys.Spec L
  pick : O.Junction (fun _ : Θ => L)

namespace Ferry

variable {O : WireSys B.N.op}

variable (P : Ferry O L A Θ)

variable (g : Console M.op G.op A)

structure Fueled (o : Tin G O) (j : S.Region) : Prop where
  valid : P.pick.Valid P.sea
  seed {X} (x : O.pred X) (hx : o.seed x) :
    ∃ y, P.pick.rel x y ∧ ∀ θ, A.ctrl.Supports j (P.inc (y θ))
  sticker {Y} (x : G.pred Y) :
    P.pick.rel (o.sticker x) (fun _ => P.res.sp (blank g x))

def crate (j : S.Region) {X} (x : O.pred X) : Θ → L.pred X :=
  let good (y : Θ → L.pred X) := ∀ θ, A.ctrl.Supports j (P.inc (y θ))
  Classical.epsilon fun y => P.pick.rel x y ∧
    ((∃ z, P.pick.rel x z ∧ good z) → good y)

variable {P g}

theorem Fueled.crate_ok {o j} (h : P.Fueled g o j) {X} (x : O.pred X) :
    P.pick.rel x (P.crate j x) ∧
      (o.seed x → ∀ θ, A.ctrl.Supports j (P.inc (P.crate j x θ))) := by
  let good (y : Θ → L.pred X) := ∀ θ, A.ctrl.Supports j (P.inc (y θ))
  have hex : ∃ y, P.pick.rel x y ∧ ((∃ z, P.pick.rel x z ∧ good z) → good y) := by
    by_cases hw : ∃ z, P.pick.rel x z ∧ good z
    · obtain ⟨y,a,b⟩ := hw
      exact ⟨y, a, fun _ => b⟩
    · exact ⟨_, h.valid.lift_rel x, fun hz => (hw hz).elim⟩
  obtain ⟨a,b⟩ := Classical.epsilon_spec hex
  exact ⟨a, fun h0 => b (h.seed x h0)⟩

end Ferry

/-- Stationary origin of the comparison. The old active system and
markings come from a fixed tailoring of the old passive system. -/
structure Master (G : WireSys B.N) where
  y : Tailor G
  v : y.a.View

namespace Master

variable (z : Master G)

abbrev O := (z.y.port z.v).sys

abbrev sticker := z.y.special z.v

abbrev tin : Tin G z.O where
  seed := fun {X} => (z.y.a.ctrl z.v).Supports (X := z.y.wire X) z.y.seed
  sticker x := z.sticker.sp (G.toOp _ x)

end Master

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
