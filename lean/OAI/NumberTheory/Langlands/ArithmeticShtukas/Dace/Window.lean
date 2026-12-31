module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Abundant

/-!
# Windows read the canonical earnings; concordance across compares the base recipe coin *as a row*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}

variable {v : JointWord a t} {w : JointWord o t} {L : Metal}

set_option backward.isDefEq.respectTransparency.types false in
structure Window (σ : Strait t) (v : JointWord a t) (L : Metal) where
  f : AF (till a).C L.heart
  good : (Mint.mk L f).Good 1
  draw : DrawHere a t (Mint.mk L f)
  p : JointTest a t
  wide : σ.Wide (price p (header v))
  white : day p (header v)

namespace Window

variable (i : Window σ v L)

abbrev mint : MintHere a := Mint.mk L i.f

abbrev look := view i.mint i.p

abbrev seen := see i.draw i.white

abbrev cash (ρ : Jacquard a M) (Ω : M) :=
  (due ρ Ω (price i.p (header v)) (lot (canon a t) i.p (header v))).map i.mint.up

/-- Visa of the minted coin through a window. Accounts for all headers,
whether at standard or free payload. -/
def Agrees (j : Window σ w L)
    {F : (jointDock a t).D.Obj ⥤ (jointDock o t).D.Obj}
    (f : F.obj (cell (header v)) ⟶ cell (header w))
    (ρ : Jacquard a M) (τ : Jacquard o M) (Ω : M) : Prop :=
  ∃ e : i.look ≅ F ⋙ j.look, (i.cash ρ Ω).Visa (j.cash τ Ω)
    (i.seen.inv ≫ e.hom.app _ ≫ j.look.map f ≫ j.seen.hom)

end Window

/-- High scan represented by windows. -/
def Overcast (σ : Strait t) (v : JointWord a t) : Prop :=
  ∃ s : Scanner (jointDock a t).D, s.Good ∧
    ∀ᶠ p in s.high, ∃ i : Window σ v s.L, Nonempty (i.look ≅ s.read p)

/-- In addition, target scan sees agreement with a source window. -/
def Parallel (σ : Strait t)
    {F : (jointDock a t).D.Obj ⥤ (jointDock o t).D.Obj}
    (f : F.obj (cell (header v)) ⟶ cell (header w))
    (ρ : Jacquard a M) (τ : Jacquard o M) (Ω : M) : Prop :=
  Overcast σ v ∧
    ∃ s : Scanner (jointDock o t).D, s.Good ∧
      ∀ᶠ p in s.high, ∃ (i : Window σ v s.L) (j : Window σ w s.L),
        i.Agrees j f ρ τ Ω ∧ Nonempty (j.look ≅ s.read p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
