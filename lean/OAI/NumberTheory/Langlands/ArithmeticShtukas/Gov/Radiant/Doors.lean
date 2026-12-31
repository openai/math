module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Matinee.Welcome
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Pride

/-!
# Radiance opens the gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory

namespace Radiant

variable (rad : H.Radiant D U d)
include rad

lemma threshold (l : D.BasicLaw) (u : H.Noon U q d) {z : Ramp g.clock I}
    (hx : d.Pal n x) (hy : d.Pal n y) (hz : d.Eligible U z)
    (le : x ≤ y) (ly : Ramp.LE U.f y.toRamp z) :
    H.Threshold D U (H.bureau.patch d z) x.shape y.shape z.shape where
  large := u.ground hz hy.eligible.nonempty ly.sub
  le := Ramp.LE.sub le
  ne := hx.eligible.nonempty
  licenses he hc ok :=
    ⟨Ramp.LE.sub le, hx.slots.trans hy.slots.symm,
      (u.mature hz he.toUnder ok
        (fun _ a => (Ramp.LE.sub le).trans (hc _ a)) hx.eligible.nonempty).grown,
      (u.mature hz he.toUnder ok hc hy.eligible.nonempty).grown,
      rad.admits l u hz he.toUnder ok hy ly hc hx le⟩

lemma matinee (l : D.BasicLaw) (u : H.Noon U q d) :
    H.Matinee D U q d where
  toNoon := u
  welcome hx hy hz := rad.threshold l u hx hy hz.eligible

end Radiant

end Gov

end OAI.NumberTheory.Langlands.ArithmeticShtukas
