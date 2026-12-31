module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cover

/-!
# Further KT calculus

Reflecting proof, for chart changes in a cell. This contract includes
facts holding even when the pin constraints aren't imposed, and allows
an axial frame/phase change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

variable [Through]
open Pack

namespace Stem

variable (s : Stem)

/-- Width and size conditions. -/
structure Buffer (primary : Bool) (p : ℝ) : Prop where
  deck : DeckOK s.can primary p
  fits : s.toBud.Fits s.can false p
  price : Price (-(c 24 : ℝ)) s
  mass {i} : s.Active i → ExactPrice 0 (waveMass (s.wave i))
  pin : s.Pin 1

def rod (g : GeoVec) : Sheaf :=
  s.cols { (0 : Aux) with geo := g }

structure Rack (p : ℝ) : Prop where
  ear {i} : ¬s.Active i → s.ears i = 0
  rod (g) : Sheaf.Fits s.can false p (s.rod g)
  level : s.virial = s.σ * s.b -
    (2 * afAction s.lam s.X + s.σ^2 / 2 +
      ∫ᶻ n, (s.W n - Through.val 0 s.ρ n) * s.ρ n ∂kProb2)
  price : Price (-(c 26 : ℝ)) (s.ears, s.pins, s.geoCol, s.virial)

/-- Rotating the packets while reselecting frame meridian. -/
structure Spin (b : Stem) (r : KS3) (θ : K) (α : Word) : Prop where
  bud : b.toBud = s.toBud.act r α
  frm : b.can.frm * KS3.az θ = r * s.can.frm
  flag : b.can.flag = s.can.flag
  τ : b.can.τ = s.can.τ
  b : b.can.b = s.can.b

structure Spins (b : Stem) (r : KS3) (θ : K) (α : Word) : Prop where
  mass (i) : waveMass (b.wave i) = waveMass (s.wave i)
  ears : b.ears = s.ears
  pins : b.pins = GeoVec.turn θ s.pins
  rod (g) : b.rod (GeoVec.turn θ g) = Sheaf.act r α (s.rod g)
  σ : b.σ = s.σ
  virial : b.virial = s.virial

/-- Ears and pins in two special directions, with the gradient variation
for external changes. -/
structure Quiet (p : ℝ) : Prop where
  phase (α : Word) :
    let y := { (0 : Bud) with X := s.X.rPhase α }
    s.dEars y = 0 ∧ s.dPins y = 0
  external {W} : EvenZ p W → ∀ b,
    let y := { (0 : Bud) with W := W, b := b }
    s.dEars y = 0 ∧ s.dPins y = 0 ∧ s.dρ y = 0 ∧
    s.dG y = fun w => mADens (fun n => ((W n - b : K) : KC)) (s.X w)

end Stem

class BarTheory : Prop where
  mass {x : Bud} {t} : x.Air → Price 0 x.lam →
    (∀ w, Harm w → Price t (waveMass (x.X w))) →
    Price t (x.σ - ∑ i,
      (if i = (0 : Clr) then x.lam else 1) * waveMass (x.X (Stem.car i)))
  rack {s : Stem} {primary p} : s.Buffer primary p → s.Rack p
  spin {s b : Stem} {primary p r θ α} :
    s.Buffer primary p → s.Spin b r θ α → s.Spins b r θ α
  quiet {s : Stem} {primary p} : s.Ready primary p → s.Quiet p
  chain {s : Stem} {primary p} : s.Ready primary p →
    ∀ {z : K → Bud} {y}, z 0 = s.toBud →
      (∀ i ∈ delta, (s.put (z i)).Buffer primary p) →
      Arc z → HasDifZ z 0 1 y →
      HasDifZ (fun t => (s.put (z t)).pins) 0 1 (s.dPins y)

  joint {P R : Type} [Reps P R] {U : Set P} {s : P → Stem} :
    (∀ t ∈ U, ∃ primary p, (s t).Buffer primary p) → Stem.Joint s U →
    LiftsOn (fun t => ((s t).ears, (s t).pins, (s t).virial, (s t).σ,
      (fun i => waveMass ((s t).wave i)))) U ∧
    ∀ i k, Sheaf.Joint (fun t => (s t).geoCol i k) U
  arc {s : K → Stem} {primary p} :
    (∀ t ∈ delta, (s t).Buffer primary p ∧ (s t).toBud.Fits (s 0).can false p) →
    Arc s →
    Arc (fun t => ((s t).ears, (s t).pins, (s t).geoCol, (s t).virial, (s t).σ,
      (fun i => waveMass ((s t).wave i))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
