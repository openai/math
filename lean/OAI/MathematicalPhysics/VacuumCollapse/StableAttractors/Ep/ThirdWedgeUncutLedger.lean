module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch

/-!
# Estimates for assembly of ribbon tapes on plots

`Ledger` gives three payments:

* fast-field estimates on wave addition (`WaveAt`),
* slow split estimates on noise with regular part zero,
* negligible discrepancy between the noise and the actual change in reduced equation
  (on a smaller wedge, when the virtual hosts fit locally).

All through plot derivatives. Also `Support`: coverage conditions and where the
terminal taper isn't needed. See `ReelAPI`: on valid centered reels we have `Support`;
if full, `Ledger`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge Ribbon
open Function Filter Topology
variable [Epoch]

/-- Station equation with the given zeroth-order auxiliary data. -/
def Loom.law [Cur] (L : Loom) : Law :=
  let s := station.law .inner
  { s with base := { s.base with a := L.a } }

namespace Reel

variable {n : ℕ} (r : Reel n)

/-- Positional data for the assembled tapes. Each virtual host shares this
base pose; its variations, including of the pose, can differ. -/
structure Center (L : ℋ (X n → Loom)) (pc : ℋ (ℝ → X n)) : Prop where
  pose (t : ℋ ℝ) : (Reed.mk L r.p r.R pc).Pose t
  shared {i : ℋ Kit.Lens} : Ev i.Ok → Ev ((r.L i r.p).pose = (L r.p).pose)

/-- Recharge plot parameters for estimates at the indicated Eulerian point,
requiring only a budget comparison for the tape there (if any). -/
def Paid (pc : ℋ (ℝ → X n)) (x : ℋ (X 4)) : Prop :=
  ∀ ⦃i : ℋ Kit.Lens⦄ ⦃y : ℋ (X 4)⦄, r.On i y x →
    ∀ j : Fin n, K.g.Dom (r.pc i (x 0) j) (pc (x 0) j)

/-- Compatibility at a point, for the equation. -/
def Joined (L : ℋ (X n → Loom)) (x : ℋ (X 4)) : Prop :=
  ∀ ⦃i : ℋ Kit.Lens⦄ ⦃y : ℋ (X 4)⦄, r.On i y x →
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (r.p, x),
      (r.L i z.1).G z.2 = (L z.1).G z.2 ∧ (r.L i z.1).a z.2 = (L z.1).a z.2)

def speed : ℋ ℝ := H.val ^ (3.5 : ℝ)
def gain : ℋ ℝ := H.val ^ (-0.76 : ℝ)
def bill [Cur] (c : X n) (d : ℝ) : X n := (speed / d ^ 4) • c

/-- Estimates for evaluated waves at the given aligned point `x`.
The wave addition `f` is in Eulerian coordinates. Bounds through low order
in lab and aligned, all orders on tapes with depth costs or in certain regions;
also tail bounds in comoving boxes, with improved time cost deep. -/
structure WaveAt (L : ℋ (X n → Loom)) (pc : ℋ (ℝ → X n)) (f : ℋ (X n → TenF))
    (x : ℋ (X 4)) : Prop where
  lab_tape {i : ℋ Kit.Lens} {y : ℋ (X 4)} :
    let d : ℋ ℝ := (album i).s.d (y 3)
    r.On i y ((L r.p).chart x) →
    K.g.Sym ⊤ (uncurry f) (r.p, (L r.p).chart x)
      (Sum.elim (bill (pc (x 0)) d) (fun _ => speed / d))
      (gain * d ^ Source.m rates) Mask.simple.left
  lab_low : K.g.Sym kRem (uncurry f) (r.p, (L r.p).chart x)
    (Sum.elim (speed • pc (x 0)) (fun _ => speed)) gain Mask.simple.left
  aligned_low :
    K.g.Sym kRem (uncurry fun q => f q ∘ (L q).chart) (r.p, x)
      (Sum.elim (speed • pc (x 0)) (fun _ => speed)) gain Mask.simple.left
  aligned :
    Ev (x ∉ Spool.plain.slow.active) →
    K.g.Sym ⊤ (uncurry fun q => f q ∘ (L q).chart) (r.p, x)
      (Sum.elim (speed • pc (x 0)) (fun _ => speed)) gain Mask.simple.left
  macro_lab :
    K.Lo 0 ‖(drum 100).rel x‖ →
    K.g.Sym ⊤ (uncurry f) (r.p, (L r.p).chart x)
      (Sum.elim (speed • pc (x 0)) (fun _ => speed)) gain Mask.simple.left
  tail :
    let S : ℋ Slow := Spool.plain.slow
    Ev (x ∈ S.active ∩ S.punct) →
    K.g.Sym ⊤ (uncurry fun q => f q ∘ (L q).chart ∘ S.boxMap x) (r.p, S.boxPt x)
      (Sum.elim (bill (pc (x 0)) (S.ρ x)) (fun _ => speed))
      (gain * S.ρ x ^ Source.m rates) Mask.simple.left
  deep :
    let S : ℋ Slow := Spool.plain.slow
    Ev (x ∈ S.active ∩ S.punct) →
    Ev (S.ρ x ≤ H.val ^ (-(1000/α))) →
    K.g.Sym ⊤ (uncurry fun q => f q ∘ (L q).chart ∘ S.boxMap x) (r.p, S.boxPt x)
      (Sum.elim (bill (pc (x 0)) (S.ρ x)) (X.cons r.R (fun _ => speed)))
      (gain * S.ρ x ^ Source.m rates) Mask.simple.left

/-- Interior coverage properties, independent of the fields. -/
structure Support (L : ℋ (X n → Loom)) : Prop where
  sound : Ev (album.SoundAt r.tubes r.p)
  patch : Ev (Disjoint (album.zone (r.tubes r.p)) readPatch)
  under : Ev (∀ x ∈ Spool.plain.slow.under, (L r.p).chart x ∉ album.zone (r.tubes r.p))
  valid (i : ℋ Kit.Lens) : Ev i.Ok → (r.test i).Valid
  inside {x : ℋ (X 4)} :
    Ev ((L r.p).chart x ∈ album.zone (r.tubes r.p)) →
    Ev (x ∈ interior (drum 100).wedge ∧ x ∈ (drum 100).punct)
  untapered {i : ℋ Kit.Lens} {y : ℋ (X 4)} {x : ℋ (X 4)} :
    r.On i y ((L r.p).chart x) → Ev (x ∈ (drum 95).wedge) →
    Ev (y 3 ≤ (album i).hi - 2 * (album i).s.width)

/-- Bounds and equation. -/
structure Ledger (L : ℋ (X n → Loom)) (pc : ℋ (ℝ → X n)) : Prop where
  waves {x : ℋ (X 4)} :
    r.Paid pc ((L r.p).chart x) →
    r.WaveAt L pc r.waves x
  noise {x : ℋ (X 4)} :
    r.Paid pc ((L r.p).chart x) →
    SplitPlotAt K.g (roll r.R).slow ⊤ nTail (fun _ => gain) pc
      (fun q => r.noise q ∘ (L q).chart) 0 r.p x
  equation {x : ℋ (X 4)} :
    r.Paid pc x →
    Ev ((L r.p).back x ∈ (drum 95).wedge) →
    r.Joined L x →
    ∀ b : ℝ, K.g.Sym ⊤
      (fun q => (L q).law.F ((L q).G + r.waves q) x
        - (L q).law.F (L q).G x - r.noise q x)
      r.p (pc (x 0)) (K.val ^ b) Mask.simple
  equation_high {x : ℋ (X 4)} :
    r.Paid pc x →
    Ev ((L r.p).back x ∈ (drum 95).wedge) →
    (¬ K.Negl (let y := (L r.p).back x; max ((drum 95).ρ y) |(drum 95).v y|)) →
    r.Joined L x →
    ∀ b : ℝ, K.g.Sym ⊤
      (uncurry fun q y => (L q).law.F ((L q).G + r.waves q) y
        - (L q).law.F (L q).G y - r.noise q y)
      (r.p, x) (Sum.elim (pc (x 0)) (fun _ => 1)) (K.val ^ b) Mask.simple.left

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
