module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices

/-!
# Incoming ribbon calibration: tape side

Interface at the wharf where we match *before* tapering. One compares incoming
data and actual waves on a small-depth comoving box. `Breezy` gives comoving bounds,
silence at a side and the initial wave formula through plot derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Ribbon Wedge
open Function Filter Topology

variable [Epoch]

namespace Wharf
variable [Cur] (l : Kit.Lens)

/-- Beginning of ribbon solution (absolute time). -/
def start := (album l).s.lo + l.t

def depth := Wedge.depth rates l.t

def time (t : ℝ) : Prop := start l ≤ t ∧ depth l t ≤ K.val ^ (-0.30 * p)

/-- Narrow rectangle in comoving coordinates covered by a tape.
Used for matching to incoming messages. -/
def box (σ : Seed) (u : X 4) : Prop :=
  let z := X.tail u
  time l (u 0) ∧ |z 0 - σ.z| ≤ 3 * shutter ∧
    ‖X.tail z - σ.y‖ ≤ (album l).s.width ^ 2 / 4

/-- Comoving → aligned → lab. -/
def lab (L : Loom) := L.chart ∘ Wedge.com Cyl.focus rates l.t

/-- Depth to the source power; scale for the gust. -/
def dt (u : X 4) := depth l (u 0) ^ Source.m rates

end Wharf

def Loom.frozen (L : Loom) : Frozen := ⟨L.a, 0, 0⟩

namespace Reel
variable {n : ℕ} (r : Reel n) (l : ℋ Kit.Lens)

/-- Wave before edge taper, in Eulerian coordinates. -/
def gust : ℋ (X n → TenF) := fun q x =>
  (r.tube l q).wave (album l).s (r.Q l q) 0 (x - (album l).offset)

/-- Change in local reduced equation caused by gust. -/
def surge : ℋ (X n → TenF) := fun q =>
  let L := r.L l q
  L.frozen.F (L.G + r.gust l q) - L.frozen.F L.G

/-- Cost for variations together with comoving derivatives. Scales the
input prices by a uniform speed to allow for moving through the phases. -/
def Docked (f : ℋ (X n → TenF)) (u : ℋ (X 4)) (cap size : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry fun q => f q ∘ Wharf.lab l (r.L l q))
    (r.p, u) (Sum.elim (cap • r.pc l (u 0)) (fun _ => cap)) size Mask.simple.left

/-- Consequences of tape bounds used in matching. -/
structure Breezy (σ : ℋ Seed) (u : ℋ (X 4)) : Prop where
  gust : r.Docked l (r.gust l) u (H.val ^ 4) (Wharf.dt l u)
  surge : r.Docked l (r.surge l) u (H.val ^ 4)
    (Wharf.dt l u / Wharf.depth l (u 0) * K.val ^ (-9000 * theta))
  port : Ev ((X.tail u) 0 = σ.z - 3 * shutter) →
    ∀ b : ℝ, r.Docked l (r.gust l) u (H.val ^ 4) (Wharf.dt l u * K.val ^ b)
  initial : Ev (u 0 = Wharf.start l) →
    ∃ y : ℋ (X 3),
      Ev ((album l).s.Cross (Fin.snoc y (album l).s.lo) ∧
        plane (σ.label (y 0)) (X.tail y) = X.tail u) ∧
      Ev (∀ᶠ q in 𝓝 r.p,
        album.place (r.tubes q) l (Fin.snoc y (album l).s.lo) =
          Wharf.lab l (r.L l q) u) ∧
      ∀ b : ℝ, K.g.Sym ⊤ (fun q =>
        let z := Fin.snoc y (album l).s.lo
        (Wharf.dt l u)⁻¹ • r.gust l q (Wharf.lab l (r.L l q) u) -
          inBase ((r.tube l q).frm z) ((r.inc l q).field (y, y 0 / (album l).s.lam)))
        r.p (r.pc l (u 0)) (K.val ^ b) Mask.simple

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
