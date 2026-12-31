module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Window

/-!
# The kernel and a circle calculation

This is the one-axis calculation for a crossed quadratic flux term.
The momentum dependence, including a **first** derivative in phase
space, matters; in particular we cannot simply reason with values
on the cone. We allow an approximate equation where the first jet
is accurate on the cone. Rather than evaluating the generator in full,
we use the equation itself, an analytic width hypothesis after
stripping the fast phase, and integration by parts in one circle
variable.

For a quadratic Hamiltonian `Q`, a carrier covector `k`, and a waveform of the
form `f h`, where `h` is quadratic in momentum, the kernel is

    −(1/2) ∂ₖ( h² / ∂ₖQ )

(`∂ₖ` differentiates in the momentum direction `k`). The crossing of
waves with amplitudes `f` and `g` contributes, to leading order, the
kernel times twice the cross mean. We normalize for convenience for
the subsequent angular prescription problem; cf. ADS breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open OpticK (Phase)
open Set
open scoped Matrix

variable [Zoom]

/-- Bilinear form. -/
def form (B : KMat 4 4) (p q : K4) : K := p ⬝ᵥ (B *ᵥ q)

/-- The response kernel. `B` is the matrix for the unperturbed Hamiltonian;
`A` for the waveform. -/
def kernel (B A : KMat 4 4) (p k : K4) : K :=
  -form A p p * form A p k / form B p k +
    form B k k * (form A p p) ^ 2 / (4 * (form B p k) ^ 2)

/-- Data for the calculation, including a fast phase. -/
structure Rumble extends Pulse where
  /-- Analysis zone width -/
  w : ℝ
  /-- Crude width -/
  c : ℝ
  /-- Amplitude price -/
  d : ℝ
  z : Phase 4
  B : K4 → KMat 4 4
  A : K4 → KMat 4 4
  /-- Normalized phase gradient -/
  k : K4 → K4
  /-- Factor so that the actual gradient is `r • k` -/
  r : K

namespace Rumble

abbrev Amplitude := Clock Tick × K4 → KC

variable (S : Rumble)

def Q : OH := fun q => (form (S.B q.1) q.2 q.2 : KC)

def h : OH := fun q => (form (S.A q.1) q.2 q.2 : KC)

def wave (f : Amplitude) : OP Tick := fun (t, q) => f (t, q.1) * S.h q

def value : K := kernel (S.B S.z.1) (S.A S.z.1) S.z.2 (S.k S.z.1)

abbrev patch := disc S.w S.z.1

abbrev zone := disc S.w S.z

abbrev cone := nearCone S.w S.Q S.z

structure Good : Prop where
  pos : 0 < S.w
  fast : 1024 * S.w ≤ S.pitch
  crude : S.pitch ≤ S.c
  B : Budget S.w (-S.w) S.patch S.B
  A : Budget S.w (-S.w) S.patch S.A
  k : Budget S.w (-S.w) S.patch S.k
  B_symm (x) : x ∈ S.patch → (S.B x).IsSymm
  A_symm (x) : x ∈ S.patch → (S.A x).IsSymm
  phase : Hol S.phase S.patch
  grad (x) : x ∈ S.patch → ∀ i, difZ S.phase x (Pi.single i 1) = S.r * S.k x i
  scale : ExactPrice (-S.pitch) S.r
  clear (q) : q ∈ S.zone → Low S.w (form (S.B q.1) q.2 (S.k q.1))
  z : S.Q S.z = 0
  mom : Price 0 S.z.2

/-- Periodic amplitude with good width after dephasing. -/
structure Fair (f : Amplitude) : Prop where
  budget : Budget S.c (S.d - S.w) (univ ×ˢ S.patch) f
  periodic (x) : x ∈ S.patch → PeriodicZ (fun t => f (t, x))
  strip (t) : Hol (fun x => f (S.back t x, x)) S.patch

/-- Generator, with a 1-jet equation on the cone. -/
structure Plays (f : Amplitude) (G : OP Tick) : Prop where
  budget : Budget S.c (S.d - S.c) (Avg.over S.zone) G
  periodic (q) : q ∈ S.zone → PeriodicZ (fun t => G (t, q))
  strip (t) : Hol (fun q : Phase 4 => G (S.back t q.1, q)) S.zone
  mean (q) : q ∈ S.zone → Clock.mean G q = 0
  error (t q) : q ∈ S.cone → Jet (S.d + 8 * S.c) q
    (freeze (Avg.br (inert S.Q) G + S.wave f) t)

end Rumble

/-- Approximation by the kernel in the one-circle calculation. -/
class QuakeTheory : Prop where
  quake : ∀ [Zoom] {S : Rumble}, S.Good → ∀ {f g G}, S.Fair f → S.Fair g → S.Plays g G →
    Price (2 * S.d + S.w)
      (Clock.mean (Avg.br (S.wave f) G) S.z - 2 * Clock.mean (f * g) S.z.1 * (S.value : KC))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
