module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Weak transfer of headers

The placement and beaming steps use weaker comparisons than classical
smooth perturbation theory:

* basic support, periodicity and regularity, C⁰ metric convergence;
* damping, which among other ways can be ensured via `Lite`;
* W^{1,4} difference control for Killing witnesses;
* corrected `Weak` comparison **on the fake**.

We encode this as fixed-period transfer, with associated
tracking conclusions. We do not need, e.g., a `Lite` comparison everywhere
on actual rays. Cf. M, Xl–Xm, Ho of Smooth branching.

We also state an I chamber tracking criterion that works in the presence
of repetitions with unbounded period, given that we already have headers.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl SmoothBranching.Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Input conditions -/

/-- Weak shell comparison (not including damping or witness tests). -/
structure WeakShell (φ : Farm) (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) :
    Prop where
  same : Ev (s.p = s₀.p)
  coated : Ev (Coated φ s)
  tends : TendsCOn 0 uf (fun _ => s.g) s₀.g X
  tends_f : TendsCOn 0 uf (fun _ => s.f) s₀.f X
  corr_echo : Ev (Echo s₀.p c.fwd ∧ Echo s₀.p c.bwd)
  corr_regular : Ev (∀ z ∈ X, c.Regular (φ.θ.G + 5 : ℕ) z)
  weak_f : Weak uf (fun _ => met s.f) @c (met s₀.f) X

namespace WeakShell

variable {φ : Farm} {s : Hy Shell} {c : Hy Corr} {s₀ : Shell}
    (h : WeakShell φ s c s₀)
include h

lemma same_P : Ev (s.P = s₀.P) :=
  h.same.mono fun hp => by rw [Shell.P, hp]

lemma chamber_i : TendsCOn 0 uf (fun _ => s.i) s₀.i univ :=
  tendsCOn_back (by decide) h.tends .i

lemma chamber_fi : TendsCOn 0 uf (fun _ => s.fi) s₀.fi univ :=
  tendsCOn_back (by decide) h.tends_f .i

end WeakShell

/-! ## Tracking in I -/

/-- Chamber hypothesis allowing unbounded integer multiples of a seed period.
Test `Weak` on recentering at those seed seams. Here `c` is a **chamber**
correction. The `r` in `Header` is separate from this shell radius `R`. -/
structure ICycle (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) (R : ℝ) : Prop where
  lo : 0.112 ≤ R
  hi : R ≤ Sector.R
  multiple : Ev (∃ n : ℕ, n * s₀.P = s.P)
  periodic : Ev (c.shift s.P = c)
  regular : Ev (∀ z ∈ shell 0 R, c.Regular 5 z)
  seam (n : Hy ℤ) : ∃ U, shell 0 R ⊆ U ∧
    Weak uf (fun _ => Bichar.shift (n * s₀.P) s.fi)
      (fun _ => c.shift (n * s₀.P)) s₀.fi U

/-- Tracking a reference geometry around a time shift. -/
structure ISeam (s : Hy Shell) (c : Hy Corr) (τ : Hy ℝ) (s₀ : Shell) (R : ℝ) :
    Prop extends Sheet.ArenaWindow R s.sheet s.fi c τ s₀.sheet s₀.fi where
  ordinary : Sheet.Tracks 0 s.sheet τ s₀.sheet
  src : Sheet.Follows s.src τ s₀.src
  sink : Sheet.Follows s.sink τ s₀.sink
  red : Sheet.Follows s.red τ s₀.red

/-- Uniform tracking and north-south behavior. -/
structure ITracks (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) (R : ℝ) : Prop where
  cycle : ICycle s c s₀ R
  seam (n : Hy ℤ) : ISeam s c (n * s₀.P) s₀ R
  rolls : Sheet.Rolls R s.sheet s.fi c
  wedge : ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Sheet.Wedge s.fi c s.sheet (-1) 1 T ε)
  backward {t t' : Hy ℝ} {x : Hy (V 3)} : Near atBot (t' - t) → Ev (rad x = 1) →
    ¬ Near (𝓝 0) (dist x (s.sink t)) →
    Near (𝓝 0) (dist (s.sheet.step s.fi t x t') (s.src t'))
  forward {t t' : Hy ℝ} {x : Hy (V 3)} : Near atTop (t' - t) → Ev (rad x = 1) →
    ¬ Near (𝓝 0) (dist x (s.src t)) →
    Near (𝓝 0) (dist (s.sheet.step s.fi t x t') (s.sink t'))

lemma ITracks.zero {s : Hy Shell} {c : Hy Corr} {s₀ : Shell} {R : ℝ}
    (h : ITracks s c s₀ R) : ISeam s c 0 s₀ R := by
  simpa only [Int.cast_zero, zero_mul] using h.seam 0

class ICycleAPI [SiteCore] : Prop where
  transfer {s : Hy Shell} {c : Hy Corr} {s₀ : Shell} {R : ℝ} {φ : Farm} {r₀ : ℝ} :
    ICycle s c s₀ R → Header φ r₀ s₀ → Ev (∃ φ' r, Header φ' r s) →
    ITracks s c s₀ R

namespace ICycle

export ICycleAPI (transfer)
end ICycle

/-! ## Fixed period transfer -/

/-- Correction for weak transfer in chamber I. -/
def iCorr (s : Shell) (c : Corr) (s₀ : Shell) : Corr :=
  backCorr .i s₀.f s.f c

variable [SiteCore]

/-- Tracking data typically arising *after* a transfer of the header itself.
Corrections are specified separately for physical and I charts (compare
`iCorr` and the simpler strong case where we use identity corrections). -/
structure HeaderLimit (φ : Farm) (r : ℝ) (s : Hy Shell) (c ci : Hy Corr) (s₀ : Shell) :
    Prop extends WeakShell φ s c s₀ where
  seed : Header φ r s₀
  header : Ev (Header φ r s)
  weak_fi : Weak uf (fun _ => s.fi) @ci s₀.fi {z | rad (sp z) < 0.14}
  weak_i : Weak uf (fun _ => s.i) @ci s₀.i {z | rad (sp z) ∈ Ioo φ.rho 0.14}
  inside : Ev (∀ z ∈ Cyl.inside,
    ci.fwd z = c.fwd (ofI z) ∧ ci.bwd z = c.bwd (ofI z))
  tracking : ITracks s ci s₀ Sector.R
  red : TendsCOn 0 uf (fun _ => s.red) s₀.red univ
  near_κ : Near (𝓝 s₀.κ) s.κ
  near_k : Near (𝓝 s₀.k) s.k
  near_b : Near (𝓝 (s₀.rates φ.θ.a).b) (s.rates φ.θ.a).b
  spread {δ : ℝ} : 0 ≤ δ → Sector.Spread φ.rho φ.ok s₀.sheet s₀.fi δ →
    Ev (Sector.Spread φ.rho φ.ok s.sheet s.fi δ)

class HeaderWeak : Prop where
  weakLimit {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} {c : Hy Corr} :
    Header φ r s₀ →
    WeakShell φ s c s₀ →
    Ev (Damping.Ma (1.0001 / φ.θ.S) s.g) →
    W14 s.g s₀.g →
    HeaderLimit φ r s c (iCorr s c s₀) s₀
  rev {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} {c ci : Hy Corr} :
    HeaderLimit φ r s c ci s₀ → ∃ d di, HeaderLimit φ r s.rev d di s₀.rev
  strongLimit {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ uf (@s) s₀ →
    HeaderLimit φ r s Corr.unit Corr.unit s₀

namespace HeaderLimit

export HeaderWeak (rev)
end HeaderLimit

namespace Header

export HeaderWeak (weakLimit strongLimit)
end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
