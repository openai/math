module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Symp Triple
open scoped ContDiff Topology

variable {d : ℕ} {P : Type*} {Z : Type}

/-- Reduced passage from x to y with fee δ = (elapsed time, yaw).
The endpoint in inertial coordinates is y rotated by +yaw. -/
def Hop (m : M) (h : ℝ) (x y : RPt d) (δ : Pair) : Prop :=
  Pass m h x (mapR (azimuth d δ.2) y) δ.1

/-- Families of reduced passages with positive times and continuous fees.
Contains no hypotheses on parameters, endpoints or positivity of masses. -/
def FlowsAlong [TopologicalSpace P] (f : Filter P) (m : P → M) (h : P → ℝ)
    (x y : P → RPt d) : Prop :=
  ∃ δ : P → Pair, ∀ᶠ p in f,
    ContinuousAt δ p ∧ Hop (m p) (h p) (x p) (y p) (δ p) ∧ 0 < (δ p).1

/-- Slice coordinates extended by masses, energy and momentum label. -/
abbrev Vars (Z : Type) := M × ℝ × ℝ × Z

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Full (not reduced) section. -/
structure CutAt (n : ℕ∞ω) (m : M) (h : ℝ) (Ω : Bil Z)
    (A : Z → RPt d) (z : Z) : Prop where
  one_le : 1 ≤ n
  pos : m.Pos
  symp : IsSymp Ω
  hd : d = 2 ∨ d = 3
  dim : Module.finrank ℝ Z = 4 * d - 2
  smooth : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ n A x
  eventually_good : ∀ᶠ x in 𝓝 z, (sys m d).Good h (A x)
  eventually_pull : ∀ᶠ x in 𝓝 z, pull2 (regForm d) A x = Ω

/-- Reduced section. -/
structure SliceAt (n : ℕ∞ω) (m : M) (h : ℝ) (Ω : Bil Z)
    (A : ℝ × Z → RPt d) (u : ℝ × Z) : Prop where
  one_le : 1 ≤ n
  pos : m.Pos
  symp : IsSymp Ω
  hd : d = 2 ∨ d = 3
  j_ne : d = 3 → u.1 ≠ 0
  dim : Module.finrank ℝ Z = 2 * d
  smooth : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ n A v
  eventually_good : ∀ᶠ v in 𝓝 u, (sys m d).Good h (A v)
  eventually_J : ∀ᶠ v in 𝓝 u, regJ (A v) = v.1 • north d
  eventually_pull : ∀ᶠ v in 𝓝 u,
    pull2 (regForm d) A v = pull Ω (ContinuousLinearMap.snd ℝ ℝ Z)

/-- Reduced section, joint also in masses and energy. -/
structure SliceFamilyAt (n : ℕ∞ω) (Ω : Bil Z) (A : Vars Z → RPt d) (u : Vars Z) : Prop where
  smooth : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ n A v
  eventually_slice : ∀ᶠ v in 𝓝 u,
    SliceAt n v.1 v.2.1 Ω (fun p => A (v.1, v.2.1, p)) v.2.2

namespace CutAt

variable {n : ℕ∞ω} {m : M} {h : ℝ} {Ω : Bil Z} {A : Z → RPt d} {z : Z}
  (hz : CutAt n m h Ω A z)
include hz

lemma contDiffAt : ContDiffAt ℝ n A z := hz.smooth.self_of_nhds

lemma good : (sys m d).Good h (A z) := hz.eventually_good.self_of_nhds

lemma pull_eq : pull2 (regForm d) A z = Ω :=
  hz.eventually_pull.self_of_nhds

lemma mono {k : ℕ∞ω} (hk : 1 ≤ k) (hkn : k ≤ n) : CutAt k m h Ω A z :=
  { hz with
    one_le := hk
    smooth := hz.smooth.mono fun _ hx => hx.of_le hkn }

lemma eventually : ∀ᶠ x in 𝓝 z, CutAt n m h Ω A x := by
  filter_upwards [hz.smooth.eventually_nhds, hz.eventually_good.eventually_nhds,
    hz.eventually_pull.eventually_nhds]
    with x hs hg hp
  exact { hz with smooth := hs, eventually_good := hg, eventually_pull := hp }

end CutAt

namespace SliceAt

variable {n : ℕ∞ω} {m : M} {h : ℝ} {Ω : Bil Z} {A : ℝ × Z → RPt d} {z : ℝ × Z}
  (hz : SliceAt n m h Ω A z)
include hz

lemma contDiffAt : ContDiffAt ℝ n A z := hz.smooth.self_of_nhds

lemma good : (sys m d).Good h (A z) := hz.eventually_good.self_of_nhds

lemma regJ_eq : regJ (A z) = z.1 • north d := hz.eventually_J.self_of_nhds

lemma pull_eq : pull2 (regForm d) A z = pull Ω (ContinuousLinearMap.snd ℝ ℝ Z) :=
  hz.eventually_pull.self_of_nhds

lemma mono {k : ℕ∞ω} (hk : 1 ≤ k) (hkn : k ≤ n) : SliceAt k m h Ω A z :=
  { hz with
    one_le := hk
    smooth := hz.smooth.mono fun _ hx => hx.of_le hkn }

lemma eventually : ∀ᶠ x in 𝓝 z, SliceAt n m h Ω A x := by
  have ne : ∀ᶠ x in 𝓝 z, d = 3 → x.1 ≠ 0 := by
    by_cases hd : d = 3
    · filter_upwards [continuousAt_fst.eventually_ne (hz.j_ne hd)] with _ hx _ using hx
    · exact .of_forall fun _ he => (hd he).elim
  filter_upwards [ne, hz.smooth.eventually_nhds, hz.eventually_good.eventually_nhds,
    hz.eventually_J.eventually_nhds, hz.eventually_pull.eventually_nhds]
    with x hne hs hg hJ hp
  exact { hz with
    j_ne := hne
    smooth := hs
    eventually_good := hg
    eventually_J := hJ
    eventually_pull := hp }

end SliceAt

namespace SliceFamilyAt

variable {n : ℕ∞ω} {Ω : Bil Z} {A : Vars Z → RPt d} {u : Vars Z}
  (hu : SliceFamilyAt n Ω A u)
include hu

lemma contDiffAt : ContDiffAt ℝ n A u := hu.smooth.self_of_nhds

lemma slice :
    SliceAt n u.1 u.2.1 Ω (fun p => A (u.1, u.2.1, p)) u.2.2 :=
  hu.eventually_slice.self_of_nhds

lemma mono {k : ℕ∞ω} (hk : 1 ≤ k) (hkn : k ≤ n) : SliceFamilyAt k Ω A u :=
  ⟨hu.smooth.mono fun _ hx => hx.of_le hkn, hu.eventually_slice.mono fun _ hx => hx.mono hk hkn⟩

lemma eventually : ∀ᶠ x in 𝓝 u, SliceFamilyAt n Ω A x := by
  filter_upwards [hu.smooth.eventually_nhds, hu.eventually_slice.eventually_nhds]
    with _ hs hg using ⟨hs, hg⟩

end SliceFamilyAt

end OAI.MathematicalPhysics.NewtonianGravity.Two
