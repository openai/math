module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Covers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsListen

/-!
# Light signals at the end

Geometry interface for frequencies of first-arrival light rays in
"How a first ray acquires its frequency" and the reflecting application.
The local hypotheses here address ray parametrization, rough endpoint velocity,
endpoint variation (Il3.1, Iq2.2), and measurable selection.

* `N` ambient; `P` extended spacetime, `D` includes boundary.
* `M` predictable interior, `B` includes boundary.
* `g` physical, `h` conformal.
* `LensWith`, `Lens`: local geometry for both the asymptotically flat
  (rough boundary) and reflecting (regular wall) cases.
* `Ear`: how a receiver's tangent pairs to measure frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Obs
open Filter Set Topology

variable {N : Mfd 4}

open scoped Matrix

/-- Hypotheses on the completion with a specific conformal factor.
In particular Ω defines the boundary. At this boundary either:
* the rough setting with edge charts; or
* regular metric and ray arrivals transverse. -/
structure LensWith (h g : Lor N) (M B P D : Set N) (Ω : N → ℝ) : Prop where
  eq : M = B ∩ P
  sub : B ⊆ D
  nhds : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ B
  subPD : P ⊆ D
  local_mem : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, (y ∈ D ↔ 0 ≤ Ω y) ∧ (y ∈ P ↔ 0 < Ω y)
  cd_Ω : ∀ x ∈ D, CdAt N line 2 Ω x
  conf : ∀ x ∈ P, h.mat x = Ω x ^ 2 • g.mat x
  same : g.SameCones h
  reg : g.Regular 2 P
  good : h.GoodOn D
  edge_or_regular :
    (∀ x ∈ D \ P, ∃ E : Cau.Edge h, x ∈ E.chart.source ∧
      ∀ y ∈ E.chart.source, Ω y = E.chart y 1) ∨
    ((∃ V : Set N, D ⊆ V ∧ h.Regular 2 V) ∧
      ∀ x y r, y ∈ B \ M → Ray h M x y r →
        (jac N line Ω y *ᵥ (r 1).vec) 0 < 0)

def Lens (h g : Lor N) (M B P D : Set N) : Prop :=
  ∃ Ω, LensWith h g M B P D Ω

/-- A listener at u: tangent agrees with the receiver-clock velocity;
face remains face near u. -/
structure Ear (M B : Set N) (L : Listener N) (u : ℝ) : Prop where
  window : L.window ∈ 𝓝 u
  moves : ∀ᶠ t in 𝓝 u, L.pt t ∈ B
  face : L.pt u ∉ M → ∀ᶠ t in 𝓝 u, L.pt t ∉ M
  mono : MonotoneOn L.clock L.window
  vel : ∃ c : ℝ, 0 < c ∧ HasVelAt N L.pt (c • L.vel u) u ∧ HasDerivAt L.clock c u

/-- Normalized launch direction (one fixed tangent space, using its
coordinate basis). -/
def heading (r : ℝ → Tangent N) : V 4 :=
  ‖(r 0).vec‖⁻¹ • (r 0).vec

/-- For angular integration we can use rays chosen measurably (Borel)
in the sense of launch direction at a fixed emission; any such choice
gives measurable frequencies. -/
structure Surveyable (h : Lor N) (M : Set N) (p : Tangent N)
    (q : sph.Points 2 → Tangent N) : Prop where
  pick : ∃ f : sph.Points 2 → ℝ → Tangent N, (∀ θ, Ray h M p.base (q θ).base (f θ)) ∧
    Measurable (fun θ => heading (f θ))
  response : ∃ F : sph.Points 2 × V 4 → ℝ, Measurable F ∧
    ∀ θ r, Ray h M p.base (q θ).base r → gain h p (q θ) r = F (θ, heading r)

lemma Surveyable.select {h : Lor N} {M p q} (hs : Surveyable h M p q) :
    ∃ f : sph.Points 2 → ℝ, Measurable f ∧ ∀ θ, f θ ∈ freqs h M p (q θ) := by
  obtain ⟨r, ray, mr⟩ := hs.pick
  obtain ⟨F, m, hF⟩ := hs.response
  exact ⟨_, m.comp (measurable_id.prodMk mr), fun θ => ⟨_, ray θ, hF _ _ (ray θ)⟩⟩

class LensAPI : Prop where
  reg {N : Mfd 4} {h g : Lor N} {M B P D : Set N}
      (hl : Lens h g M B P D) :
      h.Regular 2 P
  regM {N : Mfd 4} {h g : Lor N} {M B P D : Set N}
      (hl : Lens h g M B P D) :
      h.Regular 2 M

  /-- Velocity through arrival. -/
  hasVelWithinAt {N : Mfd 4} {h : Lor N} {M : Set N} {r x y}
      (hr : Ray h M x y r) {t : ℝ} (ht : t ∈ Icc 0 1) :
      HasVelWithinAt N (fun s => (r s).base) (r t).vec (Icc 0 1) t

  /-- Rays causal through arrival. -/
  causalOn {N : Mfd 4} {h : Lor N} {M : Set N} {r x y}
      (hr : Ray h M x y r) :
      h.CausalOn (fun t => (r t).base) (Icc 0 1)

  /-- Precise correspondence to physical light rays. -/
  covers {N : Mfd 4} {h g : Lor N} {M B P D : Set N}
      (hl : Lens h g M B P D) :
      Covers h g M B

  /-- Velocity persists for segments staying in a small box. Either endpoint
  condition, arbitrary normalization. -/
  persists {N : Mfd 4} {h g : Lor N} {M B P D : Set N}
      (hl : Lens h g M B P D)
      (k : Tangent N) (hk : k.base ∈ D) (Z : Set (Tangent N)) (hZ : Z ∈ 𝓝 k) :
      ∃ J ∈ 𝓝 k, ∃ U ∈ 𝓝 k.base, ∀ x y r, Ray h M x y r →
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        (∀ t ∈ uIcc a b, (r t).base ∈ U) →
        ∀ c : ℝ, c • r a ∈ J → c • r b ∈ Z

  /-- Measurable choice in angular integrals. -/
  select {N : Mfd 4} {h g : Lor N} {M B P D : Set N}
      (hl : Lens h g M B P D)
      (p : Tangent N) (q : sph.Points 2 → Tangent N) (hc : Continuous q)
      (hq : ∀ θ, (q θ).base ∈ B \ M)
      (hr : ∀ θ, Reads h M p (q θ)) :
      Surveyable h M p q

  /-- Gap lower support to first order at any emission parameter s,
  from any frequency readout. Includes both Dini inequalities. -/
  dini {N : Mfd 4} {h g : Lor N} {M B P D : Set N}
      (hl : Lens h g M B P D)
      (L : Listener N) (γ : ℝ → Tangent N) (s : ℝ)
      (hv : HasVelAt N (fun t => (γ t).base) (γ (-s)).vec (-s))
      (he : Ear M B L (L.first h B (γ (-s)).base))
      (hr : Reads h M (γ (-s)) (L.event h B (γ (-s)).base))
      (ha : ∀ᶠ t in 𝓝 s, IsLeast (L.heard h B (γ (-t)).base) (L.first h B (γ (-t)).base)) :
      ∀ f ∈ freqs h M (γ (-s)) (L.event h B (γ (-s)).base),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 s,
        L.gap h B (γ (-s)).base + (t - s) / f - ε * |t - s| ≤ L.gap h B (γ (-t)).base

  /- Asymptotically flat case -/

  lens {N : Mfd 4} {h g : Lor N} {M B P D : Set N} {F : Sky N}
      (hp : F.Pre g h M B P D) :
      Lens h g M B P D
  null_interior {N : Mfd 4} {h g : Lor N} {M B P D : Set N} {F : Sky N}
      (hp : F.Pre g h M B P D) :
      ∀ x ∈ M, ∀ y ∈ M, x ≠ y → h.Causal D x y → ¬ h.Chron D x y →
        ∃ r, Ray h M x y r
  exists_ray {N : Mfd 4} {h g : Lor N} {M B P D : Set N} {F : Sky N}
      (hp : F.Pre g h M B P D) {x : N} {θ : sph 2}
      (hf : F.FirstLight g h M B x θ) :
      ∃ r, Ray h M x (F.e (F.first h B x θ, θ)) r

namespace Lens
export LensAPI (reg regM covers persists select dini)
end Lens
namespace Ray
export LensAPI (hasVelWithinAt causalOn)
end Ray

end Obs
end

namespace Sky.Pre
export Obs.LensAPI (lens null_interior exists_ray)
end Sky.Pre

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
