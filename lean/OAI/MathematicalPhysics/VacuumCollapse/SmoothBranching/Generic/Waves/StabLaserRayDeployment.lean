module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.Skin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Stage

/-!
# Deploying probe packets

For Cd–Cf, Hj and Xp. Deploying sets up geometry for a probe, with an
aperture that can later be narrowed (support `skin a` and its echoes).
We can choose observation windows *after* deploying and *before* this
narrowing. For two-packet interactions the joint set is controlled
in compact cells clear of both focal vertices; for a single-hit pair
these can even be confined to the specified observation window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Bichar Cal Stab Stab.Laser Stab.Laser.Ray Wedge
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Settings of a single probe ray family. -/
structure Deployment where
  aux : V 3
  L : ℝ
  width : ℝ
  cone : Fan
  j : Next.Beam
  cost : ℝ
  ε : ℝ

variable {θ : Turf}

namespace Deployment

def fleet (s : Show θ) (l : Pose) (d : Deployment) : Fleet 1 where
  g := s.site.i
  P := s.P
  radI := 0.134
  node _ := (l.z, l.p, d.aux)
  L := d.L
  width := d.width
  cone _ := d.cone

/-- A carrier's limiting comoving address. -/
def address (s : Show θ) (l : Pose) : V 3 :=
  (Frame.label s.site.i s.rates s.ref.s (l.z 0) (sp l.z, l.p)).1

/-- Phase at past infinity (on the carrier's page). -/
def ink (s : Show θ) (l : Pose) (d : Deployment) : V 3 → ℝ :=
  fun z => l.f (((d.fleet s l).ofPage s.toTake 0 z).1)

/-- Fundamental part of wing `w`, margin in time from the face. -/
def Seen (f : Fleet 1) (w η : ℝ) (x : V 4) : Prop :=
  ∃ h, f.On 0 h (f.label x) x ∧ f.size (f.label x) < w ∧
    η ≤ h.sign * (x 0 - f.clock 0 (f.phase x)) ∧
    η ≤ h.sign * (x 0 - (f.node 0).time)

lemma Seen.wing {f} {w η} {x} (h : Seen f w η x) : x ∈ f.wing w := by
  obtain ⟨_, hx, hw, -⟩ := h
  exact hx.wing hw

/-- Successful placement of an observation window. -/
structure Placed (s : Show θ) (l : Pose) (d : Deployment) (M : Mold)
    (δ w : ℝ) (W : Window) : Prop where
  ready : W.Ready s.site.shell l δ
  phase : W.phase = l.f ∘ (d.fleet s l).phase
  compact : IsCompact (closure W.cloud)
  small {x} : x ∈ closure W.cloud → rad (sp x) < 0.106
  inside : closure W.cloud ⊆ M.D s.view (-2) (-2)
  view : ∃ η, 0 < η ∧ ∀ x ∈ closure W.cloud, Seen (d.fleet s l) w η x

section
variable (env : Cal.Env) (laser : Bool) (s : Show env.θ) (l : Pose) (d : Deployment)
local notation "S" => s.site.shell
local notation "F" => d.fleet s l

/-- A deployed probe, ready for windows and later narrowing. -/
structure Valid : Prop where
  pose : l.Valid env.farm (cap laser) S
  safe : Ray.Safe F env.farm S d.j (env.θ.S / 10^15) (cap laser)
  tail : (F).Tail s.toTake d.cost
  license : (F).License s d.ε
  positive : 0 < d.ε
  period : (S).P = s.P
  pitch (v) : |v| ≤ 5 * d.width → 0 < deriv l.f v
  -- absolute carrier through the extended I chamber
  center {x : V 4} : x ∈ (F).field → x ≠ l.z → l.reaches S x →
    ∃ h, (F).On 0 h 0 x
  at_event : ∃ h, (F).On 0 h 0 l.e
  grad_center {h x} : (F).On 0 h 0 x → grad (l.f ∘ (F).phase) x = l.q S x
  -- through E: where the aperture vanishes we are exactly on some echo of the carrier
  east {x : V 4} : rad (sp x) ∈ Icc 0.114 (cap laser) → (swap d.j).ρ x = 0 →
    ∃ k : ℤ, ReachX (cap laser) S l.z l.p (Real.exp (-(k * s.P)) • Cyl.ofE x)
  -- page interpretation even with a different Eulerian extension
  σ : (F).σ s.toTake 0 0 = address s l
  address_copy (g : Met) : (∀ x, rad (sp x) < 0.106 → g x = s.site.i x) →
    (Frame.label g s.rates s.ref.s (l.z 0) (sp l.z, l.p)).1 = address s l
  ink_event (g : Met) : (∀ x, rad (sp x) < 0.106 → g x = s.site.i x) →
    Frame.Label g s.rates s.ref.s (l.e 0) (sp l.e, sp (l.q S l.e))
      (address s l, grad (d.ink s l) (address s l))
  -- through arbitrarily narrow pose tubes
  narrow {ε} : 0 < ε → ∀ᶠ a in 𝓝[>] (0 : ℝ), (F).skin a ⊆ l.stem S ε
  window {M : Mold} {δ w} : M.Built s.ref → 0 < δ → 0 < w →
    ∃ W, d.Placed s l M δ w W
  halo : (F).Halo s.toTake d.ε d.cost

variable {env laser s l d}

lemma Valid.tree {ε} (v : d.Valid env laser s l) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), (F).tree a ⊆ l.tube S ε := by
  filter_upwards [v.narrow hε] with a ha
  rintro x ⟨k, hx⟩
  refine ⟨-k, ?_⟩
  rw [Pose.step_neg, Pose.step, v.period]
  rw [← sub_eq_add_neg]
  exact ha hx

end

section
variable (laser : Bool) (s : Show θ) (l l' : Pose) (d d' : Deployment)
local notation "S" => s.site.shell
local notation "F" => d.fleet s l
local notation "G" => d'.fleet s l'

/-- Interaction cells. Index k moves the first fundamental point up k
periods into the second chart. The cells give finite lift-control
and compact strict transversality through radius .1335. If the pair
is single-hit they are requested within U. -/
structure Cells (w : ℝ) (U : Set (V 4)) (K : ℤ → Set (V 4)) : Prop where
  compact (k) : IsCompact (K k)
  finite : {k | (K k).Nonempty}.Finite
  view : ∃ η, 0 < η ∧ ∀ k, ∀ x ∈ K k,
    Seen F w η x ∧ Seen G w η (x + (F).step k)
  transverse {k x} : x ∈ K k →
    dir (sp ((F).k x)) ≠ dir (sp ((G).k (x + (F).step k)))
  single : l.SingleHit (cap laser) S l' → ∀ k, ∀ x ∈ K k, k = 0 ∧ x ∈ U
  apart : l.Apart S l' → ∀ k, K k = ∅
  covers : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k x, rad (sp x) ≤ 0.1335 →
    x ∈ (F).skin a → x + (F).step k ∈ (G).skin a → x ∈ interior (K k)

end
end Deployment

open Deployment

/-- Cut between probe geometry and the construction of waves. -/
class DeployAPI [Stage] : Prop where
  solo {env laser s} {l : Pose} {δ : ℝ} :
    Rendered env laser s → l.Valid env.farm (cap laser) s.site.shell →
    0 < δ → ∃ W : Window, W.Ready s.site.shell l δ
  deploy {env laser s} {l : Pose} {U : Set (V 3)} {h : ℝ} :
    Rendered env laser s → l.Valid env.farm (cap laser) s.site.shell →
    U ∈ 𝓝 (address s l) → 0 < h →
    ∃ d : Deployment, d.Valid env laser s l ∧ d.L < h ∧
      closure ((d.fleet s l).page s.toTake 0) ⊆ U
  pair {env laser s} {l l'} {d d' : Deployment} {w : ℝ} {U : Set (V 4)} :
    Rendered env laser s → d.Valid env laser s l → d'.Valid env laser s l' →
    Pose.Pair s.site.shell l l' → 0 < w → U ∈ 𝓝 l.e →
    ∃ K, Cells laser s l l' d d' w U K
  east {env laser s} {l l'} {d d' : Deployment} :
    Rendered env laser s → d.Valid env laser s l → d'.Valid env laser s l' →
    Pose.SingleHit (cap laser) s.site.shell l l' →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : V 4, rad (sp x) ∈ Icc 0.114 (cap laser) →
      (swap d.j).ρ x ≤ a → a < (swap d'.j).ρ x

namespace DeployAPI
variable [Stage] [DeployAPI] {env : Cal.Env} {laser : Bool} {s : Show env.θ}
  {l l' : Pose} {d d' : Deployment}

lemma any (h : Rendered env laser s) (hl : l.Valid env.farm (cap laser) s.site.shell) :
    ∃ d : Deployment, d.Valid env laser s l := by
  obtain ⟨d, v, -⟩ := deploy h hl univ_mem zero_lt_one
  exact ⟨d, v⟩

lemma apart (h : Rendered env laser s)
    (v : d.Valid env laser s l) (v' : d'.Valid env laser s l')
    (p : l.Pair s.site.shell l') (b : l.Apart s.site.shell l') :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (d.fleet s l).tree a ∩ (d'.fleet s l').tree a ∩ {x | rad (sp x) ≤ 0.1335} = ∅ := by
  obtain ⟨K, c⟩ := pair h v v' p zero_lt_one univ_mem
  let f := d.fleet s l
  filter_upwards [c.covers] with a ha
  apply eq_empty_of_forall_notMem
  rintro x ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, (hr : rad (sp x) ≤ _)⟩
  have h₁ : rad (sp (x - f.step i)) ≤ 0.1335 := by
    simpa only [sp_sub, Fleet.sp_step, sub_zero]
  have h₂ : x - f.step i + f.step (i - j) ∈ (d'.fleet s l').skin a := by
    rw [Fleet.step_sub, ← add_sub_assoc, sub_add_cancel]
    exact hj
  have h₃ := interior_subset (ha (i - j) _ h₁ hi h₂)
  rw [c.apart b] at h₃
  exact h₃

end DeployAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves
