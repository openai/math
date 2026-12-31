module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Gentle geometry, fixed-metric contracts

See `Defs` for core definitions. Here we collect results for a *single*
ordinary periodic geometry, in chamber coordinates.

* `BasinAPI`: strict rate trapping and causal duration; in an arena,
  basin entry of every ray and escape from the chamber off the sheet.
  Also covariance under time translation.
* `LabelAPI`: past asymptotic labels, C¹ and exponential tracking,
  vertical rank, vertical-label maps on skies.
* `ArenaAPI`: assuming ray tests on vertical rails, emission cones,
  contact map, chronology, communication.

This is a restricted geometry reflecting what's used from Za4,
Xc2 and [V] B (esp. B3.1,3–5); e.g., we only need a single chamber
for cones/labels, not large-age estimates between two horizons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-- Local hypotheses at the sheet for labels. -/
structure Labeling (h : Sheet) (g : Met) (P ξ : ℝ) : Prop where
  valid : h.Valid g
  periodic : h.Periodic g P
  gentle : h.Gentle g (-1) ξ
  cd : ∀ s x, ContDiffAt ℝ 3 g (h.pt s x)

/-- The overlap side of the sheet. -/
def exterior (h : Sheet) (σ : ℝ) : Set (V 4) :=
  {z | 0 ≤ -σ * h.gap z}

section

variable {h : Sheet} {g : Met} {P r R ξ : ℝ}

lemma Setting.pt_mem (H : h.Setting g P r R) (s x) :
    h.pt s x ∈ Geometry.shell r R := by
  unfold Geometry.shell
  simp only [mem_ofPred, sp_pt, H.valid.rad_phase]
  exact ⟨(H.inside ..).1.le, (H.inside ..).2.le⟩

lemma Setting.labeling (H : h.Setting g P r R) (hb : h.Gentle g (-1) ξ) :
    h.Labeling g P ξ :=
  ⟨H.valid, H.periodic, hb, fun _ _ => H.cd _ (H.pt_mem ..)⟩

lemma Arena.labeling (H : h.Arena g P R ξ) : h.Labeling g P ξ :=
  H.setting.labeling H.gentle

lemma Only.mono {K L} (H : h.Only g K) (hs : L ⊆ K) : h.Only g L :=
  fun s e h => H s e fun t => ⟨(h t).lives, fun u hu => hs ((h t).mem u hu)⟩

lemma Rail.vertex {z : V 4} (H : h.Rail g R (sp z)) : h.Vertex g R z := by
  simpa using H (z 0)

end

/-! ## Basin behavior, escape and lifetime -/

/-- Ahead crossing time of lifted sheet's *base* by a ray. -/
def hit (h : Sheet) (g : Met) (R s : ℝ) (e : Phase) : ℝ :=
  Classical.epsilon fun t =>
    Through g (shell 0 R) s e t ∧ h.gap (tx t (ray g s e t).1) = 0

class BasinAPI : Prop where
  /-- Coarse implication. Higher strictness orders for persistence
  can be verified separately with finer rates. -/
  gentle_strict {h : Sheet} {g : Met} {σ ξ} (H : h.Gentle g σ ξ) :
    h.Strict g σ 1

  gentle_normal {h : Sheet} {g : Met} {P σ ξ}
      (H : h.Gentle g σ ξ) (hσ : σ = -1 ∨ σ = 1)
      (hv : h.Valid g) (hp : h.Periodic g P) :
    Decay σ (weight σ (0.89*ξ) * fun s x t => ‖h.normal g s x t‖)

  /-- Uniform local attraction. -/
  attract {h : Sheet} {g : Met} {P σ} (hv : h.Valid g) (hp : h.Periodic g P)
      (hσ : σ = -1 ∨ σ = 1) (hs : h.Strict g σ 1) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s e, e.2 ≠ 0 → ‖h.defect s (normed e)‖ ≤ δ →
      (∀ t, 0 ≤ σ * (t - s) → Lives g s e t ∧ ‖h.defect t (pRay g s e t)‖ ≤ ε) ∧
      ∀ ε' > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ σ * (t - s) → ‖h.defect t (pRay g s e t)‖ ≤ ε'

  gap_causal {h : Sheet} {g : Met} (hv : h.Valid g) (hf : ∀ s x, 0 < h.facing s x)
      {U} {z y : V 4} (hc : (Lor.ofSlice g).Causal U z y) :
    (h.gap y < 0 → h.gap z < 0) ∧ (h.gap y ≤ 0 → h.gap z ≤ 0)

  /-- Uniform causal lifetime from strict overlap side. -/
  lifetime {h : Sheet} {g : Met} {P r R σ} (H : h.Setting g P r R) (hσ : σ = -1 ∨ σ = 1)
      (hs : h.Strict g σ 1) (ho : h.Only g (shell r R ∩ h.exterior σ)) :
    ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ z y : V 4, (Lor.ofSlice g).Causal (shell r R) z y →
      (σ = -1 → ε ≤ h.gap z) → (σ = 1 → h.gap y ≤ -ε) → y 0 - z 0 ≤ T

  through_past {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {s} {e : Phase} (hr : rad e.1 ≤ R) (he : e.2 ≠ 0) :
    ∀ t ≤ s, Through g (shell 0 R) s e t

  approaches {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      (s : ℝ) {e : Phase} (hr : rad e.1 ≤ R) (he : e.2 ≠ 0) :
    h.Approaches g s e

  escape {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {s} {e : Phase} (hr : rad e.1 ≤ R) (he : e.2 ≠ 0) (ho : h.defect s (normed e) ≠ 0) :
    ∃ T ≥ s, Through g (shell 0 R) s e T ∧ rad (ray g s e T).1 = R ∧
      ∀ t > T, ¬ Through g (shell 0 R) s e t

  inside_radius {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z : V 4} (hz : h.gap z ≤ 0) :
    rad (sp z) < R

  hit_spec {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {s} {e : Phase} (hx : h.gap (tx s e.1) < 0) (he : e.2 ≠ 0) :
    let u := h.hit g R s e
    let f := fun t => h.gap (tx t (ray g s e t).1)
    s < u ∧ Through g (shell 0 R) s e u ∧ f u = 0 ∧ 0 < deriv f u ∧
      ∀ t, Through g (shell 0 R) s e t → (t < u → f t < 0) ∧ (u < t → 0 < f t)

  hit_cd {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {s} {e : Phase} (hx : h.gap (tx s e.1) < 0) (he : e.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × Phase => h.hit g R p.1 p.2) (s, e)

  gentle_shift {h : Sheet} {g : Met} {σ ξ} (H : h.Gentle g σ ξ) (a : ℝ) :
    (h.shift a).Gentle (Bichar.shift a g) σ ξ

  setting_shift {h : Sheet} {g : Met} {P r R} (H : h.Setting g P r R) (a : ℝ) :
    (h.shift a).Setting (Bichar.shift a g) P r R

  only_shift {h : Sheet} {g : Met} {K} (H : h.Only g K) (a : ℝ) :
    (h.shift a).Only (Bichar.shift a g) ((· + tx a 0) ⁻¹' K)

  arena_shift {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ) (a : ℝ) :
    (h.shift a).Arena (Bichar.shift a g) P R ξ

  labeling_shift {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ) (a : ℝ) :
    (h.shift a).Labeling (Bichar.shift a g) P ξ

  approaches_shift (h : Sheet) (g : Met) (a s e) :
    (h.shift a).Approaches (Bichar.shift a g) s e ↔ h.Approaches g (s+a) e

  project_shift (h : Sheet) (g : Met) (a s e t) :
    (h.shift a).project (Bichar.shift a g) s e t = h.project g (s+a) e (t+a)

  label_shift (h : Sheet) (g : Met) (a s e) :
    (h.shift a).label (Bichar.shift a g) s e = h.label g (s+a) e

  rank_shift (h : Sheet) (g : Met) (a s e) :
    (h.shift a).SkyRank (Bichar.shift a g) s e ↔ h.SkyRank g (s+a) e

  lens_shift (g : Met) (a s e t) :
    Lens (Bichar.shift a g) s e t ↔ Lens g (s+a) e (t+a)

  vertex_shift (h : Sheet) (g : Met) (a R z) :
    (h.shift a).Vertex (Bichar.shift a g) R z ↔ h.Vertex g R (z + tx a 0)

  rail_shift (h : Sheet) (g : Met) (a R x) :
    (h.shift a).Rail (Bichar.shift a g) R x ↔ h.Rail g R x

  incidence_shift (g : Met) (a R d z p y) :
    Incidence (Bichar.shift a g) R d z p y ↔ Incidence g R d (z + tx a 0) p (y + tx a 0)

namespace Gentle
export BasinAPI (gentle_strict gentle_normal gentle_shift)
end Gentle

namespace Valid
export BasinAPI (attract gap_causal)
end Valid

namespace Setting
export BasinAPI (lifetime setting_shift)
end Setting

namespace Only
export BasinAPI (only_shift)
end Only

namespace Arena
export BasinAPI (through_past approaches escape inside_radius hit_spec hit_cd arena_shift)
end Arena

namespace Labeling
export BasinAPI (labeling_shift)
end Labeling

export BasinAPI (approaches_shift project_shift label_shift rank_shift lens_shift vertex_shift
  rail_shift incidence_shift)

/-! ## Past labels and vertical rank -/

class LabelAPI : Prop where
  approaches_open {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ) :
    IsOpen {p : ℝ × Phase | h.Approaches g p.1 p.2}

  approaches_phase {h : Sheet} {g : Met} (H : h.Valid g) (s x) :
    h.Approaches g s (h.phase s x)

  label_phase {h : Sheet} {g : Met} (H : h.Valid g) (s x) :
    h.label g s (h.phase s x) = angle x

  project_tends {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    Tendsto (h.project g s e) atBot (𝓝 (h.label g s e))

  label_unit {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    rad (h.label g s e) = 1

  approaches_rescale {h : Sheet} {g : Met}
      {s e} (ha : h.Approaches g s e) {r : ℝ} (hr : 0 < r) :
    h.Approaches g s (rescale r e)

  label_rescale (h : Sheet) (g : Met) (s e) {r : ℝ} (hr : 0 < r) :
    h.label g s (rescale r e) = h.label g s e

  rank_rescale {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) {r : ℝ} (hr : 0 < r) :
    h.SkyRank g s (rescale r e) ↔ h.SkyRank g s e

  approaches_ray {h : Sheet} {g : Met}
      {s e} (ha : h.Approaches g s e) {t} (ht : Lives g s e t) :
    h.Approaches g t (ray g s e t)

  approaches_pRay {h : Sheet} {g : Met}
      {s e} (ha : h.Approaches g s e) {t} (ht : Lives g s e t) :
    h.Approaches g t (pRay g s e t)

  label_ray {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) {t} (ht : Lives g s e t) :
    h.label g t (ray g s e t) = h.labelAt g s e t

  label_pRay {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) {t} (ht : Lives g s e t) :
    h.label g t (pRay g s e t) = h.labelAt g s e t

  label_cd {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    ContDiffAt ℝ 1 (fun q : ℝ × Phase => h.label g q.1 q.2) (s, e)

  project_tendsC {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    TendsCAt 1 atBot (fun t (q : ℝ × Phase) => h.project g q.1 q.2 t)
      (fun q => h.label g q.1 q.2) (s, e)

  /-- Fast tracking including one derivative in starting time and phase. -/
  track {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    TendsCAt 1 atBot (fun t (q : ℝ × Phase) =>
      Real.exp (0.7*ξ*(-t)) • (pRay g q.1 q.2 t - h.phase t (h.labelAt g q.1 q.2 t)))
      0 (s, e)

  /-- Variation dichotomy, visible already on the spatial projection. -/
  slow {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) {v} (hv : fderiv ℝ (h.label g s) e v ≠ 0) :
    Tendsto (fun t => Real.exp (0.001*ξ*(-t)) * ‖(phaseD (ray g) s e t v).1‖)
      atBot atTop

  fast {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) {v} (hv : fderiv ℝ (h.label g s) e v = 0) :
    Tendsto (fun t => Real.exp (0.7*ξ*(-t)) * ‖phaseD (pRay g) s e t v‖)
      atBot (𝓝 0)

  freq {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    Tendsto (fun t => Real.exp (0.9*ξ*(-t)) * mult g s e t) atBot (𝓝 0) ∧
    Tendsto (fun t => Real.exp (1.1*ξ*(-t)) * mult g s e t) atBot atTop

  /-- Vertical transversality fails only at isolated times along a ray. -/
  rank_punctured {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) :
    ∀ᶠ t in 𝓝[≠] s, h.SkyRank g t (pRay g s e t)

  /-- Vertical transversality continues down a past cone. -/
  rank_past {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s e} (ha : h.Approaches g s e) (hr : h.SkyRank g s e)
      (hl : ∀ t < s, Lens g s e t) :
    ∀ t ≤ s, h.SkyRank g t (pRay g s e t)

  rank_open {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ) :
    IsOpen {p : ℝ × Phase | h.Approaches g p.1 p.2 ∧ h.SkyRank g p.1 p.2}

  /-- With vertical rank on the entire sky, the label gives a bijection. -/
  sky {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s} {x : V 3} (hr : ∀ p, rad p = 1 →
        h.Approaches g s (x, p) ∧ h.SkyRank g s (x, p))
      (q : V 3) :
    rad (h.skyInv g s x q) = 1 ∧
      h.label g s (x, h.skyInv g s x q) = angle q ∧
      ∀ p, rad p = 1 → h.label g s (x, p) = angle q → p = h.skyInv g s x q

  sky_cd {h : Sheet} {g : Met} {P ξ} (H : h.Labeling g P ξ)
      {s} {x : V 3} (hr : ∀ p, rad p = 1 →
        h.Approaches g s (x, p) ∧ h.SkyRank g s (x, p))
      {q : V 3} (hq : q ≠ 0) :
    ContDiffAt ℝ 1 (fun a : ℝ × V 3 × V 3 => h.skyInv g a.1 a.2.1 a.2.2) (s, x, q)

  /-- Actual and fake labels agree if geometries agree near the sheet and
  along the entire past ray. -/
  agree {h : Sheet} {g g' : Met} {P ξ P' ξ'}
      (H : h.Labeling g P ξ) (H' : h.Labeling g' P' ξ')
      (hs : ∀ s x, g' =ᶠ[𝓝 (h.pt s x)] g)
      {s e} (ha : h.Approaches g s e)
      (he : ∀ t ≤ s, g' =ᶠ[𝓝 (tx t (ray g s e t).1)] g) :
    h.Approaches g' s e ∧
    h.label g' s e = h.label g s e ∧
    fderiv ℝ (h.label g' s) e = fderiv ℝ (h.label g s) e

  /-- Elementary sphere lemma. -/
  sphere_bij {f : V 3 → V 3}
      (hs : ∀ x, rad x = 1 → rad (f x) = 1)
      (hc : ∀ x, rad x = 1 → ContDiffAt ℝ 1 f x)
      (hn : ∀ x, rad x = 1 → ∀ v, x ⬝ᵥ v = 0 → fderiv ℝ f x v = 0 → v = 0) :
    Set.BijOn f {x | rad x = 1} {x | rad x = 1}

namespace Labeling
export LabelAPI (approaches_open project_tends label_unit rank_rescale label_ray label_pRay
  label_cd project_tendsC track slow fast freq rank_punctured rank_past rank_open sky sky_cd
  agree)
end Labeling

namespace Valid
export LabelAPI (approaches_phase label_phase)
end Valid

namespace Approaches
export LabelAPI (approaches_rescale approaches_ray approaches_pRay)
end Approaches

export LabelAPI (label_rescale sphere_bij)

/-! ## Central cones, partner contact -/

/-- The contact arrangement of two chronologically separated vertices on rails.
`d` is the time direction from `z` to `z'`. -/
structure Pair (h : Sheet) (g : Met) (R d : ℝ) (z z' : V 4) : Prop where
  first : h.Rail g R (sp z)
  second : h.Rail g R (sp z')
  chron : (d = 1 ∧ (Lor.ofSlice g).Chron (shell 0 R) z z') ∨
    (d = -1 ∧ (Lor.ofSlice g).Chron (shell 0 R) z' z)

lemma Pair.sign {h : Sheet} {g : Met} {R d : ℝ} {z z' : V 4} (p : h.Pair g R d z z') :
    d = 1 ∨ d = -1 :=
  p.chron.imp And.left And.left

lemma Pair.symm {h : Sheet} {g : Met} {R d : ℝ} {z z' : V 4} (p : h.Pair g R d z z') :
    h.Pair g R (-d) z' z := by
  refine ⟨p.second, p.first, ?_⟩
  rcases p.chron with ⟨rfl, h⟩|⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨neg_neg _, h⟩

class ArenaAPI : Prop where
  rail_open {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ) :
    IsOpen {x | h.Rail g R x}

  incidence {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {x} (hx : h.Rail g R x) {y} (hy : y ∈ h.recvRegion R d) :
    Incidence g R d (tx (emit g R d x y) x) (aim g R d x y) y

  recv {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {z : V 4} (hx : h.Rail g R (sp z))
      {p y} (hi : Incidence g R d z p y) :
    y ∈ h.recvRegion R d

  emit_eq {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {z : V 4} (hx : h.Rail g R (sp z))
      {p y} (hi : Incidence g R d z p y) :
    emit g R d (sp z) y = z 0

  aim_eq {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {z : V 4} (hx : h.Rail g R (sp z))
      {p y} (hi : Incidence g R d z p y) (hne : y ≠ z) :
    aim g R d (sp z) y = p

  emit_continuous {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {x} (hx : h.Rail g R x) {y} (hy : y ∈ h.recvRegion R d) :
    ContinuousWithinAt (fun a => emit g R d a.1 a.2)
      (univ ×ˢ h.recvRegion R d) (x, y)

  emit_cd {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      (k : ℕ) (hc : ∀ z ∈ shell 0 R, ContDiffAt ℝ (k+1 : ℕ) g z)
      {d} (hd : d = 1 ∨ d = -1) {x} (hx : h.Rail g R x)
      {y} (hy : y ∈ h.recvRegion R d) (hne : sp y ≠ x) :
    ContDiffWithinAt ℝ k (fun a => (emit g R d a.1 a.2, aim g R d a.1 a.2))
      (univ ×ˢ h.recvRegion R d) (x, y)

  /-- Null differential in both variables (here at an interior event). -/
  emit_deriv {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {z : V 4} (hx : h.Rail g R (sp z))
      {p y} (hi : Incidence g R d z p y) (hne : y ≠ z) (hy : rad (sp y) < R)
      (v : V 3 × V 4) :
    let a := fderiv ℝ (fun r : V 3 × V 4 => emit g R d r.1 r.2) (sp z, y) v
    wav (g z) p ⬝ᵥ tx a v.1 = wav (g y) (ray g (z 0) (sp z, p) (y 0)).2 ⬝ᵥ v.2

  emit_causal {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {x} (hx : h.Rail g R x)
      {y y'} (hy' : y' ∈ h.recvRegion R d)
      (hc : (Lor.ofSlice g).Causal (shell 0 R) y y') :
    emit g R d x y ≤ emit g R d x y'

  emit_chron {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {d} (hd : d = 1 ∨ d = -1) {x} (hx : h.Rail g R x)
      {y y'} (hy' : y' ∈ h.recvRegion R d)
      (hc : (Lor.ofSlice g).Chron (shell 0 R) y y') :
    emit g R d x y < emit g R d x y'

  emit_future {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {x} (hx : h.Rail g R x) (s : ℝ) {y} (hy : y ∈ shell 0 R) :
    (Lor.ofSlice g).Chron (shell 0 R) (tx s x) y ↔ s < emit g R 1 x y

  emit_past {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {x} (hx : h.Rail g R x) (s : ℝ) {y : V 4} (hy : h.gap y < 0) :
    (Lor.ofSlice g).Chron (shell 0 R) y (tx s x) ↔ emit g R (-1) x y < s

  /-- Same-side incidence excludes chronological vertex pairs. -/
  exclusive {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z z' : V 4} (hz : h.Rail g R (sp z)) (hz' : h.Rail g R (sp z'))
      (hc : (Lor.ofSlice g).Chron (shell 0 R) z z')
      {d} (hd : d = 1 ∨ d = -1)
      {p y} (hi : Incidence g R d z p y)
      {p'} (hi' : Incidence g R d z' p' y) :
    False

  emit_lip {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {D} (hc : Convex ℝ D) (hr : ∀ x ∈ D, h.Rail g R x)
      {c : ℝ} (hc₀ : 0 < c)
      (hv : ∀ x ∈ D, ∀ s v, rad v ≤ c → (Cone.ofSlice (g (tx s x))).time (tx 1 v))
      {d} (hd : d = 1 ∨ d = -1) {y} (hy : y ∈ h.recvRegion R d)
      {x x'} (hx : x ∈ D) (hx' : x' ∈ D) :
    |emit g R d x y - emit g R d x' y| ≤ rad (x - x') / c

  /-- From the strict inside, reach a whole late slice. -/
  late {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {x} (hx : h.Rail g R x) {y} (hy : h.gap y < 0) :
    ∃ T : ℝ, ∀ y' ∈ shell 0 R, T ≤ y' 0 → (Lor.ofSlice g).Chron (shell 0 R) y y'

  /-- Emission increases strictly along every sheet generator. -/
  emit_orbit {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {x} (hx : h.Rail g R x) {q} (hq : h.Orbit g q) :
    StrictMono (fun t => emit g R 1 x (h.pt t (q t)))

  partner_spec {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z z' d} (hp : h.Pair g R d z z') {p} (hu : rad p = 1) :
    Incidence g R d z p (partner g R d z z' p).1 ∧
      Incidence g R (-d) z' (partner g R d z z' p).2 (partner g R d z z' p).1

  partner_eq {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z z' d} (hp : h.Pair g R d z z')
      {p y} (hi : Incidence g R d z p y) {p'} (hi' : Incidence g R (-d) z' p' y) :
    partner g R d z z' p = (y, p')

  transverse {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z z' d} (hp : h.Pair g R d z z')
      {p y} (hi : Incidence g R d z p y) {p'} (hi' : Incidence g R (-d) z' p' y) :
    y ≠ z ∧ y ≠ z' ∧ pRay g (z 0) (sp z, p) (y 0) ≠ pRay g (z' 0) (sp z', p') (y 0)

  partner_cd {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      (k : ℕ) (hc : ∀ z ∈ shell 0 R, ContDiffAt ℝ (k+1 : ℕ) g z)
      {z z' d} (hp : h.Pair g R d z z') {p} (hp₀ : p ≠ 0) :
    ContDiffAt ℝ k (fun a : V 4 × V 4 × V 3 => partner g R d a.1 a.2.1 (angle a.2.2))
      (z, z', p)

  /-- A short elbow can turn to any different direction. -/
  elbow {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z : V 4} (hz : h.Rail g R (sp z))
      {p q : V 3} (hp : rad p = 1) (hq : rad q = 1) (hne : p ≠ q) :
    let v := tang (g z) p + tang (g z) q
    (Cone.ofSlice (g z)).time v ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, h.Pair g R 1 z (z + t • v)) ∧
      Tendsto (fun t : ℝ => partner g R 1 z (z + t • v) p) (𝓝[>] 0) (𝓝 (z, q))

  /-- Very short contacts along a timelike line require angular separation. -/
  short {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z : V 4} (hz : h.Rail g R (sp z)) {v} (hv : (Cone.ofSlice (g z)).time v) :
    ∃ ε > (0 : ℝ), ∀ a : V 4, dist a z ≤ ε → ∀ w, dist w v ≤ ε →
      ∀ t ∈ Ioc 0 ε, ∀ p q y,
      Incidence g R 1 a p y → Incidence g R (-1) (a + t • w) q y → ε ≤ dist p q

  /-- Long contact (Xn2.1): if first ray crosses away from source, partner's
  past label at second vertex is near sink. -/
  long_contact {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {src sink} (hn : h.NS g 1 src sink)
      (ha : Function.Periodic src P) (hb : Function.Periodic sink P)
      {D} (hc : IsCompact D) (hr : ∀ x ∈ D, h.Rail g R x)
      {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ z z' : V 4, sp z ∈ D → sp z' ∈ D → T ≤ z' 0 - z 0 →
      ∀ p b, Incidence g R 1 z p b → h.gap b = 0 → δ ≤ dist (angle (sp b)) (src (b 0)) →
      ∀ y p', Incidence g R 1 z p y → Incidence g R (-1) z' p' y →
      dist (h.label g (z' 0) (sp z', p')) (sink (z' 0)) ≤ ε

  not_chord {h : Sheet} {g : Met} {P R ξ} (H : h.Arena g P R ξ)
      {z z' : V 4} (hz : h.Rail g R (sp z)) (hz' : h.Rail g R (sp z'))
      {d} (hd : d = 1 ∨ d = -1)
      {p y} (hi : Incidence g R d z p y)
      {p'} (hi' : Incidence g R d z' p' y) :
    ¬ ∀ w ∈ segment ℝ z z', (Cone.ofSlice (g w)).time (z' - z)

namespace Arena
export ArenaAPI (rail_open incidence recv emit_eq aim_eq emit_continuous emit_cd emit_deriv
  emit_causal emit_chron emit_future emit_past exclusive emit_lip late emit_orbit
  partner_spec partner_eq
  transverse partner_cd elbow short long_contact not_chord)
end Arena

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
