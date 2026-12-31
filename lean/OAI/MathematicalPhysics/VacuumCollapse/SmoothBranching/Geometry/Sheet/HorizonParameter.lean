module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Parameter continuation supplement API

For **strict** periodic sheets. One canonical sheet `persist` near a base sheet, varying
smoothly in families. Here the input metric convergence is high; no weak comparison,
and the period stays fixed (metrics periodic globally).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

open Extensions

open Bichar Ultra
open _root_.Filter Set
open scoped Topology Matrix.Norms.Elementwise

def Close (h : Sheet) (δ : ℝ) (h' : Sheet) : Prop :=
  ∀ s x, dist (h.state (s, x)) (h'.state (s, x)) ≤ δ

/-- Unique valid sheet in a ball centered at h. -/
structure Selected (h : Sheet) (g : Met) (δ : ℝ) (h' : Sheet) : Prop where
  valid : h'.Valid g
  close : h.Close δ h'
  unique {u : Sheet} : u.Valid g → h.Close δ u → u = h'

/-- Canonical nearby valid sheet (when selected in some ball). This is independent
of the ball, period, rates, or parameterization. -/
def persist (h : Sheet) (g : Met) : Sheet :=
  Classical.epsilon (fun h' => ∃ δ, h.Selected g δ h')

/-- Any projective ray in a phase tube about h for the full σ-past lies on h'. -/
def Isolates (h : Sheet) (g : Met) (σ δ : ℝ) (h' : Sheet) : Prop :=
  ∀ (s : ℝ) (e : Phase), rad e.2 = 1 →
    (∀ t, 0 ≤ σ * (s-t) → Lives g s e t ∧ ‖h.defect t (pRay g s e t)‖ ≤ δ) →
    e = h'.phase s (angle e.1)

structure Success (h : Sheet) (g : Met) (k : ℕ) (P σ δ : ℝ) : Prop
    extends h.Selected g δ (h.persist g) where
  periodic : (h.persist g).Periodic g P
  reg : (h.persist g).Reg k
  strict : (h.persist g).Strict g σ (k+3)
  isolates : h.Isolates g σ δ (h.persist g)

/-- Match metric at z, including sliced assumptions. -/
structure MetricMatchAt (k : ℕ) (g₀ : Met) (g : Hy Met) (z : V 4) : Prop where
  tends : TendsCAt (k+3 : ℕ) uf (fun _ => g) g₀ z
  sliced : Sliced (g₀ z)
  ev_sliced : ∀ᶠ y in uf ×ˢ 𝓝 z, Sliced (@g y.1 y.2)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric comparison for parameter families. -/
structure FamilyMatchAt (k : ℕ) (G₀ : E → Met) (G : Hy (E → Met)) (z : E × V 4) : Prop where
  tends : TendsCAt (k+3 : ℕ) uf (fun _ v => G v.1 v.2) (fun v => G₀ v.1 v.2) z
  sliced : Sliced (G₀ z.1 z.2)
  ev_sliced : ∀ᶠ y in uf ×ˢ 𝓝 z, Sliced (@G y.1 y.2.1 y.2.2)

end

class ParameterAPI : Prop where
  /-- High persistence, single comparison. Need matching throughout an open tube. -/
  single {k : ℕ} {g₀ : Met} {g : Hy Met} {h : Sheet} {P σ : ℝ} :
    2 ≤ k → |σ| = 1 → h.Valid g₀ → h.Periodic g₀ P → h.Strict g₀ σ (k+3) →
    Ev (Bichar.shift P g = g) →
    (∀ s x, rad x = 1 → ∀ᶠ z in 𝓝 (h.pt s x), MetricMatchAt k g₀ g z) →
    (∃ δ : ℝ, 0 < δ ∧ Ev (h.Success g k P σ δ)) ∧
    TendsCOn k uf (fun _ => (h.persist g).state) h.state {v | rad v.2 = 1} ∧
    (∀ ε : ℝ, 0 < ε → Ev (h.Close ε (h.persist g)))
  /-- High persistence jointly in parameters. Need matching throughout a tube
  around the sheet at a, open also in parameters. -/
  family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {k : ℕ} {G₀ : E → Met} {G : Hy (E → Met)} {a : E}
      {h : Sheet} {P σ : ℝ} :
    2 ≤ k → |σ| = 1 →
    h.Valid (G₀ a) → h.Periodic (G₀ a) P → h.Strict (G₀ a) σ (k+3) →
    (∀ᶠ b in 𝓝 a, Bichar.shift P (G₀ b) = G₀ b) →
    (∀ᶠ y in uf ×ˢ 𝓝 a, Bichar.shift P (@G y.1 y.2) = @G y.1 y.2) →
    (∀ s x, rad x = 1 → ∀ᶠ z in 𝓝 (a, h.pt s x), FamilyMatchAt k G₀ G z) →
    ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ b in 𝓝 a, h.Success (G₀ b) k P σ δ) ∧
      (∀ᶠ y in uf ×ˢ 𝓝 a, h.Success (@G y.1 y.2) k P σ δ) ∧
      (∀ᶠ b in 𝓝 a, ∀ s x, rad x = 1 →
        TendsCAt k uf (fun _ v => (h.persist (G v.1)).state v.2)
          (fun v => (h.persist (G₀ v.1)).state v.2) (b, s, x))

variable {h h' : Sheet} {g : Met} {δ : ℝ}

lemma Close.mono (hc : h.Close δ h') {ε : ℝ} (he : δ ≤ ε) : h.Close ε h' :=
  fun s x => (hc s x).trans he

lemma Selected.persist (hs : h.Selected g δ h') : h.persist g = h' := by
  have he : ∃ r, h.Selected g r (h.persist g) := Classical.epsilon_spec
    (p := fun H => ∃ r, h.Selected g r H) ⟨h', δ, hs⟩
  obtain ⟨r, hr⟩ := he
  rcases le_total r δ with hr' | hr'
  · exact hs.unique hr.valid (hr.close.mono hr')
  · exact (hr.unique hs.valid (hs.close.mono hr')).symm

lemma Valid.persist (hv : h.Valid g) : h.persist g = h := by
  have hs : h.Selected g 0 h := {
    valid := hv
    close := fun _ _ => (dist_self _).le
    unique := by
      intro u _ hc
      apply Sheet.ext
      funext ⟨s, x⟩
      exact (dist_le_zero.mp (hc s x)).symm
  }
  exact hs.persist

lemma Valid.defect_other (hv : h.Valid g) (hc : h'.Canonical) (s : ℝ) (x : V 3) :
    h'.defect s (h.phase s x) = h.state (s, x) - h'.state (s, x) := by
  rw [defect, hv.angle_phase, hv.state_phase, hc]

lemma Isolates.selected {σ : ℝ} (hi : h.Isolates g σ δ h')
    (hcan : h.Canonical) (hv : h'.Valid g) (hc : h.Close δ h') :
    h.Selected g δ h' where
  valid := hv
  close := hc
  unique := by
    intro u hu hcu
    refine hu.canonical.ext hv.canonical fun s x hx => ?_
    have he := hi s (u.phase s x) (hu.unit s x) (by
      intro t _
      refine ⟨hu.lives .., ?_⟩
      rw [hu.invariant, hu.defect_other hcan, ← dist_eq_norm, dist_comm]
      exact hcu t _)
    rw [hu.angle_phase, angle_eq hx] at he
    rw [← hu.state_phase, he, hv.state_phase]

/-- Ordinary family version. -/
lemma persist_family [ParameterAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {G : E → Met} {a : E} {P σ : ℝ}
    (hk : 2 ≤ k) (hσ : |σ| = 1)
    (hv : h.Valid (G a)) (hp : h.Periodic (G a) P) (hs : h.Strict (G a) σ (k+3))
    (hper : ∀ᶠ b in 𝓝 a, Bichar.shift P (G b) = G b)
    (hr : ∀ s x, rad x = 1 →
      ContDiffAt ℝ (k+3 : ℕ) (fun z => G z.1 z.2) (a, h.pt s x) ∧
      ∀ᶠ z in 𝓝 (a, h.pt s x), Sliced (G z.1 z.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a, h.Success (G b) k P σ δ ∧
      ∀ s x, rad x = 1 →
        ContDiffAt ℝ k (fun v => (h.persist (G v.1)).state v.2) (b, s, x) := by
  have hm : ∀ s x, rad x = 1 → ∀ᶠ z in 𝓝 (a, h.pt s x), FamilyMatchAt k G G z := by
    intro s x hx
    obtain ⟨hc, hs⟩ := hr s x hx
    filter_upwards [hc.eventually (by generalize k + 3 = n; simp), hs.eventually_nhds] with z hc hs
    exact ⟨hc.tendsCAt, hs.self_of_nhds, tendsto_snd.eventually hs⟩
  obtain ⟨δ, hd, hu, _, ht⟩ := ParameterAPI.family hk hσ hv hp hs hper
    (tendsto_snd.eventually hper) hm
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hu, ht] with b hu ht using ⟨hu, fun s x hx => (ht s x hx).contDiffAt⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
