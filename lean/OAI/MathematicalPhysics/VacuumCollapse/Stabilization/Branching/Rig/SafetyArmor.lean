module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Armor for safety (Xk and Md6)

This encapsulates the safety construction for shells with holes clustered in
tiny balls.

At the strongly placed stage we can transfer from a fixed center **quantitatively**
on bounded windows; keeping an open condition on this transfer (`Guard`)
allows further moves and period repetitions while still permitting changes
to the hole set. Thus e.g. one may first place a set of clusters, deploy safety,
then move and add clusters and deploy again. Each individual deployment comes
with the required persistence under all subsequent repetitions and ordinary
strong perturbations not enlarging the dirty set (`Cal.Safety.Stable`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter Cal SmoothBranching.Bichar SmoothBranching.Geometry SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise

/-- Fixed center (uses its *fake* geometry), spread radius, small parameter. -/
structure Armor where
  refShell : Shell
  δ : ℝ
  b : ℝ
  deriving Inhabited

namespace Armor

/-- Comparison in I to a fixed center on bounded windows. -/
structure Screen (g f : Met) (b : ℝ) : Prop where
  metric : ∀ z : V 4, rad (sp z) ≤ 0.112 → dist (f z) (g z) < b ^ 900000
  ray : ∀ (t : ℝ) (e : Phase) (u : ℝ), rad e.2 = 1 → |u - t| ≤ 1 → Through g (shell 0 0.112) t e u →
    Lives f t e u ∧ dist (pRay f t e u) (pRay g t e u) < b ^ 900000

variable (a : Armor) (φ : Farm) (s : Shell) (X : Set (V 4))

/-- Open guard condition on the shell. Used with `Header`. -/
structure Guard : Prop where
  dvd : a.refShell.p ∣ s.p
  screen : Screen a.refShell.fi s.fi a.b
  speed : ∀ z : V 4, rad (sp z) ≤ φ.rho → ∀ p ≠ 0, ‖Bichar.vel (s.i z) p‖ < a.b⁻¹
  spread : Sector.Spread φ.rho φ.ok s.sheet s.fi a.δ

/-- Clustering condition for holes. -/
structure Holes : Prop where
  periodic : Function.Periodic (· ∈ X) (tx s.P 0)
  sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → a.b ^ 500 < dist x y
  tube : ∀ x ∈ X, rad (sp x) < a.δ / 10
  dirty : ∀ z ∈ s.dirty, ∃ x ∈ X, dist z x ≤ a.b ^ 900000

/-- Larger balls around the holes. -/
def tent := ⋃ x ∈ X, Metric.closedBall x (a.b ^ 600)

variable {a φ s X}

lemma Guard.rep (hg : a.Guard φ s) (n : ℕ) : a.Guard φ (s.rep n) where
  dvd := dvd_mul_of_dvd_left hg.dvd _
  screen := hg.screen
  speed := hg.speed
  spread := hg.spread

lemma mem_tent {z : V 4} : z ∈ a.tent X ↔ ∃ x ∈ X, dist z x ≤ a.b ^ 600 := by
  simp [tent]

lemma notMem_tent {z : V 4} : z ∉ a.tent X ↔ ∀ x ∈ X, a.b ^ 600 < dist z x := by
  simp [mem_tent]

namespace Holes

variable (hx : a.Holes s X)
include hx

lemma rep (n : ℕ) : a.Holes (s.rep n) X where
  periodic := by
    have h := hx.periodic.nsmul n
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero] at h
    rw [Shell.rep_P]
    exact h
  sep := hx.sep
  tube := hx.tube
  dirty := hx.dirty

lemma mono {s' : Shell} (hp : s'.p = s.p) (hd : s'.dirty ⊆ s.dirty) : a.Holes s' X where
  periodic := by rw [Shell.P, hp]; exact hx.periodic
  sep := hx.sep
  tube := hx.tube
  dirty z hz := hx.dirty z (hd hz)

lemma periodic_tent : Function.Periodic (· ∈ a.tent X) (tx s.P 0) := by
  intro z
  apply propext
  simp only [mem_tent]
  constructor
  · rintro ⟨x, hm, hd⟩
    refine ⟨x - tx s.P 0, (hx.periodic.sub_eq x).mpr hm, ?_⟩
    rwa [← dist_add_right _ _ (tx s.P 0), sub_add_cancel]
  · rintro ⟨x, hm, hd⟩
    exact ⟨x + tx s.P 0, (hx.periodic x).mpr hm, by rwa [dist_add_right]⟩

lemma isClosed (hb : 0 < a.b) : IsClosed X :=
  Metric.isClosed_of_pairwise_le_dist (pow_pos hb 500) fun _ hm _ hn h => (hx.sep _ hm _ hn h).le

lemma isClosed_tent (hb : 0 < a.b) : IsClosed (a.tent X) := by
  rw [tent, ← (hx.isClosed hb).cthickening_eq_biUnion_closedBall (pow_pos hb 600).le]
  exact Metric.isClosed_cthickening

lemma dirty_subset (hb : a.b ∈ Icc 0 1) : s.dirty ⊆ a.tent X := by
  intro z hz
  obtain ⟨x, hm, hd⟩ := hx.dirty z hz
  exact mem_tent.mpr ⟨x, hm, hd.trans (pow_le_pow_of_le_one hb.1 hb.2 (by decide))⟩

end Holes

variable [SiteCore]

/-- The safety guarantee. -/
structure Good (a : Armor) (φ : Farm) : Prop where
  ref_header : ∃ r, Header φ r a.refShell
  δ_mem : a.δ ∈ Ioo 0 φ.rho
  b_mem : a.b ∈ Ioo 0 0.001
  stable {r : ℝ} {s : Shell} {X : Set (V 4)} :
    Header φ r s → a.Guard φ s → a.Holes s X →
    ∃ S : Safety, S.tent = a.tent X ∧ S.Stable φ s
  sight {r : ℝ} {s : Shell} {X : Set (V 4)} :
    Header φ r s → a.Guard φ s → a.Holes s X →
    ∀ {z : V 4}, rad (sp z) < a.δ / 5 → z ∉ a.tent X →
    ∀ {p}, rad p = 1 → ∃ q, rad q = 1 ∧ rad (q - p) < 0.001 ∧ Sight φ s z q

namespace Good

lemma port (h : a.Good φ) {r : ℝ} (hs : Header φ r s) (hg : a.Guard φ s)
    (hx : a.Holes s X) {z : V 4} (hz : rad (sp z) < a.δ / 5) (hn : z ∉ a.tent X) :
    Port φ s z := by
  have ha : rad Sector.axis = 1 := by
    rw [Sector.axis, rad_eq_one, dotProduct_single_one, Pi.single_eq_same]
  obtain ⟨q, -, -, hq⟩ := h.sight hs hg hx hz hn ha
  exact ⟨(hz.trans (div_lt_self h.δ_mem.1 (by norm_num))).trans h.δ_mem.2, q, hq⟩

end Good

class API : Prop where
  activate {φ : Farm} {r : ℝ} {s : Shell} {δ : ℝ} :
    Header φ r s → δ ∈ Ioo 0 φ.rho → ∀ᶠ b in 𝓝[>] 0, (Armor.mk s δ b).Good φ
  start {φ : Farm} {r : ℝ} {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell}
      {δ : ℝ} {b : Hy ℝ} :
    HeaderLimit φ r s c ci s₀ → δ ∈ Ioo 0 φ.rho →
    Sector.Spread φ.rho φ.ok s₀.sheet s₀.fi δ → Near (𝓝[>] 0) b →
    Ev (Screen s₀.fi s.fi b) → Ev ((Armor.mk s₀ δ b).Guard φ s)
  weak {φ : Farm} {r : ℝ} {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell} {a : Armor} :
    a.Good φ → a.Guard φ s₀ → HeaderLimit φ r s c ci s₀ → Ev (a.Guard φ s)
  strong {ι : Type} {l : Filter ι} {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell}
      {a : Armor} :
    a.Good φ → a.Guard φ s₀ → Header φ r s₀ → StrongShell φ l s s₀ →
    ∀ᶠ i in l, a.Guard φ (s i)

export API (activate start)
namespace Good

export API (weak strong)
end Good
end Armor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
