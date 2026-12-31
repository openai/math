module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Safety data for working around holes

Xk. Use a finite family of rails in the central tube. A potentially
smaller open set (patch) marks emitters on and near these rails whose
cone avoids the dirt. Cone coverage by the rails in the patch is needed
for receivers away from tents about the holes. The tents themselves
are small max-balls, with much larger balls still central and separated,
the sizes adapted to speed limits.

We keep rails, patch and tents fixed through subsequent repetitions and
small perturbations.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
section
namespace Safety
open SmoothBranching

open Set Filter SmoothBranching.Geometry

variable (S : Safety) (φ : Farm) (s : Shell)

/-- Ball tent description; speed limit for the actual metric. -/
structure Shape (K r : ℝ) (C : Set (V 4)) : Prop where
  large : 1000 ≤ K
  pos : 0 < r
  balls : S.tent = ⋃ x ∈ C, Metric.closedBall x r
  periodic : Function.Periodic (· ∈ C) (tx s.P 0)
  sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r * K^3 < dist x y
  tube : ∀ x ∈ C, ∀ y ∈ Metric.closedBall x (r * K^2), rad (sp y) < φ.rho
  speed : ∀ y, rad (sp y) ≤ φ.rho → ∀ p ≠ 0, ‖Bichar.vel (s.i y) p‖ ≤ K

/-- Safety requirements. Used together with `Header`. -/
structure Valid : Prop where
  rails : ∀ x ∈ S.rails, rad x < φ.rho
  open_patch : IsOpen S.patch
  closed_tent : IsClosed S.tent
  periodic_patch : Function.Periodic (· ∈ S.patch) (tx s.P 0)
  periodic_tent : Function.Periodic (· ∈ S.tent) (tx s.P 0)
  tube_patch : ∀ z ∈ S.patch, rad (sp z) < φ.rho
  dirty : s.dirty ⊆ S.tent
  shape : ∃ K r C, S.Shape φ s K r C
  clean : ∀ z ∈ S.patch, ∀ d : ℝ, |d| = 1 → ∀ p y,
    Incidence s.fi Sector.R d z p y → y ∉ s.dirty
  cover : ∀ d : ℝ, |d| = 1 → ∀ y ∈ s.sheet.recvRegion Sector.R d,
    s.sheet.gap y ≤ 0 → y ∉ S.tent →
    ∃ z ∈ S.patch, sp z ∈ S.rails ∧ ∃ p, Incidence s.fi Sector.R d z p y ∧
      z 0 ≠ y 0 ∧ 0 < φ.ok (sp z) (-p)

namespace Valid

variable {S φ s} {z : V 4}

theorem tube_tent (h : S.Valid φ s) (z) (hz : z ∈ S.tent) : rad (sp z) < φ.rho := by
  obtain ⟨K, r, C, hc⟩ := h.shape
  rw [hc.balls] at hz
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
  apply hc.tube x hx z (Metric.closedBall_subset_closedBall _ hzx)
  apply le_mul_of_one_le_right hc.pos.le
  exact one_le_pow₀ (le_trans (by norm_num) hc.large)

theorem sight (h : S.Valid φ s) (hz : z ∈ S.patch) {p : V 3} (hp : p ≠ 0)
    (hok : 0 < φ.ok (sp z) (-dir p)) : Sight φ s z p where
  tube := (h.tube_patch z hz).le
  ne := hp
  score := hok
  clean _ hd _ := h.clean z hz _ hd _ _

theorem cover_sight (h : S.Valid φ s) (d : ℝ) (hd : |d| = 1)
    (y) (hy : y ∈ s.sheet.recvRegion Sector.R d) (hg : s.sheet.gap y ≤ 0)
    (ht : y ∉ S.tent) :
    ∃ z ∈ S.patch, sp z ∈ S.rails ∧ ∃ p, Incidence s.fi Sector.R d z p y ∧
      z 0 ≠ y 0 ∧ Sight φ s z p := by
  obtain ⟨z, hz, hr, p, hp, hne, ho⟩ := h.cover d hd y hy hg ht
  exact ⟨z, hz, hr, p, hp, hne, h.sight hz (rad_eq_zero.not.mp (by simp [hp.unit]))
    (by rwa [dir_eq hp.unit])⟩

end Valid

/-! ## Stability -/

open SmoothBranching.Ultra SmoothBranching.Bichar

variable [SiteCore]

/-- A safety invariant on shells. -/
structure Invariant (P : Shell → Prop) : Prop where
  valid {s r} (hs : Header φ r s) : P s → S.Valid φ s
  rep {s r} (hs : Header φ r s) : P s → ∀ n : ℕ, 0 < n → P (s.rep n)
  weak {s r} (hp : P s) {t : Hy Shell} {c ci : Hy Corr}
      (hl : HeaderLimit φ r t c ci s)
      (hd : Ev (t.dirty ⊆ s.dirty)) : Ev (P t)

/-- Safety stable through later repetitions and nearby moves. -/
def Stable : Prop := ∃ P, S.Invariant φ P ∧ P s

namespace Stable
open SmoothBranching.Extensions

variable {S φ s} {r : ℝ}

theorem valid (h : S.Stable φ s) (hs : Header φ r s) : S.Valid φ s := by
  obtain ⟨P, hi, hp⟩ := h
  exact hi.valid hs hp

theorem rep (h : S.Stable φ s) (hs : Header φ r s) (n : ℕ) (hn : 0 < n) :
    S.Stable φ (s.rep n) := by
  obtain ⟨P, hi, hp⟩ := h
  exact ⟨P, hi, hi.rep hs hp n hn⟩

theorem weak (h : S.Stable φ s) {t : Hy Shell} {c ci : Hy Corr}
    (hl : HeaderLimit φ r t c ci s)
    (hd : Ev (t.dirty ⊆ s.dirty)) : Ev (S.Stable φ t) := by
  obtain ⟨P, hi, hp⟩ := h
  exact (hi.weak hp hl hd).mono fun hi' => ⟨P, hi, hi'⟩

theorem strong [HeaderWeak] (h : S.Stable φ s) (hs : Header φ r s)
    {ι : Type} {l : Filter ι} {t : ι → Shell}
    (ht : StrongShell φ l t s)
    (hd : ∀ᶠ i in l, (t i).dirty ⊆ s.dirty) :
    ∀ᶠ i in l, S.Stable φ (t i) := by
  obtain ⟨L, _, hle, ht, hd⟩ := (ht.coarsen.and hd.coarsen).exists
  refine Eventually.filter_mono hle ?_
  refine eventually_iff_near.mpr fun i hi => ?_
  exact h.weak (hs.strongLimit (ht.reindex hi.tendsto)) (hi.ev hd)

end Stable
end Safety
end

open SmoothBranching

/-- Safety on a chamber with no holes. -/
class SafetyClean [SiteCore] : Prop where
  stable_of_empty {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → s.dirty = ∅ → ∃ w : Safety, w.Stable φ s

namespace Header

export SafetyClean (stable_of_empty)
end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
