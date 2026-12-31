module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Glider tests of the width envelope

Here the moves are long — thanks to the quiet region even a long
ride on the glider can preserve our widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Relay Geo Geo.Echo Silo

variable [Zoom]

/-- Zones where we can rely on stationary geometry.
`f` is a probe allowance; `v` the annular regularity budget. -/
structure Still (c : Cloud) (v f : ℝ) (r : K) (nom : Sky → K4 → KMat 4 4) : Prop where
  valid : c.Valid v
  pos : 0 < r
  zone (x) : x ∈ c.Z → 2 * c.b.level x ≤ r
  quiet (a x) : |c.b.level x| ≤ r → nom a x = c.b.gCart x
  fee (p d) : c.sees p d → f ≤ c.t d ∧ d + f ≤ c.rx d

namespace Still

variable {c : Cloud} {v f ζ : ℝ} {r : K} {nom : Sky → K4 → KMat 4 4} {p : K4} {d : ℝ}
variable (h : c.Still v f r nom)

include h

theorem radius (hp : c.sees p d) : 2 * |p 2| ≤ r := by
  rw [← Door.level_chart h.valid.reg hp.1,
    abs_of_pos (h.valid.depth _ hp.2.1).1]
  exact h.zone _ hp.2.1

variable [Request] [Design]

theorem window (hp : c.sees p d) (fee : ζ ≤ f) (w) :
    Fly.Window c.b w nom ζ (c.stool p d) where
  pocket := fun _ hq => (h.valid.row hp hq).1
  quiet hq x hx a := h.quiet a x (hx.trans (h.radius (h.valid.row hp hq)))
  angle := fee.trans ((h.fee _ _ hp).1.trans (h.valid.cheap hp 3))
  depth hq _ _ := (h.valid.row hp hq).2.2.low.mono (le_sub_iff_add_le.mpr
    ((add_le_add_right fee _).trans (h.fee _ _ hp).2))

variable [Block] {H : Hall K}

theorem wish [Forecast] {y : Slip} {w}
    (same : c.b = H.ann) (echo : Fly.Echoes H y nom w)
    (made : ∀ a, Made (Fly.rulingOf (w a)))
    {b} (lo : 0 ≤ b) (hi : b + 1000 * y.dialPrices.Δ ≤ ζ) (fee : ζ ≤ f)
    (cap : ∀ p d, c.sees p d → ζ ≤ 0.004 * d)
    {m : DSL.Move} (leg : m.Legal b) {R}
    (cover : ∀ u q, Fly.Close H y.dial w u q → u ∈ c.b.pocketBand →
      c.b.pocketChart u ∈ c.Z → c.b.pocketChart q ∈ R) :
    c.Wish (rideOp (Fly.rulingOf ∘ w) m) R := by
  obtain ⟨t,L⟩ := echo made b ζ lo hi m leg
  rw [← same] at L
  intro p d hp
  refine .inl ⟨_, _, cap p d hp, (L _ (h.window hp fee _)).weaken ?_ (fun _ _ _ _ => trivial)⟩
  intro u hu q close
  have m := h.valid.row hp hu
  exact ⟨same ▸ close.pocket, cover u q close m.1 m.2.1⟩

end Still

/-- Last condition in `Fly.Gentle`. -/
def Paced (h : Hall K) (w : Dial K) (f : ℝ)
    (z : K → K4) (g : K → K4 → KMat 4 4) : Prop :=
  ∃ q : K → K4, Arc q ∧ ∃ r : K, 0 < r ∧ ∀ t ∈ delta,
    q t ∈ h.ann.pocketBand ∧
    h.ann.pocketChart (q t) = z t ∧
    2 * |q t 2| ≤ r ∧
    High f (q t - q 0) ∧
    High f ((q t 2 - q 0 2) / max |q 0 2| w.a) ∧
    ∀ p, |h.level p| ≤ r → g t p = h.ann.gCart p

namespace Still

variable {c : Cloud} {v f : ℝ} {r : K} {nom : Sky → K4 → KMat 4 4}
variable (h : c.Still v f r nom) {H : Hall K}
include h

theorem paced (same : c.b = H.ann) (w)
    {u : K → K4} (hu : Arc u) (d) (hp : c.sees (u 0) d)
    (box : Set.MapsTo u delta (c.booth (u 0) d)) (a : K → Sky) :
    Paced H w f (fun i => c.b.pocketChart (u i)) (nom ∘ a) := by
  refine ⟨u, hu, r, h.pos, ?_⟩
  unfold Hall.level
  rw [← same]
  intro i hi
  have m := h.valid.row hp (booth_row (box hi))
  refine ⟨m.1, rfl, h.radius m, high_pi_iff.mpr ?_, ?_, h.quiet _⟩
  · exact fun j => (box hi j).mono ((h.fee _ _ hp).1.trans (h.valid.cheap hp j))
  · have g : Low d (max |u 0 2| w.a) :=
      hp.2.2.low.of_abs_le ((le_max_left ..).trans (le_abs_self _))
    exact ((box hi 2).div g).mono (le_sub_iff_add_le'.mpr (h.fee _ _ hp).2)

theorem gentle (same : c.b = H.ann) (w) {q} (hq : q ∈ c.rays) :
    ∃ a, q = Tabs.ray a ∧ Paced H w f (fun i => (a i).2) (fun i => nom (a i).1) := by
  obtain ⟨a,_,_,hu,hp,box,rfl⟩ := hq
  exact ⟨_,rfl,h.paced same w hu _ hp box a⟩

theorem test (same : c.b = H.ann) (w) {x} (hx : x ∈ c.Z) (a : K → Sky) :
    Paced H w f (fun _ => x) (nom ∘ a) := by
  obtain ⟨p,d,hp,rfl⟩ := h.valid.pose hx
  exact h.paced same w (.const p) d hp (fun _ _ => mem_box_self) a

end Still

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud
