module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.BridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFineAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Short

-- internal

/-!
# Fine paths for the bridge
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false

open scoped Dominance

open Fourth.Ultra

-- begin internal

section

variable {ι : Type} [Fintype ι]

variable {k : ℝ} {s : Setup ι} {g : X 4 → Mat 4} {D : Set (X 4)}

def residual (s : Setup ι) (g : X 4 → Mat 4) (x : Scan.Node) :=
  rel x (speed s x - (1, Ray.rhs g 0 x.t x.z))

/-- Action budget per unit time: scanner cost of following an approximate
ray, plus jump amortized over the preceding step (length ≥1/k). -/
def fee (k : ℝ) := 10 * k^(-19 : ℝ) + 100 * k^(-20 : ℝ) * k

lemma follow (large : 1 < k) (tr : Calm s)
    (hg : ∀ p ∈ D, TemporalAt 1 g p)
    (zone : ∀ p, Buffer k s p → p ∈ D)
    (close : ∀ x, Legal k s x → ‖residual s g x‖ ≤ k ^ (-19 : ℝ))
    (small : k^(-20 : ℝ) ≤ 0.01)
    {x y : Scan.Node} (hx : Legal k s x) (h : Reach k s true x y) :
    Scan.Fine g D ((y.t - x.t) * fee k) x y := by
  have k₀ := zero_lt_one.trans large
  have mem (z) (hz : Legal k s z) : z.pt ∈ D :=
    zone _ ⟨z, hz, (dist_self _).trans_le (by positivity)⟩
  have step (a b : Scan.Node) (hop : Hop k s true a b) :
      Scan.Fine g D ((b.t - a.t) * fee k) a b := by
    let z := curve s a.t a.z
    have le := hop.flight.le large
    have fq := hop.flight.start.1
    have ok r hr : Legal k s (z r) := hop.flight.through r hr
    let c := z b.t
    have path : Scan.Fine g D ((b.t-a.t)*(10*k^(-19 : ℝ))) a c := by
      refine ⟨a.t, b.t, z, Scan.finePath_of_approx le (fun r hr => (ok r hr).1)
        (fun r hr => mem _ (ok r hr)) (fun r hr => hg _ (mem _ (ok r hr))) ?_,
        Prod.ext rfl (flow_self ..), rfl⟩
      intro r hr
      have err := close _ (ok r hr)
      rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at err
      refine ⟨_, (tr.diff a.t a.z r fq).hasDerivWithinAt, err.1, err.2.1, ?_⟩
      let v := (speed s (z r)).p - (Ray.rhs g 0 (z r).t (z r).z).2
      have fr : 0 < (z r).freq := (ok r hr).1
      have hv : ‖(z r).freq⁻¹ • v‖ ≤ _ := err.2.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr fr),
        ← div_eq_inv_mul] at hv
      exact (div_le_iff₀ fr).mp hv
    have gc : c.gap b ≤ k ^ (-20 : ℝ) :=
      (atGap c.z b.z b.t).trans_le hop.near
    have hc := ok b.t ⟨le, le_rfl⟩
    have seg : segment ℝ c.pt b.pt ⊆ D := by
      let B := Metric.closedBall c.pt (k ^ (-2 : ℝ))
      have bc : c.pt ∈ B := Metric.mem_closedBall_self (by positivity)
      have bb : b.pt ∈ B := by
        have d : dist c.pt b.pt ≤ c.gap b := le_max_left _ _
        exact (dist_comm ..).trans_le <| (d.trans gc).trans
          (Real.rpow_le_rpow_of_exponent_le large.le (by norm_num))
      exact fun p hp => zone p ⟨c, hc, (convex_closedBall ..).segment_subset bc bb hp⟩
    have jump := Scan.Fine.jump hc.1 hop.finish.1 hg seg (gc.trans small)
    refine (path.trans jump).mono ?_
    rw [fee, mul_add]
    refine add_le_add_right ?_ _
    calc
      _ ≤ 100 * k^(-20 : ℝ) := mul_le_mul_of_nonneg_left gc (by norm_num)
      _ ≤ (100 * k^(-20 : ℝ)) * ((b.t-a.t) * k) :=
        le_mul_of_one_le_right (by positivity) ((div_le_iff₀ k₀).mp hop.flight.len.1)
      _ = _ := by ring
  induction h with
  | refl =>
    rw [sub_self, zero_mul]
    exact Scan.Fine.refl hx.1 (mem _ hx)
  | tail _ hop ih =>
    exact (ih.trans (step _ _ hop)).mono (le_of_eq (by ring))

end

-- end internal

/-- Tile paths give scanner paths on the indicated zone
when the ray velocities agree closely enough there. -/
public theorem Leads.fine {ι : Type} [Fintype ι]
    {k : Scale} {s : ℋ (Setup ι)} {x y : ℋ Scan.Node}
    {g : ℋ (X 4 → Mat 4)} {D : ℋ (Set (X 4))}
    (h : Leads k s x y) (hs : Mild k light s)
    (hg : Ev (∀ p ∈ D, TemporalAt 1 g p))
    (zone : Ev (∀ p, Buffer k.val s p → p ∈ D))
    (close : ∀ z : ℋ Scan.Node, Ev (Legal k.val s z) →
      k.Bd (-20) (rz z.freq⁻¹ (speed s z - (1, Ray.rhs g 0 z.t z.z)))) :
    Ev (Scan.Fine g D (k.val ^ (-10 : ℝ)) x y) := /-impl-/ by
  obtain ⟨W, len⟩ := h.dur
  have u : Ev (W * Real.log k.val * fee k.val ≤ k.val ^ (-10 : ℝ)) := by
    unfold fee; dominance only [k.log_mag]
  have sm : Ev (k.val ^ (-20 : ℝ) ≤ 0.01) := by
    dominance only [show (0 : ℝ) < 0.01 by norm_num]
  have cl : Ev (∀ z, Legal k.val s z → ‖residual s g z‖ ≤ k.val ^ (-19 : ℝ)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun z hz => close z hz _ (by norm_num)
  evt [(backdrop (mild hs)).reg, hg, zone, len, u, sm, cl, h.left, h.reach]
    with tr hg zone len u sm cl hx r
  have := k.pos
  exact (follow k.one_lt tr hg zone cl sm hx r).mono
    ((mul_le_mul_of_nonneg_right len (show 0 ≤ fee k.val by unfold fee; positivity)).trans u)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
