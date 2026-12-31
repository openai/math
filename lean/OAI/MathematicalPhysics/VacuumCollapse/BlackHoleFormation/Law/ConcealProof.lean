module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Conceal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Report.ExactReport
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.InversionProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Hearth

/-!
# Concealment law on a team of experiments

Each segment uses one fixed address for both measurements. Calibration
gives the transmission threshold in the chamber at this address, so that
the records can be compared to the *same* sequence of costs. Variation
of the address across the disk lets us use the stochastic law for the costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

section
namespace Law
open SmoothBranching
open Physical Set Filter
open scoped Topology

open Pulse.Old in
/-- Remeasure gate addresses at the fold via generator transport. -/
lemma address_comp {D z} (h : Address D z) {a} (ha : SphereIso a)
    (cd : ∀ ⦃n⦄, rad n = 1 → ContDiffAt ℝ 1 a n) :
    Address D (a ∘ z) := by
  obtain ⟨C, hC, b⟩ := ha.bounds
  refine ⟨h.isOpen, h.nonempty, fun y hy => ha.bij.mapsTo (h.rad y hy), ?_, ?_, ?_⟩
  · intro y hy
    rw [← map_map, h.nhds y hy]
    have h0 := h.rad y hy
    ext S
    rw [mem_map, Metric.mem_nhdsWithin_iff, Metric.mem_nhdsWithin_iff]
    constructor <;> rintro ⟨ε, hε, hb⟩ <;> refine ⟨ε / C, div_pos hε hC, ?_⟩
    · rintro m ⟨hm, hm'⟩
      obtain ⟨n, hn, rfl⟩ := ha.bij.surjOn hm'
      exact hb ⟨(b hn h0).2.trans_lt ((lt_div_iff₀' hC).mp hm), hn⟩
    · rintro m ⟨hm, hs⟩
      exact hb ⟨(b hs h0).1.trans_lt ((lt_div_iff₀' hC).mp hm), ha.bij.mapsTo hs⟩
  · obtain ⟨K, hK, hk⟩ := h.bounds
    refine ⟨C * K, mul_pos hC hK, ?_⟩
    intro x hx y hy
    obtain ⟨u, v⟩ := hk x hx y hy
    obtain ⟨g, i⟩ := b (h.rad x hx) (h.rad y hy)
    constructor
    · rw [mul_assoc]
      exact g.trans (mul_le_mul_of_nonneg_left u hC.le)
    · rw [mul_comm C K, mul_assoc]
      exact v.trans (mul_le_mul_of_nonneg_left i hK.le)
  · exact fun y hy => (cd (h.rad y hy)).comp y (h.cd y hy)

public theorem conceal [Report.API] [Pulse.Old.AddressAPI] [WienerAPI] : ConcealAPI := by
  obtain ⟨U, hU, rv⟩ := Report.API.result
  refine ⟨U, hU, ?_⟩
  intro t ok on
  have feat := rv t ok on
  constructor
  swap
  · rintro ⟨b, y⟩ ⟨hb, hy⟩ (hs : t.plan.C y < b)
    rw [← add_sub_cancel (t.plan.C y) b]
    exact (feat y hy).2 _ ⟨sub_pos.mpr hs, sub_lt_sub_right hb.2 _⟩
  have h := ok.success
  let a := 4 * (t.w.ρ * t.a.c.T)
  let γ := 4 * t.w.ρ / t.a.c.decay
  have ha : 0 < a := mul_pos (by norm_num) (mul_pos h.ρ_pos h.market.pos)
  have hγ : 0 < γ := zero_lt_two.trans h.fast
  have reg y hy := (feat y hy).1.regular
  unfold Payoff.parameters
  rw [← h.T, ← h.decay]
  let p : Parameters := ⟨γ, a / t.w.drift, (a / t.w.drift) * (t.w.τ / √t.w.drift),
    t.w.P.reciprocal a⟩
  -- The same proof on both slices: transfer the address variation to
  -- the folded address and apply the scalar inversion.
  have slice (D D₀ : Set Plane) (i : Plane → V 3) (op : IsOpen D) (ne : D.Nonempty)
      (inc : MapsTo i D t.disk) (smooth : ContDiffOn ℝ 1 i D) (sub : D ⊆ D₀)
      (addr : Optics.Steering D₀ (t.plan.address t.run ∘ i)) :
      Slice p a t.line D i := by
    have ap : Address D (t.plan.address t.run ∘ i) := by
      obtain ⟨M, hp, ctl⟩ := addr.bounds
      exact {
        isOpen := op
        nonempty := ne
        rad y hy := addr.unit y (sub hy)
        nhds y hy := addr.openMap y (sub hy)
        bounds := ⟨M, hp, fun _ hx _ hy => ctl _ (sub hx) _ (sub hy)⟩
        cd y hy := (ok.scenario.address_cd _ (inc hy)).comp y
          (smooth.contDiffAt (op.mem_nhds hy))
      }
    obtain ⟨_, _, cert⟩ := ok.cert
    have fold : Address D (fun y => (t.line (i y)).z) := address_comp ap
      (ok.hearth.addr_iso cert.toClean) (fun _ => ok.hearth.addr_cd cert.toClean)
    have price := h.cost fold (fun _ hy => ok.cloak _ (inc hy))
    exact ⟨fold, inversion hγ ha h.τ_pos op ne price
      (fun _ hy => (reg _ (inc hy)).steps)
      (fun _ hy => (reg _ (inc hy)).peak)⟩

  refine ⟨t.line, a, {
    supercritical := h.fast
    common := ⟨t.a.c, t.w.ρ, t.beacon, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    period := fun _ _ => ⟨rfl, rfl⟩
    experiment := fun _ _ => rfl
    features := fun y hy => (feat y hy).1
    segment := fun y hy => (reg y hy).peak.segment (reg y hy).steps ha hγ
    horizontal := fun D op ne inc =>
      slice D _ _ op ne inc
        (((txCLE 2).contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn)
        (fun _ hy => inc hy) ok.scenario.steering.horizontal
    level := ?_
  }⟩
  obtain ⟨r, hr, g, g₀, cd, gp, steer⟩ := ok.scenario.steering.level
  exact ⟨r, hr, g, cd, g₀, fun y hy => (gp y hy).1, fun y hy => (gp y hy).2,
    slice _ _ _ Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
      (fun y hy => (gp y hy).1)
      ((txCLE 2).contDiff.comp_contDiffOn (cd.prodMk contDiffOn_id))
      Subset.rfl steer⟩

end Law
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Law.conceal
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
