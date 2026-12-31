module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Ultra API for wing estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open AP Set
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {w : Wing} {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ} {k : ℕ}

theorem critCost_iff {H : Hy (Bool → Crit)} :
    Estimate.O α (critCost d k H) ↔
    ∀ p : Hy Pt, Ev p.Work → Ev p.Regular → Twin d k α H p := by
  simp only [critCost, Estimate.o_all, Estimate.o_jet, ev_and, and_imp, mul_one]

theorem seedCost_iff {seeds : Hy (Bool → Seed)} :
    Estimate.O α (seedCost w A a d k seeds) ↔
    Estimate.O α (critCost d k (fun i => (seeds i).crit)) ∧
    (∀ p : Hy Pt, Ev (w.domain A p) → Ev p.Regular → Ev (p.x = w.base) →
      Twin d k (α * σ p.t ^ (w.h+1))
        (fun i y => connErr a ((seeds i).foot w) (p.freeze y)) p ∧
      Twin d k (α * σ p.t ^ (w.κ+1))
        (fun i y => Entropy.control w
          (weylErr a (seeds i).crit ((seeds i).foot w) (p.freeze y))) p) ∧
    (∀ p : Hy Pt, w = .past → Ev (w.band A p) → Ev p.Regular →
      Twin d k (α * σ p.t ^ w.h)
        (fun i y => connErr a (seeds i).collar (p.zoom y)) p ∧
      Twin d k (α * σ p.t ^ w.κ)
        (fun i y => weylErr a (seeds i).crit (seeds i).collar (p.zoom y)) p) := by
  simp only [seedCost, Estimate.o_both, Estimate.o_all, Estimate.o_jet,
    ev_and, and_imp, ev_const]

theorem interiorCost_iff {P : Hy (Pt → Prop)} {H : Hy (Bool → Crit)} {s : Hy (Bool → Raw)} :
    Estimate.O α (interiorCost w P a d k H s) ↔
    ∀ p : Hy Pt, Ev (P p) → Ev p.Regular → Ev (0 < p.x) →
      Twin d k (α * σ p.t ^ w.h)
        (fun i y => connErr a (s i) (p.zoom y)) p ∧
      Twin d k (α * (σ p.t ^ w.κ * p.x ^ w.maxVPower))
        (fun i y => weylErr a (H i) (s i) (p.zoom y)) p := by
  simp only [interiorCost, Estimate.o_all, Estimate.o_both, Estimate.o_jet, ev_and, and_imp]

open scoped ContDiff Topology
open Filter

theorem contDiffAt_cyl {s : Raw} {p : Pt} {n : ℕ∞ω} (hs : ContDiffAt ℝ n s p.ap) :
    ContDiffAt ℝ n (cyl s) p :=
  (State.contDiffAt_zoom (p := (Real.exp p.t,s p.ap)) (Real.exp_pos _).ne').comp p
    (f := fun q => (Real.exp q.t,s q.ap))
    (contDiffAt_fst.fst.exp.prodMk (hs.comp p (contDiffAt_ap p)))

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem zoom_self (p : Pt) : p.zoom p = p := by
  rw [Pt.zoom, add_sub_cancel_right, mul_one]

theorem contDiff_zoom : ContDiff ℝ ∞ (Function.uncurry Pt.zoom) :=
  (contDiff_snd.fst.fst.prodMk (contDiff_fst.fst.snd.mul
    ((contDiff_const.add contDiff_snd.fst.snd).sub contDiff_fst.fst.snd))).prodMk
    contDiff_snd.snd

theorem small_zoom {p : Hy Pt} {z : Pt} (hn : Near (𝓝 z) p)
    {f : Hy (Bool → Pt → E)} (h : Twin d k α f p) :
    Twin d k α (fun i y => f i (p.zoom y)) p :=
  AuxJet.precomp h (.of_forall (zoom_self _)) (AuxJet.centered
    (AuxJet.near_param hn hn (contDiffAt_infty.mp contDiff_zoom.contDiffAt k)))

/-- Lift a jet estimate on the regular annulus using radial invariance. -/
theorem spread {f : Hy (Bool → E × Q → F)} {p : Hy (E × Q)} {p₀ : E × Q}
    (hp : p₀.2 ≠ 0) (hn : Near (𝓝 p₀) p)
    (jet : ∀ (q : Hy Q) (q₀ : Q), q₀ ≠ 0 → Near (𝓝 q₀) q →
       Ev (‖q‖ ∈ Icc (1/2:ℝ) 2) → Ev (q ≠ 0) → Twin d k α f (p.1,q))
    (scale : Ev (∀ i (z : E × Q), z.2 ≠ 0 → ∀ r : ℝ, 0 < r →
      f i (z.1,(r:ℂ) • z.2) = f i z)) :
    Twin d k α f p := by
  let r := ‖p₀.2‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hp)
  have e : ‖(r:ℂ) • p₀.2‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have hq := (Near.const (r:ℂ)).smul hn.snd
  have hu := norm_pos_iff.mp (e.symm ▸ zero_lt_one)
  have h := jet _ _ hu hq (hq.norm.mem (Icc_mem_nhds (by rw [e]; norm_num) (by rw [e]; norm_num)))
    (hq.ev (eventually_ne_nhds hu))
  have cd : ContDiffAt ℝ k (fun z : E × Q => (z.1,(r:ℂ) • z.2)) p₀ :=
    contDiffAt_fst.prodMk (contDiffAt_snd.const_smul _)
  refine (AuxJet.precomp (g := fun z : E × Q => (z.1,(r:ℂ) • z.2)) h (.of_forall rfl)
     (AuxJet.centered (.of_near cd hn))).congr fun i => ?_
  filter_upwards [scale, hn.snd.ev (eventually_ne_nhds hp)] with _ h hp
  filter_upwards [continuousAt_snd.eventually_ne hp] with z hz
  exact (h i z hz r hr).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
