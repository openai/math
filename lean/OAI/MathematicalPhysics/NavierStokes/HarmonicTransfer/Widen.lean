module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.DetunedLanePerturbation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Passage to wide lanes

* Widening the class of a nominal solver: just check transport invertible.
* Getting cap smallness from vertical speed limits. This preliminary
  estimate on data is used to control all directions of derivatives of
  material coordinates (via HJ), hence to check such invertibility.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

omit [Scale] in
theorem World.goal_wide [Challenge] {w : World} (h : w.width = .wide) :
    Challenge.goal = .wide := by
  cases e : Challenge.goal with
  | wide => rfl
  | narrow => rw [w.fits e] at h; cases h

namespace HamiltonJacobi

theorem VMacro.widen {v} (hv : VMacro .narrow v) {w} : VMacro w v :=
  ⟨hv.1.widen, hv.2.widen⟩

theorem PacketPerturbation.Nice.world [Challenge] {o : PacketPerturbation} {C} (h : o.Nice .narrow C) (i : World)
    (g : Challenge.goal = .wide → Onto .wide o.v) :
    o.Nice i.width C := by
  cases hi : i.width with
  | narrow => exact h
  | wide =>
    exact { h with
      Ym := h.Ym.widen
      km := h.km.widen
      δm := h.δm.widen
      onto := g (World.goal_wide hi) }

/-! ## Cap smallness -/

variable {f : Qpkt}

private theorem axes (hy : ‖pd ((0, 1), 0) f‖ ≤ ‖P‖ ^ 10)
    (hq : ‖pd (0, 1) f‖ ≤ ‖P‖ ^ 10) :
    CapSmall f (‖P‖⁻¹ ^ 10) := by
  rintro ⟨⟨⟨t, z⟩, y⟩, q⟩ hv ht hz
  have yb : ‖y‖ ≤ Real.exp (-1e26) := hv.1.2
  have qb : ‖q‖ ≤ Real.exp (-1e26) := hv.2
  change t = 0 at ht
  change z = 0 at hz
  subst t z
  have e : ((((0, 0), y), q) : StripPoint) = y • ((0, 1), 0) + q • (0, 1) := by simp
  rw [e, pd_add_dir, pd_smul_dir, pd_smul_dir]
  spend2 [yb, qb, hy, hq]

theorem rate_cap (hf : Qpkt.YRate f) (hq : pd (0, 1) f = 0)
    (hn : ‖f‖ ≤ ‖P‖ ^ 10) : CapSmall f (‖P‖⁻¹ ^ 10) := by
  refine axes ((Rate.norm_pd_le hf qyRateOK).trans (by rwa [one_mul])) ?_
  rw [hq, norm_zero]
  exact pow_nonneg (norm_nonneg _) _

theorem cap_velvet (h : BaseQ f) (hv : Velvet f)
    (hn : ‖f‖ ≤ ‖P‖ ^ 2) : CapSmall f (‖P‖⁻¹ ^ 10) :=
  axes ((Rate.norm_pd_le hv velvetOK).trans (by cost_le [hn]))
    ((Rate.norm_pd_le h.rq rate_q_B).trans (by cost_le [hn]))

/-! ## Supplementary observations -/

theorem Closed.mean_resid {k} (h : Closed k) (Y) :
    mean (resid Y k).2 = mean (dt k.2) := by
  rw [resid, h.curlAct, add_zero, Prod.snd_add, map_add, grad_snd, mean_da, add_zero, vt_snd]

theorem VSilent.angular {v u} (h : VSilent (v - u)) (hu : u.2 = 0) : Silent v.2 := by
  simpa only [Prod.snd_sub, hu, sub_zero] using h.2

theorem starts_at_zero (h : Silent f) (x) (hx : x ∈ qSlab.dom) (ht : Frame.t x ≤ Time.start) :
    ev x f = 0 :=
  Pack.ext fun i => h i x hx (early_start.mono ht)

theorem VGood.cont_diff {w v u} (h : VGood w (v - u)) (hf : RMacro w f) :
    Good w (cont v f - cont u f) := by
  rw [cont, cont, add_sub_add_comm, add_sub_add_left_eq_sub,
    ← ContinuousLinearMap.map_sub, ← ContinuousLinearMap.map_sub, ← mul_sub, ← mul_sub]
  exact (hf.mul_good h.1).dz.add (hf.mul_good h.2).da

theorem cont_sub (v m n) : cont v (m - n) = cont v m - cont v n := by
  rw [eq_sub_iff_add_eq, ← cont_add, sub_add_cancel]

theorem ev_relative {v : V} {p : TrigonometricField qSlab} {q : Qpkt} {c : ℝ}
    (inv : Pack.single 0 p * q = 1) (h : ‖q • v‖ ≤ c) (x) :
    ‖(ev x v.1, ev x v.2)‖ ≤ c * ‖p x‖ := by
  have key (u : Qpkt) (hu : ‖q * u‖ ≤ c) : ‖ev x u‖ ≤ c * ‖p x‖ := by
    rw [← one_mul u, ← inv, mul_assoc, RingHom.map_mul, ev_single, mul_comm c]
    exact norm_mul_le_of_le (Pack.norm_single ..).le ((norm_ev_le ..).trans hu)
  exact max_le (key _ ((norm_fst_le (q • v)).trans h))
    (key _ ((norm_snd_le (q • v)).trans h))

end HamiltonJacobi

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
