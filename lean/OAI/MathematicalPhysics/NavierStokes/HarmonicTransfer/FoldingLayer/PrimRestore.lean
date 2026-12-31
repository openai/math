module

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Orbit
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Coarse
import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DeckChart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimStatement
public import OAI.Analysis.AsymptoticField.ConormalBounds.Flow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Soft


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Second primitive estimate through folding (Paper II A5)
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol
open Function IsUltrametricDist
open Route (src dst)

variable {r : Route} {P i : 𝓡} {σ : ℝ}

namespace Tube

variable {t : Tube r P}

namespace Good
variable (ht : t.Good)

include ht

theorem coarse (hi : i ∈ r.nodes) {f A} (hf : t.Layer i f A) :
    Coarse ‖r.rate P r.N‖⁻¹ f A := by
  have cmp : ‖r.rate P i‖ ≤ ‖r.rate P r.N‖ := by
    rw [(ht.route.node hi).norm_rate, (ht.route.node ht.route.N_node).norm_rate]
    exact mul_le_mul_of_nonneg_right (ht.route.norm_q_le hi) (norm_nonneg _)
  have pos := norm_pos_iff.mpr (ht.frame hi).ne
  exact ⟨inv_pos.mpr (pos.trans_le cmp), hf.reg, hf.per,
    fun _ => (hf.cjet (ht.frame hi) _).mono_set
      (fun _ h => le_trans h (inv_anti₀ pos cmp))⟩

theorem joint {f} (hf : ∀ j ∈ r.nodes, ∃ A, t.Layer j (f j) A)
    (nf : NearlyInternalOn (uncurry f) (r.nodes ×ˢ univ)) :
    Joint r.nodes f := by
  refine Suspension.joint
    (inv_pos.mpr (norm_pos_iff.mpr (ht.frame ht.route.N_node).ne)) nf ?_
  intro i hi x v hv
  obtain ⟨A, h⟩ := hf i hi
  exact (BDisc.of_cjet_line isOpen_univ h.reg
    (fun _ _ => (ht.coarse hi h).jet _) hv (fun _ _ => trivial)).disc

theorem joint_leaf : Joint r.nodes (fun j => leaf (t.b j)) :=
  (ht.joint (fun _ hi => ⟨_, (ht.frame hi).con⟩) ht.b_ni).leaf

/-- Discrete transport estimate, after normalization by q². -/
theorem improve {f : 𝓡 → Lab → 𝓡} (nf : NearlyInternalOn (uncurry f) (r.nodes ×ˢ univ))
    (init : ∀ x, ‖f 0 x‖ ≤ 1)
    (step : ∀ j ∈ r.steps, ∃ a : 𝓡, |a| ≤ 1 ∧ ∀ x,
      ‖r.B j ^ 2 * f (j + 1) (r.fwd j x) - a * f j x‖ ≤ ‖r.q j‖⁻¹ ^ 2)
    (hi : i ∈ r.nodes) (x) : ‖f i x‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
  let y j := t.pull j i x
  have ny : NearlyInternalOn y r.nodes :=
    ht.pull_ni.comp ((NearlyInternalOn.id.prod (NearlyInternalOn.const i)).prod
      (NearlyInternalOn.const x))
      fun _ h => ⟨⟨h, hi⟩, trivial⟩
  let g j := r.q j ^ 2 * f j (y j)
  have ng : NearlyInternalOn g r.nodes :=
    (ht.route.q_ni.pow 2).mul (nf.comp (NearlyInternalOn.id.prod ny) (fun _ h => ⟨h, trivial⟩))
  have bound : ‖g i‖ ≤ 1 := by
    refine ht.route.dspan.propagate ng ht.route.zero_node hi hi.2.1
      (by simpa [g, ht.route.q_zero] using init _) ?_
    intro j hj _
    obtain ⟨a, ha, hx⟩ := step j hj
    refine ⟨g (j + 1) - a * g j, ?_, ?_⟩
    · have yt : y (j + 1) = r.fwd j (y j) := by
        rw [← ht.pull_succ hj]
        exact (ht.comp (dst hj) (src hj) hi x).symm
      dsimp only [g]
      rw [yt, ht.route.link hj, mul_pow, mul_assoc, mul_left_comm a, ← mul_sub, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hx _) (sq_nonneg _)).trans ?_
      rw [← mul_pow, mul_inv_cancel₀ (ht.route.node (src hj)).norm_q_pos.ne', one_pow]
    · rw [sub_sub_cancel, cmag_real, cmag_real, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha
  dsimp only [g, y] at bound
  rw [ht.self hi, norm_mul, norm_pow] at bound
  rwa [inv_pow, ← one_div, le_div_iff₀' (pow_pos (ht.route.node hi).norm_q_pos _)]

end Good

namespace Evolves

variable {s : 𝓡 → Sample} (h : t.Evolves σ s) (ht : t.Good)

include h ht

theorem joint_alpha : Joint r.nodes (fun j => (s j).alpha) :=
  ht.joint (fun _ hi => ⟨_, (h.profile hi).alpha⟩) h.alpha_ni

theorem joint_eta : Joint r.nodes (fun j => (s j).eta) :=
  ht.joint (fun _ hi => ⟨_, (h.profile hi).eta⟩) h.eta_ni

/-- Tangential derivative improved by another expansion factor. -/
theorem leaf_alpha (hi : i ∈ r.nodes) (x) :
    ‖cv (leaf (t.b i)) (s i).alpha x‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
  refine ht.improve ((h.joint_alpha ht).cv ht.joint_leaf).ni ?_ ?_ hi x
  · intro y
    simpa [ht.route.q_zero] using ((h.profile ht.route.zero_node).alpha.cv
      (ht.frame ht.route.zero_node) leaf_mem).le y
  intro j hj
  have ha := (h.profile (src hj)).alpha
  have hp := (h.profile (dst hj)).alpha
  have frame := ht.frame (src hj)
  have hp' := ht.con_fwd hj hp
  have lifted := hp'.const_mul (r.B j)
  have bd := ((lifted.sub ha).interp frame (h.alpha_change hj)).cv frame leaf_mem
  refine ⟨1, by simp, fun y => ?_⟩
  have z := bd.le y
  rw [cv_sub _ lifted.reg ha.reg, cv_const_mul,
    cv_after hp.reg (ht.route.step hj).regular_fwd (ht.push hj y), smul_eq_mul, ← mul_assoc] at z
  rwa [sq, one_mul]

/-- In a branch hole, use oddness and tangential bound. -/
theorem low_alpha (hi : i ∈ r.nodes) {x} (hx : r.level i x < 1) :
    ‖(s i).alpha x‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
  have node := ht.route.node hi
  have eq y : 1 ≤ r.level i y ↔ r.clear i 1 (foot y) :=
    node.score_iff (by norm_num)
  have hh := mt (eq x).mpr hx.not_ge
  unfold Route.clear at hh
  push Not at hh
  obtain ⟨p, hp, hx'⟩ := hh
  let c := loc p (x 1)
  let d := loc (foot x - p) 0
  have endpt : c + d = x := by simp [c, d, ← loc_add]
  have small : ‖d‖ ≤ 1 := by
    rw [norm_loc, norm_zero, ← norm_rad]
    refine max_le ?_ zero_le_one
    rw [one_mul] at hx'
    have a : r.eps i p ≤ r.eo i := by unfold Route.eps; split; exact le_rfl; exact node.eo_lb
    rw [← norm_one (α := 𝓡)]
    exact norm_mono (rad_nonneg _) (hx'.le.trans (a.trans (node.eo_ub.trans (by norm_num))))
  have stage := h.profile hi
  have per : Period (c - blink c) :=
    ⟨by simpa [Center, c] using hp, by simp [c]⟩
  have zero : (s i).alpha c = 0 :=
    neg_eq_self.mp ((stage.odd_alpha c).symm.trans (stage.alpha.per.sub per).symm)
  have cost y (hy : r.level i y < 1) :
      ‖cv (fun _ => d) (s i).alpha y‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
    have z : fderiv 𝓡 (s i).alpha y (asymptoticUnitVec 2) = 0 :=
      stage.supp_alpha (hy.trans (by norm_num))
    rw [cv, ← leaf_split (t.b i) y d, show d 1 = 0 from rfl, zero_smul, add_zero,
      map_add, map_smul, map_smul, z, smul_zero, add_zero, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm d 0).trans small)).trans
      (h.leaf_alpha ht hi y)
  have bd z (hz : z ∈ Icc (0 : 𝓡) 1) : r.level i (c + z • d) < 1 := by
    apply lt_of_not_ge
    rw [eq]
    intro hit
    have a := hit p hp
    rw [map_add, map_smul, foot_loc, foot_loc, add_sub_cancel_left, rad_smul, abs_of_nonneg hz.1] at a
    exact hx'.not_ge (a.trans (mul_le_of_le_one_left (rad_nonneg _) hz.2))
  rw [← endpt, ← sub_zero ((s i).alpha _), ← zero]
  apply stage.alpha.reg.ni.segment_le stage.alpha.reg.diff (fun _ _ => trivial)
  intro z hz
  simpa [dirDerivWithin_cv] using cost _ (bd z hz)

end Evolves
end Tube

namespace Sample

def rho (s : Sample) (x : Lab) : 𝓡 := (1 + vv s.eta x) * s.alpha x

/-- The second primitive (before restoring). -/
def beta (s : Sample) := prim s.rho

end Sample

namespace Tube.Evolves
variable {t : Tube r P} {s : 𝓡 → Sample} (h : t.Evolves σ s) (ht : t.Good) (hσ : σ < 1)

include h hσ

theorem factor (hi : i ∈ r.nodes) : t.Layer i (fun x => 1 + vv (s i).eta x) 1 :=
  (Con.const norm_one.le).add_same ((h.profile hi).eta_v.mono hσ.le)

theorem rho (hi : i ∈ r.nodes) : t.Layer i (s i).rho ‖r.q i‖⁻¹ :=
  ((h.factor hσ hi).mul (h.profile hi).alpha).mono (one_mul _).le

theorem rho_change (hi : i ∈ r.steps) (x) :
    ‖r.B i * (s (i + 1)).rho (r.fwd i x) - (s i).rho x‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
  let y := r.fwd i x
  have eq : r.B i * (s (i + 1)).rho y - (s i).rho x =
      (1 + vv (s (i + 1)).eta y) * (r.B i * (s (i + 1)).alpha y - (s i).alpha x) +
      (vv (s (i + 1)).eta y - vv (s i).eta x) * (s i).alpha x := by
    unfold Sample.rho
    ring
  rw [eq]
  refine um_add ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((h.factor hσ (dst hi)).le y)).trans
      (h.alpha_change hi x)
  · rw [norm_mul, sq]
    exact mul_le_mul (h.eta_change hi x) ((h.profile (src hi)).alpha.le x)
      (norm_nonneg _) (by positivity)

include ht

theorem density_balance (hi : i ∈ r.steps) (x) :
    ‖r.jacLab i x * (r.B i * (s (i + 1)).rho (r.fwd i x)) - r.c i * (s i).rho x‖ ≤
      ‖r.q i‖⁻¹ ^ 2 := by
  have leg := ht.route.step hi
  rw [← sub_add_sub_cancel _ (r.jacLab i x * (s i).rho x), ← mul_sub, ← sub_mul]
  refine um_add ?_ ?_
  · rw [norm_mul, leg.norm_jac, one_mul]
    exact h.rho_change hσ hi x
  · rcases lt_or_ge (r.level i x) 1 with hx | hx
    · rw [norm_mul, Sample.rho, norm_mul]
      refine le_trans (mul_le_of_le_one_left (by positivity)
        (um_sub (leg.norm_jac _).le leg.norm_c.le)) ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) ((h.factor hσ (src hi)).le x)).trans
        (h.low_alpha ht (src hi) hx)
    · rw [leg.jac_clear (ht.route.node (src hi)) hx, sub_self, zero_mul, norm_zero]
      positivity

theorem beta_ni :
    NearlyInternalOn (fun p => (s p.1).beta p.2) (r.nodes ×ˢ univ) := by
  have jc : Joint r.nodes (fun _ _ => (asymptoticUnitVec 2 : Lab)) := RegularOn.const _
  have ni : Joint r.nodes (fun j => (s j).rho) :=
    ((RegularOn.const 1).add ((h.joint_eta ht).cv jc)).mul (h.joint_alpha ht)
  exact prim_ni (fun _ hi =>
    ht.coarse hi ((h.rho hσ hi).mono (ht.route.node hi).norm_q_inv_le)) ni.ni

theorem beta_spec (hi : i ∈ r.nodes) : IsPrim (s i).rho (s i).beta :=
  Coarse.spec (ht.coarse hi (h.rho hσ hi))

theorem vv_beta (hi : i ∈ r.nodes) : vv (s i).beta = (s i).rho := by
  refine (h.beta_spec ht hσ hi).vv_odd (h.rho hσ hi).reg.ni (h.rho hσ hi).per ?_
  intro x
  have p := h.profile hi
  rw [Sample.rho, Sample.rho, vv_of_odd p.eta.reg p.odd_eta, p.odd_alpha, mul_neg]

theorem coarse_beta (hi : i ∈ r.nodes) : t.Layer i (s i).beta ‖r.q i‖⁻¹ :=
  Con.prim (ht.frame hi) (h.rho hσ hi)

/-- The second-primitive increment has tiny vertical derivative, so it is
small modulo meridian constants. -/
theorem error_osc (hi : i ∈ r.steps) {x y} (eq : x 1 = y 1) :
    let g z := r.B i ^ 2 * (s (i + 1)).beta (r.fwd i z) - r.c i * (s i).beta z
    ‖g x - g y‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
  intro g
  have frame := ht.frame (src hi)
  have h₁ := h.coarse_beta ht hσ (src hi)
  have h₂ := h.coarse_beta ht hσ (dst hi)
  have h₃ := ht.con_fwd hi h₂
  have hg := (h₃.const_mul (r.B i ^ 2)).sub (h₁.const_mul (r.c i))
  have hd z : ‖vv g z‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
    have leg := ht.route.step hi
    have m (j b f : 𝓡) (hb : b ≠ 0) :
        b ^ 2 * (j / b * f) = j * (b * f) := by field_simp
    unfold g
    rw [vv_sub ((RegularOn.const _).mul h₃.reg) ((RegularOn.const _).mul h₁.reg),
      vv_const_mul, vv_const_mul, leg.vv_comp h₂.reg,
      h.vv_beta ht hσ (src hi), h.vv_beta ht hσ (dst hi), m _ _ _ leg.B_pos.ne']
    exact h.density_balance ht hσ hi z

  have hp := Con.prim frame ((hg.vv frame).interp frame hd)
  rw [prim_vv hg.reg hg.per] at hp
  have hb z : ‖g z - av g (z 1)‖ ≤ ‖r.q i‖⁻¹ ^ 2 := hp.le z
  have e := um_sub (hb x) (hb y)
  rwa [eq, sub_sub_sub_cancel_right] at e

theorem centered (hi : i ∈ r.nodes) (x) :
    ‖(s i).beta x - (s i).beta (loc 0 (x 1))‖ ≤ ‖r.q i‖⁻¹ ^ 2 := by
  let g j y := (s j).beta y - (s j).beta (loc 0 (y 1))
  refine ht.improve (f := g) ?_ ?_ ?_ hi x
  · have n := h.beta_ni ht hσ
    exact n.sub (n.comp (NearlyInternalOn.id.fst.prod
      (niOn_loc (.const _) (NearlyInternalOn.id.snd.apply 1))) (fun _ p => ⟨p.1, trivial⟩))
  · have bd y : ‖(s 0).beta y‖ ≤ 1 :=
      ((h.coarse_beta ht hσ ht.route.zero_node).le y).trans
        (ht.route.node ht.route.zero_node).norm_q_inv_le
    exact fun _ => um_sub (bd _) (bd _)
  · intro j hj
    have leg := ht.route.step hj
    refine ⟨r.c j, (abs_of_pos leg.c_pos).trans_le leg.c_bounds.2, fun y => ?_⟩
    have center : r.fwd j (loc 0 (y 1)) = loc 0 (r.fwd j y 1) := by simp [Route.fwd, leg.origin]
    unfold g
    rw [mul_sub, mul_sub, ← center, sub_sub_sub_comm]
    exact h.error_osc ht hσ hj rfl

/-- Key gain: the second primitive is down by q², not just q. -/
theorem beta (hi : i ∈ r.nodes) :
    t.Layer i (s i).beta (‖r.q i‖⁻¹ ^ 2) := by
  refine (h.coarse_beta ht hσ hi).interp (ht.frame hi) (fun x => ?_)
  have spec := h.beta_spec ht hσ hi
  let a θ := (s i).beta (loc 0 θ)
  have n : NearlyInternal (fun y : Lab => a (y 1)) :=
    spec.reg.ni.after (niOn_loc (.const _) (NearlyInternalOn.id.apply 1))
  have m := norm_av (spec.reg.ni.sub n) (h.centered ht hσ hi) (x 1)
  rw [av_sub, spec.av_zero, Pi.zero_apply, av_basic a] at m
  simpa [a] using um_sub (h.centered ht hσ hi x) m

end Tube.Evolves
end HarmonicTransfer.FoldingLayer

/-!
## Undoing registration (Paper II A5)
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol Topology
open Filter Metric

variable {b : Lab → 𝓡} {K : 𝓡} {A : ℝ}

/-! ### Small shifts -/

section Shift
variable {f : Lab → 𝓡}

theorem Frame.pos (hb : Frame b K) : 0 < ‖K‖⁻¹ :=
  inv_pos.mpr (norm_pos_iff.mpr hb.ne)

theorem Con.rig (hf : Con b K f A) (hb : Frame b K) {x} : RigOn f (ball x ‖K‖⁻¹) :=
  rigOn_ball_of_cjet hb.pos hf.reg.onSet fun _ _ => hf.cjet hb _

theorem disc_translate (hb : Frame b K) (hf : Con b K f A) {w}
    (hw : w ∈ alf b K) (x) {d : Lab} (hd : ‖d‖ < ‖K‖⁻¹) :
    Disc fun z => f (coFlow w z x + d) := by
  have hr := (norm_nonneg _).trans_lt hd
  obtain ⟨t, v, rfl, he, hv⟩ := NormSurj.normalize 𝓡 hr d
  have ht : ‖t‖ < 1 := he.trans_lt ((div_lt_one hr).mpr hd)
  have each (n : ℕ) : Con b K (cds univ (List.replicate n v) f) A := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [List.replicate_succ, cds_cons, dirDerivWithin_cv]
      exact con_const_cv_small hb ih hv
  apply Disc.of_tendsto (l := atTop) (fun n => Disc.sum (Finset.range n) fun k _ =>
    (Disc.const (t ^ k / k.factorial)).smul ((each k).disc hb hw x))
  exact fun _ _ => hf.reg.tendsto_taylor_open isOpen_univ ht
    (fun _ _ => trivial) (fun _ _ n => (each n).le _)

/-- Frame stability under displacements up to the finest rate. -/
theorem Con.shift (hf : Con b K f A) (hb : Frame b K)
    {d : Lab → Lab} (hd : Con b K d ‖K‖⁻¹) :
    Con b K (fun x => f (x + d x)) A := by
  refine con_of_disc hb (hf.reg.after (.add .id hd.reg)) ?_ (fun _ => hf.le _) ?_
  · intro x k hk
    dsimp
    rw [hd.per x _ hk, add_right_comm, hf.per _ _ hk]
  intro w hw x
  let y := x + d x
  -- Analytic correction around the flow started at the shifted point y.
  -- Thus by Schwarz the correction is strictly inside the fine scale.
  let p z := coFlow w z x + d (coFlow w z x) - coFlow w z y
  have hp : Disc p :=
    ((hb.wdisc hw x).disc.add (hd.disc hb hw x)).sub (hb.wdisc hw y).disc
  have h0 : p 0 = 0 := by simp [p, y, coFlow_zero]
  suffices Disc (fun z => f (coFlow w z y + p z)) by simpa [p] using this
  have hm : WDisc 0 ‖K‖⁻¹ p := by
    refine ⟨h0, hp, fun z hz => ?_⟩
    unfold p
    rw [sub_zero, add_sub_right_comm]
    exact um_add ((hb.chart.norm_sub_flow hw trivial trivial hz hz (by simp)).trans
      (by rw [norm_sub_rev]; simpa [y] using hd.le x)) (hd.le _)
  refine disc_diag_of_rigOn (U := ball 0 ‖K‖⁻¹) ?_
    (fun _ h => disc_translate hb hf hw y (mem_ball_zero_iff.mp h))
    (fun _ _ _ _ => hf.le _) hp (fun _ hz => mem_ball_iff_norm.mpr (hm.lt hb.pos hz))
  intro z _
  exact (hf.rig hb (x := coFlow w z y)).comp ((RigOn.const _).add .id)
    (fun _ h => by simpa [mem_ball_iff_norm] using h)

end Shift

/-! ### Restoring the frame -/

variable {σ : ℝ} {f : Lab → 𝓡}

namespace Registration

variable {η : Lab → 𝓡} (hr : Registration η σ)
include hr

theorem near : Tip.Near σ (slide η) := by
  apply Tip.Soft.near _ hr.small
  exact ⟨fun x => by rw [norm_smul, norm_asymptoticUnitVec, mul_one]; exact hr.bound _,
    fun x y => by rw [← sub_smul, norm_smul, norm_asymptoticUnitVec, mul_one]; exact hr.lip x y⟩

theorem left (x) : unslide η (slide η x) = x :=
  Function.leftInverse_invFun hr.bijective.1 x

theorem right (x) : slide η (unslide η x) = x :=
  Function.rightInverse_invFun hr.bijective.2 x

theorem unslide_blink (x) : unslide η (blink x) = blink (unslide η x) := by
  apply hr.bijective.1
  rw [hr.slide_blink, hr.right, hr.right]

theorem axis_unslide (ha : Axisym η) (hf : Axisym f) : Axisym (f ∘ unslide η) := by
  intro x t
  have h : slide η (unslide η x + t • asymptoticUnitVec 1) = x + t • asymptoticUnitVec 1 := by
    rw [slide, ha, add_right_comm]
    exact congrArg (· + _) (hr.right x)
  rw [← h]
  simpa only [Function.comp_apply, hr.left] using hf (unslide η x) t

theorem nonzero (x) : 1 + vv η x ≠ 0 :=
  norm_pos_iff.mp (by rw [hr.unit]; exact zero_lt_one)

theorem regular_unslide : Regular (unslide η) := by
  simpa only [image_univ, hr.bijective.2.range_eq] using
    hr.regular_slide.leftInv .univ
      (fun _ _ => bijective_fderiv_of_det (by rw [hr.det]; exact hr.nonzero _))
      (g := unslide η) (fun _ _ => hr.left _)

theorem vv_comp_slide (hf : Regular f) (x) :
    vv (f ∘ slide η) x = (1 + vv η x) * vv f (slide η x) :=
  vv_after hf hr.regular_slide (by simpa only [dirDerivWithin_cv] using hr.vertical x)

theorem vv_unslide (hf : Regular f) (x) :
    vv (f ∘ unslide η) (slide η x) = vv f x / (1 + vv η x) := by
  have e : (f ∘ unslide η) ∘ slide η = f := by funext; simp [hr.left]
  rw [eq_div_iff (hr.nonzero x), mul_comm,
    ← hr.vv_comp_slide (f := f ∘ unslide η) (hf.after hr.regular_unslide), e]

end Registration

namespace Sample

structure Restorable (s : Sample) (b : Lab → 𝓡) (K : 𝓡) (σ : ℝ) : Prop where
  base : Frame b K
  regis : Registration s.eta σ
  con : Con b K s.eta σ
  con_vv : Con b K (vv s.eta) σ
  axis : Axisym s.eta

namespace Restorable

variable {s : Sample} (hs : s.Restorable b K σ)
include hs

theorem leaf_push :
    cv (leaf b) (slide s.eta) = leaf (s.unslope b) ∘ slide s.eta := by
  funext x
  rw [cv, ← dirDerivWithin_univ, hs.regis.dirDerivWithin_slide,
    Function.comp_apply, leaf_eq (s.unslope b),
    unslope, Function.comp_apply, hs.regis.left, Pi.add_apply, add_smul, ← add_assoc, ← leaf_eq]
  rfl

theorem angle_push :
    cv (fun _ => asymptoticUnitVec 1) (slide s.eta) = fun _ => asymptoticUnitVec 1 := by
  funext x
  rw [cv, ← dirDerivWithin_univ, hs.regis.dirDerivWithin_slide,
    hs.axis.dv_angle hs.con.reg, zero_smul, add_zero]

theorem normal_push :
    cv (fun _ => K⁻¹ • asymptoticUnitVec 2) (slide s.eta) =
      fun x => (1 + vv s.eta x) • K⁻¹ • asymptoticUnitVec 2 := by
  funext x
  rw [cv, map_smul, ← dirDerivWithin_univ, hs.regis.vertical, smul_comm]

theorem weight :
    Con b K (fun x => 1 + vv s.eta x) 1 :=
  (Con.const norm_one.le).add_same (hs.con_vv.mono hs.regis.small.le)

theorem map_slide (x) :
    CoMap (alf b K) (alf (s.unslope b) K) (slide s.eta) x := by
  refine ⟨hs.regis.regular_slide.regAt univ_mem, ?_⟩
  rintro _ (rfl | rfl | h)
  · rw [hs.leaf_push]
    exact .of_mem ⟨_, leaf_mem, rfl⟩
  · rw [hs.angle_push]
    exact .of_mem ⟨_, angle_mem, rfl⟩
  · rw [mem_singleton_iff.mp h, hs.normal_push]
    exact .smul (hs.weight.co x) (.of_mem ⟨_, normal_mem, rfl⟩)

theorem sub_slide (x) :
    CoSubmersion (alf b K) (alf (s.unslope b) K) (slide s.eta) x := by
  refine ⟨hs.regis.regular_slide.regAt univ_mem, ⟨_, hs.regis.regular_unslide.regAt univ_mem,
    hs.regis.left x, Eventually.of_forall hs.regis.right⟩, ?_⟩
  rintro _ (rfl | rfl | h)
  · exact .of_mem ⟨_, leaf_mem, hs.leaf_push⟩
  · exact .of_mem ⟨_, angle_mem, hs.angle_push⟩
  · rw [mem_singleton_iff.mp h]
    have hi := hs.weight.inv zero_lt_one (fun y => (hs.regis.unit y).ge)
    rw [inv_one] at hi
    refine .congr (.smul (hi.co x) (.of_mem ⟨_, normal_mem, hs.normal_push⟩)) ?_
    filter_upwards with y
    exact (inv_smul_smul₀ (hs.regis.nonzero _) _).symm

theorem slide_iff :
    Con b K (f ∘ slide s.eta) A ↔ Con (s.unslope b) K f A := by
  constructor
  · intro h
    have r := h.reg.after hs.regis.regular_unslide
    simp only [Function.comp_apply, hs.regis.right] at r
    refine ⟨r, ?_, ?_⟩
    · rintro x k hk
      obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective x
      rw [← hs.regis.period x k hk]
      exact h.per x k hk
    · intro x
      obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective x
      exact (h.co x).of_comp (h := f) (f := slide s.eta) (hs.sub_slide x)
  · intro h
    refine ⟨h.reg.after hs.regis.regular_slide, ?_, fun x => (h.co _).comp (hs.map_slide x)⟩
    intro x k hk
    simpa only [Function.comp_apply, hs.regis.period x k hk] using h.per (slide s.eta x) k hk

theorem unslide_con (hf : Con b K f A) :
    Con (s.unslope b) K (f ∘ unslide s.eta) A := by
  apply hs.slide_iff.mp
  rwa [show (f ∘ unslide s.eta) ∘ slide s.eta = f by funext; simp [hs.regis.left]]

theorem even_leaf (x) :
    cv (leaf b) s.eta (blink x) = cv (leaf b) s.eta x := by
  unfold cv
  apply neg_injective
  have e : -leaf b (blink x) = blink (leaf b x) := by simp [leaf_eq, hs.base.even, add_comm]
  rw [← map_neg, e, fderiv_comp_blink hs.con.reg, funext hs.regis.odd]
  simp

theorem frame : Frame (s.unslope b) K where
  large := hs.base.large
  axis := hs.regis.axis_unslide hs.axis fun x t =>
    congrArg₂ (· + ·) (hs.base.axis x t)
      (hs.axis.cv (by intro y u; rw [leaf_eq, hs.base.axis, ← leaf_eq]) x t)
  even x := by
    simp only [unslope, Function.comp_apply, hs.regis.unslide_blink,
      Pi.add_apply, hs.base.even, hs.even_leaf]
  con := hs.unslide_con (hs.base.con.add_same
    ((hs.con.cv hs.base leaf_mem).mono hs.regis.small.le))
  con_vv := by
    apply hs.slide_iff.mp
    let g := fun x => b x + cv (leaf b) s.eta x
    have r := (hs.con.cv hs.base leaf_mem).reg
    have he : vv (s.unslope b) ∘ slide s.eta =
        fun x => vv g x / (1 + vv s.eta x) :=
      funext (hs.regis.vv_unslide (hs.base.con.reg.add r))
    rw [he]
    have hv := hs.con_vv.mono hs.regis.small.le
    have hg : Con b K (vv g) 1 := by
      rw [funext (vv_add hs.base.con.reg r), vv_cv_leaf hs.con.reg hs.base.con.reg]
      exact hs.base.con_vv.add_same ((hv.cv hs.base leaf_mem).add_same
        (by simpa only [mul_one] using hs.base.con_vv.smul hv))
    simpa only [div_one] using hg.div hs.weight zero_lt_one (fun y => (hs.regis.unit y).ge)

/-- Restoration can use a frame fixed via nearby registration. -/
theorem fixed_frame {s₀ : Sample} (h₀ : s₀.Restorable b K σ)
    (hc : ∀ x, ‖s.eta x - s₀.eta x‖ ≤ ‖K‖⁻¹) (hf : Con (s.unslope b) K f A) :
    Con (s₀.unslope b) K f A := by
  let d (x : Lab) : Lab := (s₀.eta (unslide s.eta x) - s.eta (unslide s.eta x)) • asymptoticUnitVec 2
  have h := hs.unslide_con ((h₀.con.sub_same hs.con).interp hs.base
    (fun x => (norm_sub_rev ..).trans_le (hc x)))
  have hd : Con (s.unslope b) K d ‖K‖⁻¹ := by
    simpa only [mul_one] using! h.smul (Con.const (norm_asymptoticUnitVec_le 2))
  have e : f ∘ slide s₀.eta = (fun x => f (x + d x)) ∘ slide s.eta := by
    funext x
    simp only [Function.comp_apply, d, hs.regis.left]
    congr 1
    rw [slide, slide, add_assoc, ← add_smul, add_sub_cancel]
  apply h₀.slide_iff.mp
  rw [e]
  exact hs.slide_iff.mpr (hf.shift hs.frame hd)

end Restorable

/-! ### Terminal profile -/

variable {r : Route} {i : 𝓡} {s : Sample}

theorem restore_eta : vv s.restore.eta = 0 := by
  funext
  simp [restore, vv, cv]

theorem Site_restore (x) :
    s.restore.Site r i (slide s.eta x) = s.Site r i x := by
  simp [restore, Site, slide]

namespace Profile

variable (hp : s.Profile r i b K 60 ‖r.q i‖⁻¹ σ)
include hp

theorem restorable (hr : r.Good) (hi : i ∈ r.nodes) (hb : Frame b K)
    (hσ : σ < 1) :
    s.Restorable b K σ := by
  have h := hp.eta.mono (mul_le_of_le_one_right hp.eta_v.nonneg
    (hr.node hi).norm_q_inv_le)
  exact ⟨hb, .of_con hb h hp.eta_v hp.odd_eta hσ, h, hp.eta_v, hp.ax_eta⟩

variable (hs : s.Restorable b K σ)
include hs

theorem restore_profile (hr : r.Good) (hi : i ∈ r.nodes)
    {s₀ : Sample} (h₀ : s₀.Restorable b K σ)
    (hc : ∀ x, ‖s.eta x - s₀.eta x‖ ≤ ‖K‖⁻¹) :
    s.restore.Profile r i (s₀.unslope b) K 50 ‖r.q i‖⁻¹ 0 := by
  have ho {x} (hx : r.level i (slide s.eta x) < 50) : r.level i x < 60 :=
    lt_of_not_ge fun h => hx.not_ge ((hr.chart hi).toShape.move' (hs.regis.close x)
      (le_trans (by norm_num) h)).le
  exact {
    eta := by rw [zero_mul]; exact Con.zero
    eta_v := restore_eta.symm ▸ Con.zero
    alpha := hs.fixed_frame h₀ hc (hs.unslide_con hp.alpha)
    a := hs.fixed_frame h₀ hc (hs.unslide_con hp.a)
    g := hs.fixed_frame h₀ hc (hs.unslide_con hp.g)
    ax_eta := .const _
    ax_alpha := hs.regis.axis_unslide hs.axis hp.ax_alpha
    ax_a := hs.regis.axis_unslide hs.axis hp.ax_a
    ax_g := hs.regis.axis_unslide hs.axis hp.ax_g
    odd_eta := by simp [restore]
    odd_alpha := by simp [restore, hs.regis.unslide_blink, hp.odd_alpha]
    even_a := by simp [restore, hs.regis.unslide_blink, hp.even_a]
    even_g := by simp [restore, hs.regis.unslide_blink, hp.even_g]
    supp_eta := fun _ => rfl
    supp_alpha := by
      intro x hx
      obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective x
      rw [restore, hs.regis.vv_unslide hp.alpha.reg, hp.supp_alpha (ho hx), zero_div]
    supp_a := fun hx => hp.supp_a (ho (by rwa [hs.regis.right]))
    supp_g := fun hx => hp.supp_g (ho (by rwa [hs.regis.right])) }

theorem represents {f} (hf : s.Represents r i f) :
    s.restore.Represents r i f := by
  have he (x) : 2 ≤ r.level i (slide s.eta x) ↔ 2 ≤ r.level i x := by
    have h (y) (hy : r.level i y < 2) : slide s.eta y = y := by
      simp [slide, hp.supp_eta (hy.trans (by norm_num))]
    rw [← not_lt, ← not_lt, not_iff_not]
    exact ⟨fun hx => hs.regis.bijective.1 (h _ hx) ▸ hx, fun hx => by rwa [h _ hx]⟩

  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.cover hy
    exact ⟨_, (he x).mpr hx, Site_restore x⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective y
    rw [Site_restore, hf.vort ((he x).mp hy), vort, vort, restore_eta, Pi.zero_apply,
      add_zero, mul_one, restore, hs.regis.vv_unslide hp.alpha.reg, div_div, mul_comm (_ * _)]
  · intro y hy
    obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective y
    rw [Site_restore, hf.tangent ((he x).mp hy)]
    simp only [restore, Function.comp_apply, hs.regis.left]
  · intro y hy
    obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective y
    rw [Site_restore, hf.weight ((he x).mp hy)]
    simp only [restore, Function.comp_apply, hs.regis.left]

end Profile

theorem restore_second (hs : s.Restorable b K σ)
    {s₀ : Sample} (h₀ : s₀.Restorable b K σ) (hc : ∀ x, ‖s.eta x - s₀.eta x‖ ≤ ‖K‖⁻¹)
    (hβ : Con b K s.beta A) (hv : vv s.beta = s.rho) :
    Con (s₀.unslope b) K (prim s.restore.alpha) A := by
  have h : vv (s.beta ∘ unslide s.eta) = s.restore.alpha := by
    funext y
    obtain ⟨x, rfl⟩ := hs.regis.bijective.surjective y
    simp only [hs.regis.vv_unslide hβ.reg, hv, rho, restore, Function.comp_apply, hs.regis.left]
    rw [mul_div_cancel_left₀ _ (hs.regis.nonzero x)]
  have hh := hs.fixed_frame h₀ hc (hs.unslide_con hβ)
  rw [← h, prim_vv hh.reg hh.per]
  exact hh.sub_same hh.overline

/-! ### Analytic families -/

theorem eval_unslide {s : 𝓡 → Sample} (hs : ∀ z, ‖z‖ < 1 → (s z).Restorable b K σ)
    (hp : Plot s) (hc : ∀ z, ‖z‖ < 1 → ∀ x, ‖(s z).eta x - (s 0).eta x‖ ≤ ‖K‖⁻¹)
    {g : 𝓡 → Lab → 𝓡} (hd : ∀ x, Disc fun z => g z x)
    (hg : ∀ z, ‖z‖ < 1 → Con b K (g z) A) (x) :
    Disc (fun z => g z (unslide (s z).eta x)) := by
  have zero : ‖(0 : 𝓡)‖ < 1 := by simp
  have h₀ := hs 0 zero
  let y z := unslide (s z).eta x
  have hy z (hz : ‖z‖ < 1) : slide (s z).eta (y z) = x := (hs z hz).regis.right x
  have hv z (hz : ‖z‖ < 1) : y z ∈ ball (y 0) ‖K‖⁻¹ := by
    rw [mem_ball_iff_norm, norm_sub_rev, ← (hs z hz).regis.iso, hy z hz,
      ← hy 0 zero, slide, slide, add_sub_add_left_eq_sub, ← sub_smul,
        norm_smul, norm_asymptoticUnitVec, mul_one]
    exact WDisc.lt ⟨rfl, hp.eta _, fun w hw => hc w hw _⟩ h₀.base.pos hz
  refine disc_diag_of_rigOn (fun z hz => (hg z hz).rig h₀.base)
    (fun _ _ => hd _) (fun z hz _ _ => (hg z hz).le _) ?_ hv
  exact Tip.Near.disc_inv h₀.base.pos (fun z hz => (hs z hz).regis.near)
    (fun z hz => RigOn.id.add (((hs z hz).con.rig h₀.base).smul (.const _)))
    (fun _ _ => (Disc.const _).add ((hp.eta _).smul (.const _))) (.const x) hv

end Sample

namespace Tube

public theorem Good.restores {r : Route} {P} {t : Tube r P} (ht : t.Good) (hσ : σ < 1) :
    t.Restores σ := by
  have node := ht.route.N_node
  have prof {s} (hs : t.Last σ s) :
      s.Profile r r.N (t.b r.N) (r.rate P r.N) 60 ‖r.q r.N‖⁻¹ σ := by
    obtain ⟨_, h, rfl⟩ := hs
    exact h.profile node
  have reg {s} (hs : t.Last σ s) :=
    (prof hs).restorable ht.route node (ht.frame node) hσ
  constructor
  · exact fun hs => (reg hs).frame
  · intro hq s hs x
    let y := unslide s.eta x
    change |t.b r.N y + cv (leaf (t.b r.N)) s.eta y| ≤ _
    have h := (((reg hs).con.cv (ht.frame node) leaf_mem).le y).trans_lt hσ
    have he : |cv (leaf (t.b r.N)) s.eta y| ≤ (10 : 𝓡)⁻¹ := by
      by_contra! a
      apply h.not_ge
      simpa [norm_abs_eq_norm] using norm_mono (by positivity) a.le
    exact (abs_add_le ..).trans ((add_le_add (ht.small hq y) he).trans (by norm_num))
  · intro s s₀ hs h₀ hc
    refine ⟨rfl, (prof hs).restore_profile (reg hs) ht.route node (reg h₀) hc,
      Sample.restore_second (reg hs) (reg h₀) hc ?_ ?_⟩
    · obtain ⟨_, h, rfl⟩ := hs
      exact h.beta ht hσ node
    · obtain ⟨_, h, rfl⟩ := hs
      exact h.vv_beta ht hσ node
  · exact fun hs => (prof hs).represents (reg hs)
  · intro s hs hp hc
    have h z hz := reg (hs z hz)
    constructor
    · exact fun x => .const _
    · exact Sample.eval_unslide h hp hc hp.alpha (fun z hz => (prof (hs z hz)).alpha)
    · exact Sample.eval_unslide h hp hc hp.a (fun z hz => (prof (hs z hz)).a)
    · exact Sample.eval_unslide h hp hc hp.g (fun z hz => (prof (hs z hz)).g)

end Tube
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
