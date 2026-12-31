module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraRootDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Blowup at the neutral space

Cf. IV's final index construction. Abstract away the PDE: we need only
a secant error on the infinitesimal neighborhood (`RootExpansion`).
At any scale r with bounded σ/r, scale both source and target:

    blow(a) = F(r a)/r².

This tends in the strong secant sense to t A + Q, with t the standard
part of σ/r. No infinitesimal zeros on larger scales by anisotropy
(this handles σ = 0, `isolated`). At r = σ > 0, each simple model
zero gives a unique zero on its halo by contraction (`branches`).
We also read off a step test for the linearized spectrum (`step`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

noncomputable section

open SmoothBranching.Ultra Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

variable {G : Type} [NormedAddCommGroup G] {x : Hy G} {x₀ : G}

private theorem near_little : Near (𝓝 x₀) x ↔ ‖x - x₀‖ ≺₀ 1 := by
  rw [near_nhds_iff]; simp only [dist_eq_norm]
  exact ⟨fun h => h.little, fun h => h.strict (.of_forall one_ne_zero)⟩

private theorem near_zero : Near (𝓝 0) x ↔ ‖x‖ ≺₀ 1 := by
  rw [near_little]; simp only [sub_zero]

private theorem near_bound {a : Hy ℝ} {a₀ : ℝ} (h : Near (𝓝 a₀) a) : a ≲ 1 :=
  let ⟨_, _, hh⟩ := h.bounded
  bound_one_iff.mpr ⟨_, hh.mono fun hi => hi.le⟩

private theorem tiny_smul [NormedSpace ℝ G] (r : Hy ℝ) {d : Hy ℝ}
    (h : ‖x‖ ≺₀ d) : ‖r • x‖ ≺₀ r * d := by
  simp only [norm_smul, Real.norm_eq_abs]
  exact (Bound.refl r).abs.mul_little h

private theorem near_scale [NormedSpace ℝ G] {r : Hy ℝ} (hr : Ev (0 < r)) :
    Near (𝓝 x₀) (r⁻¹ • x) ↔ ‖x - r • x₀‖ ≺₀ r := by
  rw [near_little]
  constructor
  · intro h
    calc
      _ ≲ ‖r • (r⁻¹ • x - x₀)‖ := .of_ev_eq
        (hr.mono fun hp => by rw [smul_sub, smul_inv_smul₀ hp.ne'])
      _ ≺₀ _ := by simpa only [mul_one] using tiny_smul r h
  · intro h
    calc
      _ ≲ ‖r⁻¹ • (x - r • x₀)‖ := .of_ev_eq
        (hr.mono fun hp => by rw [smul_sub, inv_smul_smul₀ hp.ne'])
      _ ≺₀ _ := tiny_smul _ h
      _ ≲ 1 := .of_ev_eq (hr.mono fun hp => inv_mul_cancel₀ hp.ne')

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {k : ι → ℕ} {y : ι → E}
  {A : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E} (D : RootDesign A Q k y)
  {σ : Hy ℝ} {F : Hy (E → E)} (H : RootExpansion A Q σ F)

private def blow (r : ℝ) (F : E → E) (a : E) : E := (r^2)⁻¹ • F (r • a)

include D H

omit D H in
private theorem scale_cost (s r a b d : ℝ) (hr : 0 < r) :
    (r^2)⁻¹ * ((s + r*a + r*b) * (r*d)) = (s/r + a + b)*d := by
  field_simp

/-- Uniform secant asymptotics after blowup, including finer scales. -/
private theorem secant {r : Hy ℝ} (hp : Ev (0 < r)) (hr : Near (𝓝 0) r)
    {t : ℝ} (ht : Near (𝓝 t) (σ/r)) {a b : Hy E} {u v : E}
    (ha : Near (𝓝 u) a) (hb : Near (𝓝 v) b) :
    ‖blow r F a - blow r F b - (t • A + Q (u+v)) (a-b)‖ ≺₀ ‖a-b‖ := by
  have hs := H.secant (near_zero.mp (zero_smul ℝ u ▸ hr.smul ha))
    (near_zero.mp (zero_smul ℝ v ▸ hr.smul hb))
  let L : Hy (E →L[ℝ] E) := (σ/r) • A + Q (a+b)
  have hl : Near (𝓝 (t • A + Q (u+v))) L :=
    (ht.smul (.const A)).add ((ha.add hb).map Q.continuous.continuousAt)
  have hrhs :
      (r^2)⁻¹ * ((σ + ‖r • a‖ + ‖r • b‖) * ‖r • a - r • b‖) ≲ ‖a-b‖ := by
    calc
      _ ≲ (σ/r + ‖a‖ + ‖b‖) * ‖a-b‖ := .of_ev_eq (hp.mono fun hp => by
        rw [← smul_sub]
        simp only [norm_smul, Real.norm_of_nonneg hp.le]
        exact scale_cost _ _ _ _ _ hp)
      _ ≲ _ := by
        simpa only [one_mul] using
          (near_bound ((ht.add ha.norm).add hb.norm)).mul (Bound.refl ‖a-b‖)
  have hL : ‖blow r F a - blow r F b - L (a-b)‖ ≺₀ ‖a-b‖ := by
    refine Bound.trans_little (.of_ev_eq ?_) ((tiny_smul _ hs).trans_bound hrhs)
    refine hp.mono fun hp => ?_
    dsimp only [blow, L]
    have eq (w : E) :
        (r^2)⁻¹ • Q (r • w) (r • w) = Q w w := by
      rw [map_smul Q, smul_apply, map_smul,
        smul_smul r, ← pow_two, inv_smul_smul₀ (pow_ne_zero _ hp.ne')]
    rw [smul_add, smul_sub, eq, eq, ← smul_sub r, map_smul, smul_sub, smul_sub,
      smul_smul σ, smul_smul, show (r^2)⁻¹ * (σ * r) = σ/r by field_simp,
      add_apply, smul_apply, ← sub_sub,
      map_add, add_apply, map_sub (Q a), map_sub (Q b), D.symm b a,
      ← add_sub_assoc, sub_add_cancel, sub_sub_eq_add_sub, add_sub_right_comm]
  let K := t • A + Q (u+v)
  have hK : ‖L - K‖ * ‖a-b‖ ≺₀ ‖a-b‖ := by
    simpa only [one_mul] using (near_little.mp hl).mul_bound (Bound.refl ‖a-b‖)
  refine Bound.trans_little (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (hL.add hK)
  intro i
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L (a-b)) _).trans
    (add_le_add le_rfl ((L - K).le_opNorm _))

private theorem profile {r : Hy ℝ} (hp : Ev (0 < r)) (hr : Near (𝓝 0) r)
    {t : ℝ} (ht : Near (𝓝 t) (σ/r)) {a : Hy E} {u : E} (ha : Near (𝓝 u) a) :
    Near (𝓝 (t • A u + Q u u)) (blow r F a) := by
  have h := secant D H hp hr ht ha (.const 0)
  simp only [add_zero, sub_zero] at h
  let L := t • A + Q u
  have hv := (near_zero.mpr (h.trans_bound (near_bound ha.norm))).add
    (ha.map L.continuous.continuousAt)
  rw [zero_add] at hv
  exact hv.congr (H.zero.mono fun e => by
    change _ - L a + L a = _
    rw [sub_add_cancel, show blow r F 0 = 0 by simp only [blow, smul_zero, e], sub_zero])

private theorem limit_root {r : Hy ℝ} (hp : Ev (0 < r)) (hr : Near (𝓝 0) r)
    {t : ℝ} (ht : Near (𝓝 t) (σ/r))
    {x : Hy E} (hx : ‖x‖ ≲ r) (h0 : Ev (F x = 0)) :
    ∃ u, Near (𝓝 u) (r⁻¹ • x) ∧ t • A u + Q u u = 0 := by
  obtain ⟨C, _, hc⟩ := hx
  have hn : Ev (‖r⁻¹ • x‖ ≤ C) := by
    filter_upwards [hc, hp] with _ hc hp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp]
    rwa [abs_of_nonneg (norm_nonneg x), abs_of_pos hp, mul_comm] at hc
  obtain ⟨u, hu⟩ := exists_near_of_norm_le hn
  refine ⟨u, hu, (profile D H hp hr ht hu).eq_of_const ?_⟩
  filter_upwards [hp, h0] with _ hp h0
  rw [blow, smul_inv_smul₀ hp.ne', h0, smul_zero]

/-- No roots at a scale larger than the unfolding parameter. -/
private theorem root_bound {x : Hy E} (hx : ‖x‖ ≺₀ 1) (h0 : Ev (F x = 0)) :
    ‖x‖ ≲ σ := by
  by_contra h
  change σ ≺ ‖x‖ at h
  have hp : Ev (0 < ‖x‖) := h.nz.mono fun hn => (norm_nonneg x).lt_of_ne hn.symm
  have ht : Near (𝓝 0) (σ / ‖x‖) := by
    refine near_zero_iff.mpr (Little.strict ?_ (.of_forall one_ne_zero))
    simp only [div_eq_mul_inv]
    exact (h.little.mul_bound (Bound.refl _)).trans_bound (.of_ev_eq
      (hp.mono fun hp => mul_inv_cancel₀ hp.ne'))
  have hr := (near_zero.mpr hx).norm
  rw [norm_zero] at hr
  obtain ⟨u, hu, he⟩ := limit_root D H hp hr ht (.refl _) h0
  rw [zero_smul, zero_add] at he
  have e1 : ‖u‖ = 1 := hu.norm.eq_of_const (hp.mono fun hp => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])
  rw [D.quad he, norm_zero] at e1
  exact zero_ne_one e1

public theorem RootDesign.isolated (hσ : Ev (σ = 0)) {x : Hy E} (hx : ‖x‖ ≺₀ 1)
    (hx' : Ev (F x = 0)) : Ev (x = 0) := by
  obtain ⟨_, _, hc⟩ := root_bound D H hx hx'
  filter_upwards [hσ, hc] with _ hσ hc
  rw [hσ, abs_zero, mul_zero, abs_of_nonneg (norm_nonneg x)] at hc
  exact norm_eq_zero.mp (le_antisymm hc (norm_nonneg _))

omit D [FiniteDimensional ℝ E] in
private theorem sigma_near : Near (𝓝 0) σ :=
  near_zero_iff.mpr (H.small.strict (.of_forall one_ne_zero))

omit D H in
private theorem sigma_div (hp : Ev (0 < σ)) : Near (𝓝 1) (σ/σ) :=
  (Near.const 1).congr (hp.mono fun hp => (div_self hp.ne').symm)

private theorem branch_secant (hp : Ev (0 < σ)) {z : E} {a b : Hy E}
    (ha : Near (𝓝 z) a) (hb : Near (𝓝 z) b) :
    ‖blow σ F a - blow σ F b - (A + (2 : ℝ) • Q z) (a-b)‖ ≺₀ ‖a-b‖ := by
  simpa only [one_smul, map_add, two_smul ℝ]
    using secant D H hp (sigma_near H) (sigma_div hp) ha hb

public theorem RootDesign.step (hσ : Ev (0 < σ))
    {x : Hy E} {z : E} (hx : ‖x - σ • z‖ ≺₀ σ) (v : E) :
    ‖F (x + σ^2 • v) - F x - σ^3 • (A + (2 : ℝ) • Q z) v‖ ≺₀ σ^3 := by
  have hb := (near_scale hσ).mpr hx
  have ha := hb.add ((sigma_near H).smul (.const v))
  rw [zero_smul, add_zero] at ha
  have h := tiny_smul (σ^2) (branch_secant D H hσ ha hb)
  simp only [add_sub_cancel_left] at h
  refine Bound.trans_little (.of_ev_eq (hσ.mono ?_)) (h.trans_bound ?_)
  · intro i hp
    rw [smul_sub, blow, blow, ← smul_sub (σ^2)⁻¹, smul_inv_smul₀ (pow_ne_zero _ hp.ne'),
      smul_add, smul_inv_smul₀ hp.ne', smul_smul, ← sq, map_smul, smul_smul, ← pow_succ]
  · calc
      _ ≲ σ^3 * ‖v‖ := .of_ev_eq (hσ.mono fun hp => by
        rw [norm_smul, Real.norm_of_nonneg hp.le, ← mul_assoc, ← pow_succ])
      _ ≲ _ := by simpa only [mul_one] using (Bound.refl (σ^3)).mul (.const ‖v‖)

section
omit D H
open Metric

variable {X : Type} [MetricSpace X] [CompleteSpace X]

private theorem fixed_ball {g : X → X} {c : X}
    (h : ∀ x ∈ closedBall c (2 * dist (g c) c), ∀ y ∈ closedBall c (2 * dist (g c) c),
      dist (g x) (g y) ≤ (1/2)*dist x y) :
    ∃ x ∈ closedBall c (2 * dist (g c) c), g x = x := by
  let s := closedBall c (2 * dist (g c) c)
  have hc : c ∈ s := mem_closedBall_self (by positivity)
  have hm : Set.MapsTo g s s := by
    intro x hx
    apply mem_closedBall.mpr
    calc
      _ ≤ _ := dist_triangle _ (g c) _
      _ ≤ ((1/2)*(2 * dist (g c) c)) + dist (g c) c := add_le_add
        ((h x hx c hc).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity))) le_rfl
      _ = _ := by ring
  let k : NNReal := ⟨1/2, by positivity⟩
  have hf : ContractingWith k (hm.restrict _ _ _) :=
    ⟨show (1/2 : ℝ) < 1 by norm_num, .of_dist_le_mul fun x y => h _ x.property _ y.property⟩
  obtain ⟨x, hx, e, _⟩ := hf.exists_fixedPoint' isClosed_closedBall.isComplete hm hc (edist_ne_top _ _)
  exact ⟨x, hx, e⟩

private theorem fixed_halo {g : Hy (X → X)} {c : X} (hc : Near (𝓝 c) (g c))
    (h : ∀ {x y : Hy X}, Near (𝓝 c) x → Near (𝓝 c) y →
      Ev (dist (g x) (g y) ≤ (1/2)*dist x y)) :
    ∃ x : Hy X, Near (𝓝 c) x ∧ Ev (g x = x) ∧
      ∀ y : Hy X, Near (𝓝 c) y → Ev (g y = y) → Ev (y = x) := by
  let s : Hy (Set X) := closedBall c (2 * dist (g c) c)
  have hn {x : Hy X} (hx : Ev (x ∈ s)) : Near (𝓝 c) x := by
    have hd := (Near.const 2).mul (hc.dist (.const c))
    rw [dist_self, mul_zero] at hd
    rw [near_nhds_iff]
    calc
      _ ≲ _ := .of_le (.of_forall dist_nonneg) (hx.mono fun e => mem_closedBall.mp e)
      _ ≺ 1 := near_zero_iff.mp hd
  have hi : Ev (∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ (1/2)*dist x y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hy => h (hn hx) (hn hy)
  have he : Ev (∃ x ∈ s, g x = x) := hi.mono fun hi => fixed_ball hi
  obtain ⟨x, hx⟩ := ev_exists.mp he
  obtain ⟨hx, ex⟩ := ev_and.mp hx
  refine ⟨x, hn hx, ex, fun y hy ey => ?_⟩
  filter_upwards [ex, ey, h hy (hn hx)] with _ ex ey hh
  rw [ey, ex] at hh
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x:=y) (y:=x)])

end

private theorem branch (hp : Ev (0 < σ)) (i : ι) :
    ∃ x : Hy E, Near (𝓝 (y i)) (σ⁻¹ • x) ∧ Ev (F x = 0) ∧
      ∀ w : Hy E, Near (𝓝 (y i)) (σ⁻¹ • w) → Ev (F w = 0) → Ev (w = x) := by
  let L := A + (2 : ℝ) • Q (y i)
  have hl : L.IsInvertible :=
    ⟨(L.toLinearMap.equivOfDetNeZero (D.index i).det_ne).toContinuousLinearEquiv, rfl⟩
  let g : Hy (E → E) := fun a => a - L.inverse (blow σ F a)
  have hc : Near (𝓝 (y i)) (g (y i)) := by
    have h := profile D H hp (sigma_near H) (sigma_div hp) (.const (y i))
    rw [one_smul, (D.roots _).mpr ⟨i, rfl⟩] at h
    have k := (Near.const (y i)).sub ((Near.const L.inverse).clm_apply h)
    rw [map_zero, sub_zero] at k
    exact k
  have h {a b : Hy E} (ha : Near (𝓝 (y i)) a) (hb : Near (𝓝 (y i)) b) :
      Ev (dist (g a) (g b) ≤ (1/2)*dist a b) := by
    let e : Hy E := blow σ F a - blow σ F b - L (a-b)
    have he : ‖L.inverse‖ * ‖e‖ ≺₀ ‖a-b‖ := by
      simpa only [one_mul] using
        (Bound.const ‖L.inverse‖).mul_little (branch_secant D H hp ha hb)
    filter_upwards [he (half_pos one_pos)] with _ hh
    have eq : g a - g b = -(L.inverse e) := by
      dsimp only [g, e]
      rw [map_sub, hl.inverse_apply_self, map_sub]
      abel
    rw [abs_of_nonneg (norm_nonneg _)] at hh
    rw [dist_eq_norm, eq, norm_neg, dist_eq_norm]
    exact (L.inverse.le_opNorm e).trans ((le_abs_self _).trans hh)
  obtain ⟨a, ha, ea, hu⟩ := fixed_halo hc h
  refine ⟨σ • a, ha.congr (hp.mono fun hp => (inv_smul_smul₀ hp.ne' _).symm), ?_, ?_⟩
  · filter_upwards [hp, ea] with _ hp ea
    dsimp only [g] at ea
    have hz : blow σ F a = 0 := by
      rw [← hl.self_apply_inverse (blow σ F a), sub_eq_self.mp ea, map_zero]
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (pow_ne_zero _ hp.ne'))
  · intro w hw ew
    have eg : Ev (g (σ⁻¹ • w) = σ⁻¹ • w) := by
      filter_upwards [hp, ew] with _ hp ew
      dsimp only [g, blow]
      rw [smul_inv_smul₀ hp.ne', ew, smul_zero, map_zero, sub_zero]
    filter_upwards [hp, hu _ hw eg] with _ hp hh
    rw [← hh, smul_inv_smul₀ hp.ne']

public theorem RootDesign.branches [Finite ι] (hσ : Ev (0 < σ)) :
    ∃ x : Hy (ι → E), RootBranches σ F y x := by
  choose w hn hr hu using branch D H hσ
  refine ⟨(fun i => w i), ?_, (fun i => (near_scale hσ).mp (hn i)), hr, ?_, ?_, ?_⟩
  · intro i
    have h := (sigma_near H).smul (hn i)
    rw [zero_smul] at h
    exact near_zero.mp (h.congr (hσ.mono fun hp => smul_inv_smul₀ hp.ne' _))
  · exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      ev_imp.mpr fun he => .of_forall
        (D.inj ((hn i).eq_of_eq (hn j) (he.mono fun e => congrArg _ e)))
  · intro i hi
    have h : Near (𝓝 (y i)) (σ⁻¹ • (0 : E)) := by
      rw [hi]; simp only [smul_zero]; exact .const 0
    exact (hu i 0 h H.zero).mono fun e => e.symm
  · intro z hz h0
    obtain ⟨u, h, he⟩ := limit_root D H hσ (sigma_near H) (sigma_div hσ)
      (root_bound D H hz h0) h0
    rw [one_smul] at he
    obtain ⟨i, rfl⟩ := (D.roots u).mp he
    exact ⟨i, hu i z h h0⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
