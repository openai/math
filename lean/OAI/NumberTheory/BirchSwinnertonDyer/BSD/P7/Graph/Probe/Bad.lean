module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementRate


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set _root_.MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
open Displacement

variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

namespace Probe

variable (d : Probe S T C)
variable (s : Scene S T bad R L X C W H δ)
include s

/-- Split a local contact into contributions by vertex pairs. -/
lemma seam_expand (w : Place F) :
    seamContact F w d.P d.Q =
      ∑ y, ∑ z, d.u y * d.v z * seamContact F w (S.P (d.i,y)) (T.Q (d.j,z)) := by
  let K (y : Y) (z : Z) := kernel F (S.P (d.i,y)) (T.Q (d.j,z))
  have he : kernel F d.P d.Q = fun x => ∑ y, ∑ z, d.u y * d.v z * K y z x := by
    funext x
    rw [kernel,P,Q,Profile.down_sum,Profile.down_sum,Finset.mul_sum _ _ x.1.R,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [p,q,Profile.down_smul,Profile.down_smul]
    unfold K kernel
    ring
  have hK (y z) : Integrable (K y z) (volume.prod (gamma F w)) :=
    (S.regP _).phase.integrable_kernel (T.regQ _).phase (s.apart _ _).ae w
  rw [d.P_reg.phase.seamContact_eq d.Q_reg.phase (d.apart s).ae, he]
  rw [integral_finsetSum _ (fun y _ =>
    integrable_finsetSum _ (fun z _ => (hK y z).const_mul _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun z _ => (hK y z).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul, (S.regP _).phase.seamContact_eq (T.regQ _).phase (s.apart _ _).ae]
  exact mul_left_comm ..

lemma seam_error {t : Finset (Place F)} (ht : ∀ w ∉ t, Good bad (C*L) w) :
    |d.P.contact d.Q -
      ∑ y, d.u y * S.mass (d.i,y) * ∑ z, s.g.step bad (d.i,y) (d.j,z) * d.v z| ≤
        ∑ w ∈ t, seamContact F w d.P d.Q := by
  simp_rw [d.seam_expand s]
  rw [Finset.sum_comm,P,Profile.BV.contact_sum_left (fun y _ => (d.p_reg y).bv) d.Q_reg.bv,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [Finset.sum_comm,Q,(d.p_reg y).bv.contact_sum_right (fun z _ => (d.q_reg z).bv),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z _ => ?_)
  have h := mul_nonneg (d.u_nn y) (d.v_nn z)
  rw [p,(S.regP _).bv.contact_smul_left (d.q_reg z).bv,q,
    (S.regP _).bv.contact_smul_right (T.regQ _).bv, ← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.cell_error t ht _ _) h)
  rw [← abs_of_nonneg h, ← abs_mul]
  exact le_of_eq (congrArg _ (by ring))

private lemma support {x r : F.Time} (h : kernel F d.P d.Q (x,r) ≠ 0) :
    L/C ≤ r.R ∧ r.R ≤ C*L := by
  obtain ⟨_,hy,_⟩ := d.P_val (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  obtain ⟨_,hz,_⟩ := d.Q_val (right_ne_zero_of_mul h)
  exact s.radius (Cell.mem_disp hy hz)

omit s in
private lemma agm (hc : 1 ≤ C) (hr : 0 < R) {ρ : ℝ} (hp : 0 ≤ ρ) (hp' : ρ ≤ C*R)
    (u v : ℝ) :
    u * ρ * v ≤ C*√R * (u^2 * ρ + v^2) := by
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hr)
  have h : √R * u * v ≤ R * u^2 + v^2 := by
    have he : (√R * u)^2 = R * u^2 := by rw [mul_pow,sq_sqrt hr.le]
    linarith only [sq_nonneg (√R * u - v),he,sq_nonneg v,mul_nonneg hr.le (sq_nonneg u)]
  calc
    _ = √R * u * v * ρ := by ring
    _ ≤ (R * u^2 + v^2) * ρ := mul_le_mul_of_nonneg_right h hp
    _ ≤ C*R*(u^2 * ρ) + v^2 * (C*R) := by
      rw [add_mul,mul_assoc R]
      gcongr
      exact le_mul_of_one_le_left hr.le hc
    _ = _ := by rw [← mul_assoc (√R), mul_left_comm (√R) C, mul_self_sqrt hr.le]; ring

private lemma pointwise (x r : F.Time) :
    kernel F d.P d.Q (x,r) ≤ (C/L * (C*√R)) *
      (d.P2.down F x + (x*r).R * d.Q2.down F (x*r)) := by
  have hc := s.b.c0
  have hl := s.b.l0
  by_cases he : kernel F d.P d.Q (x,r) = 0
  · rw [he]
    have : 0 ≤ d.P2.down F x := d.P2_reg.nonneg _
    have : 0 ≤ d.Q2.down F (x*r) := d.Q2_reg.nonneg _
    have := (x*r).R_pos
    positivity
  obtain ⟨y,_,hy,hy'⟩ := d.P_val (right_ne_zero_of_mul (left_ne_zero_of_mul he))
  obtain ⟨z,_,hz,hz'⟩ := d.Q_val (right_ne_zero_of_mul he)
  unfold kernel
  dsimp only
  rw [hy,hy',hz,hz',mul_left_comm ((x*r).R), mul_inv_cancel₀ (x*r).R_pos.ne', mul_one,
    mul_assoc (C/L)]
  have := x.R_pos
  have := r.R_pos
  calc
    _ = r.R⁻¹ * (d.u y * S.ρ (d.i,y) * d.v z) := by rw [TimeType.mul_R]; field_simp
    _ ≤ _ := mul_le_mul
      (by rw [← inv_div]; exact inv_anti₀ (div_pos hl hc) (d.support s he).1)
      (agm s.b.c1 s.b.r0 (S.pos _).le (s.g.rho_src _) _ _)
      (mul_nonneg (mul_nonneg (d.u_nn _) (S.pos _).le) (d.v_nn _)) (div_pos hc hl).le

private lemma shift (r : F.Time) :
    ∫ x, kernel F d.P d.Q (x,r) ≤ (C/L * (C*√R)) * (2*C) := by
  let v (x : F.Time) := x.R * d.Q2.down F x
  have hv : Integrable (fun x => v (x*r)) :=
    (measurePreserving_mul_right volume r).integrable_comp_of_integrable
      (d.Q2.integrable_R_down F)
  have hu := d.P2.integrable_down F
  calc
    _ ≤ ∫ x, (C/L * (C*√R)) * (d.P2.down F x + v (x*r)) :=
      integral_mono_of_nonneg
        (Eventually.of_forall fun x => kernel_nonneg d.P_reg.nonneg d.Q_reg.nonneg _)
        ((hu.add hv).const_mul _) (Eventually.of_forall fun x => d.pointwise s x r)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hu hv, integral_mul_right_eq_self,
        ← d.P2_reg.atLevel.mu_eq]
      unfold v
      rw [← d.Q2_reg.atLevel.nu_eq]
      have := s.b.c0
      have := s.b.l0
      exact mul_le_mul_of_nonneg_left
        (by linarith only [d.P2_mu,d.Q2_nu,s.b.c1]) (by positivity)

lemma seam_bound (w : Place F) :
    seamContact F w d.P d.Q ≤ F.mass w * (4 * W * C^3 * √R / L) := by
  let D := {x : F.Time | 2 ≤ x.R ∧ x.R ≤ C*L}
  have hD : MeasurableSet D := measurableSet_Icc.preimage TimeType.continuous_R.measurable
  have hm : gamma F w D ≤ ENNReal.ofReal (2*W) :=
    (gamma_radius_le w _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left s.b.log_le (by norm_num)))
  have hk := d.P_reg.phase.integrable_kernel d.Q_reg.phase (d.apart s).ae w
  rw [d.P_reg.phase.seamContact_eq d.Q_reg.phase (d.apart s).ae, integral_prod_symm _ hk]
  refine mul_le_mul_of_nonneg_left ?_ (F.mass_pos w).le
  have hc := s.b.c0
  have hl := s.b.l0
  have hw := s.b.w0
  let v := (C/L * (C*√R)) * (2*C)
  calc
    _ ≤ ∫ r, D.indicator (fun _ => v) r ∂gamma F w := by
      refine integral_mono hk.integral_prod_right ?_ ?_
      · exact (integrable_indicator_iff hD).mpr
          (integrableOn_const (hm.trans_lt ENNReal.ofReal_lt_top).ne)
      · intro r
        dsimp only
        by_cases hr : r ∈ D
        · rw [indicator_of_mem hr]; exact d.shift s r
        · rw [indicator_of_notMem hr,integral_eq_zero_of_ae]
          refine Eventually.of_forall fun x => ?_
          by_contra hx
          exact hr ⟨s.b.lower_div.le.trans (d.support s hx).1, (d.support s hx).2⟩
    _ ≤ 2*W*v := by
      rw [integral_indicator hD,setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hm)
        (by unfold v; positivity)
    _ = _ := by unfold v; ring

lemma displacement :
    |d.P.contact d.Q -
      ∑ y, d.u y * S.mass (d.i,y) * ∑ z, s.g.step bad (d.i,y) (d.j,z) * d.v z| ≤
        12 * s.b.gap := by
  obtain ⟨t,hb,ht⟩ := bad_cover F bad (C*L)
  refine (d.seam_error s ht).trans ((Finset.sum_le_sum
    (fun w _ => d.seam_bound s w)).trans ?_)
  rw [← Finset.sum_mul, s.b.gap_eq]
  have hc := s.b.c0
  have hl := s.b.l0
  have hw := s.b.w0
  have hm : ∑ w ∈ t, F.mass w ≤ 3 * (C * √L) := by
    refine hb.trans ?_
    have h : √L ≤ C * √L := le_mul_of_one_le_left (by positivity) s.b.c1
    have hr : √(C*L) ≤ C*√L := by
      rw [sqrt_mul hc.le]
      exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr
        ⟨hc.le,le_self_pow₀ s.b.c1 (by decide)⟩) (sqrt_nonneg L)
    linarith only [h,s.card,hr,one_le_sqrt.mpr s.b.l1]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  exact le_of_eq (by field_simp; rw [sq_sqrt hl.le]; ring)

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
