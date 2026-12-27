module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Area
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Loud


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

variable {y A C D : ℝ}

lemma M_one (y) : 1 ≤ M y :=
  le_add_of_nonneg_right (log_nonneg (by linarith [abs_nonneg y]))
lemma M_pos (y) : 0 < M y := lt_of_lt_of_le zero_lt_one (M_one y)

lemma H_one (y) : 1 ≤ H y :=
  le_add_of_nonneg_right (log_nonneg (M_one y))
lemma H_pos (y) : 0 < H y := lt_of_lt_of_le zero_lt_one (H_one y)

lemma H_pow (d : ℕ) : ∃ K > 0, ∀ y, H y ^ d ≤ K * M y := by
  refine ⟨exp 1 * d.factorial, by positivity, fun y => ?_⟩
  apply ((div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (H_pos y).le d)).trans
  rw [H, exp_add, exp_log (M_pos y)]
  exact le_of_eq (by ring)

lemma M_height (hR : 1 ≤ R) (hy : |y| ≤ R) : M y ≤ 3 + log R := by
  have hp : 0 < R := by linarith
  have ht : log (2+|y|) ≤ log (3*R) := by gcongr; linarith
  rw [log_mul (by norm_num) hp.ne'] at ht
  unfold M
  linarith [log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num)]

def axis (y : ℝ) : ℂ := Complex.I * y

private lemma mass_nn (b : ℂ → ℝ) (s : Set ℂ) : 0 ≤ mass b s :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _

lemma of_full (f : Full P) : FiniteGrowth P := by
  refine ⟨?_, f.atomic, ?_⟩
  · obtain ⟨d,C,hc,hC⟩ := f.loud
    have cp : 0 < C := by linarith
    have ev : ∀ᶠ R in atTop,
        mass (residue P) (closedBall 0 R) ≤ (2*C)*R^2 ∧
        (∫ z in closedBall 0 R, |P z|) ≤ (2*C)*R^4 := by
      filter_upwards [eventually_ge_atTop (C * H 0 ^ d), eventually_ge_atTop (M 0)]
        with R hR hM
      have hp := lt_of_lt_of_le (M_pos 0) hM
      obtain ⟨hm,ha⟩ := hC 0 R hR
      rw [Complex.ofReal_zero,mul_zero] at hm ha
      have le : R + M 0 ≤ 2*R := by linarith
      exact ⟨hm.trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)),
        ha.trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))⟩
    exact DiskQuadratic.of_atomic f.atomic
      ((bigO_pow (fun _ => integral_nonneg fun _ => abs_nonneg _) _).mpr
        ⟨_, ev.mono fun _ he => he.2⟩)
      ((bigO_pow (fun _ => mass_nn ..) _).mpr ⟨_, ev.mono fun _ he => he.1⟩)
  · obtain ⟨d,C,_,hc⟩ := f.cubic
    constructor
    · intro z; simpa using (f.atomic.at_point z).eventually_residue
    · refine (bigO_pow (fun _ => Nat.cast_nonneg _) _).mpr ⟨C, ?_⟩
      filter_upwards [eventually_ge_atTop (C * M 0 ^ d)] with R hR
      simpa using hc 0 R hR

def ScaleOK (C : ℝ) (d : ℕ) (y R : ℝ) :=
  1 ≤ R ∧ (y = 0 ∨ C * H y ^ d ≤ R)

lemma control_loud (hl : Loud P) :
    ∃ C d, 1 ≤ C ∧ 1 ≤ d ∧ ∀ y R, ScaleOK C d y R →
      h.Control (axis y) R (C * (M y + R)) := by
  obtain ⟨d,C,hc,hC⟩ := hl
  obtain ⟨D,hd,hD⟩ := h.control_zero
  refine ⟨C+D,d+1,by linarith,by omega, ?_⟩
  rintro y R ⟨hR,hy⟩
  have cp : 0 < C := by linarith
  have p : 0 < R := by linarith
  have m := M_pos y
  rcases hy with he|le
  · subst y
    rw [axis,Complex.ofReal_zero,mul_zero]
    have hold := hD R hR
    have le : D*R ≤ (C+D)*(M 0 + R) := by gcongr <;> linarith
    exact ⟨p, hold.bound.trans (by gcongr), hold.area.trans (by gcongr)⟩
  · have hp := H_pos y
    have ho := H_one y
    have cd : C ≤ C+D := by linarith
    have ge : C * H y ^ d ≤ R := le_trans (by gcongr; omega) le
    obtain ⟨hm,ha⟩ := hC y R ge
    rw [h.mass_eq_weight] at hm
    have le' : C*(M y + R) ≤ (C+D)*(M y + R) := by gcongr
    refine ⟨p, hm.trans ?_, ha.trans ?_⟩
    · apply le_trans _ (mul_le_mul_of_nonneg_right le' p.le)
      unfold M; exact le_of_eq (by ring)
    · apply le_trans _ (mul_le_mul_of_nonneg_right le' (by positivity))
      unfold M; exact le_of_eq (by ring)

include h

lemma fractions (hl : Loud P) : LocalFractions (regular P) (residue P) (Q P) := by
  obtain ⟨C,d,hc,hd,hC⟩ := h.control_loud hl
  let D := (2+2*areaConst)*C
  have ap := areaConst_pos
  have tp := tailConst_pos
  have cp : 0 < C := by linarith
  have cd : C ≤ D := le_mul_of_one_le_left cp.le (by linarith)
  refine ⟨D,d,fun j => j.factorial * 2^j * tailConst * (2*C),
    hc.trans cd, hd, fun y R hR hy => ?_⟩
  have rp : 0 < R := by linarith
  have gt : R ≤ 2*R := by linarith
  have mp := M_pos y
  have hp := H_pos y
  have ok : ScaleOK C d y R :=
    ⟨hR, hy.imp_right fun le => le_trans (by gcongr) le⟩
  have g := hC y R ok
  have g₂ := hC y (2*R) ⟨hR.trans gt, ok.2.imp_right fun le => le.trans gt⟩
  have sub : disk y R ⊆ disk y (2*R) := closedBall_subset_closedBall gt
  have w : C*(M y + 2*R) ≤ 2*C*(M y + R) := by nlinarith
  constructor
  · unfold mass disk
    have e : (fun z => |regular P z| + R*‖Q P z‖)
        =ᵐ[volume.restrict (disk y R)] (fun z => |P z| + R*‖Q P z‖) := by
      filter_upwards [ae_restrict_of_ae h.atomic.ae_regular_univ] with z hz
      rw [hz]
    unfold disk at e
    rw [h.mass_eq_weight, integral_congr_ae e, integral_add
      (h.atomic.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall ..)).abs
      ((h.Q_local.integrableOn_isCompact (isCompact_closedBall ..)).norm.const_mul R),
      integral_const_mul]
    have aq := g₂.Q_area.trans (show _ ≤ areaConst * (2*C*(M y + R))*R^2 by gcongr)
    apply (add_le_add g.bound (div_le_div_of_nonneg_right
      (add_le_add g.area (mul_le_mul_of_nonneg_left aq rp.le)) (sq_nonneg _))).trans
    apply le_of_eq
    unfold D; field_simp; ring
  · refine ⟨_, (h.tail_analytic _ _).mono sub, fun z hz hr => ?_, fun j z hz => ?_⟩
    · unfold disk
      rw [h.partial_fraction (sub hz) hr, h.sum_disk (fun w hw => by simp [hw]), add_comm]
    · have sub' : closedBall z (R/2) ⊆ disk y (3*(2*R)/4) := by
        apply closedBall_subset_closedBall'
        unfold disk at hz
        rw [mem_closedBall] at hz
        linarith
      apply (cauchy j (show 0 < R/2 by positivity)
        ((h.tail_analytic _ _).mono (sub'.trans (closedBall_subset_closedBall (by linarith))))
        (fun _ h => g₂.tail_le (sub' h))).trans
      calc
        _ ≤ j.factorial * (tailConst * (2*C*(M y + R))) / (R/2)^j := by gcongr
        _ = _ := by rw [div_pow,div_div_eq_mul_div]; ring

private def box (A R : ℝ) := {z : ℂ | |z.im| ≤ R ∧ |z.re| ≤ A}

/-- Strip cover with step s, using disks of radius r. -/
private lemma cover (hR : 0 < R) {s r B : ℝ} (sp : 0 < s) (hr : A + s ≤ r)
    (hb : ∀ y, |y| ≤ R → h.weight (axis y) r ≤ B) :
    mass (residue P) (box A R) ≤ (⌊2*R/s⌋₊ + 1 : ℝ) * B := by
  classical
  let F := (h.atoms (A+R)).filter (· ∈ box A R)
  have mem z : z ∈ F ↔ z ∈ box A R ∧ residue P z ≠ 0 := by
    rw [Finset.mem_filter,h.mem_atoms]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add h.1.2 h.1.1), h.2⟩, h.1⟩⟩
  have e : mass (residue P) (box A R) = ∑ z ∈ F, |residue P z| :=
    finsum_mem_eq_sum_of_subset _
      (fun z hz => (mem z).mpr ⟨hz.1, fun he => hz.2 (by simp [he])⟩)
      (fun z hz => ((mem z).mp hz).1)
  let t := Finset.range (⌊2*R/s⌋₊ + 1)
  let index (z : ℂ) := ⌊(z.im+R)/s⌋₊
  have maps z (hz : z ∈ F) : index z ∈ t := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_mono
    gcongr
    linarith [(abs_le.mp ((mem z).mp hz).1.1).2]
  rw [e, ← Finset.sum_fiberwise_of_maps_to maps]
  apply (Finset.sum_le_card_nsmul _ _ B ?_).trans
  · simp [t]
  intro i hi
  let y := i*s-R
  have hy : |y| ≤ R := by
    rw [Finset.mem_range,Nat.lt_succ_iff] at hi
    have hi' : (i:ℝ)*s ≤ 2*R :=
      (le_div_iff₀ sp).mp ((Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)))
    exact abs_le.mpr ⟨by unfold y; linarith [show 0 ≤ (i:ℝ)*s by positivity],
      by unfold y; linarith⟩
  apply le_trans _ (hb y hy)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro z hz
  obtain ⟨hz,ei⟩ := Finset.mem_filter.mp hz
  obtain ⟨⟨im,re⟩,hne⟩ := (mem z).mp hz
  refine h.mem_diskAtoms.mpr ⟨?_,hne⟩
  have band : |z.im - y| ≤ s := by
    have hp : 0 ≤ z.im + R := by linarith [(abs_le.mp im).1]
    have lo : (index z : ℝ)*s ≤ z.im+R :=
      (le_div_iff₀ sp).mp (Nat.floor_le (by positivity))
    have hi : z.im+R < ((index z : ℝ)+1)*s :=
      (div_lt_iff₀ sp).mp (Nat.lt_floor_add_one _)
    rw [ei] at lo hi
    unfold y
    rw [abs_le]; constructor <;> linarith
  rw [mem_closedBall,dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact le_trans (by simpa [axis] using add_le_add re band) hr

lemma strip (hl : Loud P) :
    ∃ C : ℝ, ∀ A R : ℝ, 1 ≤ A → A ≤ R →
      mass (residue P) {z | |z.im| ≤ R ∧ |z.re| ≤ A} ≤ C * R * (A + log R) := by
  obtain ⟨C,d,hc,_,hC⟩ := h.control_loud hl
  obtain ⟨K,hk,hK⟩ := H_pow d
  have cp : 0 < C := by linarith
  let D := 2 + C*K*3
  have d2 : 2 ≤ D := le_add_of_nonneg_right (by positivity)
  have dp : 0 < D := by linarith
  refine ⟨4*C*(3+D)*D, fun A R ha hR => ?_⟩
  have hr := ha.trans hR
  have rp : 0 < R := by linarith
  let s := A + log R
  have hs : A ≤ s := le_add_of_nonneg_right (log_nonneg hr)
  have sp : 0 < s := by linarith
  have large : A+s ≤ D*s := by nlinarith
  have bd y (hy : |y| ≤ R) : h.weight (axis y) (D*s) ≤ C*(3+D)*D*s^2 := by
    have mp := M_pos y
    have ht : M y ≤ 3*s := (M_height hr hy).trans (by unfold s; linarith [log_nonneg hr])
    have sc : ScaleOK C d y (D*s) := by
      refine ⟨by linarith, .inr ?_⟩
      calc
        _ ≤ C*(K*(3*s)) := by gcongr; exact (hK y).trans (by gcongr)
        _ ≤ D*s := by unfold D; nlinarith
    apply (hC _ _ sc).bound.trans
    calc
      _ ≤ C*(3*s + D*s)*(D*s) := by gcongr
      _ = _ := by ring
  have ns : (⌊2*R/s⌋₊ + 1 : ℝ)*s ≤ 4*R := by
    rw [add_mul,one_mul]
    have le : (⌊2*R/s⌋₊:ℝ)*s ≤ 2*R :=
      (le_div_iff₀ sp).mp (Nat.floor_le (by positivity))
    unfold s at *
    linarith [log_le_sub_one_of_pos rp]
  apply (h.cover rp sp large bd).trans
  calc
    _ = (⌊2*R/s⌋₊ + 1 : ℝ)*s * (C*(3+D)*D*s) := by ring
    _ ≤ 4*R * (C*(3+D)*D*s) := by gcongr
    _ = _ := by unfold s; ring

omit h in
lemma geometry (f : Full P) (g : Calm P) :
    Geometry (regular P) (residue P) (Q P) := by
  have h := of_full f
  have atz := f.atomic.at_point
  exact {
    flecks := ⟨fun _ => h.cubic.finite_inter (isCompact_closedBall ..), h.cubic.count⟩
    initial_zero := fun _ => g.zero
    harmonic := fun z hz => (atz z).harmonic_regular_iff.mpr (by simpa using hz)
    integrable := ⟨h.atomic.locallyIntegrable.congr h.atomic.ae_regular_univ, h.Q_local⟩
    meromorphic := Q_meromorphic h.atomic
    analytic := fun z hz => (Q_analyticAt_iff (atz z)).mpr (by simpa using hz)
    simple := fun z => Q_order (atz z)
    residue := fun z => Q_tendsto (atz z)
    proximity := h.proximity_growth
    characteristic := h.characteristic_growth
    quadratic := h.slope_two
    signed := by
      obtain ⟨K,_,hk⟩ := h.signed_bound
      refine isBigO_iff.mpr ⟨K, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with R hR
      rw [h.sum_disk (fun z hz => by simp [hz]), norm_one, mul_one]
      exact hk R hR
    fractions := h.fractions f.loud
    cubic := f.cubic
    strip := h.strip f.loud
  }

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
