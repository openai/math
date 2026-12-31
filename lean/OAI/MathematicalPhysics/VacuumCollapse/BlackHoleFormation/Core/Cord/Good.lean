module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Persistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Good-set comparison
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar SmoothBranching.World
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-!
## Horizon parametrization

We use the same angular parametrization as in
`Graph.SceneSolver`, now for arbitrary valid edges.
-/

section

open SmoothBranching.SphereField

namespace Sturdy

variable [SpeedAPI] [Sheet.BridgeAPI]
variable {g : Met} {k : ℕ} (f : Sturdy k g)

include f

/-- Parametrization costs one order. -/
public lemma basic {j : ℕ} (hj : 1 ≤ j) (le : j + 1 ≤ k) :
    (bow g).Basic j univ := by
  have le₁ : (j : ℕ∞ω) ≤ k := Nat.cast_le.mpr (by omega)
  have cap : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have cd : ContDiff ℝ j ((hull g).B g) := by
    refine HJ.Ambient.contDiff_B cap fun t x hx => ?_
    have nz := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
    exact (angular_cd cap nz (f.reg.pos trivial hx)
      (f.nice.high.of_le le₁).contDiffAt (f.nice.sliced _) _).comp (t, x)
      (jet_cd f.cd.contDiffAt (by exact_mod_cast le))
  have w : SphereField.Good ((hull g).B g) j univ :=
    { f.front.field with
      cd := fun _ _ => cd.contDiffAt
      one_le := by exact_mod_cast hj
      le_infty := cap }
  exact ⟨f.reg.of_le le₁, fun _ hx => (f.bounds hx).1, fun _ hx => (f.bounds hx).2,
    rad_angle _, w.cd_φ, w.cd_label, w.rad_φ, w.rad_label, w.label_φ, w.φ_label,
    fun _ => φ_zero ..⟩

public lemma basic_one : (bow g).Basic 1 univ := by
  have f₂ : Sturdy 2 g :=
    ⟨⟨f.nice.toSafe, by simpa using f.nice.cd⟩, f.edge, by simpa using f.edge.reg⟩
  simpa using f₂.basic le_rfl le_rfl

public lemma null : (bow g).Null g univ := by
  refine ⟨f.front.outflow, ?_⟩
  intro t x ht hx
  let B := (hull g).B g
  let q := (t, φ B (t, x))
  have w := f.front.field
  have hq : rad q.2 = 1 := w.rad_φ ht hx
  have r : (lip g).Reg 1 univ := f.basic_one.reg
  have d : HasDerivAt (fun u => (bow g).cyl (u, x))
      (fderiv ℝ (lip g).pt q (1, B q)) t :=
    ((r.cd_pt ht hq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (w.hasDerivAt_φ ht hx))
  have b : B q = angular g ((lip g).jet q) := HJ.Ambient.B_eq hq
  have lift := lift_angular hq (r.pos ht hq) ((r.cd ht hq).differentiableAt one_ne_zero)
    (f.nice.sliced _) (f.front.null q hq)
  rw [d.deriv, b, lift]
  exact (optimal_jet hq (r.pos ht hq) (f.nice.sliced _)).causal

public lemma past [Lor.PathTheory] {s t : ℝ} (le : s ≤ t) {x : V 3} (hx : rad x = 1) :
    ∃ y, rad y = 1 ∧ Travel g ((lip g).pt (s, y)) ((lip g).pt (t, x)) := by
  have b := f.basic_one
  let z := (bow g).label (t, x)
  have hz := b.rad_label (mem_univ t) hx
  have e : (bow g).flow (t, z) = x := b.flow_label trivial hx
  refine ⟨_, b.rad_flow (mem_univ s) hz, ?_⟩
  rw [show (lip g).pt (t, x) = (bow g).cyl (t, z) from
    (congrArg (fun x => (lip g).pt (t,x)) e).symm]
  exact Lor.Causal.of_deriv (q := fun u => (bow g).cyl (u, z)) le
    (fun u _ => b.diff_cyl one_ne_zero trivial hz)
    (fun u _ => (b.cyl_mem (mem_univ u) hz).2)
    (fun u _ => f.null.causal trivial hz)

end Sturdy

end

/-!
## Finite dependence on the past

If two regular metrics agree below a time, their edges agree there
by intrinsic characterization. For metrics with a kick we also have
a quantitative comparison of the horizon radii, given initial coarse
closeness.
-/

section

variable {g g' : Met} {k k' : ℕ} {t : ℝ} {x : V 3}

lemma gap_across (f' : Sturdy k' g') (hx : rad x = 1) :
    (hull g).gap ((lip g').pt (t, x)) = (lip g').r (t, x) - (lip g).r (t, x) := by
  rw [← lip_gap, RadGraph.gap, f'.reg.rad_pt trivial hx, f'.reg.base_pt trivial hx]

variable [Lor.PathTheory] [SpeedAPI] [Sheet.BridgeAPI]

lemma past_le (f : Sturdy k g) (f' : Sturdy k' g') (eq : EqOn g g' (chamber (Iic t)))
    (hx : rad x = 1) : (lip g).r (t, x) ≤ (lip g').r (t, x) := by
  by_contra! lt
  obtain ⟨T, hT⟩ := f.edge.finite ((lip g').pt (t,x))
    ((gap_across f' hx).trans_lt (sub_neg.mpr lt))
  obtain ⟨s, hs⟩ := exists_lt (min T t)
  obtain ⟨hsT, hst⟩ := lt_min_iff.mp hs
  obtain ⟨y, -, c⟩ := f'.past hst.le hx
  refine hsT.not_ge (hT ((lip g').pt (s, y)) ?_)
  have c' := c.slice f'.nice.toSafe (I := Iic t) ordConnected_Iic hst.le (le_refl t)
  refine (c'.change fun p hp v hv => ?_).mono fun _ hp => hp.2
  change (Cone.ofSlice (g p)).causal v
  rw [eq hp]
  exact hv

public lemma Sturdy.eq_of_past (f : Sturdy k g) (f' : Sturdy k' g')
    (eq : EqOn g g' (chamber (Iic t))) (hx : rad x = 1) :
    (lip g).r (t, x) = (lip g').r (t, x) :=
  le_antisymm (past_le f f' eq hx) (past_le f' f eq.symm hx)

variable {d ε : ℝ} {n : ℕ}

lemma gain (f' : Sturdy k' g') (pos : 0 < d) (kick : Kick g (hull g) d)
    (coarse : ∀ t x, rad x = 1 → (lip g).r (t,x) - (lip g').r (t,x) ≤ d)
    (hx : rad x = 1) (hp : 0 < ε) (hn : d < 2^n * ε)
    (close : Close (Icc (t - n*d⁻¹) t) g g' (d*ε)) :
    (lip g).r (t,x) - (lip g').r (t,x) < ε := by
  induction n generalizing ε t x with
  | zero => exact (coarse t x hx).trans_lt (by simpa using hn)
  | succ n ih =>
    by_contra! miss
    obtain ⟨D, ⟨lo, hi⟩, step⟩ := kick t
    have le : t - D ≤ t := sub_le_self _ (zero_le_one.trans lo)
    obtain ⟨y, hy, path⟩ := f'.past le hx
    have sub : t - ↑(n+1 : ℕ) * d⁻¹ ≤ t - D - n*d⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _), ← sub_sub]
      gcongr
    have sub' := sub.trans (sub_le_self _ (by positivity))
    have b := step ε ⟨hp, miss.trans (coarse t x hx)⟩ g' f'.nice.toSafe
      (close.mono (Icc_subset_Icc sub' le_rfl) le_rfl) _ _ path rfl rfl
    rw [gap_across f' hx, gap_across f' hy, ← neg_sub, neg_le_neg_iff] at b
    have lower := b miss
    rw [← neg_sub, neg_le_neg_iff] at lower
    rw [pow_succ, mul_assoc] at hn
    exact lower.not_gt (ih hy (by positivity) hn
      (close.mono (Icc_subset_Icc sub le)
        (mul_le_mul_of_nonneg_left (by linarith only [hp]) pos.le)))

public lemma lip_compare (f : Sturdy k g) (f' : Sturdy k' g') (pos : 0 < d)
    (kick : Kick g (hull g) d) (kick' : Kick g' (hull g') d)
    (coarse : ∀ t x, rad x = 1 → dist ((lip g).r (t,x)) ((lip g').r (t,x)) ≤ d)
    (hx : rad x = 1) (hp : 0 < ε) (hn : d < 2^n * ε)
    (close : Close (Icc (t - n*d⁻¹) t) g g' (d*ε)) :
    dist ((lip g).r (t,x)) ((lip g').r (t,x)) < ε := by
  simp only [Real.dist_eq, abs_sub_le_iff] at coarse
  refine abs_sub_lt_iff.mpr ⟨?_, ?_⟩
  · exact gain f' pos kick (fun t x hx => (coarse t x hx).1) hx hp hn close
  · exact gain f pos kick' (fun t x hx => (coarse t x hx).2) hx hp hn close.symm

end

/-!
## Response within the good set

By short-window comparison and uniform high jet estimates,
the profile varies continuously. We also give a past comparison
used later to prove an echo decay estimate.
-/

section

variable {k : ℕ} {base g g' : Met} {b : Constants} {t : ℝ}

public lemma Good.lipschitz (ok : Good k base b g) (hk : 1 ≤ k) :
    LipschitzWith b.C (lip g).r :=
  lipschitzWith_of_nnnorm_fderiv_le
    ((ok.cd.of_le (by exact_mod_cast hk)).differentiable one_ne_zero)
    (fun y => (fderiv_le_jnorm hk).trans (ok.bound y))

open SmoothBranching.Graph.HJ.Ambient in
private lemma ambient {a : ℝ} (pos : 0 < a)
    (unit : ∀ x, rad x = 1 → dist ((lip g).r (t,x)) ((lip g').r (t,x)) < a)
    (x : V 3) :
    dist ((lip g).r (t,x)) ((lip g').r (t,x)) < 2*a := by
  by_cases z : chi x = 0
  · have e (g) : (lip g).r (t,x) = 0 := ext_zero z
    rw [e, e, dist_self]
    exact mul_pos (by norm_num) pos
  have low : rad x ≤ 2 := by
    by_contra! h
    exact z (chi_zero ((show (1:ℝ)/2 ≤ rad x - 1 by linarith only [h]).trans (le_abs_self _)))
  have hi : ‖chi x‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (chi_nonneg x)]
    exact (mul_le_of_le_one_left (rad_nonneg _) bump.le_one).trans low
  have hx := rad_dir (chi_ne_zero_imp z)
  have e (g) : (lip g).r (t,x) = chi x • (lip g).r (t,dir x) :=
    congrArg (chi x • ·) (Sheet.ext_radius (h := hull g) (q := (t,dir x)) hx).symm
  rw [e g, e g', dist_smul₀]
  exact (mul_le_mul_of_nonneg_right hi dist_nonneg).trans_lt
    (mul_lt_mul_of_pos_left (unit _ hx) (by norm_num))

variable [Lor.PathTheory] [SpeedAPI] [Sheet.BridgeAPI]

private lemma respond {a : ℝ} (pos : 0 < a) :
    ∃ D : ℝ, ∀ {g g' : Met}, Good k base b g → Good k base b g' →
      Close (Icc (t-D) t) g g' (b.d*(a/2)) →
      ∀ x, dist ((lip g).r (t,x)) ((lip g').r (t,x)) < a := by
  obtain ⟨n, hi⟩ := pow_unbounded_of_one_lt (b.d/(a/2)) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n * b.d⁻¹, ?_⟩
  intro g g' ok ok' close x
  have hp := half_pos pos
  exact (ambient hp (fun _ u =>
    lip_compare ok.toSturdy ok'.toSturdy b.pos ok.kick ok'.kick (ok.apart ok')
      u hp ((div_lt_iff₀ hp).mp hi) close) x).trans_eq (by rw [two_mul, add_halves])

public lemma Good.respond_past (ok : Good k base b g) (ok' : Good k base b g')
    {a : ℝ} (pos : 0 < a) (close : Close (Iic t) g g' (b.d*(a/2))) (x : V 3) :
    dist ((lip g).r (t,x)) ((lip g').r (t,x)) < a :=
  respond pos |>.choose_spec ok ok' (close.mono Icc_subset_Iic_self le_rfl) x

public theorem continuous_good {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → Met} {m : ℕ∞ω} {j : ℕ} (le : j < k)
    (ok : Good k base b g)
    (often : ∀ᶠ i in l, Good k base b (f i))
    (vary : TendsCOn m l f g univ) (y) :
    TendsCAt j l (fun i => (lip (f i)).r) (lip g).r y := by
  refine TendsCAt.ascoli_of_pointwise (B := b.C) ?_ (.of_forall ?_)
  · filter_upwards [tendsto_fst.eventually often] with z hz
    exact ⟨(hz.cd.of_le (by exact_mod_cast le)).contDiffAt,
      (jnorm_mono le).trans (hz.bound z.2)⟩
  rintro ⟨t,x⟩
  refine Metric.tendsto_nhds.mpr fun a pos => ?_
  obtain ⟨D, test⟩ := respond (k := k) (base := base) (b := b) (t := t) pos
  have U := (vary.mono (subset_univ _)).tendstoUniformlyOn
    (compact_box (isCompact_Icc (a := t-D) (b := t)))
  filter_upwards [often, Metric.tendstoUniformlyOn_iff.mp U _ (mul_pos b.pos (half_pos pos))]
    with i hit h
  exact test hit ok (fun p hp => ((dist_comm ..).trans_lt (h p hp)).le) x

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord
