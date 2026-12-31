module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Transport
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Sequences
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.AnalyticEquations

/-!
# Equations for exponential tracking (Lemma 7.5)

Local graph construction via sequences on the half line.
Analytic dependence on poses uses the sequence-valued orbit result.
-/

open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
namespace Spectral.HalfLine
open scoped Analysis.NormEstimates.FastNormed Topology
open BoundedContinuousFunction

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "S" => (ℕ →ᵇ X)

/-!
## Inverting the linear recurrence on a half-line

The input is a low initial vector and a source sequence. Sequences
already include the weight `t^n`. We propagate on low modes by the
causal convolution (inverting `1 - L` with `L` a forward-in-time shift times
`t M Q`); on high modes by the anti-causal one (opposite shift times
`t⁻¹ B`). See `Sequences.unit_weighted` for invertibility via geometric
series.
-/

section
open Sequences
variable {M : X →L[ℝ] X} (d : Split M .all) {r t : ℝ}

theorem low (ht : 1 < t) (x : S)
    (h : ∀ n : ℕ, t⁻¹ • x (n+1) = M (x n)) : d.P (x 0) = 0 := by
  have he (n : ℕ) : (M ^ n) (x 0) = (t⁻¹)^n • x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ← h, pow_succ, mul_smul]
  have hp : 0 < t⁻¹ := by positivity
  refine d.mem_S_iff.mpr ⟨_, hp, inv_lt_one_of_one_lt₀ ht, ‖x‖, norm_nonneg _, fun n => ?_⟩
  beta_reduce
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (x.norm_coe_le_norm _) (by positivity)

theorem unique (ht : 1 < t) (x y : S) (h0 : d.Q (x 0) = d.Q (y 0)) (s : S)
    (hx : ∀ n : ℕ, t⁻¹ • x (n+1) = M (x n) + s n)
    (hy : ∀ n : ℕ, t⁻¹ • y (n+1) = M (y n) + s n) :
    x = y := by
  let z := x - y
  have hz (n : ℕ) : t⁻¹ • z (n+1) = M (z n) := by
    simp [z, smul_sub, hx, hy]
  rw [← sub_eq_zero]
  suffices ∀ n, z n = 0 from ext this
  intro n
  induction n with
  | zero =>
    have he : d.Q (z 0) = 0 := by simp [z, h0]
    rw [← d.Q_add_P (z 0), low d ht z hz, he, add_zero]
  | succ n ih =>
    exact (smul_eq_zero_iff_right (by positivity : t⁻¹ ≠ 0)).mp (by rw [hz, ih, map_zero])

theorem inverse {L : S →L[ℝ] S} (h : IsUnit (1 - L)) :
    ∃ u : S →L[ℝ] S, ∀ x, u x = L (u x) + x := by
  obtain ⟨v, hv, _⟩ := isUnit_iff_exists.mp h
  exact ⟨v, fun x => sub_eq_iff_eq_add'.mp (DFunLike.congr_fun hv x)⟩

def prev : ℕ → Option ℕ
  | 0 => none
  | n+1 => some n

theorem prepend (t : ℝ) :
    ∃ A : X × S →L[ℝ] S, (∀ v s, A (v,s) 0 = v) ∧ (∀ v s n, A (v,s) (n+1) = t • s n) := by
  let a : ℕ → X →L[ℝ] X
    | 0 => 1
    | _+1 => 0
  have ha (n) : ‖a n‖ ≤ 1 := by
    cases n
    · exact (a 0).opNorm_le_bound zero_le_one (fun x => by simp [a])
    · simp [a]
  let b := family a zero_le_one ha
  refine ⟨b ∘L .fst .. + t • ((pull prev) ∘L .snd ..), ?_, ?_⟩
  · intro v s
    show v + t • pull prev s 0 = _
    rw [pull_none (show prev 0 = none from rfl), smul_zero, add_zero]
  · intro v s n
    show 0 + t • pull prev s (n+1) = _
    rw [pull_some (show prev (n+1) = some n from rfl), zero_add]

variable [CompleteSpace X]

theorem causal (ht : 1 < t) (hr : 0 < r) (htr : t * r < 1)
    (h : Rate (fun n => M ^ n * d.Q) r) :
    ∃ L : X × S →L[ℝ] S, ∀ v s, d.Q (L (v,s) 0) = d.Q v ∧
      ∀ n, t⁻¹ • L (v,s) (n+1) = M (L (v,s) n) + d.Q (s n) := by
  obtain ⟨A, h0, hA⟩ := prepend (X := X) t
  obtain ⟨u, hu⟩ := inverse (unit_weighted M d.Q d.QQ d.MQ (by positivity) hr.le htr h prev)
  refine ⟨post d.Q ∘L u ∘L A, fun v s => ?_⟩
  let x := u (A (v,s))
  let w := post (t • (M * d.Q)) x
  have he (n) : x n = pull prev w n + A (v,s) n :=
    DFunLike.congr_fun (hu (A (v,s))) n
  have hx : x 0 = v := by
    rw [he, pull_none (show prev 0 = none from rfl), h0, zero_add]
  refine ⟨?_, fun n => ?_⟩
  · show (d.Q * d.Q) (x 0) = _
    rw [d.QQ, hx]
  · show t⁻¹ • d.Q (x (n+1)) = (M * d.Q) (x n) + _
    have hw : w n = t • (M * d.Q) (x n) := rfl
    rw [he, hA, pull_some (show prev (n+1) = some n from rfl), hw, ← smul_add, map_smul,
      inv_smul_smul₀ (by positivity), map_add, ← mul_apply_eq_comp,
      ← mul_assoc, ← d.MQ.eq, mul_assoc, d.QQ]

theorem anti (ht : 1 < t) :
    ∃ L : S →L[ℝ] S, ∀ s, d.Q (L s 0) = 0 ∧
      ∀ n, t⁻¹ • L s (n+1) = M (L s n) + d.P (s n) := by
  let φ := fun n : ℕ => some (n+1)
  obtain ⟨r, hr, hr'⟩ := exists_between ht
  have h := unit_weighted d.B d.P d.PP (d.BP.trans d.PB.symm)
    (by positivity) (by positivity)
    ((inv_mul_lt_one₀ (by positivity)).mpr hr') (d.back r hr) φ
  rw [d.BP] at h
  obtain ⟨u, hu⟩ := inverse h
  refine ⟨-(post d.B * u), fun s => ⟨?_, fun n => ?_⟩⟩
  · show d.Q (-d.B (u s 0)) = 0
    rw [d.Q_apply, map_neg, ← mul_apply_eq_comp, d.PB, sub_self]
  · have he : u s n = pull φ (post (t⁻¹ • d.B) (u s)) n + s n :=
      DFunLike.congr_fun (hu s) n
    rw [pull_some (show φ n = some (n+1) from rfl)] at he
    change u s n = t⁻¹ • d.B (u s (n+1)) + s n at he
    show t⁻¹ • (-d.B (u s (n+1))) = M (-d.B (u s n)) + _
    rw [smul_neg, map_neg, ← mul_apply_eq_comp, d.MB, he, map_add d.P, map_smul,
      ← mul_apply_eq_comp, d.PB]
    abel

theorem linear (ht : 1 < t) (hr : 0 < r) (htr : t * r < 1)
    (h : Rate (fun n => M ^ n * d.Q) r) :
    ∃ L : X × S →L[ℝ] S, (∀ v, d.P (L (v,0) 0) = 0) ∧
      ∀ v s x, x = L (v,s) ↔ d.Q (x 0) = d.Q v ∧ ∀ n, t⁻¹ • x (n+1) = M (x n) + s n := by
  obtain ⟨A, ha⟩ := causal d ht hr htr h
  obtain ⟨B, hb⟩ := anti d ht
  let L := A + B ∘L .snd ..
  have he (v s n) : L (v,s) n = A (v,s) n + B s n := rfl
  have hz (v s) : d.Q (L (v,s) 0) = d.Q v := by
    rw [he, map_add, (ha v s).1, (hb s).1, add_zero]
  have hl (v s n) : t⁻¹ • L (v,s) (n+1) = M (L (v,s) n) + s n := by
    rw [he, smul_add, (ha v s).2 n, (hb s).2 n, he, map_add, add_add_add_comm, d.Q_add_P]
  refine ⟨L, fun v => low d ht _ (by simpa using hl v 0), fun v s x => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨hz v s, hl v s⟩
  · exact fun ⟨h0, hx⟩ => unique d ht x _ (h0.trans (hz v s).symm) s hx (hl v s)

end

/-!
## Solving the nonlinear recurrence

Given a reference sequence near the base point and a small low
initial value, solve for a small sequence in exponentially weighted norm
following the recurrence for differences. By analytic IFT: the
equation written with the half-line inverse has derivative identity,
since the substitution of nonlinear remainders has zero derivative.
-/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem solve [CompleteSpace X] [CompleteSpace Y] (L : X × Y →L[ℝ] Y)
    {R : Y × Y → Y} (ha : AnalyticAt ℝ R 0) (hz : R 0 = 0)
    (hd : HasFDerivAt R (0 : Y × Y →L[ℝ] Y) 0) :
    ∃ f : X × Y → Y, f 0 = 0 ∧ AnalyticAt ℝ f 0 ∧
      (∀ p, fderiv ℝ f 0 p = L (p.1,0)) ∧
      (∀ᶠ z : (X × Y) × Y in 𝓝 0, f z.1 = z.2 ↔ z.2 = L (z.1.1, R (z.1.2,z.2))) := by
  let F (z : (X × Y) × Y) := z.2 - L (z.1.1, R (z.1.2,z.2))
  have hf : AnalyticAt ℝ F (0,0) :=
    analyticAt_snd.sub ((L.analyticAt _).comp ((analyticAt_fst.comp analyticAt_fst).prod
      (ha.comp_of_eq ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd) rfl)))
  have h0 : F (0,0) = 0 := by
    show 0 - L (0,R 0) = _
    rw [hz, Prod.mk_zero_zero, map_zero, sub_zero]
  let b : (X × Y) × Y →L[ℝ] Y × Y :=
    ((ContinuousLinearMap.snd ..) ∘L .fst ..).prod (.snd ..)
  have dh : HasFDerivAt R (0 : Y × Y →L[ℝ] Y) (b (0,0)) := hd
  have df := (ContinuousLinearMap.snd ..).hasFDerivAt.sub (L.hasFDerivAt.comp _
    (((ContinuousLinearMap.fst ..) ∘L .fst ..).hasFDerivAt.prodMk (dh.comp _ b.hasFDerivAt)))
  have hi : fderiv ℝ (fun y => F (0,y)) 0 = .id ℝ Y := by
    refine (df.comp 0 (f := fun y => (0,y)) (hasFDerivAt_prodMk_right _ _)).fderiv.trans ?_
    ext y
    show y - L 0 = y
    rw [map_zero, sub_zero]
  obtain ⟨f, hf0, hfa, _, he, hdf⟩ := analytic_solve hf h0 (by rw [hi]; exact Function.bijective_id)
  refine ⟨f, hf0, hfa, fun p => ?_, he.mono fun z h => h.symm.trans sub_eq_zero⟩
  rw [hdf, hi, ContinuousLinearMap.inverse_id, partial_left hf]
  have de := df.fderiv
  change fderiv ℝ F (0,0) = _ at de
  rw [de]
  show -(0 - L (p.1,0)) = _
  simp

variable {M : X →L[ℝ] X} {y : X} {G : X → X} {t : ℝ}

/-- Sequence `x`, unwound by removing weights, propagates differences
at the reference sequence `y+a`. The initial low projection is prescribed. -/
def Solution (d : Split M .all) (y : X) (G : X → X) (t : ℝ)
    (v : X) (a x : S) : Prop :=
  d.Q (x 0) = d.Q v ∧
    ∀ n, (t^(n+1))⁻¹ • x (n+1) =
      G (y + a n + (t^n)⁻¹ • x n) - G (y + a n)

structure Solver (d : Split M .all) (y : X) (G : X → X) (t : ℝ) where
  f : X × S → S
  zero : f 0 = 0
  analytic : AnalyticAt ℝ f 0
  tangent : ∀ p, d.P (fderiv ℝ f 0 p 0) = 0
  iff : ∀ᶠ z : (X × S) × S in 𝓝 0, f z.1 = z.2 ↔ Solution d y G t z.1.1 z.1.2 z.2

variable {d : Split M .all} (s : Solver d y G t)

theorem Solver.eventually :
    ∀ᶠ p in 𝓝 0, Solution d y G t p.1 p.2 (s.f p) := by
  have ht := Filter.tendsto_id.prodMk_nhds s.analytic.continuousAt.tendsto
  rw [s.zero] at ht
  filter_upwards [ht.eventually s.iff] with p hp
  exact hp.mp rfl

theorem Solver.bound : ∃ C ≥ 0, ∀ᶠ p in 𝓝 0, ‖s.f p‖ ≤ C * ‖p.1‖ := by
  obtain ⟨C, U, hU, hC⟩ := s.analytic.hasStrictFDerivAt.exists_lipschitzOnWith
  have ht : Filter.Tendsto (fun p : X × S => ((0:X),p.2)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  refine ⟨C, C.coe_nonneg, ?_⟩
  filter_upwards [hU, ht hU, (ht.prodMk_nhds tendsto_const_nhds).eventually s.iff]
    with p hp hp' he
  have hz : s.f (0,p.2) = 0 := he.mpr (by simp [Solution])
  simpa [hz, Prod.dist_eq] using hC.dist_le_mul p hp (0,p.2) hp'

variable [CompleteSpace X]

theorem remainder (ht : 1 < t) (hg : AnalyticAt ℝ G y) (hm : HasFDerivAt G M y) :
    ∃ R : S × S → S, R 0 = 0 ∧ AnalyticAt ℝ R 0 ∧ HasFDerivAt R (0 : S × S →L[ℝ] S) 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ n,
        M (z.2 n) + R z n = t^n • (G (y + z.1 n + (t^n)⁻¹ • z.2 n) - G (y + z.1 n)) := by
  obtain ⟨u, ha, hd, he⟩ := substitution_weighted hg hm (w := fun n : ℕ => (t^n)⁻¹)
    (fun _ => by positivity) (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ ht.le))
  let L : S × S →L[ℝ] S := Sequences.post M ∘L .snd ..
  refine ⟨_, ?_, ha.sub (L.analyticAt _), ?_, ?_⟩
  · have hu : u 0 = 0 := by ext n; simp [he.self_of_nhds n]
    simp [hu]
  · rw [← sub_self L]
    exact hd.sub L.hasFDerivAt
  · filter_upwards [he] with z hz n
    show M (z.2 n) + (u z n - M (z.2 n)) = _
    rw [add_sub_cancel, hz, inv_inv]

theorem exists_solver (d : Split M .all)
    (hg : AnalyticAt ℝ G y) (hm : HasFDerivAt G M y)
    {r : ℝ} (ht : 1 < t) (hr : 0 < r) (htr : t * r < 1)
    (h : Rate (fun n => M ^ n * d.Q) r) : Nonempty (Solver d y G t) := by
  obtain ⟨R, hz, ha, hd, he⟩ := remainder ht hg hm
  obtain ⟨L, h0, hl⟩ := linear d ht hr htr h
  obtain ⟨f, hf0, hfa, hfd, hfe⟩ := solve L ha hz hd
  refine ⟨f, hf0, hfa, fun p => by rw [hfd, h0], ?_⟩
  have hp : Filter.Tendsto (fun z : (X × S) × S => (z.1.2,z.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.snd.tendsto.prodMk_nhds continuousAt_snd
  filter_upwards [hfe, hp.eventually he] with z hfz hrz
  rw [hfz, hl, Solution]
  refine and_congr_right fun _ => forall_congr' fun n => ?_
  rw [hrz, inv_smul_eq_iff₀ (by positivity), inv_smul_eq_iff₀ (by positivity), pow_succ',
    mul_smul]

end

/-!
## Local tracking graph

Apply the weighted sequence solver at the half-orbit lifted analytically
from a pose chart. Impose that the initial difference equals the solver's
initial value (it suffices to impose this on the nondecaying projection).
Compare the weighted orbits to continuous time shadows via uniform
one-period estimates.
-/

open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp
  Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Filter
open Real (exp)

variable {P : ProfileClass} {y x z : E} {g : O3} {D γ : ℝ}

local notation "G" => (closedReturn D g)
local notation "M" => (monodromy y D g)
local notation "Seq" => (ℕ →ᵇ E)
local notation "t" => (exp (γ * D))

def run (D : ℝ) (g : O3) (n : ℕ) : E → E :=
  closedReturn (n * D) (g ^ n)

local notation "r" => (run D g)

variable {d : Split (monodromy y D g) .all} {a b : Seq}

def Reference (D : ℝ) (g : O3) (y : E) (a : Seq) (z : E) : Prop :=
  ∀ n, y + a n = run D g n z

def Matches (γ D : ℝ) (g : O3) (b : Seq) (x z : E) : Prop :=
  ∀ n, run D g n z + (exp (γ * D)^n)⁻¹ • b n = run D g n x

section
variable [SpaceTheory] [FlowTheory]

theorem run_zero (x : E) : r 0 x = x := by simp [run, close_one]

theorem run_succ (hD : 0 < D) (x : E) (n : ℕ) :
    r (n+1) x = G (r n x) := by
  rw [run, Nat.cast_succ, add_mul, one_mul, pow_succ, close_add (by positivity) hD.le]
  rfl

theorem matches_iff (ha : Reference D g y a z) (hD : 0 < D) (d : Split M .all) :
    Matches γ D g b x z ↔
      Solution d y G t (d.Q (x - z)) a b ∧ d.proj (x - z) = d.proj (b 0) := by
  constructor
  · intro h
    have h0 := h 0
    rw [run_zero, run_zero, pow_zero, inv_one, one_smul] at h0
    have he : x - z = b 0 := sub_eq_iff_eq_add'.mpr h0.symm
    refine ⟨⟨?_, fun n => ?_⟩, congrArg _ he⟩
    · rw [he, ← mul_apply_eq_comp, d.QQ]
    · rw [ha, h n, ← run_succ hD, ← run_succ hD, ← h (n+1), add_sub_cancel_left]
  · rintro ⟨⟨hq, hb⟩, hp⟩ n
    induction n with
    | zero =>
      rw [run_zero, run_zero, pow_zero, inv_one, one_smul]
      have hP : d.P (x - z) = d.P (b 0) := congrArg Subtype.val hp
      have he : x - z = b 0 := by
        rw [← mul_apply_eq_comp, d.QQ] at hq
        rw [← d.Q_add_P (x - z), hP, ← hq, d.Q_add_P]
      rw [← he, add_sub_cancel]
    | succ n ih =>
      rw [run_succ hD, run_succ hD, hb, ha, ih, add_sub_cancel]

omit [FlowTheory] in
theorem of_shadow (hD : 0 < D) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Shadows γ ε x z) (g : O3) :
    ∃ b : Seq, ‖b‖ ≤ ε ∧ Matches γ D g b x z := by
  let f := fun n => t^n • (run D g n x - run D g n z)
  have hb (n : ℕ) : ‖f n‖ ≤ ε := by
    unfold f run closedReturn
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← map_sub, norm_rotate,
      ← Real.exp_nat_mul, mul_left_comm]
    exact h.2 _ (by positivity)
  refine ⟨ofNormedAddCommGroupDiscrete _ _ hb, (norm_le hε).mpr hb, fun n => ?_⟩
  show _ + (t^n)⁻¹ • f n = _
  unfold f
  rw [inv_smul_smul₀ (by positivity), add_sub_cancel]

omit [SpaceTheory] in
theorem all_regular (hD : 0 < D) (h : ∀ n, Regular D (r n x)) :
    ((1/2 : ℝ) : EReal) ≤ life x := by
  have he (n : ℕ) : Regular (n*D) x := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact regular_zero x
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ih.add_iff hD.le]
      exact (regular_rotate _).mp (h n)
  refine all_regular_iff.mp fun s hs => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (s/D)
  exact (he n).mono hs ((div_lt_iff₀ hD).mp hn).le

theorem shadow (hy : Regular D y) (hD : 0 < D) (hγ : 0 < γ) (g : O3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : Seq × Seq in 𝓝 0, ∀ x z,
      Reference D g y p.1 z → Matches γ D g p.2 x z → Shadows γ (K * ‖p.2‖) x z := by
  obtain ⟨K, U, hU, hk⟩ := hy.lipschitz_F
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have ht : 1 ≤ t := Real.one_le_exp_iff.mpr (by positivity)
  have he : ∀ᶠ p : Seq × Seq in 𝓝 0, ‖p.1‖ + ‖p.2‖ < δ :=
    (continuousAt_fst.norm.add continuousAt_snd.norm).eventually (gt_mem_nhds (by simpa))
  refine ⟨t * K, by positivity, ?_⟩
  filter_upwards [he] with p hp x z ha hb
  have hz (n : ℕ) : dist (run D g n z) y ≤ ‖p.1‖ := by
    rw [← ha n, dist_eq_norm, add_sub_cancel_left]
    exact p.1.norm_coe_le_norm n
  have hd (n : ℕ) : t^n * dist (run D g n x) (run D g n z) ≤ ‖p.2‖ := by
    rw [← hb n, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
    exact p.2.norm_coe_le_norm n
  have hu (n : ℕ) : run D g n z ∈ U :=
    hsub ((hz n).trans_lt ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt hp))
  have hx (n : ℕ) : run D g n x ∈ U := by
    refine hsub ((dist_triangle _ (run D g n z) _).trans_lt (lt_of_le_of_lt ?_ hp))
    rw [add_comm]
    exact add_le_add (hz n)
      ((le_mul_of_one_le_left dist_nonneg (one_le_pow₀ ht)).trans (hd n))
  refine ⟨all_regular hD (g := g) fun n => (hk D ⟨hD.le,le_rfl⟩).1 _ (hx n), fun s hs => ?_⟩
  obtain ⟨n, u, Hu, rfl⟩ := period_split hD hs
  have hi (w) :
      F u (run D g n w) = rotate (g^n)⁻¹ (F (n*D + u) w) := by
    rw [run, closedReturn, F_rotate Hu.1, F_add (by positivity) Hu.1]
  have hi' : dist (F u (run D g n x)) (F u (run D g n z)) =
      ‖F (n*D + u) x - F (n*D + u) z‖ := by
    rw [hi, hi, dist_eq_norm, ← map_sub, norm_rotate]
  have hu' : exp (γ * u) ≤ t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Hu.2 hγ.le)
  rw [period_exp, ← hi']
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu' (by positivity))
    ((hk u Hu).2.dist_le_mul _ (hx n) _ (hu n)) dist_nonneg (by positivity)).trans ?_
  rw [mul_comm (t^n), mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hd n) (by positivity)

end

structure Lift (P : ProfileClass) (y : E) (D : ℝ) (g : O3) where
  a : E → Seq
  analytic : AnalyticAt ℝ a y
  zero : a y = 0
  ref : ∀ᶠ z in 𝓝 y, z ∈ P.poses → Reference D g y (a z) z

section
variable (L : Lift P y D g) (s : Solver d y (closedReturn D g) (exp (γ * D)))

def Lift.input (d : Split M .all) (p : E × E) : E × Seq :=
  (d.Q (p.1 - p.2), L.a p.2)

theorem Lift.input_analytic (d : Split M .all) :
    AnalyticAt ℝ (L.input d) (y,y) :=
  ((d.Q.analyticAt _).comp (analyticAt_fst.sub analyticAt_snd)).prod
    (L.analytic.comp_of_eq analyticAt_snd rfl)

theorem Lift.input_zero (d : Split M .all) : L.input d (y,y) = 0 := by
  simp [Lift.input, L.zero]

theorem Lift.lim (d : Split M .all) : Tendsto (L.input d) (𝓝 (y,y)) (𝓝 0) := by
  rw [← L.input_zero d]
  exact (L.input_analytic d).continuousAt

def corr (s : Solver d y G t) (p : E × Seq) : d.Z := d.proj (s.f p 0)

def eqns (p : E × E) : d.Z := d.proj (p.1 - p.2) - corr s (L.input d p)

theorem normal (z : d.Z) : eqns L s (y+z, y) = z := by
  have hz : d.Q z = 0 := by rw [d.Q_apply, d.mem_Z.mp z.property, sub_self]
  simp [eqns, Lift.input, L.zero, hz, corr, show s.f (0,0) = 0 from s.zero]

theorem differential :
    AnalyticAt ℝ (eqns L s) (y,y) ∧
    HasFDerivAt (eqns L s) (d.proj ∘L (ContinuousLinearMap.fst .. -
      ContinuousLinearMap.snd ..)) (y,y) := by
  let A : E × E →L[ℝ] d.Z := d.proj ∘L (ContinuousLinearMap.fst .. -
    ContinuousLinearMap.snd ..)
  let B : Seq →L[ℝ] d.Z := d.proj ∘L evalCLM ℝ 0
  have hc : AnalyticAt ℝ (corr s) 0 := (B.analyticAt _).comp s.analytic
  have dh : HasFDerivAt (corr s) (0 : E × Seq →L[ℝ] d.Z) (L.input d (y,y)) := by
    have he : B ∘L fderiv ℝ s.f 0 = 0 :=
      ContinuousLinearMap.ext fun p => Subtype.ext (s.tangent p)
    rw [L.input_zero, ← he]
    exact B.hasFDerivAt.comp _ s.analytic.differentiableAt.hasFDerivAt
  refine ⟨(A.analyticAt _).sub (hc.comp_of_eq (L.input_analytic d) (L.input_zero d)), ?_⟩
  have df := A.hasFDerivAt.sub (dh.comp _ (L.input_analytic d).differentiableAt.hasFDerivAt)
  rw [ContinuousLinearMap.zero_comp, sub_zero] at df
  exact df

variable [SpaceTheory] [FlowTheory]

theorem forward (hy : Regular D y) (hD : 0 < D) (hγ : 0 < γ) :
    ∃ C > 0, ∀ᶠ p in 𝓝 (y,y), p.2 ∈ P.poses → eqns L s p = 0 →
      Shadows γ (C * ‖d.Q (p.1 - p.2)‖) p.1 p.2 := by
  obtain ⟨K, hK, hk⟩ := shadow hy hD hγ g
  obtain ⟨c, hc, hb⟩ := s.bound
  have hs : Tendsto s.f (𝓝 0) (𝓝 0) := by
    simpa only [s.zero] using s.analytic.continuousAt.tendsto
  have ht : Tendsto (fun p => (L.a p.2, s.f (L.input d p))) (𝓝 (y,y)) (𝓝 0) :=
    (continuousAt_snd.tendsto.comp (L.lim d)).prodMk_nhds (hs.comp (L.lim d))
  refine ⟨K*c+1, by positivity, ?_⟩
  filter_upwards [continuousAt_snd.eventually L.ref, (L.lim d).eventually s.eventually,
    (L.lim d).eventually hb, ht.eventually hk] with p ha hf hp hk hm he
  have hm' : Matches γ D g (s.f (L.input d p)) p.1 p.2 :=
    (matches_iff (ha hm) hD d).mpr ⟨hf, sub_eq_zero.mp he⟩
  have hout := hk _ _ (ha hm) hm'
  refine ⟨hout.1, fun u hu => (hout.2 u hu).trans ((mul_le_mul_of_nonneg_left hp hK).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem converse (hD : 0 < D) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 (y,y), p.2 ∈ P.poses → Shadows γ ε p.1 p.2 → eqns L s p = 0 := by
  obtain ⟨ε, hε, hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp s.iff
  refine ⟨ε, hε, ?_⟩
  filter_upwards [continuousAt_snd.eventually L.ref, (L.lim d) (Metric.closedBall_mem_nhds _ hε)]
    with p ha hp hm h
  obtain ⟨b, hb, hmatch⟩ := of_shadow hD hε.le h g
  obtain ⟨hf, he⟩ := (matches_iff (ha hm) hD d).mp hmatch
  have hu' : (L.input d p, b) ∈ Metric.closedBall 0 ε := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.mp hp) hb
  have hsol : s.f (L.input d p) = b := (hu hu').mpr hf
  rw [eqns, corr, hsol, he, sub_self]

end

variable [SpaceTheory] [FlowTheory] [SpectrumTheory] [PoseGeometry]

open PoseGeometry

theorem exists_lift (hy : y ∈ P.poses) (hD : Returns y D g) :
    Nonempty (Lift P y D g) := by
  obtain ⟨f, hf, he⟩ := SpectrumTheory.orbit_analytic hy hD
  let c := P.coord y
  let p := fun z => (expRot (c z).1, ((c z).2 : ℝ))
  let m := fun z => (O3.op (p z).1, (p z).2)
  have hc : AnalyticAt ℝ c y := coord_analytic hy
  have hs := (P.phase.subtypeL.analyticAt _).comp (analyticAt_snd.comp hc)
  have hm : AnalyticAt ℝ m y :=
    (contDiff_expRot.contDiffAt.analyticAt.comp (analyticAt_fst.comp hc)).prod hs
  have hp : p y = (1,0) := by simp [p, c, coord_self hy]
  have hm0 : m y = (1,0) := by unfold m; rw [hp]; rfl
  have ht : Tendsto p (𝓝 y) (𝓝 (1,0)) := by
    rw [← hp]
    exact ((continuous_expRot.continuousAt.comp hc.continuousAt.fst).prodMk
      hs.continuousAt).tendsto
  let B : (ℤ →ᵇ E) →L[ℝ] Seq := Sequences.pull fun n => some n
  let a := fun z => B (f (m z)) - BoundedContinuousFunction.const _ y
  have ha : AnalyticAt ℝ a y :=
    ((B.analyticAt _).comp (hf.comp_of_eq hm hm0)).sub analyticAt_const
  have href : ∀ᶠ z in 𝓝 y, z ∈ P.poses → Reference D g y (a z) z := by
    filter_upwards [eventually_nhdsWithin_iff.mp (orbit_coord hy), ht.eventually he]
      with z hzc hz hpz n
    have hB (n) : B (f (m z)) n = f (m z) n :=
      Sequences.pull_some (φ := fun k : ℕ => some (k : ℤ)) (j := n) rfl _
    show y + (B (f (m z)) n - y) = _
    rw [add_sub_cancel, hB]
    refine (hz n).trans ?_
    show orbitAt y g (p z) n = r n z
    induction n with
    | zero =>
      rw [Nat.cast_zero, Spectral.orbit_zero, run_zero]
      exact hzc hpz
    | succ n ih =>
      rw [Nat.cast_succ, ← orbit_step (P.returning hy) hD, ih, run_succ hD.1]
  refine ⟨a, ha, ?_, href⟩
  ext1 n
  have h := href.self_of_nhds hy n
  rw [run, close_pow hD, add_eq_left] at h
  exact h

theorem graph (hy : y ∈ P.poses) (hD : Returns y D g)
    (d : Split M .all) (ha : Allowed d D γ) :
    Nonempty (TrackingGraph P y d γ) := by
  obtain ⟨L⟩ := exists_lift hy hD
  obtain ⟨hγ, _, hr, htr, h⟩ := ha
  have reg := (P.returning hy).regular _ hD.1.le
  have hg := close_analytic reg g
  have ht : 1 < t := Real.one_lt_exp_iff.mpr (mul_pos hγ hD.1)
  obtain ⟨s⟩ := exists_solver d hg hg.differentiableAt.hasFDerivAt ht hr htr h
  obtain ⟨h₁,h₂⟩ := differential L s
  exact ⟨eqns L s, h₁, by simpa using normal L s 0, normal L s, h₂,
    forward L s reg hD.1 hγ, converse L s hD.1⟩

end Spectral.HalfLine

public theorem trackingGraphTheory [SpaceTheory] [FlowTheory] [SpectrumTheory] [PoseGeometry] :
    TrackingGraphTheory where
  graph := Spectral.HalfLine.graph

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
