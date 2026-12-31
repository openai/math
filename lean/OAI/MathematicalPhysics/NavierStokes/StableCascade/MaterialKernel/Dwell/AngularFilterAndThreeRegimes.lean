module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.AngularAndRadialCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.KernelCalculus
public import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Angular filter and the three regimes of the schedule

Given instantaneous estimates in zoom coordinates, we get finite
angular tests achieving the desired response after time integration:
see `Setup.exists_filter`. This part does not involve the kernel
formula.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MaterialKernel.Dwell
open AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise FastNormed FastCol Fast

open Set

variable [Scale] (S : Setup) (P : Case)

/-! ## Interface between algebra and analysis

A conormal is built from atoms of several flavors: the integrated kernel
times possible coordinate, cumulative heat (under the time integral), or
a base derivative of the integral, with specified angular derivatives.
Each atom to be measured is normalized by its own power of ε.
-/

inductive Flavor
  | plain
  | heat (i k : Fin 3)
  | coord (i : Fin 3)
  | base (i : Fin 3)

/-- Scale for a measurement of order j: ε^(2+2j). -/
def Setup.amp (j : ℕ) : 𝓡 := (S.ε ^ 2) ^ (j + 1)

def Case.XX : AsymptoticMatrix3 := Matrix.vecMulVec P.X P.X

namespace Flavor

/-- A base derivative counts as one order. -/
def order : Flavor → ℕ → ℕ
  | .base _, j => j + 1
  | _, j => j

/-- Additional factor in leading response. -/
def factor (F : Flavor) : 𝓡 :=
  match F with
  | .plain => 1
  | .heat i k => S.g P.group i k
  | .coord i => P.X i
  | .base i => P.h * P.ξ i

variable {j : ℕ}

/-- Individual monomial contribution to the conormal. -/
def atom (F : Flavor) (m : Motion) (x : AsymptoticVector3)
    (l : Multi j) (Y : AsymptoticVector3) : AsymptoticMatrix3 :=
  match F with
  | .plain => md l (m.principal x) Y
  | .heat i k => md l (m.heated x i k) Y
  | .coord i => Y i • md l (m.principal x) Y
  | .base i => md l (fun Z => dirDerivWithin Set.univ
    (asymptoticUnitVec i) (fun z => m.principal z Z) x) Y

end Flavor

/-- A scaled measurement of f recovers A to error e. -/
def Measures {n : ℕ} (τ : Test n) (scale : 𝓡) (e : ℝ)
    (f : AsymptoticVector3 → AsymptoticMatrix3) (A : AsymptoticMatrix3) : Prop :=
  ‖scale • τ.apply f - A‖ ≤ e

/-- Individual atom estimates for one test in case P, with
`v k` giving the k-th profile derivative at the near sample. -/
def MeasuresAtoms (m : Motion) (x : AsymptoticVector3) {n : ℕ} (τ : Test n) (v : ℕ → 𝓡) : Prop :=
  ∀ (F : Flavor) {j}, F.order j ≤ 4 → ∀ l : Multi j,
    Measures τ (S.amp (F.order j)) ‖S.η‖ (F.atom m x l)
      (l.mono P.ξ • (F.factor S P * v (F.order j)) • P.XX)

/-- Adjacent profile derivatives have a unit determinant across two tests. -/
structure IsPair (v : Bool → ℕ → 𝓡) : Prop where
  unit : ∀ t j, j ≤ 4 → ‖v t j‖ = 1
  det : ∀ j, j ≤ 3 →
    ‖v false j * v true (j + 1) - v true j * v false (j + 1)‖ = 1

def AtomTests (a : Aperture) (m : Motion) : Prop :=
  ∃ v, IsPair v ∧
    ∀ (n : ℕ) (P : Case) (t : Bool),
      ∃ τ : Test n, ∀ x, x ∈ a.domain → MeasuresAtoms S P m x τ (v t)

namespace Setup

theorem η_ne : S.η ≠ 0 := S.positive.ne'
theorem ηpos : 0 < ‖S.η‖ := norm_pos_iff.mpr S.η_ne

theorem εpos : 0 < S.ε := pow_pos S.positive _
theorem ε_ne : S.ε ≠ 0 := S.εpos.ne'

theorem norm_ε : ‖S.ε‖ = ‖S.η‖ ^ 3 := norm_pow ..

theorem ε_le : ‖S.ε‖ ≤ 1 := S.norm_ε.trans_le (pow_le_one₀ S.ηpos.le S.small.le)

theorem sq_le : ‖S.ε ^ 2‖ ≤ 1 :=
  (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) S.ε_le)

theorem amp_le (j) : ‖S.amp j‖ ≤ 1 :=
  (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) S.sq_le)

theorem amp_succ (j) : S.amp (j + 1) = S.amp j * S.ε ^ 2 := pow_succ ..

end Setup
/-! ## Interface for instantaneous estimates -/

/-- Angular chart near `axis`. -/
def Setup.angle (z : AsymptoticVector3) := S.axis P + S.ε ^ 2 • z

/-- Region of the angular chart considered. -/
def Setup.window := {z : AsymptoticVector3 | ‖z‖ ≤ ‖S.η‖⁻¹ ^ 2}

/-- Target precision after multiplying by the duration of a dwell. -/
def Setup.prec := ‖S.ε ^ 3‖ * ‖S.η‖

/-- Large direction for background angular derivatives. -/
def Setup.step : AsymptoticVector3 := S.η⁻¹ ^ 2 • asymptoticUnitVec 2

/-- `k t z` is to be integrated over t, divided by focus duration,
to give a desired scaled atom `amp • f` evaluated in the angular
chart. The sample at `σ` (minus suitable interpolant) should then
be approximately `M`. -/
structure Zoom (m : Motion) (x : AsymptoticVector3) (σ amp : 𝓡)
    (f : AsymptoticVector3 → AsymptoticMatrix3) (M : AsymptoticMatrix3)
      (k : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3) : Prop where
  bundle : Bundles m S.window k (fun z => S.ε ^ 3 • amp • f (S.angle P z))
  rough : ∀ t ∈ m.I, ∀ B, 1 ≤ B → BoundedBy m B t x →
    ∀ z ∈ S.window, ‖k t z‖ ≤ B ^ 100 * S.prec
  broad : ∀ t ∈ m.I, BoundedBy m S.B t x →
    ‖S.ε‖ * ‖m.A t x‖ ≤ ‖m.A t x *ᵥ S.axis P‖ →
    ∀ z ∈ S.window, JetBound {S.step} (k t) z (S.B ^ 100 * S.prec)
  focus : ∀ t ∈ m.I, Focus S P m t x →
    ‖k t (σ • asymptoticUnitVec 2) - M‖ ≤ ‖S.η‖ ∧
      ∀ u : 𝓡, ‖u‖ = ‖S.η‖⁻¹ → ‖k t (u • asymptoticUnitVec 2)‖ ≤ ‖S.η‖

namespace Setup

theorem axis_norm : ‖S.axis P‖ = 1 :=
  (um_eq_of_near ((S.axis_close P).trans_lt (P.norm_X.symm ▸ S.small))).trans P.norm_X

theorem window_open : IsOpen S.window := by
  have hne : ‖S.η‖⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero S.ηpos.ne')
  have : S.window = Metric.closedBall 0 (‖S.η‖⁻¹ ^ 2) := by ext; simp [window]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ hne

theorem ε_le_η : ‖S.ε‖ ≤ ‖S.η‖ := by
  rw [S.norm_ε]
  exact pow_le_of_le_one S.ηpos.le S.small.le (by decide)

theorem angle_delta_lt {z} (hz : z ∈ S.window) : ‖S.ε ^ 2 • z‖ < ‖S.ε‖ := by
  rw [norm_smul, norm_pow]
  trop [show ‖z‖ ≤ ‖S.η‖⁻¹ ^ 2 from hz, S.norm_ε, S.small, S.ηpos]

theorem angle_norm {z} (hz : z ∈ S.window) : ‖S.angle P z‖ = 1 := by
  have hd : ‖S.ε ^ 2 • z‖ < ‖S.axis P‖ := by
    rw [S.axis_norm]; exact (S.angle_delta_lt hz).trans_le S.ε_le
  exact (um_add_eq_left hd).trans (S.axis_norm P)

theorem angle_normal {z} (hz : z ∈ S.window) : ‖S.angle P z 1‖ = 1 := by
  rw [angle, Pi.add_apply, S.axis_normal]
  have h := (norm_le_pi_norm _ 1).trans_lt ((S.angle_delta_lt hz).trans_le S.ε_le)
  rw [um_add_eq_left (h.trans_eq norm_one.symm), norm_one]

theorem prec_nonneg : 0 ≤ S.prec := mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Sampling line in zoom coordinates; parameter u is on the unit disk. -/
def line (u : 𝓡) : AsymptoticVector3 := (S.η⁻¹ * u) • asymptoticUnitVec 2

theorem line_mem {u} (hu : ‖u‖ ≤ 1) : S.line u ∈ S.window := by
  change ‖_‖ ≤ ‖S.η‖⁻¹ ^ 2
  rw [line, norm_smul, AsymptoticField.norm_asymptoticUnitVec, mul_one, norm_mul, norm_inv]
  trop [S.small, S.ηpos, hu]

/-- Interpolation nodes of norm one. -/
def node {N : ℕ} (i : Fin N) : 𝓡 := (i.val + 1 : ℕ)

theorem nodes (N) : UnitNodes (@node _ N) :=
  unitNodes_natCast.comp (v := fun i : Fin N => i.val + 1) (fun _ _ h => Fin.ext (Nat.succ.inj h))

theorem node_norm {N} (i : Fin N) : ‖node i‖ = 1 := norm_natCast_col (by omega)

variable {n : ℕ}

private theorem poly_angle : PolyFn 2 (fun u => S.angle P (S.line u) 2) := by
  refine ⟨fun k => if k = 0 then S.axis P 2 else S.ε ^ 2 * S.η⁻¹, ?_⟩
  funext u
  simp [angle, line, asymptoticUnitVec, Finset.sum_range_succ]
  ring

/-- A moment on the zoomed unit disk induces a conormal test. -/
theorem zoom_test {N} (hn : n ≤ N) (μ : Moment N) :
    ∃ τ : Test n, ∀ f : AsymptoticVector3 → AsymptoticMatrix3, τ.apply f =
      μ.apply (fun u => f (S.angle P (S.line u))) := by
  let mom : Moment n := {
    size := μ.size
    pt := fun i => S.angle P (S.line (μ.pt i)) 2
    wt := μ.wt
    small := fun i => (norm_le_pi_norm _ _).trans (S.angle_norm P (S.line_mem (μ.small i))).le
    bound := μ.bound
    annihilates := by
      intro k hk
      have hp : PolyFn N (fun x : 𝓡 => x ^ k) := by
        have := (PolyFn.const (K := 𝓡) (1 : 𝓡)).smul_pow k
        simpa using this.mono (show 1 + k ≤ N by omega)
      exact μ.apply_poly (hp.comp_affine (S.poly_angle P))
  }
  let τ : Test n := {
    b := -S.axis P 0
    small := by
      rw [norm_neg]
      exact (norm_le_pi_norm _ _).trans (S.axis_norm P).le
    moment := mom
  }
  refine ⟨τ, fun f => ?_⟩
  have eqn (x : 𝓡) : ![S.axis P 0, 1, S.angle P (S.line x) 2] =
      S.angle P (S.line x) := by
    funext i
    fin_cases i
    · simp [angle, line, asymptoticUnitVec]
    · simp [angle, line, asymptoticUnitVec, S.axis_normal]
    · rfl
  simp only [τ, mom, Test.apply, Moment.apply, neg_neg, eqn]

theorem norm_step : ‖S.step‖ = ‖S.η‖⁻¹ ^ 2 := by
  rw [step, norm_smul, norm_pow, norm_inv, AsymptoticField.norm_asymptoticUnitVec, mul_one]

/-- Sufficient interpolation order to kill broad-background terms. Uniform:
just use Taylor continuation on the larger window and restrict. -/
theorem degree (n : ℕ) (R : ℝ) :
    ∃ N ≥ n, ∀ g : AsymptoticVector3 → AsymptoticMatrix3, RegularOn g S.window →
      (∀ z ∈ S.window, JetBound {S.step} g z R) →
      TateApprox N S.prec (fun u => g (S.line u)) := by
  have hp : 0 < S.prec :=
    mul_pos (norm_pos_iff.mpr (pow_ne_zero _ S.ε_ne)) S.ηpos
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  obtain ⟨N, hN⟩ := BDisc.uniform_approx (A := R) (E := AsymptoticMatrix3) S.small hp
  refine ⟨max n N, le_max_left .., fun g hr hg => ?_⟩
  have hd := BDisc.of_cjet_line S.window_open hr hg (mem_singleton _)
    (x := 0) (fun t ht => by
      change ‖_‖ ≤ ‖S.η‖⁻¹ ^ 2
      rw [zero_add, norm_smul, S.norm_step]
      exact mul_le_of_le_one_left (sq_nonneg _) ht.le)
  have eq (u) : S.line u = 0 + (S.η * u) • S.step := by
    rw [zero_add, line, step, ← mul_smul]
    congr 1
    field_simp [S.η_ne]
  simp only [eq]
  exact (hN _ hd).mono (le_max_right ..) le_rfl

theorem near {N} {θ : 𝓡} {g : 𝓡 → AsymptoticMatrix3} {M : AsymptoticMatrix3} {D : ℝ}
    (hθ : ‖θ‖ ≤ 1) (h : ‖g θ - M‖ ≤ D) (hn : ∀ i : Fin N, ‖g (node i)‖ ≤ D) :
    ‖(interpolationMoment (nodes N) hθ).apply g - M‖ ≤ D := by
  rw [interpolationMoment_apply, sub_right_comm]
  refine um_sub h ?_
  have hD : 0 ≤ D := (norm_nonneg _).trans h
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hD fun i _ =>
    um_smul_left ((nodes N).norm_cardinal_le i hθ) (hn i)

/-! ## Applying the schedule -/

variable {S P} {m : Motion} {x : AsymptoticVector3}

theorem schedule_integral (h : Schedule S P m x)
    (ht : m.t₀ ≤ m.t₁) (hl : ‖m.t₁ - m.t₀‖ ≤ 1)
    {R : 𝓡 → AsymptoticMatrix3} {M : AsymptoticMatrix3}
    (hni : NearlyInternalOn R m.I)
    (hf : ∀ t ∈ m.I, Focus S P m t x → ‖R t - M‖ ≤ ‖S.η‖)
    (hr : ∀ t ∈ m.I, ∀ B, 1 ≤ B → BoundedBy m B t x → ‖R t‖ ≤ B ^ 100 * S.prec)
    (hb : ∀ t ∈ m.I, BoundedBy m S.B t x →
      ‖S.ε‖ * ‖m.A t x‖ ≤ ‖m.A t x *ᵥ S.axis P‖ → ‖R t‖ ≤ S.prec) :
    ‖intervalIntegral m.t₀ m.t₁ R - S.ε ^ 3 • M‖ ≤ S.prec := by
  have on {a b} (ha : a ∈ m.I) (hb : b ∈ m.I) : NearlyInternalOn R (uIcc a b) :=
    hni.mono (uIcc_subset_Icc ha hb)
  -- Rest of schedule is negligible.
  have single {a b} (hab : Background S P m x a b) : ‖intervalIntegral a b R‖ ≤ S.prec := by
    obtain ⟨ha, hbi, hle, hbg⟩ := hab
    rcases hbg with hbg | ⟨B, hB, hlen, hbg⟩
    · have hl' : ‖b - a‖ ≤ 1 :=
        (AsymptoticField.norm_mono (sub_nonneg.mpr hle) (sub_le_sub hbi.2 ha.1)).trans hl
      refine norm_intervalIntegral_le_short (on ha hbi) hl' ?_
      intro t htt
      obtain ⟨h₁, h₂⟩ := hbg t (by rwa [← uIcc_of_le hle])
      exact hb t (uIcc_subset_Icc ha hbi htt) h₁ h₂
    · have hrough : ∀ t ∈ uIcc a b, ‖R t‖ ≤ B ^ 100 * S.prec := fun t htt =>
        hr t (uIcc_subset_Icc ha hbi htt) _ hB (hbg t (by rwa [← uIcc_of_le hle]))
      refine (norm_intervalIntegral_le (on ha hbi) hrough).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left S.prec_nonneg hlen
  have chain {a b} (ha : a ∈ m.I)
      (hab : Relation.ReflTransGen (Background S P m x) a b) :
      ‖intervalIntegral a b R‖ ≤ S.prec := by
    induction hab with
    | refl =>
      rw [intervalIntegral_same, norm_zero]
      exact S.prec_nonneg
    | tail _ hs ih =>
      rw [← intervalIntegral_add_adjacent (on ha hs.1) (on hs.1 hs.2.1)]
      exact um_add ih (single hs)
  -- Focus integral.
  obtain ⟨a, ha, b, hbi, hd, hfocus, hleft, hright⟩ := h
  have hle : a ≤ b := sub_nonneg.mp (hd.symm ▸ (pow_pos S.εpos 3).le)
  have hmain : ‖intervalIntegral a b R - S.ε ^ 3 • M‖ ≤ S.prec := by
    have herr : ∀ t ∈ uIcc a b, ‖R t - M‖ ≤ ‖S.η‖ := fun t htt =>
      hf t (uIcc_subset_Icc ha hbi htt) (hfocus t (by rwa [← uIcc_of_le hle]))
    have := ((on ha hbi).hasCI.sub (HasCI.const _ _ M)).bound herr
    rwa [hd] at this
  have h₀ : m.t₀ ∈ m.I := left_mem_Icc.mpr ht
  have h₁ : m.t₁ ∈ m.I := right_mem_Icc.mpr ht
  rw [← intervalIntegral_add_adjacent (on h₀ ha)
    (on ha h₁), ← intervalIntegral_add_adjacent (on ha hbi) (on hbi h₁),
    add_sub_assoc, add_sub_right_comm (intervalIntegral a b R)]
  exact um_add (chain h₀ hleft) (um_add hmain (chain hbi hright))

theorem exists_filter (S : Setup) (P : Case) (n : ℕ) {σ : 𝓡} (hσ : ‖σ‖ ≤ 1) :
    ∃ τ : Test n, ∀ {m : Motion} {x : AsymptoticVector3}, Schedule S P m x →
      ∀ {amp f M k}, Zoom S P m x σ amp f M k →
      Measures τ amp ‖S.η‖ f M := by
  obtain ⟨N, hn, high⟩ := S.degree n (S.B ^ 100 * S.prec)
  let θ := S.η * σ
  have hθ : ‖θ‖ ≤ 1 := um_mul_left S.small.le hσ
  let μ := interpolationMoment (nodes N) hθ
  obtain ⟨τ, hτ⟩ := S.zoom_test P hn μ
  refine ⟨τ, ?_⟩
  intro m x h amp f M k hk
  let R t := μ.apply fun u => k t (S.line u)
  have total : HasCI m.t₀ m.t₁ R (S.ε ^ 3 • amp • τ.apply f) := by
    rw [hτ, ← μ.apply_smul, ← μ.apply_smul]
    exact HasCI.total fun i => (hk.bundle.ci (S.line_mem (μ.small i))).smul _
  suffices hci : ‖intervalIntegral m.t₀ m.t₁ R - S.ε ^ 3 • M‖ ≤ S.prec by
    rw [total.eq, ← smul_sub, norm_smul] at hci
    exact le_of_mul_le_mul_left hci (norm_pos_iff.mpr (pow_ne_zero _ S.ε_ne))
  have ni := total.ni
  rw [uIcc_of_le hk.bundle.time.le] at ni
  refine schedule_integral h hk.bundle.time.le hk.bundle.len ni ?_ ?_ ?_
  · intro t htt hf
    obtain ⟨hnear, hfar⟩ := hk.focus t htt hf
    refine near hθ ?_ (fun i => hfar _ ?_)
    · rw [line, show θ = S.η * σ from rfl, inv_mul_cancel_left₀ S.η_ne]
      exact hnear
    · rw [norm_mul, norm_inv, node_norm, mul_one]
  · intro t htt B hB hb
    exact μ.norm_apply_le (fun _ hu => hk.rough t htt _ hB hb _ (S.line_mem hu))
  · intro t htt hb hmat
    exact μ.norm_apply_approx (high _ (hk.bundle.instant htt) (hk.broad t htt hb hmat))

end Setup
end StableCascade.MaterialKernel.Dwell

end

end OAI.MathematicalPhysics.NavierStokes
