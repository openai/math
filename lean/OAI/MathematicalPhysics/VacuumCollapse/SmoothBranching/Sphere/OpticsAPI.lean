module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Rechart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning.EdgeTuning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI

/-!
# Scaling and neck optics

Interface for Xb–Xc and Ab–Ac. The order of choices in `plan` is:
* aperture parameters from the exact spheres;
* ideal neck family (`Book`), including its pole cap width;
* core size parameter C large;
* accuracy required for the scaled neck geometry;
* given the exact stage family, design and continuous positive tolerance.

After steering, we get fit to the model family, spacelike shoulders,
and success for sector optics. The pin part, also involving transfer
of the arena, is a separate criterion.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

namespace Optics

open Set Filter Cyl Ultra Geometry Steer
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ## Output conditions -/

/-- Neck slope for this stage and amplitude. -/
def ratio (C : ℝ) (S : Stage) (l : ℝ) : ℝ :=
  l ^ 2 * C / (35 * S.b)

/-- Rear/chart adjustment, only used at positive amplitude. -/
def rear (C : ℝ) (S : Stage) (l : ℝ) : Rechart :=
  Rechart.neck (ratio C S l)

/-- Stationary fit with specified clock; only needed at zero detuning. -/
def ExactFit (τ : ℝ) (J : ℕ) (n : Neck) (C s μ : ℝ) (g : Bichar.Met) : Prop :=
  ∃ h : Bichar.Met, SteadyMetric h ∧ ∀ z ∈ shell 0.159 0.181,
    (∃ a : ℝ, 0 < a ∧ h z = a • Clock.back (-1 / μ) 0 g z) ∧
    ContDiffAt ℝ (J + 5 : ℕ) h z ∧
    jnorm (J + 5) (h - n.metric C s 0) z ≤ τ

def FitClock (τ : ℝ) (J : ℕ) (n : Neck) (C μ : ℝ) (g : ℝ × ℝ → Bichar.Met) : Prop :=
  Tuning.Fits τ J n C g ∧ ∀ s ∈ Icc (0 : ℝ) 1, ExactFit τ J n C s μ (g (s, 0))

structure Run (J : ℕ) (rho : ℝ) (ok : Sector.Rule)
    (δ K C τ : ℝ) (n : ℝ → ℝ → Neck)
    (S : Stage) (l : ℝ) (g : V 4 → Fabric) : Prop where
  ratio_mem : ratio C S l ∈ Ioo 0 1
  fits : ∀ d k : ℝ, |d| ≤ 1 / 2 → |k| ≤ 1 →
    FitClock τ J (n d S.coef) C (l ^ 2) (fun p => ge ((rear C S l).fabric (g (knobs d k p))))
  before (w) : w ∈ box → Cyl.Base (g w)
  base (w) : w ∈ box → Cyl.Base ((rear C S l).fabric (g w))
  radial (w) : w ∈ box → ∀ r ∈ Icc 0.112 0.203,
    K ≤ |C * (r - 0.17)| → Geometry.Radial (ge ((rear C S l).fabric (g w))) r
  cone (w) : w ∈ box → w 3 = 1 → |w 2| ≤ 0.8 →
    Sector.Cone rho ok (Neck.locus δ) 0.203 ((rear C S l).fabric (g w))

/-! ## Steering premise -/

structure Meets (J : ℕ) (F : ℝ → Stage) (D : Design) (η : ℝ → ℝ)
    (g : Par → Fabric) : Prop where
  seed (a) (w) : w ∈ box → ∀ᶠ p in 𝓝 (a, w), g (p.1, p.2, 0) = (F p.1).g
  reg (a) (w) : w ∈ box → RegAt (J + 10) g (a, w, 0)
  reading : ∃ k : ℕ, J + 10 ≤ k ∧
    ∃ R, ReadingOK k (fun a => meterE (F a)) (fun p => ge (g p)) D η R

def Ready (J : ℕ) (rho : ℝ) (ok : Sector.Rule) (gap δ K C : ℝ) (n : ℝ → ℝ → Neck) : Prop :=
  ∀ {δ' ε : ℝ} {m : ℕ} (W : Stage.Show δ' ε m), J + 15 ≤ m →
  (∀ a, Wall rho ok gap (W.stage a 0).g) →
  ∀ τ : ℝ, 0 < τ →
    let D := blueprint n (fun a => (W.stage a 0).coef)
    Spec m D ∧ ∃ η, Continuous η ∧ (∀ a, 0 < η a) ∧
      ∀ g, Meets J (fun a => W.stage a 0) D η g →
      ∀ a, ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0,
        Run J rho ok δ K C τ n (W.stage p.1 0) p.2 (fun w => g (p.1, w, p.2))

/-! ## Main API -/

class API : Prop where
  plan {J : ℕ} {rho : ℝ} {ok : Sector.Rule} {gap : ℝ}
      (hb : Sector.Base rho ok ∅) {γ H δ : ℝ} {creased : Bool} {n : ℝ → ℝ → Neck}
      (p : Book γ H δ creased n) (he : 8 * γ ≤ gap) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ C : ℝ in atTop, Ready J rho ok gap δ K C n

  pin {rho : ℝ} {s : Hy ℝ} {g b : Hy Fabric} {h : Hy Sheet}
      {g₀ : Fabric} {h₀ : Sheet} (δ : ℝ)
      (hr : rho < 0.001)
      (hs : Near (𝓝[>] 0) s)
      (hf : TendsCOn 3 uf @g g₀ X)
      (ht : Ev (b = (Rechart.neck s).fabric g ∧ Cyl.Base g ∧ Echo 1 g ∧ IsCd 2 g ∧
        Cyl.Base b ∧ Sector.AboveTube h ∧
        ∃ ξ, h.Arena (gi b) (Cyl.shift 1) Sector.R ξ))
      (hw : Sheet.ArenaWindow Sector.R h (gi b) Bichar.Corr.unit 0 h₀ (gi g₀))
      (hb : Cyl.Base g₀)
      (hp : Sector.Pin rho {x | rad x = 0.17} 0.195 g₀ h₀ (gi g₀)) :
    Ev (Sector.Pin rho (Neck.locus δ) 0.203 b h (gi b))

export API (plan pin)

/-! ## Convenience -/

lemma Palette.family {γ H δ : ℝ} {creased : Bool} {n : ℝ → Neck}
    (h : Palette γ H δ creased n) {J : ℕ} (tuned : ∀ c ∈ Curv, (n c).Tuned H δ creased J) :
    Tuning.Family H δ creased J n where
  valid := tuned
  cd_c _ _ := by simp only [h.c]; exact contDiffAt_id
  cd_k c θ hc hθ := h.k_cd c hc θ hθ
  cd_F c θ hc hθ := h.F_cd c hc θ hθ
  cd_B c θ hc hθ := h.B_cd c hc θ hθ

lemma knobs_mem_box {d k : ℝ} (hd : |d| ≤ 1 / 2) (hk : |k| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ Tuning.box) :
    knobs d k p ∈ box :=
  ⟨hd, hk, (abs_le.mpr hp.2).trans (by norm_num), hp.1⟩

lemma knobs_recover (w : V 4) :
    knobs (w 0) (w 1) (w 3, w 2) = w := by funext i; fin_cases i <;> rfl

lemma knobs_cd (d k : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (knobs d k) := by
  refine contDiff_pi.mpr ?_
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_snd
  · exact contDiff_fst

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage.Dry.curvature {S : Stage} (h : S.Dry) :
    S.coef ∈ Icc 0.2 0.3 :=
  ⟨le_trans (by norm_num) h.coef_range.1.le, h.coef_range.2.le.trans (by norm_num)⟩

lemma Run.shoulder {J : ℕ} {rho : ℝ} {ok : Sector.Rule} {δ K C τ : ℝ} {n : ℝ → ℝ → Neck}
    {S : Stage} {l : ℝ} {g : V 4 → Fabric}
    (h : Run J rho ok δ K C τ n S l g) (hC : 100 * K ≤ C)
    {w} (hw : w ∈ box) {r} (hr : r ∈ Icc World.rim 0.16 ∪ Icc 0.18 World.stop) :
    Geometry.Radial (ge ((rear C S l).fabric (g w))) r := by
  have hr' : r ∈ Icc 0.112 0.203 ∧ 0.01 ≤ |r - 0.17| := by
    rcases hr with hr | hr
    · exact ⟨Icc_subset_Icc (by norm_num [World.rim]) (by norm_num) hr,
        le_trans (by linarith [hr.2]) (neg_le_abs _)⟩
    · exact ⟨Icc_subset_Icc (by norm_num) (by norm_num [World.stop]) hr,
        le_trans (by linarith [hr.1]) (le_abs_self _)⟩
  refine h.radial w hw r hr'.1 ?_
  rw [abs_mul]
  exact le_trans (by linarith [le_abs_self C])
    (mul_le_mul_of_nonneg_left hr'.2 (abs_nonneg C))

end Optics

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
