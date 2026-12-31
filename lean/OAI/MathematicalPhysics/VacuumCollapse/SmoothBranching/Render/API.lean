module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI

/-!
# Spacetime solver API

This collects contracts used at many stages of the construction:

* `BridgeAPI`: density bridge, physical → joint.
* `LinearAPI`: joint solver.
* `UpgradeAPI`: recover intrinsic range, openness and repetition.
* `RetractAPI`: nonlinear retractions with restoration in vacuum;
  CSS-preserving case with gas.
* `PaceAPI`: slow variable phase, periodic or nonperiodic.

The first three give the regularity implications at fixed charges.
Roughly: modulo the witness and setup conditions, the single
`Intrinsic` twist-test suffices for actual range at any useful
higher order, provided damping and smoothness to suit.
The last two are versions of the C-method station
and pacing procedures (V.C; Ma2, Zb) at finite charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

/-! ## Bridge -/

/-- Common data for abstract implications between density conditions. -/
structure Baseline (c : Mode) (p : ℕ) (d : Data) : Prop where
  hα : IsCut c.α
  hp : 0 < p
  loops : Loops p d
  mem : (dataC c (4 * baseLevel)).mem d
  exactData : ExactData d
  damped : Damped coreLevel d.1.1
  gentle : c.gas = true → Gentle (gasBudget coreLevel) d.1.1
  pos : d.2.2.Pos

class BridgeAPI : Prop where
  jointDense {c : Mode} {p : ℕ} {d : Data}
    (h : Baseline c p d) (hw : CapTest c.α d.1.1) (ha : d.2.2.Adapted d.1.1)
    (hd : PhysicalDense c p d.1) : JointDense c p d

/-- `stationed` builds exact data at an exact seed using canonical gauge.
These lemmas spell out the application to regular seeds, including the
hypotheses for the bridge, as well as continuity at higher orders. -/
class StationAPI : Prop where
  baseline_plot {c : Mode} {p : ℕ} {y : Seed}
    (h : Plot c p y) :
    Baseline c p (stationed y) ∧ (stationed y).2.2.Adapted y.1
  high_plot {c : Mode} {p m n : ℕ} {K : Set Seed}
    (hm : 1000 + n ≤ m) (hc : (seedC c m).Compact K) (h : ∀ y ∈ K, Plot c p y)
    (hg : ∀ y ∈ K, c.gas = true → Gentle (gasBudget m) y.1) :
    (dataC c n).Compact (stationed '' K) ∧
    ∃ C > (0 : ℝ), ∀ ⦃y⦄, y ∈ K → ∀ ⦃z⦄, z ∈ K → ∀ ⦃r : ℝ⦄, seedC c m (y - z) r →
      dataC c n (stationed y - stationed z) (C * r)

namespace Plot

theorem jointDense [StationAPI] [BridgeAPI] {c : Mode} {p : ℕ} {y : Seed}
    (h : Plot c p y) : JointDense c p (stationed y) :=
  BridgeAPI.jointDense (StationAPI.baseline_plot h).1 h.witness (StationAPI.baseline_plot h).2
    h.intrinsic.physicalDense

end Plot

theorem setup_stationed_plot [StationAPI] [BridgeAPI]
    {c : Mode} {p k m : ℕ} {K : Set Seed}
    (ha : IsCut c.α) (hp : 0 < p) (hk : 100 + densityLevel ≤ k)
    (hm : 1000 + baseReg c k ≤ m)
    (hc : (seedC c m).Compact K) (h : ∀ y ∈ K, Plot c p y)
    (hd : ∀ y ∈ K, Damped (k + 5) y.1)
    (hg : ∀ y ∈ K, c.gas = true → Gentle (gasBudget m) y.1) :
    Setup c p k (stationed '' K) where
  hα := ha
  hp := hp
  hk := hk
  compact := (StationAPI.high_plot hm hc h hg).1
  loops := by
    rintro _ ⟨y, hy, rfl⟩
    exact (StationAPI.baseline_plot (h _ hy)).1.loops
  pos := by
    rintro _ ⟨y, hy, rfl⟩
    exact (StationAPI.baseline_plot (h _ hy)).1.pos
  damped := by
    rintro _ ⟨y, hy, rfl⟩
    exact hd y hy
  gentle := by
    rintro _ ⟨y, hy, rfl⟩ hgas
    apply (hg y hy hgas).of_le
    apply gasBudget_mono
    rw [baseReg, ite_eq_left hgas] at hm
    omega
  dense := by
    rintro _ ⟨y, hy, rfl⟩
    exact (h y hy).jointDense

/-! ## Upgrade -/

class UpgradeAPI : Prop where
  /-- For a possibly nonadapted gauge after a perturbation argument. -/
  intrinsic {c : Mode} {p : ℕ} {d : Data}
    (h : Baseline c p d) (hd : JointDense c p d)
    (ht : Triker d.1.1 d.2.2) : IntrinsicSeed c p d.1

  intrinsic_of_physical {c : Mode} {p : ℕ} {y : Seed}
    (ha : IsCut c.α) (hp : 0 < p) (hl : Loops p y)
    (hm : (seedC c coreLevel).mem y)
    (hd : Damped coreLevel y.1)
    (hg : c.gas = true → Gentle (gasBudget coreLevel) y.1)
    (he : ExactSeed c.α y) (hw : CapTest c.α y.1)
    (h : PhysicalDense c p y) :
    IntrinsicSeed c p y

  /-- Persistence and repetition combined: no upper bound on q. -/
  stable_seed {c : Mode} {p : ℕ} {y : Seed} (h : Plot c p y) :
    ∃ ε > (0 : ℝ), ∀ ⦃q : ℕ⦄, 0 < q → p ∣ q → ∀ ⦃z : Seed⦄,
      Loops q z → seedC c coreLevel (z - y) ε → ExactSeed c.α z →
      Plot c q z

  /-- Raised order vacuum linear solver even with conservation
  only required in the open region (for e.g. Ha5). -/
  high_vac {α : ℝ} {p m n : ℕ} {g : Tensor}
    (h : Reg α p g) (hm : coreLevel ≤ m) (hn : 10000 + n ≤ m)
    (hc : IsCd m g) (hd : Damped m g)
    (z : Circle) (R : Fin 2 → Tensor)
    (ht : LoopTwist p z R) (hr : ∀ i, IsCd m (R i))
    (hdiv : ∀ i, Cap α (divert g (R i))) :
    ∃ u : Fin 2 → Tensor, LoopTwist p z u ∧ (∀ i, IsCd n (u i)) ∧
      ∀ i, Cap α (gravLin g (u i) - R i)

def PhysicalDenseVac (α : ℝ) (p : ℕ) (g : Tensor) : Prop :=
  ∀ (z : Circle) (R : Fin 2 → Tensor), LoopTwist p z R →
    (∀ i, IsCd (1000000 + baseLevel : ℕ) (R i)) → (∀ i, divert g (R i) = 0) →
    ∀ ε > (0 : ℝ), ∃ (u T : Fin 2 → Tensor),
      LoopTwist p z u ∧ (∀ i, IsCd (900 + baseLevel : ℕ) (u i)) ∧
      LoopTwist p z T ∧ (∀ i, cdGauge (800 + baseLevel) (T i) ε) ∧
      ∀ i, Cap α (gravLin g (u i) - R i - T i)

section
variable [UpgradeAPI] {c : Mode} {α : ℝ} {p q : ℕ}

theorem Plot.of_dvd {y : Seed} (h : Plot c p y) (hq : 0 < q) (hp : p ∣ q) :
    Plot c q y := by
  obtain ⟨ε, he, hh⟩ := UpgradeAPI.stable_seed h
  apply hh hq hp (h.loops.of_dvd hp) _ h.exactSeed
  rw [sub_self]
  exact seedC_solid.valid.mono seedC_solid.valid.zero he.le

theorem Reg.of_dvd {g : Tensor} (h : Reg α p g) (hq : 0 < q) (hp : p ∣ q) :
    Reg α q g :=
  plot_vac.mp (h.toSeed.of_dvd hq hp)

theorem Reg.stable_all {g : Tensor} (h : Reg α p g) :
    ∃ ε > (0 : ℝ), ∀ ⦃q : ℕ⦄, 0 < q → p ∣ q → ∀ ⦃g' : Tensor⦄,
      Echo q g' → cdGauge coreLevel (g' - g) ε → Vac α g' →
      Reg α q g' := by
  obtain ⟨ε, he, hh⟩ := UpgradeAPI.stable_seed h.toSeed
  refine ⟨ε, he, fun q hq hp g' hl hd hv => plot_vac.mp ?_⟩
  apply hh hq hp (((loops_field _).mpr hl).prod .zero) _ (exactSeed_vac.mpr hv)
  rw [Prod.mk_sub_mk, sub_self, seedC_vac]
  exact hd

theorem Reg.stable {g : Tensor} (h : Reg α p g) :
    ∃ ε > (0 : ℝ), ∀ ⦃g' : Tensor⦄,
      Echo p g' → cdGauge coreLevel (g' - g) ε → Vac α g' →
      Reg α p g' :=
  let ⟨ε, he, hh⟩ := h.stable_all
  ⟨ε, he, hh h.hp dvd_rfl⟩

theorem PhysicalDense.reg {y : Seed} (h : PhysicalDense c p y)
    (ha : IsCut c.α) (hp : 0 < p) (hl : Loops p y)
    (hm : (seedC c coreLevel).mem y)
    (hd : Damped coreLevel y.1)
    (hg : c.gas = true → Gentle (gasBudget coreLevel) y.1)
    (he : ExactSeed c.α y) (hw : CapTest c.α y.1) :
    Plot c p y :=
  ⟨ha, hp, hl, hm, hd, hg, he, hw,
   UpgradeAPI.intrinsic_of_physical ha hp hl hm hd hg he hw h⟩

theorem PhysicalDenseVac.reg {g : Tensor} (h : PhysicalDenseVac α p g)
    (ha : IsCut α) (hp : 0 < p) (hl : Echo p g)
    (hc : IsCd coreLevel g)
    (hd : Damped coreLevel g) (he : Vac α g) (hw : CapTest α g) :
    Reg α p g := by
  refine plot_vac.mp (PhysicalDense.reg ?_ ha hp (((loops_field _).mpr hl).prod .zero)
    (mem_seedC_vac.mpr (hl.cd_mem hp hc)) hd (by intro h; cases h) (exactSeed_vac.mpr he) hw)
  intro z R ht hr hdiv ε hε
  obtain ⟨u, T, hu, hc', ht', htε, hcap⟩ := h z R ht hr hdiv ε hε
  refine ⟨fun i => (u i, 0), T, hu.prod .zero,
    fun i => mem_seedC_vac.mpr (Twists.cd_mem hu hp hc' i), ht', htε, ?_⟩
  intro i
  rw [stressLin_vac]
  exact hcap i

end

/-! ## Retraction

`proj` acts on metrics near a compact regular family. Additionally the
correction `proj - id` is represented via `fake`, which has a slot for
an *independent* equation residual. It vanishes if that slot is zero.
This stronger information helps retain mixed jet smallness (Ma2).

Loss `loss d` is independent of ceiling and family. In vacuum the same map
works at **all** the indicated regularities, which is important for finite
dimensional constructions where smooth dependence is used at a lower order
than the regularity needed in the end.
-/

/-- Pointwise law, at input `g`. -/
structure Retracts (α : ℝ) (p d k : ℕ)
    (proj : Tensor → Tensor) (fake : Tensor × Tensor → Tensor) (g : Tensor) : Prop where
  reg : Reg α p (proj g)
  smooth : Gauge.SmoothNear (loopsG p (cdGauge k)) (loopsG p (cdGauge (k - loss d)))
    d proj g
  fake_zero : fake (g, 0) = 0
  fake_eq ⦃R : Tensor⦄ :
    IsCd 0 R → Cap α (grav g - R) → proj g = g + fake (g, R)
  fake_smooth : Gauge.SmoothNear
    ((loopsG p (cdGauge k)).prod (loopsG p (cdGauge (k - 2))))
    (loopsG p (cdGauge (k - loss d))) d fake (g, 0)

/-- CSS gas version. -/
structure GasRetracts (α : ℝ) (p d k : ℕ)
    (proj : Seed → Seed) (fake : Seed × Tensor → Seed) (y : Seed) : Prop where
  reg : Plot (gasMode α) p (proj y)
  smooth : Gauge.SmoothNear (cssG (seedC (gasMode α) k))
    (cssG (seedC (gasMode α) (k - loss d))) d proj y
  fake_zero : fake (y, 0) = 0
  fake_eq ⦃R : Tensor⦄ :
    IsCd 0 R → Cap α (stressOp y - R) → proj y = y + fake (y, R)
  fake_smooth : Gauge.SmoothNear
    ((cssG (seedC (gasMode α) k)).prod (cssG (cdGauge (k - 2))))
    (cssG (seedC (gasMode α) (k - loss d))) d fake (y, 0)

class RetractAPI : Prop where
  vac {α : ℝ} {p d m M : ℕ} {K : Set Tensor}
    (ha : IsCut α) (hp : 0 < p)
    (hd : 1 ≤ d) (hm : coreLevel + loss d ≤ m) (hM : m ≤ M)
    (hc : (cdGauge m).Compact K)
    (h : ∀ g ∈ K, Reg α p g) (hD : ∀ g ∈ K, Damped M g) :
    ∃ ε > (0 : ℝ), ∃ proj fake, ∀ k ∈ Icc m M, ∀ g : Tensor,
      Echo p g → IsCd k g → (∃ g₀ ∈ K, cdGauge m (g - g₀) ε) →
      Retracts α p d k proj fake g

  gas {α : ℝ} {p d k : ℕ} {K : Set Seed}
    (ha : IsCut α) (hp : 0 < p)
    (hd : 1 ≤ d) (hk : coreLevel + loss d ≤ k)
    (hc : (seedC (gasMode α) k).Compact K)
    (hcss : ∀ y ∈ K, IsCSS y)
    (h : ∀ y ∈ K, Plot (gasMode α) p y)
    (hg : ∀ y ∈ K, Gentle (gasBudget k) y.1) :
    ∃ ε > (0 : ℝ), ∃ proj fake, ∀ y : Seed, IsCSS y →
      (∃ y₀ ∈ K, seedC (gasMode α) k (y - y₀) ε) →
      GasRetracts α p d k proj fake y

namespace Retracts

variable {α : ℝ} {p d k : ℕ} {proj : Tensor → Tensor} {fake : Tensor × Tensor → Tensor}
  {g : Tensor}

theorem fixes (h : Retracts α p d k proj fake g) (hv : Vac α g) : proj g = g := by
  rw [h.fake_eq (R := 0) .zero (by rw [sub_zero]; exact hv), h.fake_zero, add_zero]

theorem mem (h : Retracts α p d k proj fake g) : (cdGauge (k - loss d)).mem (proj g) :=
  (mem_loopsG.mp h.smooth.apply_mem).2

theorem cd (h : Retracts α p d k proj fake g) : IsCd (k - loss d : ℕ) (proj g) :=
  let ⟨_, hr⟩ := h.mem
  hr.isCd

end Retracts

namespace GasRetracts

variable {α : ℝ} {p d k : ℕ} {proj : Seed → Seed} {fake : Seed × Tensor → Seed} {y : Seed}

theorem fixes (h : GasRetracts α p d k proj fake y) (hv : ExactSeed α y) : proj y = y := by
  rw [h.fake_eq (R := 0) .zero (by rw [sub_zero]; exact hv), h.fake_zero, add_zero]

theorem css (h : GasRetracts α p d k proj fake y) : IsCSS (proj y) :=
  (mem_cssG.mp h.smooth.apply_mem).1

theorem mem (h : GasRetracts α p d k proj fake y) :
    (seedC (gasMode α) (k - loss d)).mem (proj y) :=
  (mem_cssG.mp h.smooth.apply_mem).2

end GasRetracts

/-! ## Pacing

We pace an arbitrary slowly switching sequence in a regular compact set.
This covers path and family versions, both one-way infinite transitions
(eventually constant input is allowed) and long periods. For a periodic
input the output station is again regular for the multiplied period.

Shadowing is meant to arbitrary requested accuracy on requested windows
if switching is sufficiently slow — e.g. the error on a plateau will be
very small, not necessarily decaying further out on the plateau.
No finite-range property or product-topology continuity is assumed.
-/

structure Slow (m : ℕ) (K : Set Tensor) (δ : ℝ) (f : ℤ → Tensor) : Prop where
  mem (i : ℤ) : f i ∈ K
  step (i : ℤ) : cdGauge m (f (i+1) - f i) δ

structure Pace (p m n : ℕ) (K : Set Tensor) (δ : ℝ) (P : (ℤ → Tensor) → Tensor) : Prop where
  pos : 0 < δ
  mem ⦃f⦄ : Slow m K δ f → (cdGauge n).mem (P f)
  fixed ⦃g⦄ : g ∈ K → P (fun _ => g) = g
  shift ⦃f⦄ : Slow m K δ f → ∀ j : ℤ,
    P (fun i => f (i + j)) = scroll (j * p) (P f)
  continuous ⦃f⦄ : Slow m K δ f → ∀ ε > (0 : ℝ), ∃ η > 0,
    ∀ f', (∀ i : ℤ, cdGauge m (f' i - f i) η) →
      cdGauge n (P f' - P f) ε
  shadow (R : ℝ) : ∀ ε > (0 : ℝ), ∃ η ∈ Ioc 0 δ, ∀ f, Slow m K η f →
    ∀ i : ℤ, ∀ x ∈ band (-R) R,
      cnorm n (scroll (i * p) (P f) - f i) x ≤ ε

structure VacPace (α : ℝ) (p m n : ℕ) (K : Set Tensor) (δ : ℝ) (P : (ℤ → Tensor) → Tensor) :
    Prop extends Pace p m n K δ P where
  vac ⦃f⦄ : Slow m K δ f → Vac α (P f)
  damped ⦃f⦄ : Slow m K δ f → Damped m (P f)
  reg ⦃f⦄ : Slow m K δ f → ∀ q : ℕ, 0 < q → Function.Periodic f q →
    Reg α (q * p) (P f)

class PaceAPI : Prop where
  vac {α : ℝ} {p m : ℕ} {K : Set Tensor}
    (ha : IsCut α) (hp : 0 < p)
    (hm : coreLevel + loss 1 ≤ m)
    (hc : (cdGauge m).Compact K)
    (h : ∀ g ∈ K, Reg α p g) (hD : ∀ g ∈ K, Damped m g) :
    ∃ δ P, VacPace α p m (m - loss 1) K δ P
  /-- The analogue without correction, to pace auxiliary fields. -/
  plain {p m : ℕ} {K : Set Tensor}
    (hp : 0 < p)
    (hc : (cdGauge m).Compact K) (h : ∀ g ∈ K, Echo p g) :
    ∃ δ P, Pace p m m K δ P

section
variable {p m n : ℕ} {K : Set Tensor} {δ : ℝ} {f : ℤ → Tensor} {P : (ℤ → Tensor) → Tensor}

theorem Slow.mono (h : Slow m K δ f) {η : ℝ} (hle : δ ≤ η) : Slow m K η f :=
  ⟨h.mem, fun i => (cdGauge_valid _).mono (h.step i) hle⟩

theorem Slow.const {g : Tensor} (h : g ∈ K) (hd : 0 ≤ δ) : Slow m K δ (fun _ => g) := by
  refine ⟨fun _ => h, fun _ => ?_⟩
  rw [sub_self]
  exact (cdGauge_valid _).mono (cdGauge_valid _).zero hd

theorem Slow.shift (h : Slow m K δ f) (j : ℤ) : Slow m K δ (fun i => f (i + j)) := by
  refine ⟨fun i => h.mem _, fun i => ?_⟩
  rw [add_right_comm i]
  exact h.step (i + j)

theorem Pace.cd (h : Pace p m n K δ P) (hf : Slow m K δ f) : IsCd n (P f) :=
  let ⟨_, hr⟩ := h.mem hf
  hr.isCd

theorem Pace.echo (h : Pace p m n K δ P) (hf : Slow m K δ f)
    {q : ℕ} (hq : Function.Periodic f q) : Echo (q * p) (P f) := by
  rw [← loops_field, Loops, Nat.cast_mul, ← h.shift hf q, show (fun i => f (i + q)) = f from
    funext hq]

end

/-! ## Simultaneous bounds in the joint linear vacuum solver -/

structure Solver (c : Mode) (p k : ℕ) (K : Set Data) (A : Finset ℝ)
    (inv : Data → Force →ₗ[ℝ] Ctrl) : Prop where
  solves ⦃d⦄ : d ∈ K → ∀ ⦃f⦄, (forceH c k).mem f → linOp d (inv d f) = f
  shift ⦃d⦄ : d ∈ K → ∀ ⦃f⦄, (forceH c k).mem f →
    inv d (scroll p f) = scroll p (inv d f)
  bound : ∃ C > (0 : ℝ), ∀ ⦃d⦄, d ∈ K → ∀ ⦃f⦄, (forceH c k).mem f →
    ∀ ⦃s : ℝ⦄, s = (k : ℝ) ∨ s ∈ A → ∀ ⦃r⦄, forceH c s f r →
      ctrlH c k s (inv d f) (C * r)
  continuous ⦃d⦄ : d ∈ K → ∀ ⦃f⦄, (forceH c k).mem f →
    ∀ n : ℕ, 1000 + n ≤ k →
    ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ ⦃d'⦄, d' ∈ K → dataC c (3000 + k) (d' - d) δ →
      ∀ ⦃f'⦄, forceH c k (f' - f) δ →
      ctrlC c n (inv d' f' - inv d f) ε

namespace Solver

variable {c : Mode} {p k : ℕ} {K : Set Data} {A : Finset ℝ} {inv : Data → Force →ₗ[ℝ] Ctrl}
  (h : Solver c p k K A inv) {d : Data} {f : Force}
include h

theorem mem (hd : d ∈ K) (hf : (forceH c k).mem f) : (ctrlH c k k).mem (inv d f) := by
  obtain ⟨C, _, hh⟩ := h.bound
  obtain ⟨r, hr⟩ := hf
  exact ⟨_, hh hd ⟨_, hr⟩ (.inl rfl) hr⟩

theorem loops (hd : d ∈ K) (hf : (forceH c k).mem f) (hl : Loops p f) :
    Loops p (inv d f) := by
  rw [Loops, ← h.shift hd hf, hl.eq]

theorem twist (hd : d ∈ K) {z : Circle} {u : Fin 2 → Force}
    (hu : ∀ i, (forceH c k).mem (u i)) (ht : LoopTwist p z u) :
    LoopTwist p z (fun i => inv d (u i)) :=
  ht.map _ fun i => h.shift hd (hu i)

end Solver

class LinearAPI : Prop where
  solver {c : Mode} {p k : ℕ} {K : Set Data}
    (hv : c.gas = false) (hs : Setup c p k K)
    (hc : (dataC c (3000 + k)).Compact K)
    (A : Finset ℝ) (hA : ∀ s ∈ A, s ∈ Icc (1/2 : ℝ) (k : ℝ)) :
    ∃ inv, Solver c p k K A inv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
