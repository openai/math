module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan

/-!
# Statistical realization

Interface for rendering capped vacuum spaces by introducing oscillations,
given effective metric and brightness data of sufficient finite regularity.
Data depend Lipschitz continuously on a finite-dimensional parameter varying
in a compact set; output also varies continuously. At an anchor parameter we
also require realization on the deck, with collars fixed before demanding
arbitrary accuracy of the realization. Compare V.D and SB R.

This file gives:

* `Album`, `Vacuum` and their `Good` properties (including short segment tests).
* `End`: statistical realization property.
* `UnderAPI`: extracting effective geometry.
* `BrightAPI`: upgrading the tests to a symmetry-breaking criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open Cyl Render DeckStat Geometry

/-! ## Effective family -/

abbrev Par := ℝ × V 4 × ℝ

structure Album where
  α : ℝ
  p : ℕ
  K : Set Par
  σ : Par → Seed
  a₀ : Par

namespace Album

variable (μ : Album)

def g (a : Par) : Tensor := (μ.σ a).1

def b (a : Par) : Glow := Gas.phys (Gas.light (μ.g a) ((μ.σ a).2 ^ 2))

structure Good (n : ℕ) : Prop where
  compact : IsCompact μ.K
  anchor : μ.a₀ ∈ μ.K
  reg ⦃a⦄ : a ∈ μ.K → GasReg μ.α μ.p (μ.σ a)
  gentle ⦃a⦄ : a ∈ μ.K → Damping.Gentle n (μ.g a)
  mem ⦃a⦄ : a ∈ μ.K → (seedC (gasMode μ.α) n).mem (μ.σ a)
  lip : ∃ C : ℝ, 0 < C ∧ ∀ ⦃a⦄, a ∈ μ.K → ∀ ⦃a'⦄, a' ∈ μ.K →
    seedC (gasMode μ.α) n (μ.σ a - μ.σ a') (C * dist a a')

end Album

/-! ## Rendered family -/

structure Vacuum where
  q : ℕ
  h : Par → Tensor
  s : Kernel.Scale

namespace Vacuum

variable (v : Vacuum)

/-- Finite-demand output (before brightness upgrade). Tests apply after
any common spacetime scaling, with the metric *coefficients* just composed. -/
structure OK (k m : ℕ) (μ : Album) (M : ℝ) : Prop where
  hq : 0 < v.q
  dvd : μ.p ∣ v.q
  scale : v.s.Good m
  large : M < v.s.K
  reach : v.s.reach < 1 / (100 * M)
  echo ⦃a⦄ : a ∈ μ.K → Echo v.q (v.h a)
  good ⦃a⦄ : a ∈ μ.K → Cyl.Good (v.h a)
  vac ⦃a⦄ : a ∈ μ.K → Vac μ.α (v.h a)
  intrinsic ⦃a⦄ : a ∈ μ.K → Intrinsic μ.α v.q (v.h a)
  mem ⦃a⦄ : a ∈ μ.K → (cdGauge k).mem (v.h a)
  cont ⦃a⦄ : a ∈ μ.K → (cdGauge k).Tendsto v.h (𝓝[μ.K] a) (v.h a)
  test ⦃a⦄ : a ∈ μ.K → ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃z⦄, rad z ∈ Icc M⁻¹ M →
    Kernel.Test v.s (met (μ.g a) ∘ (r • ·)) (met (v.h a) ∘ (r • ·)) z

/-- Also require symmetry breaking in bright regions, tested on small
balls in dyadically rescaled windows. -/
structure Good (k m : ℕ) (μ : Album) (M : ℝ) : Prop extends v.OK k m μ M where
  bright ⦃a⦄ : a ∈ μ.K → ∀ (j : ℤ) ⦃z⦄, z ∈ region μ.α → rad z ∈ Icc 1 2 →
    M⁻¹ ≤ ‖Coord.ricci (met (μ.g a) ∘ dy j) z‖ →
    Coord.NoHomothety (met (v.h a) ∘ dy j) (Metric.ball z M⁻¹)

end Vacuum

/-! ## Realization -/

class End : Prop where
  realize (k m : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ μ : Album, μ.Good n →
      ∃ Bmin : ℝ, ∀ P : Plan,
        P.Ready n (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀) → Bmin ≤ P.B →
        ∃ U, P.Collar U ∧ ∀ M : ℝ, 2 ≤ M →
          ∃ v : Vacuum, v.Good k m μ M ∧
            ∃ (s' : Kernel.Scale) (D : Draw), s'.Good m ∧ M < s'.K ∧
              D.Valid k P U (met (v.h μ.a₀)) M s'

/-! ## Related properties -/

class UnderAPI : Prop where
  under (n : ℕ) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ {μ : Album}, μ.Good j →
    Plan.Under n (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀)

class BrightAPI : Prop where
  upgrade : ∃ m₀ : ℕ, ∀ {n : ℕ}, 4 ≤ n → ∀ {μ : Album}, μ.Good n → ∀ M : ℝ, 2 ≤ M →
    ∃ D ≥ M, ∀ {k m : ℕ}, 4 ≤ k → m₀ ≤ m → ∀ {v : Vacuum},
      v.OK k m μ D → v.Good k m μ M

/-! ## Regularity and lowering demands -/

namespace Album.Good

variable {μ : Album} {n : ℕ} (h : μ.Good n)
include h

theorem hp : 0 < μ.p := (h.reg h.anchor).hp

theorem hα : IsCut μ.α := (h.reg h.anchor).hα

theorem g_mem {a} (ha : a ∈ μ.K) : (cdGauge n).mem (μ.g a) :=
  let ⟨_, hr⟩ := h.mem ha
  ⟨_, hr.1⟩

theorem good {a} (ha : a ∈ μ.K) : Cyl.Good (μ.g a) :=
  (h.reg ha).good

theorem echo {a} (ha : a ∈ μ.K) : Echo μ.p (μ.g a) :=
  (h.reg ha).echo

theorem cd {a} (ha : a ∈ μ.K) : IsCd n (μ.g a) :=
  let ⟨_, hr⟩ := h.g_mem ha
  hr.isCd

theorem cont {a} (ha : a ∈ μ.K) :
    (seedC (gasMode μ.α) n).Tendsto μ.σ (𝓝[μ.K] a) (μ.σ a) := by
  obtain ⟨C, hc, hC⟩ := h.lip
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a (div_pos hε hc))] with b hb hb'
  exact seedC_solid.valid.mono (hC hb ha) ((lt_div_iff₀' hc).mp hb').le

theorem g_cont {a} (ha : a ∈ μ.K) :
    (cdGauge n).Tendsto μ.g (𝓝[μ.K] a) (μ.g a) :=
  (Gauge.tendsto_prod.mp (h.cont ha)).1

theorem compact_image : (seedC (gasMode μ.α) n).Compact (μ.σ '' μ.K) :=
  Gauge.compact_image h.compact (fun _ ha => h.mem ha) (fun _ => h.cont)

theorem g_compact : (cdGauge n).Compact (μ.g '' μ.K) :=
  Gauge.compact_image h.compact (fun _ => h.g_mem) (fun _ => h.g_cont)

theorem of_le {j : ℕ} (hj : j ≤ n) : μ.Good j :=
  { h with
    gentle := fun _ ha => (h.gentle ha).of_le hj
    mem := fun _ ha => (seedC_drop hj).mem (h.mem ha)
    lip := by
      obtain ⟨C, hc, hC⟩ := h.lip
      obtain ⟨D, hd, hD⟩ := (seedC_drop (c := gasMode μ.α) hj).bound
      exact ⟨_, mul_pos hd hc, fun _ ha _ hb => by rw [mul_assoc]; exact hD _ _ (hC ha hb)⟩ }

end Album.Good

namespace Vacuum

variable {μ : Album} {v : Vacuum} {k m k' m' : ℕ} {M : ℝ}

theorem OK.cd (h : v.OK k m μ M) {a} (ha : a ∈ μ.K) : IsCd k (v.h a) :=
  let ⟨_, hr⟩ := h.mem ha
  hr.isCd

theorem OK.of_le (h : v.OK k m μ M) (hk : k' ≤ k) (hm : m' ≤ m) : v.OK k' m' μ M :=
  { h with
    scale := h.scale.mono hm
    mem := fun _ ha => (cdGauge_drop hk).mem (h.mem ha)
    cont := fun _ ha => (cdGauge_drop hk).tendsto (h.cont ha) }

theorem Good.of_le (h : v.Good k m μ M) (hk : k' ≤ k) (hm : m' ≤ m) : v.Good k' m' μ M :=
  ⟨h.toOK.of_le hk hm, h.bright⟩

theorem OK.mono (h : v.OK k m μ M) {D : ℝ} (hD : 0 < D) (hDM : D ≤ M) :
    v.OK k m μ D :=
  { h with
    large := hDM.trans_lt h.large
    reach := h.reach.trans_le
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hDM (by norm_num)))
    test := fun _ ha _ hr _ hz =>
      h.test ha hr ⟨(inv_anti₀ hD hDM).trans hz.1, hz.2.trans hDM⟩ }

end Vacuum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
