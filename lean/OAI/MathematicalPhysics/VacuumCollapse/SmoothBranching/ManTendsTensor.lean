module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Convergence of tensors

Like `Mfd.TensorAt` and `TendsMCAt`, `Mfd.TendsTensorAt` uses tests in all preferred
charts. Thus we can pull back without regularity assumptions on the atlas; with
local regularity we can test in one chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff

variable {m n : ℕ} {k r : ℕ∞ω} {ι : Type*} {l : Filter ι}

theorem TendsCAt.coord_pullback
    {g : ι → V n → Mat n n} {g₀ : V n → Mat n n}
    {f : ι → V m → V n} {f₀ : V m → V n} {x : V m}
    (hg : TendsCAt k l g g₀ (f₀ x)) (hf : TendsCAt (k + 1) l f f₀ x) :
    TendsCAt k l (fun i => Coord.pullback (f i) (g i)) (Coord.pullback f₀ g₀) x := by
  have hJ : TendsCAt k l (fun i => jacmat (f i)) (jacmat f₀) x :=
    (hf.fderiv_right le_rfl).clm (matCL n m).symm.toContinuousLinearMap
  have hG := (hf.of_le (self_le_add_right k 1)).andThen hg
  have hp : ∀ p : Mat n n × Mat n m, ContDiffAt ℝ k (fun z => pull z.1 z.2) p := by
    intro p
    have h₁ : ContDiffAt ℝ k Prod.fst p := contDiffAt_fst
    have h₂ : ContDiffAt ℝ k Prod.snd p := contDiffAt_snd
    exact (h₂.matrix_transpose.matrix_mul h₁).matrix_mul h₂
  exact (hG.prodMk hJ).post (hp _)

namespace Mfd

/-- Tensor convergence at a point, tested in all preferred charts. -/
def TendsTensorAt (M : Mfd m) (k : ℕ∞ω) (l : Filter ι)
    (g : ι → M → Mat m m) (g₀ : M → Mat m m) (x : M) : Prop :=
  ∀ p, x ∈ (M.chart p).source →
    TendsCAt k l (fun i => M.inChart (g i) (M.chart p)) (M.inChart g₀ (M.chart p)) (M.chart p x)

variable {M : Mfd m} {N : Mfd n} {x : M} {g : ι → M → Mat m m} {g₀ : M → Mat m m}

theorem TendsTensorAt.of_le (h : M.TendsTensorAt k l g g₀ x) (hr : r ≤ k) :
    M.TendsTensorAt r l g g₀ x :=
  fun p hp => (h p hp).of_le hr

theorem TendsTensorAt.tensorAt (h : M.TendsTensorAt k l g g₀ x) : M.TensorAt k g₀ x :=
  fun p hp => (h p hp).contDiffAt

theorem TensorAt.tendsTensorAt (h : M.TensorAt k g₀ x) :
    M.TendsTensorAt k l (fun _ => g₀) g₀ x :=
  fun p hp => (h p hp).tendsCAt

theorem TendsTensorAt.reindex (h : M.TendsTensorAt k l g g₀ x)
    {ι' : Type*} {l' : Filter ι'} {u : ι' → ι} (hu : Tendsto u l' l) :
    M.TendsTensorAt k l' (fun i => g (u i)) g₀ x :=
  fun p hp => (h p hp).reindex hu

theorem TendsTensorAt.infty (h : ∀ j : ℕ, M.TendsTensorAt j l g g₀ x) :
    M.TendsTensorAt ∞ l g g₀ x :=
  fun p hp => .infty fun j => h j p hp

theorem TendsTensorAt.congr {g' : ι → M → Mat m m} {g₀' : M → Mat m m}
    (hg : M.TendsTensorAt k l g g₀ x)
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 z.2 = g' z.1 z.2)
    (h₀ : g₀ =ᶠ[𝓝 x] g₀') :
    M.TendsTensorAt k l g' g₀' x := by
  intro p hp
  refine (hg p hp).congr ?_ (M.inChart_congr h₀ hp)
  have he : Tendsto (M.chart p).symm (𝓝 (M.chart p x)) (𝓝 x) := by
    simpa only [ContinuousAt, (M.chart p).left_inv hp] using
      (M.chart p).symm.continuousAt ((M.chart p).map_source hp)
  filter_upwards [(tendsto_id.prodMap he).eventually h] with z hz
  change g z.1 ((M.chart p).symm z.2) = _ at hz
  unfold inChart pullback
  rw [hz]
  rfl

theorem tendsTensorAt_flat_iff {g : ι → V m → Mat m m} {g₀ : V m → Mat m m} {x : V m} :
    (flat m).TendsTensorAt k l g g₀ x ↔ TendsCAt k l g g₀ x := by
  unfold TendsTensorAt
  have e (f : V m → Mat m m) : (flat m).inChart f (.refl _) = f := inChart_flat f x
  simp only [e]
  exact ⟨fun h => h x ((flat m).mem x), fun h _ _ => h⟩

theorem TendsTensorAt.pullback {g : ι → N → Mat n n} {g₀ : N → Mat n n}
    {f : ι → M → N} {f₀ : M → N} (hg : N.TendsTensorAt k l g g₀ (f₀ x))
    (hf : TendsMCAt M N (k + 1) l f f₀ x) :
    M.TendsTensorAt k l (fun i => M.pullback N (f i) (g i)) (M.pullback N f₀ g₀) x := by
  intro p hp
  let q := f₀ x
  have hq : f₀ x ∈ (N.chart q).source := N.mem _
  have h : TendsCAt k l (fun i => N.inChart (g i) (N.chart q)) (N.inChart g₀ (N.chart q))
      ((N.chart q ∘ f₀ ∘ (M.chart p).symm) (M.chart p x)) := by
    simpa only [Function.comp_apply, (M.chart p).left_inv hp] using hg q hq
  have h₁ := hf.of_le (self_le_add_left 1 k)
  refine (h.coord_pullback (hf.tendsCAt hp hq)).congr ?_
    (inChart_pullback h₁.cdAt hp hq g₀).symm
  rw [← (M.chart p).map_nhds_eq hp, prod_map_right, eventually_map]
  filter_upwards [h₁.eventually_cdAt M.reg_one N.reg_one (by decide),
    tendsto_snd.eventually ((M.chart p).open_source.mem_nhds hp),
    hf.tendsto.eventually ((N.chart q).open_source.mem_nhds hq)] with z hd hpz hqz
  exact (inChart_pullback hd hpz hqz (g z.1)).symm.eq_of_nhds

variable {e : OpenPartialHomeomorph M (V m)}

theorem TendsTensorAt.inChart (hg : M.TendsTensorAt k l g g₀ x)
    (he : IsChart M (k + 1) e) (hx : x ∈ e.source) :
    TendsCAt k l (fun i => M.inChart (g i) e) (M.inChart g₀ e) (e x) := by
  have h : M.TendsTensorAt k l g g₀ (e.symm (e x)) := by rwa [e.left_inv hx]
  exact tendsTensorAt_flat_iff.mp (h.pullback (he.symm_cdAt (e.map_source hx)).tendsMCAt)

theorem tendsTensorAt_of_inChart (he : IsChart M 1 e) (hx : x ∈ e.source)
    (hd : CdAt M (flat m) (k + 1) e x)
    (hg : TendsCAt k l (fun i => M.inChart (g i) e) (M.inChart g₀ e) (e x)) :
    M.TendsTensorAt k l g g₀ x := by
  refine ((tendsTensorAt_flat_iff.mpr hg).pullback hd.tendsMCAt).congr ?_
    (eventuallyEq_pullback_inChart he hx g₀)
  filter_upwards [tendsto_snd.eventually (e.open_source.mem_nhds hx)] with z hz
  exact pullback_inChart he hz _

theorem tendsTensorAt_iff (he : IsChart M (k + 1) e) (hx : x ∈ e.source) :
    M.TendsTensorAt k l g g₀ x ↔
      TendsCAt k l (fun i => M.inChart (g i) e) (M.inChart g₀ e) (e x) :=
  ⟨fun h => h.inChart he hx,
    tendsTensorAt_of_inChart (he.of_le (self_le_add_left _ _)) hx (he.cdAt hx)⟩

theorem tendsTensorAt_iff_chart (hM : CdAt M M (k + 1) id x)
    {p : M} (hp : x ∈ (M.chart p).source) :
    M.TendsTensorAt k l g g₀ x ↔
      TendsCAt k l (fun i => M.inChart (g i) (M.chart p))
        (M.inChart g₀ (M.chart p)) (M.chart p x) :=
  ⟨fun h => h p hp, tendsTensorAt_of_inChart (M.isChart p) hp (cdAt_chart hM hp)⟩

theorem TendsTensorAt.eventually_tensorAt (h : M.TendsTensorAt k l g g₀ x)
    (hM : Reg M (k + 1)) (hk : k ≠ ∞) :
    ∀ᶠ z in l ×ˢ 𝓝 x, M.TensorAt k (g z.1) z.2 := by
  have ht := (tendsto_id (x := l)).prodMap ((M.chart x).continuousAt (M.mem x))
  filter_upwards [ht.eventually ((h x (M.mem x)).eventually_contDiffAt le_rfl hk),
    tendsto_snd.eventually ((M.chart x).open_source.mem_nhds (M.mem x))] with z hcz hxz
  exact (tensorAt_iff_chart (hM _) hxz).mpr hcz

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsMCAt.tendsCAt_line {a : ι → M → ℝ} {a₀ : M → ℝ}
    (h : TendsMCAt M line k l a a₀ x) {p : M} (hp : x ∈ (M.chart p).source) :
    TendsCAt k l (fun i => a i ∘ (M.chart p).symm) (a₀ ∘ (M.chart p).symm) (M.chart p x) :=
  (h.tendsCAt hp (line.mem _)).apply 0

theorem inChart_smul_field (a : M → ℝ) (f : M → Mat m m)
    (e : OpenPartialHomeomorph M (V m)) :
    M.inChart (fun y => a y • f y) e = fun z => a (e.symm z) • M.inChart f e z := by
  funext z
  simp only [inChart, pullback, pull, Matrix.mul_smul, Matrix.smul_mul]

theorem TendsTensorAt.smul {a : ι → M → ℝ} {a₀ : M → ℝ}
    (hg : M.TendsTensorAt k l g g₀ x) (ha : TendsMCAt M line k l a a₀ x) :
    M.TendsTensorAt k l (fun i y => a i y • g i y) (fun y => a₀ y • g₀ y) x := by
  intro p hp
  simp only [inChart_smul_field]
  exact (ha.tendsCAt_line hp).smul (hg p hp)

end Mfd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
