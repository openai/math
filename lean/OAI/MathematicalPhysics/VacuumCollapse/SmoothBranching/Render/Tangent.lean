module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds

/-!
# Physical vacuum tangents

The common retraction fixes infinitesimal vacuum variations to
first order (the fake correction formula). Also, tangent vectors
to actual vacuum families are infinitesimal vacuum variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

/-! ## Tangents -/

@[expose] public section

open Cyl
open scoped FastInstances ModuleShortcut

/-- A regular solution of the linearized vacuum equations
(no gauge condition), with matching discretely self-similar period. -/
structure CapTangent (α : ℝ) (p n : ℕ) (g h : Tensor) : Prop where
  echo : Echo p h
  isCd : IsCd n h
  vac : Cap α (gravLin g h)

namespace CapTangent

variable {p m n : ℕ} {g h : Tensor} {α β : ℝ}

theorem of_le (t : CapTangent α p n g h) (hm : m ≤ n) : CapTangent α p m g h :=
  { t with isCd := t.isCd.of_le (Nat.cast_le.mpr hm) }

theorem of_full (t : CapTangent α p n g h) (ha : 1 < α) : CapTangent β p n g h :=
  { t with vac := t.vac.of_full ha }

end CapTangent
end

/-! ## Changing from gauges to Banach spaces -/

open Cyl Gauge Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Cell" p:arg k:arg => Cyc p k (EAlg.Ten ℝ)
local notation "space" p:arg k:arg => loopsG p (cdGauge k) (E := Tensor)

variable {p d k n : ℕ}

theorem ball_cell {x : Cell p k} {r : ℝ} (h : ‖x‖ ≤ r) : (space p k) x.val r :=
  ⟨(loops_field _).mpr x.echo, x.norm_le.mp h⟩

private abbrev value : Cell p k →ₗ[ℝ] Tensor :=
  Cyc.valₗ.copy Cyc.val (by ext x : 1; rw [Cyc.valₗ_apply])

theorem through_cycles {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] {g : Gauge F} {x : E}
    (L : E →ₗ[ℝ] F) (hL : ∀ y, g (L y) ‖y‖) {f : F → Tensor}
    {m : ℕ} (h : g.SmoothNear (space p m) d f (L x)) (hk : k < d) (hn : n ≤ m) :
    let v y := Cyc.lift p n (f (L y))
    ContDiffAt ℝ k v x ∧ ∀ᶠ y in 𝓝 x, (v y).val = f (L y) := by
  intro v
  have hc := h.pre L ofNorm_valid ⟨_, le_rfl⟩
    ⟨1, zero_le_one, fun y r hy => by rw [one_mul]; exact h.src.mono (hL _) hy⟩
  have he : ∀ᶠ y in ofNorm.around x, (v y).val = f (L y) := by
    filter_upwards [hc.eventually] with y hy
    obtain ⟨_, l, b⟩ := hy.apply_mem
    exact Cyc.val_lift_of_mem ⟨_, l.echo, b.lower hn⟩
  have hu : ofNorm.SmoothNear ofNorm d v x :=
    hc.lift ofNorm_valid value
      (fun a => ⟨a, fun y _ h => y.norm_le.mpr (h.2.lower hn)⟩)
      (he.mono fun _ h => ⟨⟨_, le_rfl⟩, h⟩)
  exact ⟨hu.contDiffAt hk, by rwa [around_ofNorm] at he⟩

namespace Retracts

variable {R : Tensor → Tensor} {F : Tensor × Tensor → Tensor}

public theorem through {α : ℝ} {b : Cell p k} (h : Retracts α p d k R F b.val)
    {i : ℕ} (hi : i < d) (hn : n ≤ k - loss d) :
    let v (y : Cell p k) := Cyc.lift p n (R y.val)
    ContDiffAt ℝ i v b ∧ ∀ᶠ y in 𝓝 b, (v y).val = R y.val := by
  exact through_cycles value (fun _ => ball_cell le_rfl) h.smooth hi hn

public theorem fake_through {α : ℝ} {b : Cell p k} (h : Retracts α p d k R F b.val)
    {i : ℕ} (hi : i < d) (hn : n ≤ k - loss d) :
    let v (y : Cell p k × Cell p (k - 2)) := Cyc.lift p n (F (y.1.val, y.2.val))
    ContDiffAt ℝ i v (b, 0) ∧
      ∀ᶠ y in 𝓝 (b, 0), (v y).val = F (y.1.val, y.2.val) := by
  exact through_cycles (value.prodMap value) (g := (space p k).prod (space p _))
    (fun y => ⟨ball_cell (norm_fst_le y), ball_cell (norm_snd_le y)⟩)
    (by simp only [LinearMap.prodMap_apply, map_zero]; exact h.fake_smooth) hi hn

end Retracts

/-! ## Tangents and the retraction -/

variable {α : ℝ} {g : ℝ → Cell p k} {v : Cell p k}

private theorem grav_curve (hk : 2 ≤ k) (hv : HasDerivAt g v 0)
    (h : Reg α p (g 0).val) :
    ∃ G : ℝ → Cell p (k - 2), ∃ y,
      HasDerivAt G y 0 ∧ (∀ᶠ t in 𝓝 0, (G t).val = grav (g t).val) ∧
      y.val = gravLin (g 0).val v.val := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
  exact ⟨gravCyc m ∘ g, _, ((gravCyc_cd h.hp h.good).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 hv,
    hv.continuousAt.eventually (eventually_gravCyc_val h.hp h.good),
    fderiv_gravCyc_val h.hp h.good _⟩

public theorem vac_var (hk : 2 ≤ k) (hv : HasDerivAt g v 0)
    (hr : ∀ᶠ t in 𝓝 0, Reg α p (g t).val) :
    CapTangent α p k (g 0).val v.val := by
  obtain ⟨G, y, hd, he, hy⟩ := grav_curve hk hv hr.self_of_nhds
  refine ⟨v.echo, v.isCd, fun x hx => ?_⟩
  rw [← hy, ← Cyc.eval_apply]
  apply ((Cyc.eval x).hasFDerivAt.comp_hasDerivAt 0 hd).unique
  apply (hasDerivAt_const _ 0).congr_of_eventuallyEq
  filter_upwards [he, hr] with t he ht
  rw [Function.comp_apply, Cyc.eval_apply, he]
  exact ht.vac x hx

/-- Retracting fixes a tangent vector. Formulated along any curve. -/
public theorem fixes_tangent {R : Tensor → Tensor} {F : Tensor × Tensor → Tensor}
    (hk : 2 ≤ k) (hd : 1 < d) (hn : n ≤ k - loss d)
    (hv : HasDerivAt g v 0)
    (h : ∀ᶠ t in 𝓝 0, Retracts α p d k R F (g t).val)
    (hr : Reg α p (g 0).val)
    (htan : CapTangent α p k (g 0).val v.val) :
    HasDerivAt (fun t => Cyc.lift p n (R (g t).val))
      (Cyc.lower (show n ≤ k by omega) v) 0 := by
  have hn' : n ≤ k := by omega
  -- Defect after removing the affine (cap-vanishing) part
  obtain ⟨G, y, hg, heG, heY⟩ := grav_curve hk hv hr
  let D (t : ℝ) := G t - G 0 - t • y
  have hD : HasDerivAt D 0 0 := by
    simpa using! (hg.sub_const (G 0)).sub ((hasDerivAt_id' _).smul_const y)
  have hD0 : D 0 = 0 := by simp [D]
  -- Fake correction along D: same derivative as fake correction along 0
  obtain ⟨hf1, hf2⟩ := h.self_of_nhds.fake_through hd hn
  let f (y : Cell p k × Cell p (k - 2)) := Cyc.lift p n (F (y.1.val, y.2.val))
  let L := fderiv ℝ f (g 0, 0)
  have hl : HasFDerivAt f L (g 0, 0) := (hf1.differentiableAt one_ne_zero).hasFDerivAt
  have hd₀ : HasDerivAt (fun t => f (g t, 0)) (L (v, 0)) 0 :=
    hl.comp_hasDerivAt (f := fun t => (g t, 0)) 0 (hv.prodMk (hasDerivAt_const _ _))
  have hd₁ : HasDerivAt (fun t => f (g t, D t)) (L (v, 0)) 0 :=
    (show HasFDerivAt f L (g 0, D 0) by rwa [hD0]).comp_hasDerivAt
      (f := fun t => (g t, D t)) 0 (hv.prodMk hD)
  have hz : L (v, 0) = 0 := by
    refine hd₀.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_)
    filter_upwards [h] with t ht
    simpa only [f, Cyc.val_zero, ht.fake_zero] using Cyc.lift_val (0 : Cell p n)
  -- Actual retraction = original + fake correction along D
  rw [hz] at hd₁
  have hd₂ := ((Cyc.lower hn').hasFDerivAt.comp_hasDerivAt 0 hv).add hd₁
  rw [add_zero] at hd₂
  apply hd₂.congr_of_eventuallyEq
  have tend : Tendsto D (𝓝 0) (𝓝 0) := hD0 ▸ hD.continuousAt
  filter_upwards [h, heG,
    (hv.continuousAt.tendsto.prodMk_nhds tend).eventually hf2] with t ht he hf
  have eq : (Cyc.lower hn' (g t) + f (g t, D t)).val = R (g t).val := by
    change (f (g t, D t)).val = F ((g t).val, (D t).val) at hf
    rw [Cyc.val_add, Cyc.val_lower, hf]
    refine (ht.fake_eq ((D t).isCd.of_le (by simp)) ?_).symm
    simp only [D, Cyc.val_sub, Cyc.val_smul, he, heG.self_of_nhds, heY]
    rw [← sub_add, sub_sub_cancel]
    exact Cap.add hr.vac (htan.vac.smul _)
  exact show Cyc.lift _ _ (R _) = _ from
    (congrArg _ eq.symm).trans (Cyc.lift_val _)

/-! ## Mark readings -/

variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : Tensor → A → Y}

public abbrev cellRead (f : Tensor → A → Y) (z : Cell p n × A) : Y :=
  f z.1.val z.2

public theorem read_line {e : Cell p n × A}
    (hf : DifferentiableAt ℝ (cellRead f) e) (v : Cell p n × A) :
    HasDerivAt (fun t : ℝ => f (e.1.val + t • v.1.val) (e.2 + t • v.2))
      (fderiv ℝ (cellRead f) e v) 0 := by
  have h : HasDerivAt (fun t : ℝ => cellRead f (e + t • v)) _ 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  simpa [cellRead] using h

/-- A differentiable disk in the vacuum locus with full mark readings
provides full rank on vacuum tangents. -/
public theorem span_disk {D : Y → Cell p n × A} {c : Y}
    (hn : 2 ≤ n) (hf : DifferentiableAt ℝ (cellRead f) (D 0))
    (hd : DifferentiableAt ℝ D 0)
    (hr : ∀ᶠ y in 𝓝 0, cellRead f (D y) = c + y ∧ Reg α p (D y).1.val)
    (y : Y) :
    ∃ h u, CapTangent α p n (D 0).1.val h ∧
      HasDerivAt (fun t : ℝ => f ((D 0).1.val + t • h) ((D 0).2 + t • u)) y 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
    simpa using hl.continuousAt.tendsto
  have hv := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  set v := fderiv ℝ D 0 y
  have tan := vac_var hn hv.fst ((ht.eventually hr).mono fun _ h => h.2)
  simp only [Function.comp_apply, zero_smul] at tan
  refine ⟨_, v.2, tan, ?_⟩
  have he : fderiv ℝ (cellRead f) (D 0) v = y :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)).unique
      ((hl.const_add c).congr_of_eventuallyEq ((ht.eventually hr).mono fun _ h => h.1))
  exact he ▸ read_line hf v

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
