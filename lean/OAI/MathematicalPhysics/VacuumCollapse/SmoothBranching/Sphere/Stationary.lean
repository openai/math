module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI

/-!
# Holding conditions locally on CSS families

Some of the station conditions are open, some are stable only for exact
solutions. We pass from joint smoothness in parameters to the stability
criteria for the cylinder gauges. For these purposes CSS is just repetition
with every dyadic period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra Cyl Render Damping
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
variable {n p k : ℕ}

/-! ## CSS station gauge -/

namespace SeedAt

variable {f : P → Seed} (h : SeedAt 1 n f x)
include h

lemma mem_gas (α : ℝ) : (seedC (gasMode α) n).mem (f x) := by
  rw [mem_seedC, mem_launchC]
  exact ⟨h.fst.mem, (by intro hn; cases hn), h.snd.mem one_ne_zero⟩

lemma tendsto_gas (α : ℝ) : (seedC (gasMode α) n).Tendsto f (𝓝 x) (f x) := by
  intro ε he
  filter_upwards [h.fst.tendsto ε he, h.snd.tendsto one_ne_zero ε he] with i hi hj
  exact ⟨hi, (by intro hn; cases hn), hj⟩

lemma stable [UpgradeAPI] {α : ℝ} (hn : coreLevel ≤ n) (hx : GasReg α p (f x)) :
    ∀ᶠ y in 𝓝 x, ExactSeed α (f y) → GasReg α p (f y) := by
  obtain ⟨ε, he, hs⟩ := UpgradeAPI.stable_seed hx
  filter_upwards [h.eventually one_ne_zero, (h.of_le hn).tendsto_gas α ε he] with y hy he
  exact hs hx.hp dvd_rfl (hy.css.loops p) he

end SeedAt

namespace RegAt

variable {f : P → Fabric} (h : RegAt n f x)
include h

lemma tends_cd : TendsCOn n (𝓝 x) f (f x) X :=
  of_cdGauge_tendsto h.isCd h.tendsto

lemma tends_near {y : Hy P} (hy : Near (𝓝 x) y) :
    TendsCOn n uf (fun _ => f y) (f x) X :=
  of_cdGauge_tendsto h.isCd (fun ε he => hy.ev (h.tendsto ε he))

lemma echo : Echo 1 (f x) := (h.css.loops 1).echo

lemma echo_near {y : Hy P} (hy : Near (𝓝 x) y) : Ev (Echo 1 (f y)) :=
  hy.ev (h.eventually.mono fun _ r => r.echo)

variable [TransferAPI] (hn : 2 ≤ n)
include hn

lemma stable_gentle (hg : Gentle k (f x)) : ∀ᶠ z in 𝓝 x, Gentle k (f z) :=
  eventually_iff_near.mpr fun _ hy =>
    hg.ev Nat.one_pos h.echo (h.echo_near hy) ((h.of_le hn).tends_near hy)

lemma stable_i (hb : Base (f x)) {ν : ℝ} (hr : Calm ν (gi (f x)) coreI) :
    ∀ᶠ z in 𝓝 x, Calm ν (gi (f z)) coreI :=
  eventually_iff_near.mpr fun _ hy =>
    hr.ev_i hb Nat.one_pos h.echo (h.echo_near hy) ((h.of_le hn).tends_near hy)

lemma stable_d (hb : Base (f x)) {ν : ℝ} (hr : Calm ν (gd (f x)) coreD) :
    ∀ᶠ z in 𝓝 x, Calm ν (gd (f z)) coreD :=
  eventually_iff_near.mpr fun _ hy =>
    hr.ev_d hb Nat.one_pos h.echo (h.echo_near hy) ((h.of_le hn).tends_near hy)

end RegAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
