module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact

/-!
# Classical stability bounds for the gas renderer

API for the cylinder-C estimates at compact families. As in `Core`, the
convention is specified by `ℓ`; output includes both brightness and stress.
A family (`Harbor`) has periodic, gentle **metrics**, but we allow a full
(not necessarily periodic) neighborhood in uniformly local spaces.

See also the absolute nonstandard version for modeled metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Families -/

structure Anchor (k : ℕ) (g : Tensor) : Prop where
  echo : ∃ p : ℕ, 0 < p ∧ Echo p g
  gentle : Gentle k g

theorem Anchor.of_echo {p k : ℕ} (hp : 0 < p) {g : Tensor} (he : Echo p g)
    (hg : Gentle k g) : Anchor k g := ⟨⟨p, hp, he⟩, hg⟩

structure Harbor (k ℓ l : ℕ) (K : Set Seed) : Prop where
  kind : ℓ = 1 ∨ ℓ = 2
  compact : (srcG ℓ l).Compact K
  anchor : ∀ ⦃d⦄, d ∈ K → Anchor k d.1

variable {k ℓ l j : ℕ} {K : Set Seed} {d d' : Seed}

theorem Anchor.harbor (h : Anchor k d.1) (hℓ : ℓ = 1 ∨ ℓ = 2) (hd : (srcG ℓ l).mem d) :
    Harbor k ℓ l {d} :=
  ⟨hℓ, srcG_valid.compact_singleton hd, by rintro _ rfl; exact h⟩

/-- Gauge ball tube (order specified explicitly). -/
def tube (ℓ l : ℕ) (K : Set Seed) (δ : ℝ) : Set Seed :=
  {d | ∃ a ∈ K, srcG ℓ l (d - a) δ}

variable {δ : ℝ}

theorem subset_tube (hδ : 0 ≤ δ) : K ⊆ tube ℓ l K δ :=
  fun d hd => ⟨d, hd, (sub_self d).symm ▸ srcG_valid.zero_of_nonneg hδ⟩

theorem add_mem_tube (hd : d ∈ K) {e : Seed} (he : srcG ℓ l e δ) :
    d + e ∈ tube ℓ l K δ :=
  ⟨d, hd, (add_sub_cancel_left d e).symm ▸ he⟩

theorem tube_singleton : d ∈ tube ℓ l {d'} δ ↔ srcG ℓ l (d - d') δ := by simp [tube]

theorem Harbor.of_image {E : Type*} [Sub E] {p : Gauge E} {S : Set E}
    (hc : p.Compact S) (π : E → Seed) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (ha : ∀ x ∈ S, Anchor k (π x).1) (hsub : ∀ x y, π (x - y) = π x - π y)
    (hπ : ∀ x r, p x r → srcG ℓ l (π x) r) :
    Harbor k ℓ l (π '' S) where
  kind := hℓ
  compact := hc.image (fun x hx => (hc.mem hx).imp fun _ => hπ x _)
    fun x _ ε hε => ⟨ε, hε, fun y _ h => hsub y x ▸ hπ _ _ h⟩
  anchor := by rintro _ ⟨x, hx, rfl⟩; exact ha x hx

/-! ## Stability on a tube -/

/-- An approximate solution. Only tested on the unit shell, and no
requirement at the cylinder puncture. -/
structure Approx (g : Tensor) (B : Launch) (U : Light) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  profile : ∀ x, x ≠ 0 → Profile 2 (U x)
  diff (x p) : x ≠ 0 → rad p = 1 →
    DifferentiableAt ℝ (Function.uncurry U) (x, p)
  bounded : ∃ C : ℝ, ∀ x, x ≠ 0 → ∀ p, rad p = 1 → |U x p| ≤ C
  trace (y p) : y ≠ 0 → rad p = 1 → |U (tx 0 y) p - B y p| ≤ ε
  transport (x p) : x ≠ 0 → rad p = 1 → |transport (met g) U x p| ≤ ε

structure Bounds (ℓ j : ℕ) (d : Seed) (C : ℝ) : Prop where
  pos : 0 < C
  kind : ℓ = 1 ∨ ℓ = 2
  reg : (srcG ℓ (j+8)).mem d
  sound : Sound (j+8) d.1
  bound : outG j (output ℓ d) C
  nonneg : (∀ y p, 0 ≤ input ℓ d.2 y p) → ∀ x p, 0 ≤ (output ℓ d).1 x p
  stable ⦃U : Light⦄ ⦃ε : ℝ⦄ : Approx d.1 (input ℓ d.2) U ε →
    ∀ x, x ≠ 0 →
      (∀ p, |U x p - (output ℓ d).1 x p| ≤ C * ε) ∧
      ‖stressOf d.1 U x - (output ℓ d).2 x‖ ≤ C * ε
  d_bound ⦃e : Seed⦄ ⦃r⦄ : (srcG ℓ 8).mem e → srcG ℓ (j+3) e r →
    outG j (dOutput ℓ d e) (C * r)
  d_weak ⦃e : Seed⦄ ⦃r⦄ : (srcG ℓ 8).mem e → cdGauge 1 e.1 r → phaseGauge ℓ 0 e.2 r →
    outG 0 (dOutput ℓ d e) (C * r)

structure LipBounds (ℓ j : ℕ) (d d' : Seed) (C : ℝ) : Prop where
  lip ⦃r⦄ : srcG ℓ (j+3) (d' - d) r →
    outG j (output ℓ d' - output ℓ d) (C * r)
  quad ⦃r⦄ : srcG ℓ (j+3) (d' - d) r →
    outG j (output ℓ d' - output ℓ d - dOutput ℓ d (d' - d)) (C * r ^ 2)
  d_lip ⦃r⦄ : srcG ℓ (j+3) (d' - d) r →
    ∀ ⦃e : Seed⦄ ⦃s⦄, (srcG ℓ 8).mem e → srcG ℓ (j+3) e s →
    outG j (dOutput ℓ d' e - dOutput ℓ d e) (C * r * s)

structure Uniform (ℓ j : ℕ) (S : Set Seed) (C : ℝ) : Prop where
  pos : 0 < C
  single : ∀ ⦃d⦄, d ∈ S → Bounds ℓ j d C
  pair : ∀ ⦃d d'⦄, d ∈ S → d' ∈ S → LipBounds ℓ j d d' C

class BoundsAPI : Prop where
  stability : ∀ {k ℓ l : ℕ} {K}, Harbor k ℓ l K →
    ∀ {j : ℕ}, j+8 ≤ k → j+8 ≤ l →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C, Uniform ℓ j (tube ℓ (j+8) K δ) C

variable {C : ℝ}

theorem Bounds.mem (h : Bounds ℓ j d C) : (srcG ℓ 8).mem d :=
  h.reg.imp fun _ => srcG_lower (by omega)

theorem Bounds.launch_mem (h : Bounds ℓ j d C) : (phaseGauge ℓ 8).mem d.2 :=
  (srcG_mem.mp h.mem).2

theorem Bounds.law (h : Bounds ℓ j d C) : OutputLaw (j+8) ℓ d :=
  h.sound.law h.kind h.launch_mem

theorem Bounds.nonneg_light (h : Bounds 1 j d C) (x p) : 0 ≤ light d.1 (d.2 ^ 2) x p :=
  h.nonneg (fun y q => sq_nonneg (d.2 y q)) x p

theorem Bounds.mono {c : ℝ} (h : Bounds ℓ j d c) (hc : c ≤ C) : Bounds ℓ j d C where
  pos := h.pos.trans_le hc
  kind := h.kind
  reg := h.reg
  sound := h.sound
  bound := outG_valid.mono h.bound hc
  nonneg := h.nonneg
  stable _ _ ha x hx :=
    let hl := mul_le_mul_of_nonneg_right hc ha.nonneg
    let t := h.stable ha x hx
    ⟨fun p => (t.1 p).trans hl, t.2.trans hl⟩
  d_bound _ _ he he' := outG_valid.mono (h.d_bound he he')
    (mul_le_mul_of_nonneg_right hc (srcG_valid.nonneg he'))
  d_weak _ _ he h₁ h₂ := outG_valid.mono (h.d_weak he h₁ h₂)
    (mul_le_mul_of_nonneg_right hc (phaseGauge_valid.nonneg h₂))

theorem LipBounds.mono {c : ℝ} (h : LipBounds ℓ j d d' c) (hc : c ≤ C) :
    LipBounds ℓ j d d' C where
  lip _ hd := outG_valid.mono (h.lip hd) (mul_le_mul_of_nonneg_right hc (srcG_valid.nonneg hd))
  quad _ hd := outG_valid.mono (h.quad hd) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  d_lip _ hd _ _ he he' := outG_valid.mono (h.d_lip hd he he')
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (srcG_valid.nonneg hd))
      (srcG_valid.nonneg he'))

theorem Uniform.subset {S : Set Seed} (h : Uniform ℓ j S C) (hk : K ⊆ S) :
    Uniform ℓ j K C :=
  ⟨h.pos, fun _ hd => h.single (hk hd), fun _ _ hd hd' => h.pair (hk hd) (hk hd')⟩

variable [BoundsAPI]

theorem Harbor.stability (h : Harbor k ℓ l K) (hjk : j+8 ≤ k) (hjl : j+8 ≤ l) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C, Uniform ℓ j (tube ℓ (j+8) K δ) C :=
  BoundsAPI.stability h hjk hjl

theorem Harbor.uniform (h : Harbor k ℓ l K) (hjk : j+8 ≤ k) (hjl : j+8 ≤ l) :
    ∃ C, Uniform ℓ j K C :=
  let ⟨_, ht, c, hc⟩ := h.stability hjk hjl
  ⟨c, hc.subset (subset_tube ht.le)⟩

theorem Anchor.stability (h : Anchor k d.1) (hk : 8 ≤ k) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hd : (srcG ℓ 8).mem d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C, Uniform ℓ 0 {d' | srcG ℓ 8 (d' - d) δ} C :=
  let ⟨_, ht, _, hc⟩ := (h.harbor hℓ hd).stability (j := 0) hk le_rfl
  ⟨_, ht, _, hc.subset fun _ => tube_singleton.mpr⟩

theorem Anchor.bounds (h : Anchor k d.1) (hk : 8 ≤ k) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hd : (srcG ℓ 8).mem d) : ∃ C, Bounds ℓ 0 d C :=
  let ⟨_, hc⟩ := (h.harbor hℓ hd).uniform (j := 0) hk le_rfl
  ⟨_, hc.single rfl⟩

theorem Anchor.eventually_add_smul (h : Anchor k d.1) (hk : 8 ≤ k)
    (hℓ : ℓ = 1 ∨ ℓ = 2) (hd : (srcG ℓ 8).mem d)
    {e : Seed} (he : (srcG ℓ 8).mem e) :
    ∃ C, ∀ᶠ t : ℝ in 𝓝 0, Bounds ℓ 0 (d + t • e) C := by
  obtain ⟨δ, hδ, C, hc⟩ := (h.harbor hℓ hd).stability (j := 0) hk le_rfl
  obtain ⟨r, hr⟩ := he
  refine ⟨C, ?_⟩
  have ht : ContinuousAt (fun t : ℝ => |t| * r) 0 := continuousAt_id.abs.mul continuousAt_const
  filter_upwards [ht.eventually (gt_mem_nhds (a := δ) (by simpa using hδ))] with t ht'
  exact hc.single (add_mem_tube (mem_singleton d) (srcG_valid.mono (srcG_valid.smul t hr) ht'.le))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
