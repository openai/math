module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Primitive
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Index
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

/-!
# The individual pulses

Output of the single-pulse construction (Mj, Mk and Xh, with the elliptic
gauge reduction). All estimates here are through arbitrary standard-order
jets and use the subpower budget. The weak pulses stop at quadratic order
and have weaker residual estimates.

These are pulses *before* delaying them to handle their interactions, taking
their echo sum, terminating the gauge in the collar and correcting by a
regular solve.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open Topology Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Ultra SmoothBranching.Render SmoothBranching.Cyl Dome SmoothBranching.Rig.Zoom Bench
open scoped ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-- Gauge error in the physical normalization of `F`. -/
abbrev C (g : Fabric) (Y : VField) := gaugeC (panel g Y)

/-- A field measured in the pulse frame. -/
def framed (p : ConePatch) (f : Fabric) : Fabric :=
  fun z => action (p.M z) *ᵥ f (p.ψ z)

/-- Leading flat model, common for each quiet choice (strong only). -/
abbrev Keys := Half → ℝ → Fabric

structure Suite where
  h₁ : Fans H
  h₂ : Fans H
  h : Fans H
  dye : Fans X
  k₂ : ℕ → Fabric
deriving Inhabited

structure Songs where
  row : Param → Suite
  k : Keys
deriving Inhabited

variable [Zoom] [Depth] [Bench]

abbrev ε : Hy (X → ℝ) := fun z => r / R r z

/-- Pointwise estimates on fields in the pulse frame, on the chart.
`f₁` linear in both modes; `f₂` quadratic in weak mode; `f` actual
nonlinear pulse in strong mode. `k₂`, `k` specify flat models
in weak, resp. strong mode. -/
structure Verse (u : Hy Kit) (j : Hy ℕ) (k : Hy Keys) (k₂ f₁ f₂ f : Hy Fabric)
    (z : Hy X) : Prop where
  first (m : ℕ) : Polar subp r (ε z * (r / d r z) ^ m) f₁ z
  first_near : Ev (rad z ≤ δ/8) →
    Polar subp r (ε z * recoil (R r z))
      (f₁ - blow r⁻¹ (Profile.wave (u.profile j))) z
  second : weak = true → Polar subp r (ε z) f₂ z
  second_near : weak = true → Ev (rad z ≤ δ/8) →
    Polar subp r r (f₂ - blow r⁻¹ k₂) z
  full : weak = false → Polar subp r (amp u j * ε z) f z
  full_rem : weak = false →
    Polar subp r ((amp u j)^2 * ε z) (f - amp u j • f₁) z
  full_near : weak = false → Ev (rad z ≤ δ/8) →
    Polar subp r (amp u j * r) (f - blow r⁻¹ (k (u.quiet j) (amp u j))) z
  full_ax : weak = false → Ax subp r (amp u j * ε z) f z
  full_quiet : weak = false →
    Ev (OnCone (u.quiet j) r z ∧ rad (bearing (u.quiet j) z - axis) ≤ 0.0015) →
    Pulse.Reg subp r (amp u j * ε z) f z

variable {E : Type*}

abbrev wide [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Hy ℝ) (f : Hy (X → E)) (x : Hy X) :=
  RoundAt subp (rad x) A f x

structure Tone (u : Hy Kit) (i : Hy Lift) (k : Hy Keys) (s : Hy Suite) (z : Hy X) : Prop
    extends Verse u i.1 k (s.k₂ i.1) (framed (chart u i) (s.h₁ i))
      (framed (chart u i) (s.h₂ i)) (framed (chart u i) (s.h i)) z where
  /-- Reduced linear error is negligible. -/
  first_P (m : ℕ) : Ev (lat ((chart u i).ψ z) ≤ protect) →
    wide (r^m) (P u.g (pole u) (s.h₁ i)) ((chart u i).ψ z)
  /-- Linear gauge error negligible in the collar. -/
  first_C (m : ℕ) : Ev (lat ((chart u i).ψ z) ∈ Icc cap protect) →
    wide (r^m) (C u.g (pole u) (s.h₁ i)) ((chart u i).ψ z)
  second_P : weak = true → Ev (lat ((chart u i).ψ z) ≤ protect) →
    Thin subp r (ε z) ((P u.g (pole u) (s.h₂ i) + quad u.g (s.h₁ i)) ∘ (chart u i).ψ) z
  second_C : weak = true → Ev (lat ((chart u i).ψ z) ∈ Icc cap protect) →
    Thin subp r r (C u.g (pole u) (s.h₂ i) ∘ (chart u i).ψ) z
  full_F : weak = false → Ev (lat ((chart u i).ψ z) ≤ protect) →
    wide (b*r) (F u.g (pole u) (s.h i)) ((chart u i).ψ z)
  dye : weak = false → wide (b*r) (s.dye i) ((chart u i).ψ z)
  full_C : weak = false → Ev (lat ((chart u i).ψ z) ∈ Icc cap protect) →
    Thin subp r (r^2) ((C u.g (pole u) (s.h i) - s.dye i) ∘ (chart u i).ψ) z

/-- Estimates on the flat models needed by the optical phase arguments. -/
structure Score (u : Hy Kit) (j : Hy ℕ) (k : Hy Keys) (k₂ : Hy Fabric) : Prop where
  base : weak = true → Phase.Base (u.profile j) k₂
  input : weak = false → ∀ h : Hy Half, Phase.Input (u.profile j) (k h)

/-- Support and echo. -/
structure Voice [Zero E] (u : Hy Kit) (width : ℝ) (f : Hy (Fans E)) : Prop where
  beat : Ev (OnBeat period f)
  region : Ev (∀ i x, x ∈ tsupport (f i) →
    u.has i ∧ x ∈ (chart u i).ψ '' (tube u i width).region)

/-- A lot member's individual pulses. Estimates through the largest chart,
support through smaller charts, stated lift by lift. -/
structure Soloist (u : Hy Kit) (k : Hy Keys) (s : Hy Suite) : Prop where
  voice₁ : Voice u 1 s.h₁
  voice₂ : Voice u 1 s.h₂
  voice : Voice u 1 s.h
  color : Voice u (3/2) s.dye
  silent : weak = false → Ev (∀ i, amp u i.1 = 0 → s.h i = 0 ∧ s.dye i = 0)
  tone {i : Hy Lift} {z : Hy X} : Ev (u.has i) → Ev (z ∈ Ω u i) → Tone u i k s z
  score {j : Hy ℕ} : Ev (j ∈ u.slots) → Score u j k (s.k₂ j)

/-- The single-pulse construction output for the lot. -/
structure Singly (a : Hy Lot) (s : Hy Songs) : Prop where
  row {t : Hy Param} : Ev (t ∈ a.K) → Soloist (a.d t) s.k (s.row t)
  tracks₁ (n : ℕ) : Ev (∀ i, Tracks n a.K (fun t => (s.row t).h₁ i))
  tracks₂ (n : ℕ) : Ev (∀ i, Tracks n a.K (fun t => (s.row t).h₂ i))
  tracks (n : ℕ) : Ev (∀ i, Tracks n a.K (fun t => (s.row t).h i))
  tracks_dye (n : ℕ) : Ev (∀ i, Tracks n a.K (fun t => (s.row t).dye i))

section

variable {u : Hy Kit} {j : Hy ℕ} {k : Hy Keys} {k₂ f₁ f₂ f : Hy Fabric} {z : Hy X}

lemma Verse.congr {g₁ g₂ g : Hy Fabric}
    (v : Verse u j k k₂ f₁ f₂ f z)
    (h₁ : Ev (g₁ =ᶠ[𝓝 z] f₁)) (h₂ : Ev (g₂ =ᶠ[𝓝 z] f₂)) (h : Ev (g =ᶠ[𝓝 z] f)) :
    Verse u j k k₂ g₁ g₂ g z where
  first m := (v.first m).congr h₁
  first_near n := (v.first_near n).congr (h₁.mono fun e => e.sub .rfl)
  second w := (v.second w).congr h₂
  second_near w n := (v.second_near w n).congr (h₂.mono fun e => e.sub .rfl)
  full w := (v.full w).congr h
  full_ax w := (v.full_ax w).congr h
  full_quiet w q := (v.full_quiet w q).congr h
  full_rem w := (v.full_rem w).congr ((h.and h₁).mono fun e => e.1.sub (e.2.const_smul _))
  full_near w n := (v.full_near w n).congr (h.mono fun e => e.sub .rfl)

end

/-! ## Splitting off a TT rough part for interactions -/

def rough (h : Half) (f : Fabric) : Fabric :=
  fun y => tt (bearing h y) *ᵥ jump h f y

omit [Zoom] [Depth] [Bench] in
private lemma arsinh_bound {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : ℝ) :
    |Real.arsinh (t/a)| ≤ Real.log a⁻¹ + (1 + 2*|t|) := by
  suffices h : ∀ t : ℝ, Real.arsinh (t/a) ≤ Real.log a⁻¹ + (1 + 2*|t|) from
    abs_le.mpr ⟨neg_le.mp (by simpa only [neg_div,Real.arsinh_neg,abs_neg] using h (-t)), h t⟩
  intro t
  rw [← Real.exp_le_exp,Real.exp_arsinh,Real.exp_add,Real.exp_log (inv_pos.mpr ha)]
  have hs : √(1+(t/a)^2) ≤ 1 + |t/a| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs (t/a), abs_nonneg (t/a)]⟩
  calc
    _ ≤ |t| / a + (1/a + |t|/a) := by
      rw [abs_div,abs_of_pos ha] at hs
      gcongr
      · exact le_abs_self t
      · exact hs.trans (by gcongr; exact (one_le_div ha).mpr ha'.le)
    _ = a⁻¹ * (1 + 2*|t|) := by ring
    _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (1+2*|t|)]

variable [Early] [Slow]
variable {A σ : Hy ℝ} {h : Hy Half} {z : Hy X}

omit [Bench] in
lemma arsinh_cost {t : Hy ℝ} (ht : t ≲[subp] 1) :
    Real.arsinh (t/r) ≲[subp] 1 := by
  have h : Ev (|Real.arsinh (t/r)| ≤ Real.log r⁻¹ + (1 + 2*|t|)) :=
    (r_pos.and r_lt).mono fun h => arsinh_bound h.1 h.2 t
  ugrow [ht,h,log_r_tick]

omit [Bench] in
lemma vertical_cost (hz : R r z ≲[subp] 1) (hc : Ev (OnCone h r z)) :
    Real.arsinh (s h z/r) ≲[subp] 1 :=
  arsinh_cost (by ugrow [hz, sizes r_pos z, vert_size r_pos hc])

structure Grain (h : Hy Half) (A : Hy ℝ) (f : Hy Fabric) (z : Hy X) : Prop where
  base : Thin subp r A (rough h f) z
  slim {σ : Hy ℝ} : Opens subp h r z σ → ThinAt subp r σ (A*σ^2) (rough h f) z
  smooth : Thin subp r (A / R r z) (pd 0 (f - rough h f)) z

variable {f : Hy Fabric}

omit [Bench] in
lemma grain_of_ax (hz : R r z ≲[subp] 1) (hc : Ev (OnCone h r z))
    (hf : Polar subp r A f z)
    (ha : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) → Ax subp r A f (setS h z t)) :
    Grain h A f z := by
  have ht := (reg_tt subp r_pos hc).thin r_pos
  have hs {σ : Hy ℝ} (ho : Opens subp h r z σ) :
      ThinAt subp r σ (A*σ^2) (rough h f) z := by
    unfold rough
    pjet [ht.narrow r_pos ho.upper, ax_jump r_pos ho hc (vertical_cost hz hc) ha]
  have ho := Opens.one subp r_pos hc
  have hj : Thin subp r (A*1^2) (jump h f) z := ax_jump r_pos ho hc (vertical_cost hz hc) ha
  have hb : Thin subp r A (rough h f) z := (hs ho).mono (by ugrow [])
  refine ⟨hb,hs,(hf.off hc).congr ?_⟩
  refine (((hf.thin.diff r_pos).and (hj.diff r_pos)).and (hb.diff r_pos)).mono ?_
  rintro _ ⟨⟨hf,hj⟩,hb⟩
  filter_upwards [hf,hj,hb] with y hf hj hb
  have he : pd 0 (rough h f) y = _ := pd_vertical_mulVec h tt hj hb
  rw [pd_sub hf hb, he, pd_jump hf hj, offTT, sub_mulVec, one_mulVec]

omit [Bench] in
lemma rough_quiet (hz : R r z ≲[subp] 1) (hc : Ev (OnCone h r z))
    (ha : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) → Pulse.Reg subp r A f (setS h z t)) :
    Thin subp r (A * d r z / R r z) (rough h f) z := by
  unfold rough
  pjet [(reg_tt subp r_pos hc).thin r_pos, reg_jump r_pos hc (vertical_cost hz hc) ha]

variable {u : Hy Kit} {i : Hy Lift} {k : Hy Keys} {song : Hy Suite}

omit [Early] [Slow] in
lemma Ω_vertical (hz : Ev (z ∈ Ω u i)) (hc : Ev (OnCone h r z))
    {t : Hy ℝ} (ht : Ev (|t| ≤ |s h z|)) :
    Ev (setS h z t ∈ Ω u i) :=
  ((hz.and hc).and ht).mono fun he =>
    Rectangular.vertical ((tube u i 4).rectangular r) he.1.1 he.1.2 he.2

omit [Bench] [Slow] in
lemma ε_vertical (hc : Ev (OnCone h r z)) {t : Hy ℝ}
    (ht : Ev (OnCone h r (setS h z t))) :
    ε (setS h z t) ≲[subp] ε z := by
  unfold ε
  ugrow [set_size r_pos hc ht]

variable [Brief]

lemma Soloist.grain (hs : Soloist u k song) (hw : weak = false)
    (hi : Ev (u.has i)) (hz : Ev (z ∈ Ω u i)) (hc : Ev (OnCone h r z)) :
    Grain h (amp u i.1 * ε z) (framed (chart u i) (song.h i)) z := by
  refine grain_of_ax (Ω_R hz) hc ((hs.tone hi hz).full hw) ?_
  intro t ht
  exact ((hs.tone hi (Ω_vertical hz hc ht)).full_ax hw).mono
    (by ugrow [ε_vertical hc (set_inner hc ht)])

lemma Soloist.quiet (hs : Soloist u k song) (hw : weak = false)
    (hi : Ev (u.has i)) (hz : Ev (z ∈ Ω u i)) (hc : Ev (OnCone h r z))
    (hq : Ev (h = u.quiet i.1 ∧ rad (bearing h z - axis) ≤ 0.0015)) :
    Thin subp r (amp u i.1 * ε z * d r z / R r z)
      (rough h (framed (chart u i) (song.h i))) z := by
  refine rough_quiet (Ω_R hz) hc ?_
  intro t ht
  refine ((hs.tone hi (Ω_vertical hz hc ht)).full_quiet hw ?_).mono
    (by ugrow [ε_vertical hc (set_inner hc ht)])
  exact (hq.and (set_inner hc ht)).mono fun he => by
    rw [← he.1.1,bearing_setS]
    exact ⟨he.2,he.1.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
