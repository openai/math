module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.Quench
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Taylor estimates in differences, on jets
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff
open scoped FastInstances
local notation "X" => V 4

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public section

variable {k : ℕ} {x : X} {f g : X → E} {b c : ℝ}

lemma Hit.sub (hf : Hit k x f b) (hg : Hit k x g c) :
    Hit k x (f - g) (b + c) :=
  ⟨hf.1.sub hg.1, (jnorm_sub hf.1 hg.1).trans (add_le_add hf.2 hg.2)⟩

lemma Hit.congr (hf : Hit k x f b) (he : g =ᶠ[𝓝 x] f) : Hit k x g b :=
  ⟨hf.1.congr_of_eventuallyEq he, (jnorm_congr he).trans_le hf.2⟩

lemma Hit.zero (hb : 0 ≤ b) : Hit k x (0 : X → E) b :=
  ⟨contDiffAt_const, jnorm_zero_fun.trans_le hb⟩

lemma Hit.smul (hf : Hit k x f b) (d : ℝ) : Hit k x (d • f) (|d| * b) :=
  ⟨hf.1.const_smul _, (jnorm_const_smul _ hf.1).trans_le
    (mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _))⟩

end

/-- Crossed Taylor estimate in jets on an open domain. The jet of the
base need not be bounded; the loss is polynomial in this jet. -/
@[expose] public def Secant (k : ℕ) (K : Set E) (f : E → F) (C ρ : ℝ) : Prop :=
  ∀ {a u v r : X → E} {x : X} {A η δ σ : ℝ}, a x ∈ K → Hit k x a A → η ≤ ρ →
    Hit k x (u-a) η → Hit k x (v-a) η → Hit k x (u-v) δ → Hit k x (u-v-r) σ →
    Hit k x (fun y => f (u y) - f (v y) - (fderiv ℝ f (a y)) (r y))
      (C * (1 + A)^k * (η * δ + σ))

public lemma exists_secant [FiniteDimensional ℝ E] [CompleteSpace F]
    {K Ω : Set E} (hc : IsCompact K) (ho : IsOpen Ω) (hs : K ⊆ Ω)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) :
    ∃ C > 0, ∃ ρ > 0, Secant k K f C ρ := by
  obtain ⟨R, hp, hR⟩ := hc.exists_cthickening_subset_open ho hs
  let L := Metric.cthickening R K
  have hL : IsCompact L := hc.cthickening
  obtain ⟨S, hS, sec, diag⟩ := PDE.exists_smooth_secant hL ho hR hf
  have hk : ContDiff ℝ k S := hS.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨c, _, cb⟩ := jet_comp (E := X) (hL.prod hL) (fun _ _ => hk.contDiffAt)
  obtain ⟨b, bp, bb⟩ := jet_lip (E := X) (k := k) (hL.prod hL)
    (fun _ _ => (hS.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  let d := max b c
  have bd : b ≤ d := le_max_left ..
  have cd : c ≤ d := le_max_right ..
  have dp := bp.trans_le bd
  refine ⟨2 ^ k * d, by positivity, min (R/2) 1, by positivity, ?_⟩
  intro a u v r x A η δ σ ax ha hη hu hv hδ hσ
  have ap := ha.nonneg
  have h1 : 1 ≤ 1 + A := le_add_of_nonneg_right ap
  have aa := ha.mono (le_add_of_nonneg_left zero_le_one)
  have shift {w : X → E} (hw : Hit k x (w-a) η) : Hit k x w (1 + A) := by
    simpa only [sub_add_cancel] using (hw.mono (le_min_iff.mp hη).2).add ha
  have near {w : X → E} (hw : Hit k x (w-a) η) : ∀ᶠ y in 𝓝 x, w y ∈ L := by
    have lt : dist (w x) (a x) < R := by
      rw [dist_eq_norm]
      exact (hw.value.trans (le_min_iff.mp hη).1).trans_lt (half_lt_self hp)
    exact ((shift hw).1.continuousAt.eventually (Metric.isOpen_thickening.mem_nhds
      (Metric.mem_thickening_iff.mpr ⟨_, ax, lt⟩))).mono
        fun y hy => Metric.thickening_subset_cthickening _ _ hy
  have nu := near hu
  have nv := near hv
  have na := near (w := a) (by rw [sub_self]; exact .zero hu.nonneg)

  let p := fun y => (u y, v y)
  let q := fun y => (a y, a y)
  have ph : Hit k x p (1+A) := (shift hu).pair (shift hv)
  have qh : Hit k x q (1+A) := aa.pair aa
  have pm : p x ∈ L ×ˢ L := ⟨nu.self_of_nhds, nv.self_of_nhds⟩
  have qm : q x ∈ L ×ˢ L := ⟨na.self_of_nhds, na.self_of_nhds⟩
  have pq : Hit k x (p-q) η := hu.pair hv
  have pp : 0 ≤ (1+A)^k := by positivity
  have cq := hk.contDiffAt.comp x qh.1
  have s : Hit k x (S ∘ q) (d * (1+A)^k) :=
    ⟨cq, (cb qh.1 qm h1 qh.2).trans (mul_le_mul_of_nonneg_right cd pp)⟩
  have t : Hit k x (S ∘ p - S ∘ q) (d * (1+A)^k * η) :=
    ⟨(hk.contDiffAt.comp x ph.1).sub cq,
      (bb ph.1 qh.1 pm qm h1 ph.2 qh.2).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right bd pp) pq.2 (jnorm_nonneg ..) (mul_nonneg dp.le pp))⟩
  refine (((t.apply hδ).add (s.apply hσ)).mono (le_of_eq (by ring))).congr ?_
  filter_upwards [nu, nv, na] with y uy vy ay
  change _ = (S (u y, v y) - S (a y, a y)) (u y - v y) +
    S (a y, a y) (u y - v y - r y)
  rw [sec _ uy _ vy, diag _ ay, sub_apply, map_sub _ _ (r y)]
  abel

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console
