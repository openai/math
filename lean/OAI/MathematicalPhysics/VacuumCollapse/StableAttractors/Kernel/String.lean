module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringClean

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ramp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid

-- end internal

/-!
# Wavefront and readings

Includes the incoming ray WF propagation results (`StringClean`); here,
line integral readings transverse to WF.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

open Filter Topology MeasureTheory Weak Veil ER Ray Set
open scoped ContDiff
open scoped Accelerate FastAdditive

/-! ## Regular weighted readings along transverse probes

Retime by a smooth ramp, flattening to infinite order at the endpoints.
Then the reading is an ordinary test with compact support. Pullback
transversality holds precisely where needed: at the endpoints the original
probe hypothesis excludes all wavefront on the support of the weight, and
retiming has nonvanishing derivative in the interior.
-/

-- begin internal

open Ramp

section
variable {a b : ℝ}

private theorem transverse {t : ℝ} (h : a < b) {y : ℝ → Pt}
    (hy : CAt ⊤ y (ramp a b t)) {ξ : Pt}
    (ht : ramp a b t ∈ Ioo a b ∧ ξ ⬝ᵥ deriv y (ramp a b t) ≠ 0) :
    Axes.tr (fderiv ℝ (fun u => y (ramp a b u)) t) ξ ≠ 0 := by
  have hd := ((hy.differentiableAt (by decide)).hasDerivAt.scomp t (rampderiv a b t)).deriv
  intro he
  have hc := Axes.tr_dot (fderiv ℝ (y ∘ ramp a b) t) ξ 1
  change Axes.tr (fderiv ℝ (y ∘ ramp a b) t) ξ = 0 at he
  rw [he, Axes.zero_dot, ← deriv, hd, Axes.dot_smul, Axes.dot_pi] at hc
  exact mul_ne_zero ((mul_pos (bump_pos (ramp_open ht.1)) (sub_pos.mpr h)).ne') ht.2 hc.symm

private theorem evcomp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : ∀ᶠ z in 𝓝 x, CAt ⊤ f z) (hg : ∀ᶠ z in 𝓝 (f x), CAt ⊤ g z) :
    ∀ᶠ z in 𝓝 x, CAt ⊤ (fun y => g (f y)) z := by
  filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually hg] with z hf hg
  exact hg.comp z hf

end

-- end internal

section
variable {x : ℝ → Pt} {h : ℝ → Ten ℝ} {l r : ℝ} {w v : 𝒲 TenF}

/-- Single-distribution version for changes of representatives. -/
public theorem probe_congr
    (hl : l < r)
    (hx : ∀ t ∈ Icc l r, ∀ᶠ u in 𝓝 t, CAt ⊤ x u)
    (hh : ∀ t ∈ Icc l r, ∀ᶠ u in 𝓝 t, CAt ⊤ h u)
    (he : ∀ t ∈ Icc l r, WEq w v (x t))
    (hn : ∀ t ∈ Icc l r, t ∈ tsupport h → ∀ ξ, WF w (x t) ξ ∨ WF v (x t) ξ →
      t ∈ Ioo l r ∧ ξ ⬝ᵥ deriv x t ≠ 0) :
    wlim (∫ t in Icc l r, w (x t) ⬝ᵥ h t) = wlim (∫ t in Icc l r, v (x t) ⬝ᵥ h t) := /-impl-/ by
  simp_rw [ramp_subst hl]
  apply WEqOn.pair_eq _ bump_test
  intro t _
  have ht := ramp_mem hl t
  have hr : ∀ᶠ u in 𝓝 t, CAt ⊤ (ramp l r) u :=
    .of_forall fun _ => ramp_comp contDiffAt_const contDiffAt_const contDiffAt_id
  by_cases hs : ramp l r t ∈ tsupport h
  · have hp := (he _ ht).pull (f := fun u => x (ramp l r u)) (y := t) (evcomp hr (hx _ ht))
      (fun ξ hw => transverse hl (hx _ ht).self_of_nhds (hn _ ht hs ξ (.inl hw)))
      (fun ξ hw => transverse hl (hx _ ht).self_of_nhds (hn _ ht hs ξ (.inr hw)))
    have hk := (evcomp hr (hh _ ht)).mono fun u hu =>
      (CAt.const (r-l)).smul (hu.clm (dotCLM IdS).flip)
    have z := hp.op hk
    exact z
  · have eh : ∀ᶠ u in 𝓝 t, h (ramp l r u) = 0 :=
      hr.self_of_nhds.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)
    apply WEq.trans (WAt.zero.eq ?_).symm (WAt.zero.eq ?_)
    all_goals
      filter_upwards [eh] with u hu tick
      simp [hu]

end

variable {A P Q κ τ : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Axes Q τ]

variable [FDReal P] [Fintype κ] [FDReal Q] [Fintype τ]
  {w v : A → 𝒲 (P × Pt → Ten ℝ)} {g : Q → P}
  {x : Q × ℝ → Pt} {h : Q × ℝ → Ten ℝ} {l r : Q → ℝ} {q : Q}

-- begin internal

private theorem retime (hp : Probe w g x h l r q) (t : ℝ) :
    PWAt (fun a => fun z : Q × ℝ =>
      let u := (z.1, ramp (l z.1) (r z.1) z.2)
      (r z.1 - l z.1) * (w a (g z.1, x u) ⬝ᵥ h u)) q t := by
  let c (z : Q × ℝ) := (z.1, ramp (l z.1) (r z.1) z.2)
  have hl := evcomp (f := Prod.fst) (x := (q, t)) (.of_forall fun _ => contDiffAt_fst) hp.left
  have hr := evcomp (f := Prod.fst) (x := (q, t)) (.of_forall fun _ => contDiffAt_fst) hp.right
  have hc : ∀ᶠ z in 𝓝 (q, t), CAt ⊤ c z := by
    filter_upwards [hl, hr] with z hl hr
    exact contDiffAt_fst.prodMk (ramp_comp hl hr contDiffAt_snd)
  have ht := ramp_mem hp.span t
  by_cases hs : c (q, t) ∈ tsupport h
  · have hy : CAt ⊤ (fun u => x (q, u)) (ramp (l q) (r q) t) :=
      (hp.path _ ht).self_of_nhds.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    have hpull := (hp.valid _ ht).pull (f := fun z => x (c z)) (y := t) hp.param
      (evcomp hc (hp.path _ ht))
      (fun ξ hw => transverse hp.span hy (hp.transverse _ ht hs ξ hw))
    have hb : ∀ᶠ z in 𝓝 (q, t), CAt ⊤
        (fun z => (r z.1 - l z.1) • (dotCLM IdS).flip (h (c z))) z := by
      filter_upwards [hl, hr, evcomp hc (hp.weight _ ht)] with z hl hr hh
      exact (hr.sub hl).smul (hh.clm (dotCLM IdS).flip)
    have hh := hpull.op hb
    exact hh
  · refine PWAt.zero.congr ?_
    have he := hc.self_of_nhds.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)
    filter_upwards [he] with z hz _ _
    change h (z.1, ramp _ _ _) = 0 at hz
    simp only [hz, dotProduct_zero, mul_zero]

private theorem regular_of_probe {F : A → 𝒲 (Q → ℝ)} {w : A → 𝒲 (Q × ℝ → ℝ)}
    (hw : ∀ t, PWAt w q t)
    (he : ∀ᶠ z in 𝓝 q, ∀ a [Tick], F a z = probe (fun t => w a (z, t)) bump) :
    ∀ᶠ z in 𝓝 q, Regular F z := by
  have hs : {q} ×ˢ Icc (0 : ℝ) 1 ⊆ {z | PWAt w z.1 z.2} := by
    rintro ⟨z, t⟩ ⟨hz, _⟩
    obtain rfl : z = q := hz
    exact hw _
  obtain ⟨U, V, hu, hv, hq, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_iff_mem_nhds.mpr fun _ hz => PWAt.near hz) hs
  obtain ⟨S, hS, ho, hq⟩ := mem_nhds_iff.mp (inter_mem (hu.mem_nhds (hq rfl)) he)
  have hp : PWOn w S V := fun _ hz _ ht => hUV (mk_mem_prod (hS hz).1 ht)
  have eh {z} (hz : z ∈ S) (a) :
      (fun [Tick] => F a z) = (fun [Tick] => probe (fun t => w a (z, t)) bump) :=
    funext fun _ => (hS hz).2 a
  have ht := bump_test.mono hV
  filter_upwards [ho.mem_nhds hq] with q hq
  constructor
  · intro a
    rw [eh hq]
    exact (hp.slice a hq).conv ht
  · refine ⟨_, ho.mem_nhds hq, ((hp.pair_action ho hv).uniform ht).congr ho ?_⟩
    exact fun a _ hz => congrArg wlim (eh hz a).symm
  · refine ⟨_, ho.mem_nhds hq, ((hp.probe_action ho hv).uniform ht).congr ho ?_⟩
    exact fun i _ hz => congrFun (eh hz i.1).symm ⟨i.2⟩

-- end internal

/-- Regularity in a neighborhood by a single-path condition at the central parameter. -/
public theorem Probe.regular_near (hp : Probe w g x h l r q) :
    ∀ᶠ q' in 𝓝 q, Regular
      (fun a => fun z => ∫ t in Icc (l z) (r z), w a (g z, x (z, t)) ⬝ᵥ h (z, t)) q' := /-impl-/ by
  apply regular_of_probe (retime hp)
  filter_upwards [hp.left.self_of_nhds.continuousAt.eventually_lt
    hp.right.self_of_nhds.continuousAt hp.span] with z hz a tick
  exact ramp_subst hz _

public theorem Probe.regular (hp : Probe w g x h l r q) :
    Regular (fun a => fun z => ∫ t in Icc (l z) (r z), w a (g z, x (z, t)) ⬝ᵥ h (z, t)) q := /-impl-/
  hp.regular_near.self_of_nhds

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel
