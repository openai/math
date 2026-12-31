module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeScope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-!
# Plotted inverses

Two applications of this pattern:

* Tube builder (`Overleaf`): coordinate inverse, including a comoving
  version with anisotropic costs.
* Planner (`Aim`): solving for the guide position by inverting an
  endpoint equation.

An inverse map has already been specified as part of a global
algorithm. We want uniform estimates, including when fed a plot of
inputs to the algorithm and taking variations of that plot.

Decouple three tasks:

1. `Pass`: the given choice function actually works on germs —
   including the plot. E.g., stability of injection on a compact set
   as we move along the plot, then ordinary inverse function theorem.
2. `Gentle.chart`: no parameters; get a quantitative chart via
   *low-cost* bounds. This determines the radius to which we can
   expect a good inverse.
3. On passing, get estimates of each kind on this inverse. At low
   cost (`Pass.gentle`), or with plot variations
   (`Pass.glide`, `Pass.fits`).

## The germ criterion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

noncomputable section
open scoped Accelerate
open scoped Dominance EvRW

open Set Filter Function Topology

variable {n d : ℕ}

section Regular

variable {f : X n → X d → X d} {p : X n} {x : X d}

/-- Map including the plot in source and target. -/
def carry (f : X n → X d → X d) (z : X n × X d) := (z.1, uncurry f z)

lemma carry_rank {k : ℕ∞} (hd : CAt k (uncurry f) (p, x)) (hk : 1 ≤ k)
    (hi : (jac (f p) x).det ≠ 0) :
    Injective (fderiv ℝ (carry f) (p, x)) :=
  triangular_injective (hd.diff hk) (jac_det_ne_iff.mp hi)

/-- Injectivity on compact set persists.

Use established local and global results at the central parameter only:

* On diagonal, `carry` is locally injective.
* Off diagonal, inequality persists by continuity. -/
lemma stable {U : Set (X d)} (hU : IsCompact U)
    (h : ∀ x ∈ U, CAt 1 (uncurry f) (p, x) ∧ (jac (f p) x).det ≠ 0)
    (hi : InjOn (f p) U) :
    ∀ᶠ q in 𝓝 p, InjOn (f q) U := by
  suffices ∀ᶠ q in 𝓝 p, ∀ z ∈ U ×ˢ U, f q z.1 = f q z.2 → z.1 = z.2 from
    this.mono fun q hq x hx y hy => hq (x, y) ⟨hx, hy⟩
  apply (hU.prod hU).eventually_forall_of_forall_eventually
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have ta : ContinuousAt (fun z : X n × X d × X d => (z.1, z.2.1)) (p, x, y) :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have tb : ContinuousAt (fun z : X n × X d × X d => (z.1, z.2.2)) (p, x, y) :=
    continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)
  by_cases he : f p x = f p y
  · obtain rfl : x = y := hi hx hy he
    obtain ⟨hd, hf⟩ := h x hx
    have hh : CAt 1 (carry f) (p, x) := contDiffAt_fst.prodMk hd
    obtain ⟨s, hs, hj⟩ := (hh.inverse_facts le_rfl (carry_rank hd le_rfl hf)).2.2.1
    filter_upwards [ta.preimage_mem_nhds hs, tb.preimage_mem_nhds hs] with z ha hb e
    exact congrArg Prod.snd (hj ha hb (Prod.ext rfl e))
  · have ha := (h x hx).1.continuousAt.comp_of_eq ta rfl
    have hb := (h y hy).1.continuousAt.comp_of_eq tb rfl
    exact ((ha.ne_iff_eventually_ne hb).mp he).mono fun _ hne e => (hne e).elim

end Regular

/-- A genuine inverse on germs including plot variation. -/
public structure Pass (f g : ℋ (X n → X d → X d)) (p : ℋ (X n)) (x : ℋ (X d)) : Prop where
  fw : UCAt ⊤ (uncurry f) (p, x)
  back : UCAt ⊤ (uncurry g) (p, f p x)
  left : Ev (∀ᶠ z : X n × X d in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2)
  right : Ev (∀ᶠ z : X n × X d in 𝓝 (p, f p x), f z.1 (g z.1 z.2) = z.2)

variable {p : ℋ (X n)} {x : ℋ (X d)} {f g : ℋ (X n → X d → X d)}

public lemma Pass.eq (h : Pass f g p x) : Ev (g p (f p x) = x) :=
  h.left.mono fun hl => hl.self_of_nhds

/-- To pass, suffices to know the chosen inverse is left inverse on germs,
plus regularity — no regularity hypotheses on `g`! Expand by the plot variables
and use the inverse function theorem. -/
public lemma Pass.of_left
    (hd : UCAt ⊤ (uncurry f) (p, x))
    (hi : Ev ((jac (f p) x).det ≠ 0))
    (hl : Ev (∀ᶠ z : X n × X d in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2)) :
    Pass f g p x := by
  suffices ∀ k : ℕ, Ev (CAt k (uncurry g) (p, f p x) ∧
      ∀ᶠ z : X n × X d in 𝓝 (p, f p x), f z.1 (g z.1 z.2) = z.2) from
    ⟨hd, fun k _ => (this k).mono And.left, hl, (this 0).mono And.right⟩
  intro k
  evt [hd k.succ le_top, hi, hl] with hd hi hl
  have hk : (1 : ℕ∞) ≤ k.succ := by exact_mod_cast Nat.succ_pos k
  have hh : CAt k.succ (carry f) (p, x) := contDiffAt_fst.prodMk hd
  obtain ⟨hm, hb, -⟩ := hh.inverse_facts hk (carry_rank hd hk hi)
  constructor
  · exact CAt.lower (hb (carry g) (hl.mono fun _ he => Prod.ext rfl he)).snd (by simp)
  · change ∀ᶠ z in 𝓝 (carry f (p, x)), _
    rw [← hm, eventually_map]
    exact hl.mono fun _ he => congrArg _ he

/-- The compact set criterion. All the work on the forward family
can be done at the given parameter `p`. Only need a formal property of
the inverse choice: that whenever the map is injective on this set, the
choice takes preimages there (if they exist). -/
public lemma Pass.of_compact {U : ℋ (Set (X d))} (hc : Ev (IsCompact U))
    (hx : Ev (U ∈ 𝓝 x))
    (hf : ∀ z : ℋ (X d), Ev (z ∈ U) →
      UCAt ⊤ (uncurry f) (p, z) ∧ Ev ((jac (f p) z).det ≠ 0))
    (hi : ∀ z y : ℋ (X d), Ev (z ∈ U) → Ev (y ∈ U) → Ev (f p z = f p y) → Ev (z = y))
    (hg : Ev (∀ q, InjOn (f q) U → LeftInvOn (g q) (f q) U)) :
    Pass f g p x := by
  obtain ⟨hd, hm⟩ := hf x (hx.mono fun h => mem_of_mem_nhds h)
  have hj : Ev (InjOn (f p) U) := by
    simp only [InjOn, Ev.forall_iff, Ev.imp_iff]
    exact fun _ hz _ hy => hi _ _ hz hy
  have hr : Ev (∀ z ∈ U, CAt 1 (uncurry f) (p, z) ∧ (jac (f p) z).det ≠ 0) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro z hz
    exact ((hf z hz).1 1 le_top).and (hf z hz).2
  apply Pass.of_left hd hm
  evt [hc, hr, hj, hg, hx]
  filter_upwards [continuousAt_fst.eventually (stable hc hr hj),
    continuousAt_snd.preimage_mem_nhds hx] with z hi hz
  exact hg _ hi hz

public lemma Pass.jac_near (h : Pass f g p x) :
    Ev (∀ᶠ z : X n × X d in 𝓝 (p, x),
      (jac (f z.1) z.2).mm (jac (g z.1) (f z.1 z.2)) = Mat.one d) := by
  evt [slice_diff h.fw, slice_diff h.back, h.fw.continuous, h.left] with hf hg hc hl
  filter_upwards [hf, (continuousAt_fst.prodMk hc).eventually hg, hl.eventually_nhds]
    with z hf hg hl
  have he : g z.1 ∘ f z.1 =ᶠ[𝓝 z.2] id :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hl :)
  exact Mat.mm_eq_one_swap (jac_left_inv hg hf he)

/-! ## The low-cost chart criterion -/

/-- At the point: isotropic cost `s` *with one rebate*; Jacobian nondegenerate at this price. -/
public structure Gentle (k : ℕ∞) (s : ℋ ℝ) (f : ℋ (X d → X d)) (x : ℋ (X d)) : Prop where
  drift : K.g.Drift k f x (fun _ => s) s⁻¹
  det : K.g.Dom (1 : ℋ ℝ) (jac f x).det

variable {k : ℕ∞} {s : ℋ ℝ}

namespace Gentle
variable {f : ℋ (X d → X d)}

lemma jacobian (h : Gentle k s f x) (hk : 1 ≤ k) : K.g.Dom (jac f x) 1 :=
  (h.drift.along_jac_iso (l := 0) (by simpa)).val.trans (by dominance only)

public lemma mag (h : Gentle k s f x) (hk : 1 ≤ k) :
    K.Mag 0 (jac f x).det := by
  dominance only [h.det, (h.jacobian hk).det]

/-- Being gentle throughout a ball gives the chart criterion. -/
public lemma chart {r : ℋ ℝ} (hk : 2 ≤ k) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0))
    (hsmall : ¬K.g.Dom (1 : ℋ ℝ) (s * r))
    (h : ∀ z : ℋ (X d), K.g.Dom (z - x) r → Gentle k s f z) :
    K.g.IsChart k f x s r := by
  refine ⟨hk, hs, hr, hsmall, (fun z hz => (h z hz).drift), ?_⟩
  have hx := h x (by simp only [sub_self]; exact .zero)
  have hj := hx.jacobian (le_trans (by decide) hk)
  have hi : K.g.Dom (jac f x).inv 1 := by
    simpa using hj.mat_inv (hx.det.inv_real (Ev.all one_ne_zero))
  refine ⟨(jac f x).inv.clm, hi.clm Mat.clmEquiv.toContinuousLinearMap, ?_⟩
  evt [hx.det.ne_of_ne (Ev.all one_ne_zero)] with hd
  rw [← jac_clm]
  exact ⟨Mat.inv_mv_mv hd, LeftInverse.injective (Mat.mv_inv_mv hd)⟩

end Gentle

variable {y : ℋ (X d)}

/-- Low-cost estimates on an inverse. -/
public lemma Pass.gentle (h : Pass f g p x) (hk : 1 ≤ k) (hs : Ev (s ≠ 0))
    (hf : Gentle k s (f p) x) (he : Ev (f p x = y)) :
    Gentle k s (g p) y := by
  evrw [← he]
  constructor
  · refine Gauge.Fits.drift ?_ hs
    refine Gauge.Fits.inverse_det (g := f p) ?_ (hs.mono fun hs _ => hs)
      ((slice_uc h.back).lower le_top) ?_ ?_
    · evrw [h.eq]
      exact hf.drift.fits_inv
    · evt [h.right] with hr
      exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hr
    · simp only [fderiv_det_eq]
      evrw [h.eq]
      exact hf.det
  · have hb : Ev ((jac (f p) x).det * (jac (g p) (f p x)).det = 1) := by
      evt [h.jac_near] with hj
      rw [← Mat.det_mm, hj.self_of_nhds, Mat.det_one]
    dominance only [hb, hf.mag hk]

/-! ## Inverting with costs on the family -/

variable {a : ℋ (X n)} {b c : ℋ (X d)}

set_option backward.isDefEq.respectTransparency.types false in
/-- Given that `f` transmits costs, and a determinant-volume lower bound,
the inverse transmits costs the opposite way, preserving the plot costs.
Apply Calc's implicit function estimate to the equation
`f q (g q y) = y`, with `(q,y)` as implicit function parameters.

In particular applies even if some plot costs vanish — only need to
compare volumes in the **fiber**. -/
public lemma Pass.fits (h : Pass f g p x)
    (hf : K.g.Fits k (uncurry f) (p, x) (Sum.elim a b) c Mask.simple.left)
    (hb : Ev (∀ i, b i ≠ 0))
    (hvol : K.g.Dom (∏ i, b i) ((jac (f p) x).det * ∏ i, c i))
    (he : Ev (f p x = y)) :
    K.g.Fits k (uncurry g) (p, y) (Sum.elim a c) b Mask.simple.left := by
  evrw [← he]
  have hx : Ev (uncurry g (p, f p x) = x) := h.eq
  refine Gauge.Fits.implicit_mask (g := fun z : (X n × X d) × X d => f z.1.1 z.2) (e := c) ?_
    (h.back.lower le_top) (Gauge.Fits.snd_proj.congr h.right) ?_ (by simp [Mask.mem_simple])
  · -- The equation with the extra parameter group is estimated by composition.
    evrw [hx]
    refine (hf.comp_mask (x := ((p, f p x), x)) (f := fun z => (z.1.1, z.2)) ?_ ?_ :)
    · exact .prodMk (.fst .fst_proj) .snd_proj
    · exact .prodMk .fst_fst .untagged
  · intro hk v z hv
    -- Undo the fiber map on linearized boxes, by determinant.
    refine Gauge.Box.of_det (L := fderiv ℝ (f p) x) (b := c) hb ?_ ?_ ?_
    · intro i
      apply (hf.fderiv_axis hk (.inr i) (by simp [Mask.left, Mask.mem_via])).congr
      evt [hf.uc.diff hk] with hd
      exact pd_inr i hd
    · simpa only [fderiv_det_eq]
    · apply hv.congr
      evt [hx]; rw [hx]

/-- Isotropic version of `Pass.fits` phrased as gain of one derivative
on positive orders. -/
public lemma Pass.glide (h : Pass f g p x) (hs : Ev (s ≠ 0))
    (hf : K.g.Drift k (uncurry f) (p, x) (Sum.elim a fun _ => s) s⁻¹ Mask.simple.left)
    (hd : K.g.Dom (1 : ℋ ℝ) (jac (f p) x).det) (he : Ev (f p x = y)) :
    K.g.Drift k (uncurry g) (p, y) (Sum.elim a fun _ => s) s⁻¹ Mask.simple.left :=
  (h.fits hf.fits_inv (hs.mono fun h _ => h) (by dominance only [hd]) he).drift hs

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
