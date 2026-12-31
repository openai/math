module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymLength
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.RadAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Helmholtz equation with rapid forcing

Construct the outgoing correction; verify via spherical means; compactify and obtain
uniform bounds. `Good` packages commutation with spatial convolution via `IntJet`.
This also lets us differentiate reproduction of smooth polynomial-growth fields
to get full bandlimitation.

* `Good`, `Temperate.band` (multiplier application): commutation.
* `helm_bd`: global bounds for the solution itself.
* `helm_solved`: inverts the operator (via radial means and flux).
* `Amp.profile` etc.: compactification and behavior near infinity.
* `Amp.outgoing`: symbol consequence for the cap argument.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl

set_option autoImplicit false
open scoped Accelerate

open scoped Dominance

open Corner
open Set Filter Topology Function MeasureTheory Torus Gauge

open scoped Real ContDiff

/-! ## Differentiation under the integral -/

section

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral and its derivatives, by domination on an ordinary neighborhood. -/
theorem jet [Finite ι] [CompleteSpace F] {f : E → V → F} {x : E}
    {s : Set E} (hs : s ∈ 𝓝 x) {b : V → ℝ} (hb : Integrable b)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (f x))
    (hr : ∀ x ∈ s, ∀ y, CAt ⊤ (fun z => f z y) x)
    (hd : ∀ x : ℋ E, Ev (x ∈ s) → ∀ y : ℋ V, ∀ w : List ι,
      ordinary.Dom (pds w (fun z => f z y) x) (b y)) :
    IntJet ⊤ volume f x := by
  apply intJet_dominated hs hm (.of_forall fun y z hz => hr z hz y)
  intro w _
  obtain ⟨C, _, h⟩ := Dom.uniform (x := fun z : E × V => pds w (fun x => f x z.2) z.1)
    (p := fun z => z.1 ∈ s) (a := fun z => b z.2) (fun z hz => hd z.1 hz z.2 w)
  apply Ev.const_iff.mp
  evt [h] with h
  exact ⟨_, hb.abs.const_mul C, .of_forall fun y z hz => h.2 (z, y) hz⟩

variable {G : Gauge} {f : ℋ (E → F)} {x : ℋ E} {c b : ℋ ℝ}

theorem iso (h : G.Sym ⊤ f x (fun _ => c) b) (w : List ι) :
    G.Dom (pds w f x) (b * c ^ w.length) := by
  simpa only [List.map_const', List.prod_replicate] using h.bound w le_top

theorem unit (h : G.Sym ⊤ f x (fun _ => 1) b) (w : List ι) :
    G.Dom (pds w f x) b := by simpa only [one_pow, mul_one] using iso h w

theorem mk_unit (hu : UCAt ⊤ f x)
    (hd : ∀ w : List ι, G.Dom (pds w f x) b) :
    G.Sym ⊤ f x (fun _ => 1) b :=
  ⟨hu, fun w _ _ => by simpa only [List.prod_map_one, mul_one] using hd w⟩

end

variable {G : Gauge} {S : Set ℝ} {x : Pt} {t : ℝ} {f g : W} {K : V → ℂ}

/-! ## Spacetime and spatial derivatives -/

theorem axes_cons (t : ℝ) : AxisMap (some ∘ Fin.succ) (X.cons t : V → Pt) where
  smooth _ _ := (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  axis_eq := pd_xcons t

theorem pds_slice (hf : COn ⊤ f (cyl S)) (ht : t ∈ S) (w : List (Fin 3)) :
    pds w (slice f t) = slice (pds (w.map Fin.succ) f) t := by
  funext y
  unfold slice
  simpa using (axes_cons t).pds_eq w ((hf _ (cyl_cons ht y)).lower le_top)

theorem hel4_eq (k : ℝ) (hf : COn ⊤ f (cyl S)) (hx : x ∈ cyl S) :
    hel4 k f x =
      (∑ i : Fin 3, pds [i.succ, i.succ] f x) + (k ^ 2 : ℝ) • f x := by
  change (∑ i : Fin 3, pds [i, i] (slice f (x 0)) (X.tail x)) +
    (k ^ 2 : ℝ) • f (X.cons (x 0) (X.tail x)) = _
  simp only [pds_slice hf hx]
  simp [slice]

theorem hel4_add (k : ℝ) (hf : COn ⊤ f (cyl S)) (hg : COn ⊤ g (cyl S)) (hx : x ∈ cyl S) :
    hel4 k (f + g) x = hel4 k f x + hel4 k g x := by
  rw [hel4_eq (f := f + g) _ (fun y hy => (hf y hy).add (hg y hy)) hx,
    hel4_eq k hf hx, hel4_eq k hg hx]
  simp_rw [show f + g = (fun y => f y + g y) by rfl,
    pds_add _ ((hf _ hx).lower le_top) ((hg _ hx).lower le_top), Finset.sum_add_distrib, smul_add]
  abel

theorem hel4_sub (k : ℝ) (hf : COn ⊤ f (cyl S)) (hg : COn ⊤ g (cyl S)) (hx : x ∈ cyl S) :
    hel4 k (f - g) x = hel4 k f x - hel4 k g x := by
  have h : COn ⊤ (f - g) (cyl S) := fun y hy => (hf y hy).sub (hg y hy)
  rw [eq_sub_iff_add_eq, ← hel4_add k h hg hx, sub_add_cancel]

/-! ## Spatial convolutions -/

def down (x : Pt) (y : V) : Pt := X.cons (x 0) (X.tail x - y)

theorem down_mem (h : x ∈ cyl S) (y : V) : down x y ∈ cyl S := cyl_cons h _

def density (K : V → ℂ) (f : W) (x : Pt) (y : V) : ℂ := K y * f (down x y)

def conv (K : V → ℂ) (f : W) (x : Pt) : ℂ := ∫ y, density K f x y

theorem conv_congr (e : EqOn f g (cyl S)) (hx : x ∈ cyl S) :
    conv K f x = conv K g x :=
  integral_congr_ae (.of_forall fun y => congrArg (K y * ·) (e (down_mem hx y)))

private theorem down_eq (x : Pt) (y : V) : down x y = x + X.cons 0 (-y) := by
  apply X.ext_tail <;> simp [down, sub_eq_add_neg]

private theorem cat_down (hf : COn ⊤ f (cyl S)) (hx : x ∈ cyl S) (y : V) :
    CAt ⊤ (fun z => f (down z y)) x :=
  CAt.chain (hf _ (down_mem hx y)) (by
    simp only [down_eq]
    exact contDiffAt_id.add contDiffAt_const)

private theorem pds_density (hf : COn ⊤ f (cyl S)) (hx : x ∈ cyl S)
    (w : List (Fin 4)) (y : V) :
    pds w (fun z => density K f z y) x = density K (pds w f) x y := by
  let L := ContinuousLinearMap.mul ℝ ℂ (K y)
  refine (pds_clm L w ((cat_down hf hx y).lower le_top)).trans ?_
  exact congrArg L (by
    simp only [down_eq]
    exact pds_translate _ _ _ (hf _ ((down_eq x y) ▸ down_mem hx y)) w)

/-- Integrable and differentiable under convolution; applies both to frequency
cutoffs on moderate-growth fields and to the fundamental solution on rapid forcing. -/
structure Good (S : Set ℝ) (K : V → ℂ) (f : W) : Prop where
  source : COn ⊤ f (cyl S)
  jet (x : Pt) (hx : x ∈ cyl S) : IntJet ⊤ volume (density K f) x

namespace Good
open HasIntegral.Extensions

variable (h : Good S K f)
include h

theorem reg : COn ⊤ (conv K f) (cyl S) := fun x hx => (h.jet x hx).reg

theorem int_pds (hx : x ∈ cyl S) (w : List (Fin 4)) :
    HasIntegral volume (density K (pds w f) x) (pds w (conv K f) x) :=
  (((h.jet x hx).int w le_top).hasIntegral.trans
    ((h.jet x hx).pds w le_top).symm).congr (.of_forall (pds_density h.source hx w))

theorem commute (hx : x ∈ cyl S) (w : List (Fin 4)) :
    pds w (conv K f) x = conv K (pds w f) x := (h.int_pds hx w).eq.symm

theorem int (hx : x ∈ cyl S) :
    HasIntegral volume (density K f x) (conv K f x) := h.int_pds hx []

theorem int_hel (hx : x ∈ cyl S) (k : ℝ) :
    HasIntegral volume (density K (hel4 k f) x) (hel4 k (conv K f) x) := by
  rw [hel4_eq k h.reg hx]
  refine ((HasIntegral.sum fun i _ => h.int_pds hx [i.succ, i.succ]).add
    ((h.int hx).smul (k ^ 2))).congr (.of_forall fun y => ?_)
  simp only [density, hel4_eq k h.source (down_mem hx y), mul_add, Finset.mul_sum, mul_smul_comm]

theorem commute_hel (hx : x ∈ cyl S) (k : ℝ) :
    hel4 k (conv K f) x = conv K (hel4 k f) x := (h.int_hel hx k).eq.symm

end Good

theorem good (hf : COn ⊤ f (cyl S)) (hS : IsOpen S) (hm : AEStronglyMeasurable K)
    {b : V → ℝ} (hb : Integrable b)
    (hd : ∀ T, IsCompact T → T ⊆ S → ∀ x : ℋ Pt, Ev (x ∈ cyl T) →
      ordinary.Dom (X.tail x) 1 → ∀ y : ℋ V, ∀ w : List (Fin 4),
        ordinary.Dom (density K (pds w f) x y) (b y)) :
    Good S K f where
  source := hf
  jet x hx := by
    obtain ⟨T, ht, hx', hts⟩ := exists_compact_subset hS hx
    obtain ⟨r, hr⟩ := exists_gt ‖X.tail x‖
    have hs : {x ∈ cyl T | ‖X.tail x‖ < r} ∈ 𝓝 x := inter_mem
      ((continuous_apply (0 : Fin 4)).continuousAt (mem_interior_iff_mem_nhds.mp hx'))
      (X.continuous_tail.norm.continuousAt (gt_mem_nhds hr))
    apply jet hs hb
    · intro z hz
      exact hm.mul (((slice_smooth hf (hts hz.1)).continuous.comp
        (continuous_const.sub continuous_id')).aestronglyMeasurable)
    · intro z hz y
      exact (CAt.const _).mul (cat_down hf (hts hz.1) y)
    · intro z hz y w
      have h1 : ordinary.Dom (X.tail z) 1 := by
        apply Dom.of_const (C := r)
        evt [hz] with hz
        simpa using hz.2.le
      refine (hd T ht hts z (by evt [hz] with hz; exact hz.1) h1 y w).congr ?_
      evt [hz] with hz
      exact (pds_density hf (hts hz.1) w y).symm

/-! ### Multiplier operators on temperate fields -/

/-- Growth bounds locally uniformly in slow time. A single exponent suffices here. -/
structure Temperate (S : Set ℝ) (f : W) : Prop where
  smooth : COn ⊤ f (cyl S)
  bound : ∃ n : ℕ, ∀ T, IsCompact T → T ⊆ S → ∀ x : ℋ Pt,
    Ev (x ∈ cyl T) → ∀ w, ordinary.Dom (pds w f x) (br (X.tail x) ^ n)

namespace Temperate

theorem add (hf : Temperate S f) (hg : Temperate S g) : Temperate S (f + g) where
  smooth x hx := (hf.smooth x hx).add (hg.smooth x hx)
  bound := by
    obtain ⟨m, hm⟩ := hf.bound
    obtain ⟨n, hn⟩ := hg.bound
    refine ⟨max m n, fun T ht hts x hx w => ?_⟩
    have e : Ev (pds w (f + g) x = pds w f x + pds w g x) := by
      evt [hx] with hx
      exact pds_add w ((hf.smooth _ (hts hx)).lower le_top) ((hg.smooth _ (hts hx)).lower le_top)
    dominance only [e, br_lower (X.tail x), hm T ht hts x hx w, hn T ht hts x hx w]

theorem poly_pds (hf : Temperate S f) (w : List (Fin 4)) (ht : t ∈ S) :
    Poly (slice (pds w f) t) where
  cont := (slice_smooth (hf.smooth.pds w le_top) ht).continuous
  growth := by
    obtain ⟨n, hn⟩ := hf.bound
    refine ⟨n, fun x => ?_⟩
    simpa [slice] using hn {t} isCompact_singleton (singleton_subset_iff.mpr ht) (X.cons t x)
      (.all (cyl_cons rfl x)) w

theorem poly (hf : Temperate S f) (ht : t ∈ S) : Poly (slice f t) := hf.poly_pds [] ht

theorem good_mult (hf : Temperate S f) (hS : IsOpen S) (m : Mult) :
    Good S m.ker f := by
  obtain ⟨n, hn⟩ := hf.bound
  refine good hf.smooth hS m.cker.aestronglyMeasurable integrable_dcy
    (fun T ht hts x hx h1 y w => ?_)
  have hy := hn T ht hts (down x y) (by evt [hx] with hx; exact down_mem hx y) w
  simp only [down, X.tail_cons] at hy
  unfold density down dcy
  dominance! only [hy, m.rapid (n + 4) y, br_diff (X.tail x) y, br_lower y, br_upper (X.tail x), h1]

end Temperate

theorem conv_slice (m : Mult) (f : W) (t : ℝ) :
    slice (conv m.ker f) t = m.op (slice f t) := by
  funext x
  simp [slice, conv, density, down, Mult.op]

/-- Reproduction passes to all derivatives by commuting with convolution. -/
theorem Temperate.band {c : V} {r : ℝ} (hf : Temperate S f) (hS : IsOpen S)
    (h : ∀ m, Adapted c r m → EqOn (conv m.ker f) f (cyl S)) :
    Band S c r f := by
  refine ⟨hf.smooth, fun w t ht => ⟨hf.poly_pds w ht, fun m hm => ?_⟩⟩
  rw [← conv_slice]
  unfold slice
  funext x
  rw [← (hf.good_mult hS m).commute (cyl_cons ht x)]
  exact pds_congr w (mem_of_superset ((cyl_open hS).mem_nhds (cyl_cons ht x)) (h m hm))

/-! ## Green kernel -/

def weight (y : V) := (len y)⁻¹ * (br y ^ 4)⁻¹

theorem dcy_nonneg (y : V) : 0 ≤ dcy y :=
  inv_nonneg.mpr (pow_nonneg (br_nonneg _) _)

theorem weight_nonneg (y : V) : 0 ≤ weight y :=
  mul_nonneg (inv_nonneg.mpr (len_nonneg y)) (dcy_nonneg _)

theorem integrable_weight : Integrable weight := by
  have hm : AEStronglyMeasurable weight := (continuous_len.measurable.inv.mul
    (continuous_br.pow 4).measurable.inv).aestronglyMeasurable
  have h : IntegrableOn weight (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp [V, X])
      (by norm_num [V, X]) (.of_forall fun y => ?_) hm
    rw [Real.norm_of_nonneg (weight_nonneg _), weight, Real.rpow_neg_one, one_mul]
    by_cases hy : y = 0
    · simp [hy]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (one_le_pow₀ (one_le_br _)))).trans
        (inv_anti₀ (norm_pos_iff.mpr hy) (norm_le_len _))
  have h' : IntegrableOn weight (Metric.ball 0 1)ᶜ := by
    refine integrable_dcy.integrableOn.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy : 1 ≤ ‖y‖ := by simpa using hy
    rw [Real.norm_of_nonneg (weight_nonneg _)]
    exact mul_le_of_le_one_left (dcy_nonneg _) (inv_le_one_of_one_le₀ (hy.trans (norm_le_len _)))
  simpa using h.union h'

def factor : ℝ := -(4 * π)⁻¹

def green (k : ℝ) (y : V) : ℂ := factor • (len y)⁻¹ • cis (-k * len y)

theorem cis_dom (t : ℋ ℝ) : ordinary.Dom (cis t) 1 :=
  Dom.of_le (.all (by simp [Globe.norm_cis]))

theorem green_meas (k : ℝ) : Measurable (green k) := by
  unfold green
  have hc := Globe.continuous_cis.measurable
  have : Measurable (len : V → ℝ) := continuous_len.measurable
  fun_prop

theorem green_dom (k : ℝ) (y : ℋ V) : ordinary.Dom (green k y) (len y)⁻¹ := by
  unfold green
  dominance only [cis_dom (-k * len y)]

theorem helm_conv (k : ℝ) (f : W) : helm4 k f = conv (green k) f := by
  funext x
  rw [helm4, helm, ← integral_smul, ← integral_sub_left_eq_self _ _ (X.tail x)]
  simp only [sub_sub_cancel, conv, density, down, green, factor, smul_mul_assoc]

/-! ### Rapid source estimates -/

theorem rapid_sym {u : ℋ W} (h : IsRapid G S u) (n : ℕ)
    (z : ℋ Pt) (hz : Ev (z ∈ cyl S)) :
    G.Sym ⊤ u z (fun _ => 1) (br (X.tail z) ^ n)⁻¹ := by
  refine (h n z hz).mono ?_
  unfold rad
  dominance only [br_upper_len (X.tail z), br_lower (X.tail z)]

theorem rapid_smooth (hf : StdRapid S f) : COn ⊤ f (cyl S) :=
  fun x hx => (hf 0 x (.all hx)).uc.cAt

theorem good_green (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) : Good S (green k) f := by
  refine good (rapid_smooth hf) hS (green_meas k).aestronglyMeasurable integrable_weight
    (fun _ _ hts x hx h1 y w => ?_)
  have hy := unit (rapid_sym hf 4 (down x y) (by evt [hx] with hx; exact down_mem (hts hx) y)) w
  have hz := br_diff (X.tail x) (X.tail x - y)
  simp only [sub_sub_cancel] at hz
  simp only [down, X.tail_cons] at hy
  unfold density down weight
  dominance! only [hy, hz, br_lower y, br_upper (X.tail x), h1, green_dom k y]

/-- Local kernel integrable near zero + integrable translate for the far part. -/
private theorem two_weights {v : ℋ (V → ℂ)} (x : ℋ V)
    (h : ∀ y : ℋ V, G.Dom (v y) (weight y + dcy (x - y))) :
    G.Dom (∫ y, v y) 1 := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (p := fun _ => True) (a := fun y => weight y + dcy (x - y))
    (fun y _ => h y)
  apply (hc.const_mul ((∫ y, weight y) + ∫ y, dcy y)).apply
  evt [h] with h
  rw [abs_one, mul_one, mul_comm, ← integral_sub_left_eq_self dcy volume x,
    ← integral_add integrable_weight (integrable_dcy.comp_sub_left x), ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_weight.add (integrable_dcy.comp_sub_left x)).const_mul _) (.of_forall fun y => ?_)
  simpa [abs_of_nonneg (add_nonneg (weight_nonneg y) (dcy_nonneg (x - y)))] using h.2 y trivial

/-- Uniform solution bound (at the same gauge as given rapid forcing). -/
theorem helm_bd {u : ℋ W} (h : IsRapid G S u) (he : Ev (StdRapid S u))
    (hS : IsOpen S) (k : ℝ) : CB G (cyl S) (fun _ => 1) (helm4 k u) := by
  intro x hx
  simp only [helm_conv]
  apply mk_unit
  · apply UCAt.of_ev
    evt [he, hx] with he hx
    exact (good_green he hS k).reg x hx
  intro w
  have eq : Ev (conv (green k) (pds w u) x = pds w (conv (green k) u) x) := by
    evt [he, hx] with he hx
    exact ((good_green he hS k).commute hx w).symm
  refine Dom.congr (two_weights (v := density (green k) (pds w u) x) (X.tail x) (fun y => ?_)) eq
  have hy := unit (rapid_sym h 4 (down x y) (by evt [hx] with hx; exact down_mem hx y)) w
  have nn : Ev (0 ≤ len y) := .all (len_nonneg _)
  simp only [down, X.tail_cons] at hy
  unfold density down weight dcy
  dominance! only [hy, nn, br_lower y, br_lower (X.tail x - y), br_upper_len y, green_dom k y]

theorem helm_std (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) :
    StdBound S (helm4 k f) := helm_bd hf (.all hf) hS k

theorem std_temperate (h : StdBound S f) : Temperate S f where
  smooth x hx := (h x (.all hx)).uc.cAt
  bound := ⟨0, fun _ _ hts x hx w => by
    simpa using unit (h x (by evt [hx] with hx; exact hts hx)) w⟩

/-! ## Verification by radial means -/

namespace Verify

private theorem sphere {v : ℋ (V → ℂ)} {s : ℋ ℝ}
    (h : ∀ d : ℋ V, Ev (d ∈ shell 3) → ordinary.Dom (v d) s) :
    ordinary.Dom (∫ d, v d ∂area 3) s := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (p := fun d => d ∈ shell 3) (a := fun _ => s) h
  apply (hc.const_mul ((area 3).real univ)).apply
  evt [h] with h
  rw [mul_assoc, ← smul_eq_mul, ← integral_const]
  exact norm_integral_le_of_norm_le (integrable_const _) ((ae_area 3).mono h.2)

private theorem tendsto {v : ℝ → ℂ} (h : ∀ r : ℋ ℝ, ordinary.Dom (v r) (1 + r ^ 2)⁻¹) :
    Tendsto v atTop (𝓝 0) := by
  apply tendsto_of_follows
  intro r hr
  have hp := hr.ev (eventually_gt_atTop 0)
  have hi : Cv r⁻¹ 0 := tendsto_inv_atTop_zero.comp hr
  exact cv_zero_iff.mpr (by dominance only [h r, hp, cv_zero_iff.mp hi])

/-- Data needed at a fixed spatial point (rapid falloff stated with a
single power). -/
structure Data (u : V → ℂ) (x : V) : Prop where
  smooth : COn ⊤ u univ
  bd (w : List (Fin 3)) (r : ℋ ℝ) (d : ℋ V) (hd : Ev (d ∈ shell 3)) :
    ordinary.Dom (pds w u (x - r • d)) ((1 + |r|) ^ 3)⁻¹

private theorem data (hf : StdRapid S f) (ht : t ∈ S) (x : V) :
    Data (slice f t) x where
  smooth _ _ := (slice_smooth (rapid_smooth hf) ht).contDiffAt
  bd w r d hd := by
    simp only [pds_slice (rapid_smooth hf) ht, slice]
    have h := unit (rapid_sym hf 3 (X.cons t (x - r • d)) (.all (cyl_cons ht _))) (w.map Fin.succ)
    simp only [X.tail_cons] at h
    have e : Ev (|r| = len (r • d)) := by
      evt [hd] with hd
      rw [len_smul, show len d = 1 from hd, mul_one]
    have hy := br_diff x (x - r • d)
    simp only [sub_sub_cancel] at hy
    dominance! only [h, e, br_len (r • d), hy, br_lower (x - r • d)]

variable {u : V → ℂ} {z : V} (h : Data u z)
include h

private theorem mean (r : ℋ ℝ) :
    ordinary.Dom (radMean u z r) (1 + r ^ 2)⁻¹ := by
  have hu := sphere (v := fun d => u (z - r • d)) (h.bd [] r)
  unfold radMean
  dominance! only [hu]

private theorem mean_deriv (r : ℋ ℝ) :
    ordinary.Dom (deriv (radMean u z) r) (1 + r ^ 2)⁻¹ := by
  simp only [deriv_radMean h.smooth]
  apply sphere
  intro d hd
  have hu := h.bd [] r d hd
  simp only [pds_nil] at hu
  have hs : ordinary.Dom (∑ i, d i • pd i u (z - r • d)) ((1 + |r|) ^ 3)⁻¹ := by
    refine Dom.sum _ (f := fun i => d i • pd i u (z - r • d)) (fun i _ => ?_)
    have hi : ordinary.Dom (d i) 1 := by
      apply Dom.of_le
      evt [hd] with hd
      simpa [show len d = 1 from hd] using norm_apply_le_len d i
    have hp := h.bd [i] r d hd
    simp only [pds_cons, pds_nil] at hp
    dominance! only [hi, hp]
  dominance! only [hu, hs]

private theorem mean_hel (k : ℝ) (r : ℋ ℝ) :
    ordinary.Dom (radMean (hel k u) z r) (1 + r ^ 2)⁻¹ := by
  have hk (d : ℋ V) (hd : Ev (d ∈ shell 3)) :
      ordinary.Dom (hel k u (z - r • d)) ((1 + |r|) ^ 3)⁻¹ := by
    unfold hel
    refine Dom.add (Dom.sum _ (f := fun i => pd i (pd i u) (z - r • d))
      (fun i _ => h.bd [i, i] r d hd)) ?_
    simpa only [one_mul, pds_nil] using (Dom.const (k ^ 2)).smul (h.bd [] r d hd)
  have hi := sphere (v := fun d => hel k u (z - r • d)) hk
  unfold radMean
  dominance! only [hi]

/-- Flux/Wronskian computation for the spherical mean ODE. -/
private theorem flux (k : ℝ) :
    (∫ r in Ioi (0 : ℝ), cis (-k * r) * radMean (hel k u) z r) =
      -((4 * π : ℝ) • u z) := by
  let g (r : ℝ) := cis (-k * r) * radMean (hel k u) z r
  let F (r : ℝ) := cis (-k * r) *
    (deriv (radMean u z) r + (Complex.I * k) * radMean u z r)
  have d (r) : HasDerivAt F (g r) r := Globe.flux h.smooth k z r
  have i : Integrable g := by
    refine envelope integrable_inv_one_add_sq ?_ (fun r => ?_)
    · rw [show g = deriv F from funext fun r => (d r).deriv.symm]
      exact (measurable_deriv F).aestronglyMeasurable
    · unfold g
      dominance! only [cis_dom (-k * r), mean_hel h k r]
  have t : Tendsto F atTop (𝓝 0) := by
    refine tendsto (fun r => ?_)
    unfold F
    dominance! only [cis_dom (-k * r), mean h r, mean_deriv h r]
  change (∫ r in Ioi (0 : ℝ), g r) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => d r) i.integrableOn t]
  dsimp only [F]
  rw [deriv_radMean h.smooth]
  simp [radMean, cis, integral_const, area_three_real]

private theorem polar (k : ℝ)
    (hi : Integrable (fun y => green k y * hel k u (z - y))) :
    (∫ y, green k y * hel k u (z - y)) = u z := by
  rw [integral_polar (by decide) hi]
  have e : (∫ r in Ioi (0 : ℝ), factor • (cis (-k * r) * radMean (hel k u) z r)) = u z := by
    rw [integral_smul, flux h k, factor, smul_neg, smul_smul, neg_mul,
      inv_mul_cancel₀ (by positivity)]
    simp
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [radMean, mul_smul_comm, ← integral_const_mul,
    ← integral_smul, ← integral_smul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_area 3] with d hd
  change 0 < r at hr
  simp only [green, len_smul, abs_of_pos hr, show len d = 1 from hd, mul_one,
    smul_mul_assoc, smul_smul]
  congr 1
  rw [show 3 - 1 = (2 : ℕ) by rfl]
  field_simp

end Verify

/-- Green solution identity by commuting inside the convolution, then
evaluating the integral by spherical means on one slice. -/
theorem helm_solved (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (hx : x ∈ cyl S) :
    hel4 k (helm4 k f) x = f x := by
  have h := (good_green hf hS k).int_hel hx k
  have hp : density (green k) (hel4 k f) x =
      fun y => green k y * hel k (slice f (x 0)) (X.tail x - y) := by
    funext y
    unfold slice
    simp [density, down, hel4]
  rw [hp] at h
  rw [helm_conv, ← h.eq, Verify.polar (Verify.data hf hx (X.tail x)) k h.int]
  simp [slice]

/-! ## Smooth outgoing compactification

Near the source end of the Green integral we rationalize the phase; in the
remaining tail we hold the displacement fixed and exploit rapid decay at the
source point. Here `z : ℝ × Pt` has first coordinate `s`; the spatial evaluation
point is `q/s`, for `q = base z`. The formulas only need to reconstruct for
positive `s`; their smooth continuation through zero is convenient.
-/

namespace Amp
open scoped Price

abbrev Z := ℝ × Pt

def base (z : Z) := X.tail z.2
def time (z : Z) := z.2 0

def zone (S : Set ℝ) : Set Z :=
  {z | time z ∈ S ∧ |z.1| < 2 ∧ len (base z) ∈ Ioo (1 / 2) 2}

theorem zone_open (hS : IsOpen S) : IsOpen (zone S) :=
  (hS.preimage ((continuous_apply _).comp continuous_snd)).inter
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_Ioo.preimage (continuous_len.comp (X.continuous_tail.comp continuous_snd))))

def cut : Mult := (Adapted.cutoff 0 (by norm_num : (1 : ℝ) / 8 < 1 / 4)).choose

theorem cut_spec : (∀ y, len y ≤ 1 / 8 → cut y = 1) ∧ (∀ y, 1 / 4 ≤ len y → cut y = 0) := by
  obtain ⟨ha, hz⟩ := (Adapted.cutoff 0 (by norm_num : (1 : ℝ) / 8 < 1 / 4)).choose_spec
  exact ⟨fun _ h => (ha.germ (by simpa only [sub_zero])).eq_of_nhds,
    fun _ h => (hz _ (by simpa only [sub_zero])).eq_of_nhds⟩

def delta (z : Z) (y : V) := base z - z.1 • y

def far (z : Z) (y : V) := z.1⁻¹ • base z - y

/-- Rationalized difference of radii; smooth when `base`, `delta` stay
away from zero, even at `s=0`. -/
def speed (z : Z) (y : V) : ℝ :=
  (y ⬝ᵥ (base z + delta z y)) * (len (base z) + len (delta z y))⁻¹

/-- Radiation normalizing factor. -/
def front (k : ℝ) (z : Z) : ℂ := z.1⁻¹ • cis (k * (z.1⁻¹ * len (base z)))

def core (k : ℝ) (f : W) (z : Z) (y : V) : ℂ :=
  cut (z.1 • y) * (factor • (len (delta z y))⁻¹ •
    (cis (k * speed z y) * f (X.cons (time z) y)))

def tail (k : ℝ) (f : W) (z : Z) (y : V) : ℂ :=
  (1 - cut (delta z y)) *
    (front k z * (green k y * f (X.cons (time z) (far z y))))

/-- Smooth profile near null infinity. The two terms integrate respectively
in source and displacement. See `profile_eq` for reconstruction at `s > 0`. -/
def profile (k : ℝ) (f : W) (z : Z) : ℂ :=
  (∫ y, core k f z y) + ∫ y, tail k f z y

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

theorem cis_sym {f : ℋ (E → ℝ)} (h : G.Drift ⊤ f z c 1) :
    G.Sym ⊤ (fun x => cis (f x)) z c 1 := SymbolEst.phase h

/-- Raise an isotropic derivative cost from `a` to `b`; for positive-order
derivatives this lets us assume unit amplitude if `b` absorbs `s*a`. Useful
before phase composition. -/
theorem boost {f : ℋ (E → F)} {a b : ℋ ℝ}
    (h : G.Drift ⊤ f z (fun _ => a) s) (hab : G.Dom a b) (hs : G.Dom (s * a) b) :
    G.Drift ⊤ f z (fun _ => b) 1 :=
  h.reprice (fun _ => hab) (fun _ => by simpa only [one_mul] using hs)

end

/-! ### Symbol estimates on integrands -/

theorem mult_sym (m : Mult) (y : ℋ V) : G.Sym ⊤ m.val y (fun _ => 1) 1 := by
  refine mk_unit (.of_ev (.all m.smooth.contDiffAt)) (fun w => .of_ordinary ?_)
  simpa using compact_rapid (CBd.continuous_pds (m.lower _) le_rfl)
    (CBd.compact_pds m.compact w) 0 y

private theorem apply_cut {z : ℋ Z} {f : ℋ (Z → V)} {a : ℋ ℝ}
    (h : G.Drift ⊤ f z (fun _ => a) 1) :
    G.Sym ⊤ (fun z => cut (f z)) z (fun _ => a) 1 :=
  (mult_sym _ _).comp h.fits_one

variable {z : ℋ Z} {a : ℋ ℝ}

private theorem zid (ha : G.Dom (1 : ℋ ℝ) a) : G.Drift ⊤ (fun x => x) z (fun _ => a) 1 :=
  Drift.id.cost (fun _ => ha)

/-- Feeding a rapid source at a moving point. -/
private theorem rapid_at {u : ℋ W} (h : IsRapid G S u) (hz : Ev (z ∈ zone S))
    (n : ℕ) (ha : G.Dom (1 : ℋ ℝ) a)
    {g : ℋ (Z → V)} (hg : G.Drift ⊤ g z (fun _ => a) 1) :
    G.Sym ⊤ (fun x => u (X.cons (time x) (g x))) z (fun _ => a) (br (g z) ^ n)⁻¹ := by
  have r := rapid_sym h n _ (by evt [hz] with hz; exact cyl_cons hz.1 (g z))
  simp only [X.tail_cons] at r
  refine r.comp (f := fun x => X.cons (time x) (g x)) ?_
  exact ((SymbolEst.Linear.cons ((zid ha).snd.apply 0) hg).mono (by dominance only)).fits_one

private theorem zs (hz : Ev (z ∈ zone S)) : G.Dom z.1 1 := by
  apply Dom.of_const (C := 2)
  evt [hz] with hz
  simpa using hz.2.1.le

private theorem base_sym (hz : Ev (z ∈ zone S)) (ha : G.Dom (1 : ℋ ℝ) a) :
    G.Sym ⊤ base z (fun _ => a) 1 := by
  refine (SymbolEst.Linear.tail (zid ha).snd).sym (Dom.of_const (C := 2) ?_)
  evt [hz] with hz
  simpa [base] using (norm_le_len _).trans hz.2.2.2.le

theorem below {v : ℋ ℝ} {a : ℝ} (ha : 0 < a) (h : Ev (a < v)) :
    G.Dom (1 : ℋ ℝ) v := by
  dominance only [ha, h]

private theorem base_len (hz : Ev (z ∈ zone S)) (ha : G.Dom (1 : ℋ ℝ) a) :
    G.Sym ⊤ (fun z => len (base z)) z (fun _ => a) 1 := by
  have p : Ev (1 / 2 < len (base z)) := by evt [hz] with hz; exact hz.2.2.1
  exact (base_sym hz ha).length (below (by norm_num) p) (by evt [p] with p; price only [p])

private theorem inv_unit {f : ℋ (Z → ℝ)} (hf : G.Sym ⊤ f z (fun _ => a) 1)
    {r : ℝ} (hr : 0 < r) (h : Ev (r < f z)) :
    G.Sym ⊤ (fun x => (f x)⁻¹) z (fun _ => a) 1 := by
  have hn : Ev (f z ≠ 0) := by evt [h] with h; exact (hr.trans h).ne'
  simpa using hf.inv ((below hr h).abs_right) hn

private theorem travel (hz : Ev (z ∈ zone S)) (y : ℋ V) :
    G.Drift ⊤ (fun x => x.1 • y) z (fun _ => br y) 1 := by
  have hs : G.Sym ⊤ (fun x => x.1 • y) z (fun _ => 1) (1 * br y) :=
    ((zid Dom.refl).fst.sym (zs hz)).smul (.const (.of_ordinary (br_norm y)))
  exact boost hs.drift (by dominance only [br_lower y]) (by dominance only)

/-- Absorb derivative cost `a` using arbitrary extra decay in `a`. -/
private theorem unitize {v : ℋ (Z → ℂ)} {b : ℋ ℝ}
    (h : ∀ w : List (Unit ⊕ Fin 4), G.Sym ⊤ v z (fun _ => a) (b * (a ^ w.length)⁻¹)) :
    G.Sym ⊤ v z (fun _ => 1) b := by
  refine mk_unit (h []).uc (fun w => ?_)
  dominance only [iso (h w) w]

/-- Core estimates: with source `y` fixed, cutoff puts displacement in a smooth
regime in scaled variables. Raw phase amplitude and derivative cost `br y`;
exponentiate at cost `(br y)²`. Source rapid in `br y`. -/
private theorem core_sym {u : ℋ W} (h : IsRapid G S u) (hz : Ev (z ∈ zone S))
    (k : ℝ) (y : ℋ V) :
    G.Sym ⊤ (fun z => core k u z y) z (fun _ => 1) (dcy y) := by
  by_cases hoff : Ev (1 / 4 < len (z.1 • y))
  · refine Sym.zero.congr ?_
    evt [hoff] with hoff
    have c : Continuous (fun z : Z => len (z.1 • y)) :=
      continuous_len.comp (continuous_fst.smul continuous_const)
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds hoff)] with x hx
    rw [core, cut_spec.2 _ hx.le, zero_mul]
  have he : Ev (len (z.1 • y) ≤ 1 / 4) := by
    evt [Ev.not_iff.mpr hoff] with h; exact le_of_not_gt h
  have hv := travel (G := G) hz y
  have hy : G.Dom (z.1 • y) 1 := by
    apply Dom.of_le
    evt [he] with he
    exact (norm_le_len _).trans (by price only [he])
  have hd : Ev (1 / 4 < len (delta z y)) := by
    evt [he, hz] with he hz
    have hl := len_add_le (delta z y) (z.1 • y)
    rw [show delta z y + z.1 • y = base z from sub_add_cancel _ _] at hl
    price! only [he, hl, hz.2.2.1]
  have hp : G.Dom (1 : ℋ ℝ) (br y) := by dominance only [br_lower y]
  have hb := base_sym hz hp
  have hd' : G.Sym ⊤ (fun z => delta z y) z (fun _ => br y) 1 := hb.sub (hv.sym hy)
  have hr := hd'.length (below (by norm_num) hd) (by evt [hd] with hd; price only [hd])

  have hi := inv_unit hr (by norm_num) hd
  have hd2 : Ev (1 / 4 < len (base z) + len (delta z y)) := by
    evt [hd] with hd; price only [hd, len_nonneg (base z)]
  have hs : G.Sym ⊤ (fun z => k * speed z y) z (fun _ => br y) (br y) := by
    refine ((Sym.fixed k).mul ((SymbolEst.dot (Sym.const (.of_ordinary (br_norm y)))
      (hb.add hd')).mul (inv_unit ((base_len hz hp).add hr) (by norm_num) hd2))).mono ?_
    dominance only
  have hs' : G.Drift ⊤ (fun z => k * speed z y) z (fun _ => br y ^ 2) 1 :=
    boost hs.drift (by dominance only [br_lower y]) (by dominance only)
  have up : G.Dom (br y) (br y ^ 2) := by dominance only [br_lower y]
  apply unitize (a := br y ^ 2)
  intro w
  have hu := rapid_at h hz (4 + 2 * w.length) (hp.trans up) (Drift.const y)
  refine (((apply_cut hv).cost fun _ => up).mul ((Sym.fixed factor).smul
    ((hi.cost fun _ => up).smul ((cis_sym hs').mul hu)))).mono ?_
  unfold dcy
  dominance only [br_lower y]

private theorem tail_dom (hz : Ev (z ∈ zone S)) (h0 : Ev (z.1 ≠ 0))
    (y : ℋ V) (hy : Ev (1 / 8 ≤ len (delta z y))) :
    ordinary.Dom z.1⁻¹ (br (far z y)) ∧ ordinary.Dom (br y) (br (far z y)) := by
  have hl : Ev (len (delta z y) = |z.1| * len (far z y)) := by
    evt [h0] with h0
    rw [← len_smul, far, smul_sub, smul_inv_smul₀ h0, delta]
  have hs : ordinary.Dom z.1⁻¹ (br (far z y)) := by
    dominance only [hl, hy, br_len (far z y)]
  have he : Ev (y = z.1⁻¹ • base z - far z y) := .all (sub_sub_cancel _ _).symm
  refine ⟨hs, ?_⟩
  dominance only [he, hs, br_upper y, (base_sym hz (G := ordinary) Dom.refl).val,
    br_lower (far z y), br_norm (far z y)]

/-- Tail estimates away from the face: with displacement `y` fixed, cutoff
puts source in a regime of rapid decay in *both* `y` and `s⁻¹`. This absorbs
derivative cost and leaves extra decay in `s⁻¹`, for extension through zero. -/
private theorem tail_away {u : ℋ W} (h : IsRapid G S u) (hz : Ev (z ∈ zone S))
    (h0 : Ev (z.1 ≠ 0)) (k : ℝ) (y : ℋ V) :
    G.Sym ⊤ (fun z => tail k u z y) z (fun _ => 1) (z.1 ^ 2 * weight y) := by
  by_cases hoff : Ev (len (delta z y) < 1 / 8)
  · refine Sym.zero.congr ?_
    evt [hoff] with hoff
    have c : Continuous (fun z : Z => len (delta z y)) := by
      unfold delta base; exact continuous_len.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds hoff)] with x hx
    rw [tail, cut_spec.1 _ hx.le, sub_self, zero_mul]

  let b : ℋ ℝ := br (far z y)
  obtain ⟨hs, hy⟩ := tail_dom hz h0 y (by evt [Ev.not_iff.mpr hoff] with h; exact le_of_not_gt h)
  have hs : G.Dom z.1⁻¹ b := .of_ordinary hs
  have hy : G.Dom (br y) b := .of_ordinary hy
  have hp : Ev (1 ≤ b) := br_lower _
  have hp' : G.Dom (1 : ℋ ℝ) b := by dominance only [hp]
  have up : G.Dom b (b ^ 2) := by dominance only [hp]
  have hid : G.Drift ⊤ (fun x => x) z (fun _ => b) z.1 :=
    SymbolEst.drift_id fun _ => by dominance only [hs, h0]
  have hi := ((hid.fst.sym Dom.refl).inv (by dominance only) h0).mono hs
  have hf : G.Sym ⊤ (fun z => far z y) z (fun _ => b) b :=
    ((hi.smul (base_sym hz hp')).mono (by dominance only)).sub
      (.const ((Dom.of_ordinary (br_norm y)).trans hy))
  have hd : G.Drift ⊤ (fun z => delta z y) z (fun _ => b) 1 :=
    (base_sym hz hp').drift.sub ((travel hz y).cost fun _ => hy)
  have ht : G.Drift ⊤ (fun z => k * (z.1⁻¹ * len (base z))) z (fun _ => b ^ 2) 1 :=
    boost ((Sym.fixed k).mul (hi.mul (base_len hz hp'))).drift up (by dominance only)
  apply unitize (a := b ^ 2)
  intro w
  have hu := rapid_at h hz (7 + 2 * w.length) (hp'.trans up) (boost hf.drift up (by dominance only))

  refine (((Sym.fixed (1 : ℂ)).sub (apply_cut (hd.cost fun _ => up))).mul
    (((hi.cost fun _ => up).smul (cis_sym ht)).mul
      ((Sym.const (.of_ordinary (green_dom k y))).mul hu))).mono ?_
  unfold weight
  dominance! only [hs, hy, hp, h0, br_lower y]

/-- Smooth zero extension across the face, given flatness estimates. -/
private theorem paste {f : Z → ℂ} {D : Set Z} (hD : IsOpen D)
    (h0 : ∀ x ∈ D, x.1 = 0 → f x = 0)
    (h : ∀ x : ℋ Z, Ev (x ∈ D) → Ev (x.1 ≠ 0) → ordinary.Sym ⊤ f x (fun _ => 1) (x.1 ^ 2)) :
    COn ⊤ f D ∧ ∀ x ∈ D, x.1 = 0 → ∀ w, pds w f x = 0 := by
  have fill (x : Z) (hx : x ∈ D) : ordinary.Sym ⊤ f x (fun _ => 1) (x.1 ^ 2) := by
    by_cases he : x.1 = 0
    · rcases x with ⟨t, b⟩
      change t = 0 at he
      subst t
      have hd := hD.mem_nhds hx
      refine .of_fin fun n hn => sym_fill (fun y hc hz => ?_) (fun y hc hne => ?_) cv_const
      · exact ((hc.ev hd).and hz).mono fun e => h0 y e.1 e.2
      · exact (h y (hc.ev hd) hne).lower hn
    · exact h x (.all hx) (.all he)
  refine ⟨fun x hx => (fill x hx).uc.cAt, fun x hx he w => ?_⟩
  obtain ⟨C, hc⟩ := unit (fill x hx) w
  simpa [he] using Ev.const_iff.mp hc

private theorem tail_paste (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (y : V) :
    COn ⊤ (fun z => tail k f z y) (zone S) ∧
    ∀ z ∈ zone S, z.1 = 0 → ∀ w, pds w (fun z => tail k f z y) z = 0 :=
  paste (zone_open hS) (by intro z _ hz; simp [tail, front, hz])
    (fun _ hz h0 => (tail_away hf hz h0 k y).mono (by dominance only))

private theorem tail_sym {u : ℋ W} (h : IsRapid G S u) (he : Ev (StdRapid S u))
    (hS : IsOpen S) (hz : Ev (z ∈ zone S)) (k : ℝ) (y : ℋ V) :
    G.Sym ⊤ (fun z => tail k u z y) z (fun _ => 1) (weight y) := by
  by_cases h0 : Ev (z.1 ≠ 0)
  · exact (tail_away h hz h0 k y).mono (by dominance only [zs (G := G) hz])
  · apply mk_unit
    · apply UCAt.of_ev
      evt [he, hz] with he hz
      exact (tail_paste he hS k y).1 _ hz
    · intro w
      apply Dom.zero.congr
      evt [he, hz, Ev.not_iff.mpr h0] with he hz h0
      exact ((tail_paste he hS k y).2 z hz (not_not.mp h0) w).symm

/-! ### Integration -/

private theorem core_jet (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) {z : Z} (hz : z ∈ zone S) :
    IntJet ⊤ volume (core k f) z := by
  refine jet ((zone_open hS).mem_nhds hz) integrable_dcy ?_
    (fun _ hz y => (core_sym hf (.all hz) k y).uc.cAt)
    (fun _ hz y => unit (core_sym hf hz k y))
  intro x hx
  have hl : Measurable (len : V → ℝ) := continuous_len.measurable
  have hs : Measurable (speed x) := by unfold speed delta dotProduct; fun_prop
  have hd : Measurable (delta x) := by unfold delta; fun_prop
  have hp := Globe.continuous_cis.measurable.comp
    ((measurable_const (a := k)).mul hs)
  have hm := (slice_smooth (rapid_smooth hf) hx.1).continuous.measurable
  have hc := cut.cont.measurable.comp (show Measurable (fun y : V => x.1 • y) by fun_prop)
  apply Measurable.aestronglyMeasurable
  exact hc.mul ((measurable_const (a := factor)).smul ((hl.comp hd).inv.smul (hp.mul hm)))

private theorem tail_jet (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) {z : Z} (hz : z ∈ zone S) :
    IntJet ⊤ volume (tail k f) z := by
  refine jet ((zone_open hS).mem_nhds hz) integrable_weight ?_
    (fun _ hz y => (tail_paste hf hS k y).1 _ hz)
    (fun _ hz y => unit (tail_sym hf (.all hf) hS hz k y))
  intro x hx
  have hd : Measurable (delta x) := by unfold delta; fun_prop
  have he : Measurable (far x) := by unfold far; fun_prop
  have hm := (slice_smooth (rapid_smooth hf) hx.1).continuous.measurable
  apply Measurable.aestronglyMeasurable
  exact (measurable_const.sub (cut.cont.measurable.comp hd)).mul
    (measurable_const.mul ((green_meas k).mul (hm.comp he)))

private theorem int_sym {v : ℋ (Z → V → ℂ)} {b : V → ℝ} (hb : Integrable b)
    (hj : Ev (IntJet ⊤ volume v z))
    (h : ∀ y : ℋ V, G.Sym ⊤ (fun z => v z y) z (fun _ => 1) (b y)) :
    G.Sym ⊤ (fun z => ∫ y, v z y) z (fun _ => 1) 1 := by
  apply mk_unit
  · exact .of_ev (by evt [hj] with h; exact h.reg)
  · intro w
    refine Dom.congr (dom_integral hb (u := fun y => pds w (fun z => v z y) z)
      (fun y => by simpa using unit (h y) w)) ?_
    evt [hj] with h
    exact (h.pds w le_top).symm

/-- Gauge control up to (and across) the boundary face. -/
theorem sym {u : ℋ W} (h : IsRapid G S u) (he : Ev (StdRapid S u)) (hS : IsOpen S)
    (k : ℝ) (hz : Ev (z ∈ zone S)) :
    G.Sym ⊤ (profile k u) z (fun _ => 1) 1 := by
  refine (int_sym (v := core k u) integrable_dcy ?_ (core_sym h hz k)).add
    (int_sym (v := tail k u) integrable_weight ?_ (tail_sym h he hS hz k))
  · evt [he, hz] with he hz; exact core_jet he hS k hz
  · evt [he, hz] with he hz; exact tail_jet he hS k hz

theorem smooth (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) :
    COn ⊤ (profile k f) (zone S) :=
  fun _ hz => (sym hf (.all hf) hS k (.all hz)).uc.cAt

theorem bound {u : ℋ W} (h : IsRapid G S u) (he : Ev (StdRapid S u)) (hS : IsOpen S)
    (k : ℝ) : ampBound G S (profile k u) := by
  intro z hz
  apply sym h he hS k
  evt [hz] with h
  have h₁ : z.1 ∈ Icc 0 1 := h.1
  have h₂ : len (base z) = 1 := h.2.2
  exact ⟨h.2.1, by price only [h₁], by rw [h₂]; norm_num⟩

/-! ### Reconstruction -/

private theorem speed_eq {z : Z} (hp : 0 < z.1) (hz : 0 < len (base z)) (y : V) :
    speed z y = z.1⁻¹ * (len (base z) - len (delta z y)) := by
  have e : z.1 * (y ⬝ᵥ (base z + delta z y)) =
      (len (base z) - len (delta z y)) * (len (base z) + len (delta z y)) := by
    rw [← smul_eq_mul, ← smul_dotProduct,
      show z.1 • y = base z - delta z y from (sub_sub_cancel ..).symm,
      sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (delta z y) (base z),
      ← len_sq_dot, ← len_sq_dot]
    ring
  unfold speed
  field_simp
  linear_combination e

private theorem far_far (z : Z) (y : V) : far z (far z y) = y := sub_sub_cancel _ _

private theorem delta_far {z : Z} (hp : 0 < z.1) (y : V) :
    delta z y = z.1 • far z y := by
  rw [far, smul_sub, smul_inv_smul₀ hp.ne', delta]

private theorem core_eq (k : ℝ) (f : W) {z : Z} (hp : 0 < z.1) (hz : 0 < len (base z)) (y : V) :
    core k f z y = cut (z.1 • y) * (front k z *
      (green k (far z y) * f (X.cons (time z) y))) := by
  have hl : len (delta z y) = z.1 * len (far z y) := by rw [delta_far hp, len_smul, abs_of_pos hp]
  have he : k * speed z y =
      k * (z.1⁻¹ * len (base z)) + -k * len (far z y) := by
    rw [speed_eq hp hz, hl, mul_sub z.1⁻¹, inv_mul_cancel_left₀ hp.ne']
    ring
  rw [core, he, hl, Globe.cis_add, mul_inv, front, green]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

def observe (z : Z) := X.cons (time z) (z.1⁻¹ • base z)

theorem profile_eq (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) {z : Z}
    (hz : z ∈ zone S) (hp : 0 < z.1) :
    profile k f z = front k z * helm4 k f (observe z) := by
  have hi : Integrable (core k f z) := (core_jet hf hS k hz).int [] le_top
  have hj : Integrable (tail k f z) := (tail_jet hf hS k hz).int [] le_top

  rw [profile, ← integral_sub_left_eq_self (core k f z) volume (z.1⁻¹ • base z),
    ← integral_add (hi.comp_sub_left _) hj, helm_conv, conv, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change core k f z (far z y) + tail k f z y = _
  have hb := (show (0 : ℝ) < 1 / 2 by norm_num).trans hz.2.2.1
  rw [core_eq k f hp hb, tail, far_far, ← delta_far hp y, ← add_mul, add_sub_cancel, one_mul]
  simp [density, observe, down, far]

/-! ### Outgoing symbol bounds -/

def coordinates (t : ℝ) (x : V) : Z := ((len x)⁻¹, X.cons t (ang x))

theorem coordinates_mem (ht : t ∈ S) {x : V} (hx : 1 ≤ len x) :
    coordinates t x ∈ zone S := by
  have hp : 0 < len x := zero_lt_one.trans_le hx
  refine ⟨by simpa only [time, coordinates, X.cons_zero], ?_, ?_⟩
  · change |(len x)⁻¹| < 2
    price only [hx]
  · rw [base, coordinates, X.tail_cons, len_ang (len_pos.mp hp)]
    norm_num

theorem eval_slice (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (ht : t ∈ S)
    {x : V} (hx : 1 ≤ len x) :
    (len x)⁻¹ • profile k f (coordinates t x) = cis (k * len x) * slice (helm4 k f) t x := by
  have hp : 0 < len x := zero_lt_one.trans_le hx
  rw [profile_eq hf hS k (coordinates_mem ht hx) (inv_pos.mpr hp), front, observe, smul_mul_assoc]
  simp only [coordinates, time, base, X.tail_cons, X.cons_zero,
    inv_inv, len_smul_ang, len_ang (len_pos.mp hp), mul_one]
  exact inv_smul_smul₀ hp.ne' _

theorem eval (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (hx : x ∈ cyl S) (hr : 1 ≤ rad x) :
    helm4 k f x = (rad x)⁻¹ • (cis (-k * rad x) *
      profile k f ((rad x)⁻¹, X.cons (x 0) (dir x))) := by
  rw [← mul_smul_comm]
  change _ = _ * ((len _)⁻¹ • profile k f (coordinates (x 0) (X.tail x)))
  rw [eval_slice hf hS k hx hr, ← mul_assoc, ← Globe.cis_add]
  simp [rad, cis, slice]

/-- After demodulation, the solution has conormal decay. -/
theorem outgoing (hf : StdRapid S f) (hS : IsOpen S) (k : ℝ) (ht : t ∈ S)
    (x : ℋ V) (hx : Ev (1 < len x)) :
    ordinary.Sym ⊤ (fun y => cis (k * len y) * slice (helm4 k f) t y)
      x (fun _ => (len x)⁻¹) (len x)⁻¹ := by
  have hp : Ev (0 < len x) := by evt [hx] with h; price only [h]
  have hid : ordinary.Sym ⊤ (fun y => y) x (fun _ => (len x)⁻¹) (len x) :=
    (SymbolEst.drift_id (fun _ => by dominance only [hp])).sym
      (Dom.of_le (.all ((norm_le_len _).trans (le_abs_self _))))
  have hl := hid.length Dom.refl hp
  have hi := hl.inv (by dominance only) (by dominance only [hx])
  have hc : ordinary.Drift ⊤ (coordinates t) x (fun _ => (len x)⁻¹) 1 :=
    (hi.drift.mono (by dominance only [hx])).prodMk
      ((SymbolEst.Linear.cons (Drift.const (s := 1) t) (hi.smul hid).drift).mono (by dominance only))
  have ha := sym hf (.all hf) hS k (z := coordinates t x)
    (by evt [hx] with h; exact coordinates_mem ht h.le)
  refine ((hi.smul (ha.comp hc.fits_one)).mono (by dominance only)).congr ?_
  evt [hx] with hx
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hx)]
    with y hy using (eval_slice hf hS k ht hy.le).symm

end Amp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl
