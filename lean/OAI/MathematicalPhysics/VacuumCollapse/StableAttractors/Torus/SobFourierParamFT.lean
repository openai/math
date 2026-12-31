module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

-- internal

/-!
# Symbol estimates for parameterized Fourier transforms

* `Tube.eval`: support in a fixed compact tube and regularity allow commuting partial
  Fourier transform with slicing (take parameter derivatives, then
  restrict to the fiber).
* `sym_param_ft`, `sym_param_ift`: joint symbol estimates by transforming
  one slice at a time. `Calc.Interpolate` reassembles slices, with
  compatibility of masks that restrict only parameter derivatives.
* `sym_cut_ft_apply`: joint symbol estimate for truncation error. We use
  `sym_synth` to synthesize from a frequency tail, which has *parameter*
  symbol estimates with arbitrary gain (`cut_gain`). No quantitative
  frequency-derivative bounds are required of the cutoff. Fourier
  inversion on slices (`slice_error`) avoids having to justify passing
  parameter derivatives through a noncompact frequency integral.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

open scoped Dominance

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Finite ι]
  {d : ℕ}

-- begin internal

private def Tube (f : P × X d → ℂ) (p : P) : Prop :=
  ∃ s, IsCompact s ∧ ∀ᶠ q in 𝓝 p, Function.support (fun x => f (q, x)) ⊆ s

private def partialOp (T : (X d → ℂ) → X d → ℂ)
    (f : P × X d → ℂ) (z : P × X d) : ℂ :=
  T (fun y => f (z.1, y)) z.2

private def slice (f : P × X d → ℂ) (v : List ι) (p : P) (x : X d) : ℂ :=
  pds (v.map Sum.inl) f (p, x)

section

variable {f g : P × X d → ℂ} {p : P} {T : (X d → ℂ) → X d → ℂ}

omit [Finite ι] in
private lemma slice_sub (v : List ι) (hf : ∀ x, CAt v.length f (p, x))
    (hg : ∀ x, CAt v.length g (p, x)) :
    slice (fun z => f z - g z) v p = fun x => slice f v p x - slice g v p x :=
  funext fun x => pds_sub _ (by simpa using hf x) (by simpa using hg x)

private lemma exists_kernel (hT : T = ft ∨ T = ift) (k : ℕ∞) :
    ∃ K : X d × X d → ℂ, ContDiff ℝ k K ∧ ∀ f x, T f x = ∫ y, K (x, y) * f y := by
  rcases hT with rfl | rfl
  · exact ⟨_, contDiff_wave contDiff_fst.neg contDiff_snd, fun _ _ => rfl⟩
  refine ⟨_, (contDiff_wave contDiff_snd contDiff_fst).const_smul (cvol d), fun f x => ?_⟩
  simp only [ift, smul_mul_assoc, integral_smul]

private lemma Tube.eval (hs : Tube f p) (hT : T = ft ∨ T = ift)
    {k : ℕ∞} (hr : ∀ y, CAt k f (p, y)) :
    (∀ x, CAt k (partialOp T f) (p, x)) ∧
    ∀ v : List ι, v.length ≤ k → slice (partialOp T f) v p = T (slice f v p) := by
  obtain ⟨s, hc, hs⟩ := hs
  obtain ⟨K, hk, eq⟩ := exists_kernel hT k
  let F (z : P × X d) (y : X d) := K (z.2, y) * f (z.1, y)
  have h (x y) : CAt k (Function.uncurry F) ((p, x), y) :=
    (hk.contDiffAt.comp _ (contDiffAt_fst.snd.prodMk contDiffAt_snd)).mul
      ((hr y).comp ((p, x), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have hj (x) : IntJet k volume F (p, x) := by
    refine intJet_compact_support hc (fun y _ => h x y) ?_
    exact (continuous_fst.continuousAt.eventually hs).mono fun z hz =>
      (Function.support_mul_subset_right ..).trans hz
  rw [show partialOp T f = fun z => ∫ y, F z y from funext fun z => eq ..]
  refine ⟨fun x => (hj x).reg, fun v hv => funext fun x => ?_⟩
  rw [slice, (hj x).pds _ (by simpa using hv), eq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hy : CAt k (fun z => F z y) (p, x) := (h x y).left
  dsimp only
  rw [← pds_left v (hy.lower hv), slice, ← pds_left v ((hr y).lower hv)]
  exact pds_clm (ContinuousLinearMap.mul ℝ ℂ (K (x, y))) v ((hr y).lower hv).left

end

-- end internal

theorem pds_param_ft {f : P × X d → ℂ} {p : P} (v : List ι)
    (hr : ∀ x, CAt v.length f (p, x))
    (hs : ∃ s, IsCompact s ∧ ∀ᶠ q in 𝓝 p, Function.support (fun x => f (q, x)) ⊆ s)
    (ξ : X d) :
    pds v (fun q => ft (fun x => f (q, x)) ξ) p =
      ft (fun x => pds v (fun q => f (q, x)) p) ξ := /-impl-/ by
  obtain ⟨h, e⟩ := Tube.eval (ι := ι) hs (.inl rfl) hr
  change pds v (fun q => partialOp ft f (q, ξ)) p = _
  simp_rw [pds_left v (hr _)]
  exact (pds_left v (h ξ)).trans (congrFun (e v le_rfl) ξ)

/-! ## Parameter symbols -/

variable {G : Gauge} {f : ℋ (P × X d → ℂ)} {p : ℋ P} (w c : ℋ (X d))
  {cap : ℋ (ι → ℝ)} {m : Mask ι} {a : ℋ ℝ}
  (hw : Ev (∀ i, 0 < w i)) (hc : Ev (∀ i, 0 < c i))
  (hunc : ∀ i : Fin d, G.Dom (1 : ℋ ℝ) (w i * c i))
  (hs : Ev (∀ᶠ q in 𝓝 p, ∀ x, f (q, x) ≠ 0 → ∀ i, |x i| ≤ w i))
  (hf : ∀ x : ℋ (X d), G.Sym ⊤ f (p, x) (Sum.elim cap c) a m.left)

-- begin internal

open Gauge

private lemma rect_mem {x w : X d} : x ∈ Set.Icc (-w) w ↔ ∀ i, |x i| ≤ w i := by
  simp only [Set.mem_Icc, abs_le, forall_and]; rfl

private lemma norm_div_le_iff {x w : X d} (hw : ∀ i, 0 < w i) {r : ℝ} (hr : 0 ≤ r) :
    ‖x/w‖ ≤ r ↔ ∀ i, |x i| ≤ r * w i := by
  simp [pi_norm_le_iff_of_nonneg hr, abs_of_pos (hw _), div_le_iff₀ (hw _)]

section
variable {w c}

include hs
omit [NormedSpace ℝ P] [Finite ι] in
private lemma evTube : Ev (Tube f p) := by
  evt [hs]
  exact ⟨Set.Icc (-w) w, isCompact_Icc, hs.mono fun q hq x h => rect_mem.mpr (hq x h)⟩

include hf
omit [Finite ι] in
private lemma slice_rapid (wc : G.DualWidths w c) (v : List ι) (hv : v ∈ m) :
    G.RapidBox ⊤ (slice f v p) w c (a * (v.map cap).prod) := by
  refine .of_support wc (fun x => (hf x).slice_left v hv) fun x hx => Dom.of_le ?_
  evt [hx, wc.hw, hs, ev_joint hf v.length] with hx hw hs r
  have supp : Function.support (slice f v p) ⊆ Set.Icc (-w) w := by
    intro y hy
    rw [rect_mem]
    by_contra h
    have he : (fun q => f (q, y)) =ᶠ[𝓝 p] fun _ => 0 :=
      hs.mono fun q hq => of_not_not fun hne => h (hq y hne)
    exact hy ((pds_left v (r y)).symm.trans ((pds_congr v he).trans (pds_zero v)))
  rw [abs_one, norm_div_le_iff hw zero_le_one]
  simpa using rect_mem.mp (closure_minimal supp isClosed_Icc hx)

private lemma sym_partialOp {T : (X d → ℂ) → X d → ℂ} (hT : T = ft ∨ T = ift)
    (wc : G.DualWidths w c) (ξ : ℋ (X d)) (n : ℕ) :
    G.Sym ⊤ (partialOp T f) (p, ξ) (Sum.elim cap w)
      (a * (∏ i, w i) * (br (ξ/c) ^ n)⁻¹) m.left := by
  apply sym_of_slices
  · intro j _
    evt [evTube hs, ev_joint hf j] with t r
    exact (t.eval (ι := ι) hT r).1 ξ
  intro v hv
  have h := slice_rapid hs hf wc v hv
  have h' : G.RapidBox ⊤ (T (slice f v p)) c w ((a * (v.map cap).prod) * ∏ i, w i) := by
    rcases hT with rfl | rfl
    · exact h.ft
    · exact h.ift
  apply ((h'.sym ξ n).mono (by dominance only)).congr
  evt [evTube hs, ev_joint hf v.length] with t r
  exact ((t.eval hT r).2 v le_rfl).eventuallyEq

end

-- end internal

section
include hw hc hunc hs hf

/-- Joint estimate on the partial transform: spatial widths `w`, dual widths `c`,
fixed parameter costs `cap`. Assume support in a fixed spatial rectangle over an
open neighborhood of the parameter. -/
theorem sym_param_ft (ξ : ℋ (X d)) (n : ℕ) :
    G.Sym ⊤ (fun z : P × X d => ft (fun x => f (z.1, x)) z.2) (p, ξ)
      (Sum.elim cap w) (a * (∏ i, w i) * (br (ξ/c) ^ n)⁻¹) m.left := /-impl-/
  sym_partialOp hs hf (.inl rfl) ⟨hw, hc, hunc⟩ ξ n

theorem sym_param_ift (ξ : ℋ (X d)) (n : ℕ) :
    G.Sym ⊤ (fun z : P × X d => ift (fun x => f (z.1, x)) z.2) (p, ξ)
      (Sum.elim cap w) (a * (∏ i, w i) * (br (ξ/c) ^ n)⁻¹) m.left := /-impl-/
  sym_partialOp hs hf (.inr rfl) ⟨hw, hc, hunc⟩ ξ n

end

/-! ## Truncation error -/

-- begin internal

section
variable {w c}
omit [Finite ι]

-- Synthesize `f` by Fourier inversion from `g` *at the level of slices*.
-- Thus `g` need only have parameter symbol bounds (and regularity).

private lemma sym_synth {g : ℋ (P × X d → ℂ)}
    (cw : G.DualWidths c w) (x : ℋ (X d))
    (rf : UCAt ⊤ f (p, x))
    (rg : ∀ j : ℕ, Ev (∀ y, CAt j g (p, y)))
    (h : ∀ (ξ : ℋ (X d)) (l : ℕ), G.Sym ⊤ (fun q => g (q, ξ)) p cap
      (a * (br (ξ/c) ^ l)⁻¹) m)
    (he : ∀ v ∈ m, Ev (Integrable (slice g v p) → slice f v p = ift (slice g v p))) :
    G.Sym ⊤ f (p, x) (Sum.elim cap c) (a * ∏ i, c i) m.left := by
  refine sym_of_slices rf fun v hv => ?_
  have rapid : G.RapidBox 0 (slice g v p) c w (a * (v.map cap).prod) := by
    refine ⟨cw, fun ξ l => TopBound.zero ⟨?_, fun u hu => ?_⟩⟩
    · evt [rg v.length] with r
      exact ((r ξ).pds _ (by simp)).right
    · obtain rfl : u = [] := by simpa using hu
      simp only [List.map_nil, List.prod_nil, mul_one]
      apply (((h ξ l).bound v le_top hv).trans (by dominance only)).congr
      evt [rg v.length] with r
      exact pds_left v (r ξ)
  apply ((rapid.sym_ift x 0 (by simp)).mono (by dominance only)).congr
  evt [he v hv, rapid.mass.int] with e i
  exact (e i).eventuallyEq

-- Pointwise cutoff estimate on the Fourier side, retaining parameter derivatives.

include hc in
private lemma cut_gain {N : ℋ ℝ} (hN : Ev (0 < N)) {ξ : ℋ (X d)}
    {χ g : ℋ (P → ℂ)}
    (hb : G.Sym ⊤ χ p cap 1 m)
    (he : Ev ((∀ i, |ξ i| ≤ N * c i) → ∀ᶠ q in 𝓝 p, χ q = 1))
    (h : ∀ l : ℕ, G.Sym ⊤ g p cap (a * (br (ξ/c) ^ l)⁻¹) m)
    (n l : ℕ) :
    G.Sym ⊤ (fun q => g q - χ q * g q) p cap
      (a * (N ^ n)⁻¹ * (br (ξ/c) ^ l)⁻¹) m := by
  by_cases hs : Ev (‖ξ/c‖ ≤ N)
  · apply Sym.zero.congr
    evt [hs, he, hc, hN]
    exact (he ((norm_div_le_iff hc hN.le).mp hs)).mono fun q hq => by simp [hq]
  apply ((h (n+l)).sub (by simpa using hb.mul (h (n+l)))).mono
  simp only [pow_add]
  have hn : Ev (N ≤ br (ξ/c)) := by
    evt [Ev.not_iff.mpr hs] with hs
    exact (not_le.mp hs).le.trans (norm_le_br _)
  dominance only [hn, hN]

end

-- Ordinary identity, slice by slice; the final integrability assumption
-- is exactly what's supplied by `sym_synth`.

private lemma slice_error {f g : P × X d → ℂ} {p : P} (v : List ι)
    (tf : Tube f p) (rf : ∀ x, CAt v.length f (p, x))
    (tg : Tube g p) (rg : ∀ x, CAt v.length g (p, x))
    (hi : Integrable (ft (slice f v p)))
    (he : ift (ft (slice f v p)) = slice f v p)
    (h : Integrable (slice (fun z => partialOp ft f z - g z) v p)) :
    slice (fun z => f z - partialOp ift g z) v p =
      ift (slice (fun z => partialOp ft f z - g z) v p) := by
  obtain ⟨r, e⟩ := tf.eval (ι := ι) (.inl rfl) rf
  obtain ⟨r', e'⟩ := tg.eval (ι := ι) (.inr rfl) rg
  rw [slice_sub v r rg, e v le_rfl] at h ⊢
  rw [slice_sub v rf r', e' v le_rfl]
  change Integrable (ft (slice f v p) - slice g v p) at h
  have hi' : Integrable (slice g v p) := by simpa using hi.sub h
  funext x
  simp only [ift_eq, ft_sub hi hi', Pi.sub_apply, smul_sub]
  rw [← ift_eq, ← ift_eq, he]

-- end internal

variable {χ : ℋ (P × X d → ℂ)} {N : ℋ ℝ} (hN : Ev (0 < N))
  (hr : ∀ ξ : ℋ (X d), UCAt ⊤ χ (p, ξ))
  (hk : Ev (∃ s, IsCompact s ∧ ∀ᶠ q in 𝓝 p, ∀ ξ, χ (q, ξ) ≠ 0 → ξ ∈ s))
  (hb : ∀ ξ : ℋ (X d), G.Sym ⊤ (fun q => χ (q, ξ)) p cap 1 m)
  (he : Ev (∀ ξ, (∀ i, |ξ i| ≤ N * c i) → ∀ᶠ q in 𝓝 p, χ (q, ξ) = 1))
include hw hc hunc hs hf hN hr hk hb he

/-- Joint jet estimate for the error of frequency truncation. -/
theorem sym_cut_ft_apply (x : ℋ (X d)) (n : ℕ) :
    G.Sym ⊤
      (fun z => f z - ift (fun ξ => χ (z.1, ξ) * ft (fun y => f (z.1, y)) ξ) z.2)
      (p, x) (Sum.elim cap c)
      (a * (∏ i, w i) * (∏ i, c i) * (N ^ n)⁻¹) m.left := /-impl-/ by
  have wc : G.DualWidths w c := ⟨hw, hc, hunc⟩
  let H : ℋ (P × X d → ℂ) := fun z => χ z * partialOp ft f z
  have hf' (ξ : ℋ (X d)) (l : ℕ) :
      G.Sym ⊤ (partialOp ft f) (p, ξ) (Sum.elim cap w) (a * (∏ i, w i) * (br (ξ/c) ^ l)⁻¹) m.left :=
    sym_param_ft w c hw hc hunc hs hf ξ l
  have rF (j : ℕ) : Ev (∀ ξ, CAt j (partialOp ft f) (p, ξ)) :=
    Ev.forall_iff.mpr fun ξ => (hf' ξ 0).uc j le_top
  have rH (j : ℕ) : Ev (∀ ξ, CAt j H (p, ξ)) := Ev.forall_iff.mpr fun ξ => by
    evt [hr ξ j le_top, rF j] with h h'
    exact h.mul (h' ξ)
  have tH : Ev (Tube H p) := by
    evt [hk]
    obtain ⟨s, hc, hs⟩ := hk
    exact ⟨s, hc, hs.mono fun q hq => (Function.support_mul_subset_left ..).trans (fun ξ => hq ξ)⟩
  change G.Sym ⊤ (fun z => f z - partialOp ift H z) _ _ _ _

  refine (sym_synth (a := a * (∏ i, w i) * (N ^ n)⁻¹)
    (g := fun z => partialOp ft f z - H z) wc.swap x ?_ ?_ ?_ ?_).mono (by dominance only)
  · intro j _
    evt [ev_joint hf j, tH, rH j] with rf t r
    exact (rf x).sub ((t.eval (ι := ι) (.inr rfl) r).1 x)
  · intro j
    evt [rF j, rH j] with r s
    exact fun ξ => (r ξ).sub (s ξ)
  · exact fun ξ l => cut_gain hc hN (hb ξ) (he.mono fun e => e ξ)
      (fun l => (hf' ξ l).onBase) n l
  · intro v hv
    have h := slice_rapid hs hf wc v hv
    evt [evTube hs, ev_joint hf v.length, tH, rH v.length, h.ft.mass.int, h.ift_ft]
      with tf rf tg rg hi he
    exact slice_error v tf rf tg rg hi he

/-- Error of frequency truncation, evaluated at the spatial origin. -/
theorem sym_cut_ft (n : ℕ) :
    G.Sym ⊤
      (fun q => f (q, 0) - cvol d • ∫ ξ, χ (q, ξ) * ft (fun x => f (q, x)) ξ)
      p cap (a * (∏ i, w i) * (∏ i, c i) * (N ^ n)⁻¹) m := /-impl-/ by
  apply (sym_cut_ft_apply w c hw hc hunc hs hf hN hr hk hb he 0 n).onBase.congr
  evt []
  simp [ift]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
