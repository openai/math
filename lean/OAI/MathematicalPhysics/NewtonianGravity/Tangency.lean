module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Mat
import Mathlib.Analysis.Analytic.IsolatedZeros
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Filter
open scoped Topology ContDiff

namespace Loss.Gate

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [QALaws]
  {x : E} {m l : ℕ}

theorem ram_qa {f : ℝ × F → G} {a : ℝ × E → ℝ} {g : ℝ × E → F}
    (hl : 0 < l) (hf : QA m f (g (0, x)))
    (ha : QA (m * l) a x) (hg : QA (m * l) g x) (ha0 : 0 < a (0, x)) :
    QA (m * l) (fun z => f (z.1 ^ l * a z, g z)) x := by
  have h : QA m (fun z : ℝ × ℝ × F => f (z.1, z.2.2)) (a (0, x), g (0, x)) :=
    QA.comp (f := fun z : ℝ × ℝ × F => z.2.2) hf
      (QA.of_analyticAt (QA.index hf) contDiffAt_snd.snd.analyticAt)
  have h' := QA.ramify (a := fun z => z.2.1) h hl
    (QA.of_analyticAt (QA.index ha) contDiffAt_snd.fst.analyticAt) ha0
  exact QA.comp h' (QA.prodMk ha hg)

private theorem peel_qa {f : ℝ × E → ℝ}
    (hf : QA m (fun z => z.1 * f z) x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f (0, y)) :
    QA m f x := by
  obtain ⟨g, hg, he⟩ := QA.divide hf
  simp only [zero_mul, sub_zero, smul_eq_mul] at he
  have hi (y : E) : Tendsto (fun t => (t, y)) (𝓝[>] (0 : ℝ)) (qaNhds y) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuousAt_id.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds,
        (eventually_mem_nhdsWithin).mono fun t ht => (show 0 ≤ t from le_of_lt ht)⟩
  have he' : ∀ᶠ y in 𝓝 x, f (0, y) = g (0, y) := by
    rw [qaNhds, eventually_nhdsWithin_iff] at he
    filter_upwards [hc, QA.eventually hg,
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually he.eventually_nhds] with
      y hy hgy hey
    have hiy := hi y
    refine tendsto_nhds_unique_of_eventuallyEq (hy.continuousWithinAt.tendsto.comp hiy)
      ((QA.continuousWithinAt hgy).tendsto.comp hiy) ?_
    filter_upwards [eventually_mem_nhdsWithin,
      hiy.eventually (eventually_nhdsWithin_iff.mpr hey)] with t ht e
    exact mul_left_cancel₀ (ne_of_gt ht) e
  refine QA.congr hg ?_
  filter_upwards [he, (continuousAt_snd.eventually he').filter_mono nhdsWithin_le_nhds] with
    ⟨t, y⟩ h he
  by_cases ht : t = 0
  · subst t; exact he.symm
  · exact mul_left_cancel₀ ht h.symm

private theorem peel_pow_qa {f : ℝ × E → ℝ}
    (hf : QA m (fun z => z.1 ^ l * f z) x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f (0, y)) :
    QA m f x := by
  induction l with
  | zero => simpa only [pow_zero, one_mul] using hf
  | succ l ih =>
    simp only [pow_succ', mul_assoc] at hf
    exact ih (peel_qa hf (hc.mono fun _ hy => (continuousAt_fst.pow l).mul hy))

theorem post_qa {f : ℝ × E → F} {g : F → G}
    (hf : QA m f x) (hg : ContDiffAt ℝ ω g (f (0, x))) :
    QA m (fun z => g (f z)) x :=
  QA.analytic_comp hf hg.analyticAt

theorem of_cd_qa {f : ℝ × E → F} (hm : 2 ≤ m) (hf : ContDiffAt ℝ ω f (0, x)) :
    QA m f x :=
  QA.of_analyticAt hm hf.analyticAt

end

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CAt.pre {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {y : F} {n : ℕ∞ω}
    (hg : CAt n g y) (hf : CAt n f x) (he : f x = y) :
    CAt n (fun z => g (f z)) x :=
  (he.symm ▸ hg).comp x hf

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CAt.arrive {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {y : F} {n : ℕ∞ω} (hf : CAt n f x) (he : f x = y) :
    Tendsto f (𝓝 x) (𝓝 y) :=
  he ▸ hf.continuousAt

theorem ram_cAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : E) :
    CAt ∞ (fun p => (c * p.1 ^ 2, p.2)) ((0 : ℝ), x) :=
  (CAt.const.mul (cAt_fst.pow 2)).prodMk cAt_snd

/-- Finite positive order of vanishing at 0, with leading unit. -/
structure Order (f : ℝ → ℝ) (l : ℕ) (d : ℝ → ℝ) : Prop where
  pos : 0 < l
  smooth : CAt ∞ d 0
  unit : d 0 ≠ 0
  eqn : ∀ᶠ u in 𝓝 0, f u = u ^ l * d u

namespace Blow

abbrev Vec := ℝ × ℝ

/-- A graph as a function of the base coordinate u and the label b.
Increasing graph height corresponds to increasing label. -/
structure IsGraph (G : Vec → ℝ) : Prop where
  zero : G 0 = 0
  smooth : CAt ∞ G 0
  derivative : fderiv ℝ G 0 (0, 1) = 1
  qa : QA 3 (fun p : Vec => G (p.2, -p.1 ^ 2)) 0

/-- Intersection equation for the two labels z at u. -/
def gap (G : Vec → ℝ) (σ : ℝ) (z : Vec) (u : ℝ) : ℝ :=
  G (u, z.2) + σ * G (σ * u, z.1)

/-- Form of contact at zero labels. -/
abbrev Contact (G : Vec → ℝ) (σ : ℝ) (l : ℕ) (d : ℝ → ℝ) : Prop :=
  Order (gap G σ 0) l d

variable {G : Vec → ℝ} {σ : ℝ} {l : ℕ} {d : ℝ → ℝ}

/-- Gap divided by t^l in coordinates ((t,z),v), where labels and base are
scaled as (t^l z,t v). At zero the equation is polynomial. -/
private def resolved (G : Vec → ℝ) (σ : ℝ) (l : ℕ) (d : ℝ → ℝ)
    (p : (ℝ × Vec) × ℝ) : ℝ :=
  let t := p.1.1
  let z := p.1.2
  let u := t * p.2
  p.2 ^ l * d u + (z.2 * divLast G (u, t ^ l * z.2)
    + σ * (z.1 * divLast G (σ * u, t ^ l * z.1)))

variable (hG : IsGraph G) (hc : Contact G σ l d)
include hG hc

private theorem resolved_zero (z : Vec) (v : ℝ) :
    resolved G σ l d ((0, z), v) = v ^ l * d 0 + (z.2 + σ * z.1) := by
  have hz : divLast G (0, 0) = 1 := divLast_zero.trans hG.derivative
  simp only [resolved, zero_mul, zero_pow hc.pos.ne', mul_zero, hz, mul_one]

private theorem resolved_smooth (z : Vec) (v : ℝ) :
    CAt ∞ (resolved G σ l d) ((0, z), v) := by
  unfold resolved
  cd [hc.smooth, hG.smooth.divLast (m := ∞) (by decide)] <;>
    simp only [zero_pow hc.pos.ne', zero_mul, mul_zero]

private theorem gap_resolved (z : Vec) (v : ℝ) :
    ∀ᶠ p in 𝓝 ((0, z), v), gap G σ (p.1.1 ^ l • p.1.2) (p.1.1 * p.2) =
      p.1.1 ^ l * resolved G σ l d p := by
  let p₀ := (((0 : ℝ), z), v)
  have ht : Tendsto (fun p => p.1.1) (𝓝 p₀) (𝓝 0) := continuous_fst.fst.continuousAt
  have hl : Tendsto (fun p => p.1.1 ^ l) (𝓝 p₀) (𝓝 0) :=
    (zero_pow hc.pos.ne' : (0 : ℝ) ^ l = 0) ▸ ht.pow l
  have hz : Tendsto (fun p => p.1.2) (𝓝 p₀) (𝓝 z) := continuous_fst.snd.continuousAt
  have hu : Tendsto (fun p => p.1.1 * p.2) (𝓝 p₀) (𝓝 0) :=
    zero_mul v ▸ ht.mul continuous_snd.continuousAt
  have h1 := hu.prodMk_nhds (hl.mul hz.snd_nhds)
  have h2 := (hu.const_mul σ).prodMk_nhds (hl.mul hz.fst_nhds)
  rw [zero_mul] at h1
  rw [zero_mul, mul_zero] at h2
  have hf := ContDiffAt.eventually_smul_divLast hG.smooth.contDiffAt (by decide)
  filter_upwards [hu.eventually hc.eqn, h1.eventually hf, h2.eventually hf] with
    ⟨⟨t, z⟩, v⟩ h e f
  simp only [gap, resolved, mul_pow, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero, smul_eq_mul] at h e f ⊢
  linear_combination h - e - σ * f

omit hG hc

/-- Square root (s ≥ 0) of minus a nonpositive scaled label. -/
def root (l : ℕ) (c s x : ℝ) : ℝ :=
  s ^ l * √(-(c ^ l * x))

theorem neg_sq_root (c s x : ℝ) (hx : c ^ l * x < 0) :
    -root l c s x ^ 2 = (c * s ^ 2) ^ l * x := by
  rw [root, mul_pow, Real.sq_sqrt (neg_nonneg.mpr hx.le), mul_pow,
    ← pow_mul, mul_comm l 2, pow_mul]
  ring

variable [QALaws]

/-- Plug a prescribed label into a graph or other object on its QA side. -/
theorem root_qa {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec → F} {c : ℝ} {x : E} {u g : ℝ × E → ℝ}
    (hf : QA 3 f (u (0, x))) (hl : 0 < l) (hu : QA (3 * l) u x) (hg : QA (3 * l) g x)
    (h : c ^ l * g (0, x) < 0) :
    QA (3 * l) (fun z => f (root l c z.1 (g z), u z)) x :=
  ram_qa hl hf (post_qa (g := fun y => √(-(c ^ l * y))) hg
    ((contDiffAt_const.mul contDiffAt_id).neg.sqrt (neg_pos.mpr h).ne')) hu
    (Real.sqrt_pos.mpr (neg_pos.mpr h))

include hG
private theorem graph_qa {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {x : E} {u g : ℝ × E → ℝ} (hl : 0 < l) (hu : QA (3 * l) u x)
    (hg : QA (3 * l) g x) (hu0 : u (0, x) = 0) (h : c ^ l * g (0, x) < 0) :
    QA (3 * l) (fun z => G (u z, (c * z.1 ^ 2) ^ l * g z)) x := by
  refine QA.congr (root_qa (hu0.symm ▸ hG.qa) hl hu hg h) ?_
  exact (((QA.continuousWithinAt hg).tendsto.const_mul (c ^ l)).eventually
    (gt_mem_nhds h)).mono fun z hz => congrArg (fun y => G (u z, y)) (neg_sq_root _ _ _ hz)

include hc
private theorem resolved_qa (z : Vec) (v : ℝ) {c : ℝ}
    (hx : c ^ l * z.1 < 0) (hy : c ^ l * z.2 < 0) :
    QA (3 * l) (fun p => resolved G σ l d ((c * p.1 ^ 2, p.2.1), p.2.2)) (z, v) := by
  have cn : c ^ l ≠ 0 := left_ne_zero_of_mul hx.ne
  have ht : ContDiffAt ℝ ω (fun p => c * p.1 ^ 2) ((0 : ℝ), z, v) :=
    contDiffAt_const.mul (contDiffAt_fst.pow 2)
  have hu := ht.mul contDiffAt_snd.snd
  have i : 2 ≤ 3 * l := by have := hc.pos; omega
  have c0 : c * (0 : ℝ) ^ 2 = 0 := by rw [zero_pow (by decide), mul_zero]
  have hu0 : c * 0 ^ 2 * v = 0 := by rw [c0, zero_mul]
  have hp := graph_qa hG hc.pos (of_cd_qa i hu)
    (of_cd_qa i contDiffAt_snd.fst.snd) hu0 hy
  have hm := graph_qa hG hc.pos (of_cd_qa i ((contDiffAt_const (c := σ)).mul hu))
    (of_cd_qa i contDiffAt_snd.fst.fst) (by rw [hu0, mul_zero]) hx
  have hs := post_qa (g := fun r => (c ^ l)⁻¹ * (r.1 + σ * r.2)) (QA.prodMk hp hm)
    (contDiffAt_const.mul (contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd)))
  have hpull := ContDiffAt.cAt ((ht.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd) (by decide)
  have hcd := (resolved_smooth hG hc z v).pre (hpull.of_le le_top) (by rw [c0])
  apply peel_pow_qa (l := 2 * l) _ ((continuousAt_const.prodMk_nhds continuousAt_id).eventually
    (hcd.ev.mono fun _ h => h.continuousAt))
  apply QA.congr hs
  filter_upwards [(((hpull.arrive (by rw [c0])).eventually (gap_resolved hG hc z v)).filter_mono
    nhdsWithin_le_nhds)] with p e
  change (c ^ l)⁻¹ * gap G σ ((c * p.1 ^ 2) ^ l • p.2.1) (c * p.1 ^ 2 * p.2.2) = _
  rw [e, mul_pow, mul_assoc, inv_mul_cancel_left₀ cn, pow_mul]

/-- Smooth solution of the scaled gap equation, with QA after ramification.
Returned function is the **scaled** base coordinate. -/
theorem solve {z : Vec} {v : ℝ} (hv : v ≠ 0)
    (he : v ^ l * d 0 + (z.2 + σ * z.1) = 0) :
    ∃ f : ℝ × Vec → ℝ, f (0, z) = v ∧ CAt ∞ f (0, z) ∧
      (∀ᶠ p in 𝓝 (0, z), gap G σ (p.1 ^ l • p.2) (p.1 * f p) = 0) ∧
      ∀ (c : ℝ), c ^ l * z.1 < 0 → c ^ l * z.2 < 0 →
        QA (3 * l) (fun p => f (c * p.1 ^ 2, p.2)) z := by
  have hi : (fderiv ℝ (fun u => resolved G σ l d ((0, z), u)) v).IsInvertible := by
    simp_rw [resolved_zero hG hc]
    apply fderiv_isInvertible_real
    rw [(((hasDerivAt_pow l v).mul_const (d 0)).add_const _).deriv]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hc.pos.ne') (pow_ne_zero _ hv)) hc.unit
  obtain ⟨f, rfl, hff, hsolve, -⟩ :=
    (resolved_smooth hG hc z v).exists_implicit (by decide)
      ((resolved_zero hG hc z v).trans he) hi
  refine ⟨f, rfl, hff, ?_, ?_⟩
  · filter_upwards [(continuousAt_id.prodMk_nhds hff.continuousAt).eventually
      (gap_resolved hG hc z _), hsolve] with p e h
    exact e.trans (mul_eq_zero_of_right _ h)
  intro c hx hy
  have c0 : c * 0 ^ 2 = 0 := by rw [zero_pow (by decide), mul_zero]
  have cz : (c * 0 ^ 2, z) = (0, z) := Prod.ext c0 rfl
  apply QA.implicit (resolved_qa hG hc z _ hx hy)
  · simp only [c0]
    exact hi.bijective
  · exact (hff.pre (ram_cAt c z) cz).continuousAt.continuousWithinAt
  · exact (((ram_cAt c z).arrive cz).eventually hsolve).filter_mono nhdsWithin_le_nhds

end Blow

namespace Order

variable {f d : ℝ → ℝ} {l : ℕ}

theorem of_analytic (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ u in 𝓝 0, f u = 0) : ∃ l d, Order f l d := by
  obtain ⟨l, d, hd, hd0, he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [sub_zero, smul_eq_mul] at he
  refine ⟨l, d, ⟨Nat.pos_of_ne_zero ?_, (AnalyticAt.cAt hd), hd0, he⟩⟩
  rintro rfl
  rw [he.self_of_nhds, pow_zero, one_mul] at h0
  exact hd0 h0

theorem positive_iff (h : Order f l d) :
    ∀ᶠ u in 𝓝 0, 0 < f u ↔ 0 < u ^ l * d 0 := by
  rcases h.unit.lt_or_gt with hn | hp
  · filter_upwards [h.eqn, h.smooth.continuousAt.eventually (gt_mem_nhds hn)] with u hu hdu
    change d u < 0 at hdu
    simp only [hu, mul_pos_iff, hdu, hn, hdu.not_gt, hn.not_gt]
  · filter_upwards [h.eqn, h.smooth.continuousAt.eventually (lt_mem_nhds hp)] with u hu hdu
    rw [hu, mul_pos_iff_of_pos_right hp, mul_pos_iff_of_pos_right hdu]

/-- Signs when positive values accumulate from the left. -/
theorem left (h : Order f l d) (hp : ∃ᶠ u in 𝓝[<] 0, 0 < f u) :
    (∀ᶠ u in 𝓝[<] 0, 0 < f u) ∧
      ((Even l ∧ 0 < d 0 ∧ ∀ᶠ u in 𝓝[>] 0, 0 < f u) ∨ (Odd l ∧ d 0 < 0)) := by
  obtain ⟨u, ⟨hu, hu0⟩, hs⟩ :=
    ((frequently_nhdsWithin_iff.mp hp).and_eventually h.positive_iff).exists
  change u < 0 at hu0
  rcases Nat.even_or_odd l with he | ho
  · have hd := (mul_pos_iff_of_pos_left (he.pow_pos hu0.ne)).mp (hs.mp hu)
    refine ⟨?_, Or.inl ⟨he, hd, ?_⟩⟩
    · exact eventually_nhdsWithin_iff.mpr (h.positive_iff.mono fun v hv (hv0 : v < 0) =>
        hv.mpr (mul_pos (he.pow_pos hv0.ne) hd))
    · exact eventually_nhdsWithin_iff.mpr (h.positive_iff.mono fun v hv (hv0 : 0 < v) =>
        hv.mpr (mul_pos (he.pow_pos hv0.ne') hd))
  · have hd := ((mul_pos_iff.mp (hs.mp hu)).resolve_left fun h => (ho.pow_neg hu0).not_gt h.1).2
    exact ⟨eventually_nhdsWithin_iff.mpr (h.positive_iff.mono fun v hv (hv0 : v < 0) =>
      hv.mpr (mul_pos_of_neg_of_neg (ho.pow_neg hv0) hd)), Or.inr ⟨ho, hd⟩⟩

theorem odd_of_odd (h : Order f l d) (he : ∀ u, f (-u) = -f u) : Odd l := by
  refine (Nat.even_or_odd l).resolve_left fun hl => ?_
  have hn : Tendsto (fun u => -u) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hc := h.smooth.continuousAt.tendsto
  have e : d 0 = -d 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc.comp hn).mono_left nhdsWithin_le_nhds) (hc.neg.mono_left nhdsWithin_le_nhds)
      (l := 𝓝[≠] (0 : ℝ)) (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [h.eqn, hn.eventually h.eqn] with u e e' (hu : u ≠ 0)
    rw [he, e, ← mul_neg, hl.neg_pow] at e'
    exact mul_left_cancel₀ (pow_ne_zero _ hu) e'.symm
  exact h.unit (by linarith only [e])

end Order

theorem odd_pow_surj {l : ℕ} (h : Odd l) : Function.Surjective (fun x : ℝ => x ^ l) := by
  have hp : Tendsto (fun x : ℝ => x ^ l) atTop atTop :=
    tendsto_pow_atTop h.pos.ne'
  refine (continuous_id.pow l).surjective hp ?_
  refine (tendsto_neg_atTop_atBot.comp (hp.comp tendsto_neg_atBot_atTop)).congr' ?_
  exact .of_forall fun x => show -((-x) ^ l) = x ^ l by rw [h.neg_pow, neg_neg]

namespace Blow
variable {G : Vec → ℝ} (hG : IsGraph G)
include hG

theorem IsGraph.analytic [QALaws] : AnalyticAt ℝ (fun u => G (u, 0)) 0 := by
  simpa only [zero_pow (by decide : 2 ≠ 0), neg_zero] using QA.analyticAt hG.qa

theorem IsGraph.contact [QALaws] {σ : ℝ} (h : ¬ ∀ᶠ u in 𝓝 0, gap G σ 0 u = 0) :
    ∃ l d, Contact G σ l d := by
  refine Order.of_analytic ?_ ?_ h
  · have ha : CAt ω _ _ := AnalyticAt.cAt hG.analytic
    exact (ha.add (CAt.const.mul
      (ha.pre (CAt.const.mul CAt.id) (mul_zero σ)))).contDiffAt.analyticAt
  · simp only [gap, Prod.snd_zero, Prod.fst_zero, mul_zero]
    rw [show G (0, 0) = 0 from hG.zero, mul_zero, zero_add]

theorem IsGraph.lt_base :
    ∀ᶠ p in 𝓝 0, p.2 < 0 → G p < G (p.1, 0) := by
  have h := hG.smooth.contDiffAt
  have hpos : 0 < divLast G (0, 0) := by rw [divLast_zero]; exact hG.derivative.symm ▸ zero_lt_one
  filter_upwards [(ContDiffAt.divLast (m := ∞) h (by decide)).continuousAt.eventually (lt_mem_nhds hpos),
    (ContDiffAt.eventually_smul_divLast h) (by decide)] with p hp e hlt
  exact sub_neg.mp (e.symm.trans_lt (mul_neg_of_neg_of_pos hlt hp))

end Blow
end Loss.Gate
end OAI.MathematicalPhysics.NewtonianGravity.Two

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Tangency

open Set Filter Hol Blow
open scoped Topology ContDiff Matrix.Norms.Operator

/-- Local coordinates (u,w). Reversal acts as (σu,-σw). -/
structure Axes where
  r : ℝ
  σ : ℝ
  k : ℝ

def Axes.pt (B : Axes) (q : Plane) : Plane :=
  if B.σ = 1 then (B.r + q.1, B.k * q.2) else (B.r + B.k * q.2, q.1)

theorem Axes.smooth_pt (B : Axes) : ContDiff ℝ ω B.pt := by
  unfold Axes.pt
  by_cases h : B.σ = 1
  · simp only [h, ite_true]
    cd
  · simp only [h, ite_false]
    cd

structure Frame extends Axes where
  G : Plane → ℝ
  base : Plane
  /-- Phases and smooth transport -/
  data : Plane → Plane × Mat
  /-- Asymptotic transports on each leg (arguments: root, u) -/
  past : Plane → Mat
  future : Plane → Mat
  /-- Gauge matrices (argument: binding) -/
  gPast : ℝ → Mat
  gFuture : ℝ → Mat

namespace Frame
variable (B : Frame)

/-- The incoming and outgoing bindings agree with z. -/
def Match (z q : Plane) : Prop :=
  -B.σ * q.2 = B.G (B.σ * q.1, z.1) ∧ q.2 = B.G (q.1, z.2)

def Good (q : Plane) : Prop :=
  -B.σ * q.2 < B.G (B.σ * q.1, 0) ∧ q.2 < B.G (q.1, 0)

def wave (z q : Plane) : Mat :=
  B.future (√(-z.2), q.1) * B.past (√(-z.1), q.1)

/-- Atlas data and gauges at a matched hyperbolic point -/
structure Relation (A : Atlas) (h : ℝ) (z q : Plane) : Prop where
  vert : A.vert h (B.pt q) = z + B.base
  tran : A.tran h (B.pt q) = B.wave z q
  gauge : (B.data q).2 = B.gFuture z.2 * B.wave z q * B.gPast z.1
  past : Special (B.gPast z.1)
  future : Special (B.gFuture z.2)
  cdPast : ContDiffAt ℝ ∞ B.gPast z.1
  cdFuture : ContDiffAt ℝ ∞ B.gFuture z.2

end Frame

/-- Local hypotheses. `safe` is to consist of good hyperbolic symmetric gates. -/
structure AtFrame (A : Atlas) (h : ℝ) (P : Dock) (safe : Set ℝ) (B : Frame) : Prop where
  sign : B.σ = 1 ∨ B.σ = -1
  factor : B.k ≠ 0
  graph : IsGraph B.G
  isolated : ¬ ∀ᶠ u in 𝓝 0, gap B.G B.σ 0 u = 0
  dom : ∀ᶠ q in 𝓝 0, B.Good q → (h, B.pt q) ∈ A.dom
  axis : ∀ᶠ q in 𝓝 0, (B.pt q).2 = 0 → ((B.pt q).1 ∈ safe ↔ B.Good q)
  smooth : CAt ∞ B.data 0
  valid : ∀ᶠ p in 𝓝 (0 : Plane × Plane), ∀ L : Plane → Plane, L p.1 = p.2 → CAt ∞ L p.1 →
    (∀ᶠ x in 𝓝 p.1, B.Match x (L x)) → P.valid (B.data ∘ L) p.1
  past : QA 3 B.past 0
  future : QA 3 B.future 0
  relation : ∀ᶠ p in 𝓝 (0 : Plane × Plane), B.Match p.1 p.2 → p.1.1 < 0 → p.1.2 < 0 →
    B.Relation A h p.1 p.2

/-- Good points on the indicated side locally all belong to one component. -/
def SamePatch (B : Frame) (A : Atlas) (h c : ℝ) (p : Plane) : Prop :=
  ∀ᶠ q in 𝓝 0, B.Good q → 0 < c * q.1 → B.pt q ∈ A.patch h p

variable {A : Atlas} {P : Dock} {h : ℝ} {safe : Set ℝ} {B : Frame} {l : ℕ} {z : Plane}

theorem AtFrame.good (H : AtFrame A h P safe B) :
    ∀ᶠ p in 𝓝 (0 : Plane × Plane), B.Match p.1 p.2 → p.1.1 < 0 → p.1.2 < 0 → B.Good p.2 := by
  have h₁ : Tendsto (fun p : Plane × Plane => (B.σ * p.2.1, p.1.1)) (𝓝 0) (𝓝 0) :=
    (CAt.arrive (n := ∞) (by cd) (Prod.ext (mul_zero _) rfl))
  have h₂ : Tendsto (fun p : Plane × Plane => (p.2.1, p.1.2)) (𝓝 0) (𝓝 0) :=
    (CAt.arrive (n := ∞) (by cd) rfl)
  filter_upwards [h₁.eventually H.graph.lt_base, h₂.eventually H.graph.lt_base]
    with p h₁ h₂ em hx hy
  exact ⟨em.1.trans_lt (h₁ hx), em.2.trans_lt (h₂ hy)⟩

abbrev Tu := ℝ × Plane

private def label (l : ℕ) (p : Tu) : Plane :=
  p.1 ^ l • p.2

private structure Branch (B : Frame) (l : ℕ) (z : Plane) (q : Tu → Plane) : Prop where
  pos : 0 < l
  center : q (0, z) = 0
  smooth : CAt ∞ q (0, z)
  eqn : ∀ᶠ p in 𝓝 (0, z), B.Match (label l p) (q p)

variable {q : Tu → Plane}

private theorem right {C : Tu → Prop}
    (e : ∀ᶠ p in 𝓝 ((0 : ℝ), z), 0 < p.1 → C p) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z, C p := by
  rw [nhds_prod_eq] at e
  exact ((e.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl)).and
    (tendsto_fst.eventually eventually_mem_nhdsWithin)).mono fun _ h => h.1 h.2

private theorem label_zero (hl : 0 < l) : label l (0, z) = 0 := by
  rw [label]; simp only [zero_pow hl.ne', zero_smul]

private theorem label_cont : Continuous (label l) :=
  (continuous_fst.pow _).smul continuous_snd

private theorem Branch.arrive (b : Branch B l z q) :
    Tendsto (fun p => (label l p, q p)) (𝓝 (0, z)) (𝓝 0) :=
  (show Tendsto (label l) (𝓝 (0, z)) (𝓝 0) from by
    rw [← label_zero (z := z) b.pos]; exact label_cont.continuousAt).prodMk_nhds
      (b.smooth.arrive b.center)

private theorem Branch.scaled (b : Branch B l z q) (H : AtFrame A h P safe B) :
    Scaled P l (fun t y => B.data (q (t, y))) z := by
  refine ⟨H.smooth.pre b.smooth b.center, right ?_⟩
  filter_upwards [b.arrive.eventually H.valid, b.smooth.eventually, b.eqn.eventually_nhds]
    with ⟨t, y⟩ hv hc he (ht : 0 < t)
  let L (x : Plane) := (t, (t ^ l)⁻¹ • x)
  have ht' := pow_ne_zero l ht.ne'
  have hl : L (label l (t, y)) = (t, y) := Prod.ext rfl (inv_smul_smul₀ ht' _)
  have hl' : CAt ∞ L (label l (t, y)) := by unfold L; cd
  refine hv (fun x => q (L x)) (congrArg q hl) (hc.pre hl' hl) ?_
  filter_upwards [(hl'.arrive hl).eventually he] with x e
  rwa [show label l (L x) = x from smul_inv_smul₀ ht' _] at e

private theorem Branch.represent (b : Branch B l z q) (H : AtFrame A h P safe B)
    {c : ℝ} {p : Plane} (hp : SamePatch B A h c p) :
    ∀ᶠ t in 𝓝 (0, z),
      (label l t).1 < 0 → (label l t).2 < 0 → 0 < c * (q t).1 →
      let W := fun y => B.wave (label l (t.1, y)) (q (t.1, y))
      GaugeAt (fun y => (B.data (q (t.1, y))).2) W t.2 ∧
      ∃ p' ∈ A.patch h p, Represents A h p' W t.2 := by
  have er := b.arrive.eventually H.relation
  have eg := b.arrive.eventually H.good
  have eq := (b.smooth.arrive b.center).eventually (H.dom.and hp)
  filter_upwards [er.eventually_nhds, eg, eq, b.eqn.eventually_nhds, b.smooth.ev] with
    ⟨t, y⟩ hr hg he hem hc hx hy hu
  have good := hg hem.self_of_nhds hx hy
  have rel := hr.self_of_nhds hem.self_of_nhds hx hy
  have ha : Tendsto (fun y' => (t, y')) (𝓝 y) (𝓝 (t, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have rels : ∀ᶠ y' in 𝓝 y, B.Relation A h (label l (t, y')) (q (t, y')) := by
    refine ha.eventually (show ∀ᶠ t in 𝓝 (t, y), B.Relation A h (label l t) (q t) from ?_)
    filter_upwards [hr, hem, label_cont.fst.continuousAt.eventually (gt_mem_nhds hx),
      label_cont.snd.continuousAt.eventually (gt_mem_nhds hy)] with _ e e' hx hy
    exact e e' hx hy
  constructor
  · refine ⟨(fun a => B.gPast (t ^ l * a)), (fun a => B.gFuture (t ^ l * a)), ?_, ?_, ?_⟩
    · cd [rel.cdPast]
      rfl
    · cd [rel.cdFuture]
      rfl
    · exact rels.mono fun _ r => ⟨r.past, r.future, r.gauge⟩
  · refine ⟨_, he.2 good hu, he.1 good, (fun y' => B.pt (q (t, y'))),
      t ^ l, B.base, left_ne_zero_of_mul (show _ * y.1 ≠ 0 from hx.ne), rfl, ?_, ?_⟩
    · cd [hc, B.smooth_pt]
    · exact rels.mono fun _ r => ⟨r.vert, r.tran.symm⟩

variable [QALaws]

private theorem wave_qa (H : AtFrame A h P safe B) {c : ℝ} {Q : Tu → Plane}
    (hl : 0 < l) (hu : QA (3 * l) (fun s => (Q s).1) z) (hu0 : (Q (0, z)).1 = 0)
    (hx : c ^ l * z.1 < 0) (hy : c ^ l * z.2 < 0) :
    QA (3 * l) (fun s => B.wave (label l (c * s.1 ^ 2, s.2)) (Q s)) z := by
  have hm := QA.index hu
  have hf := root_qa (hu0.symm ▸ H.future) hl hu
    (of_cd_qa hm contDiffAt_snd.snd) hy
  have hp := root_qa (hu0.symm ▸ H.past) hl hu
    (of_cd_qa hm contDiffAt_snd.fst) hx
  refine QA.congr (post_qa (g := fun p => p.1 * p.2) (QA.prodMk hf hp) (by cd)) ?_
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [(continuous_snd.fst.const_mul (c ^ l)).continuousAt.eventually (gt_mem_nhds hx),
    (continuous_snd.snd.const_mul (c ^ l)).continuousAt.eventually (gt_mem_nhds hy)] with
    ⟨s, y⟩ hx hy (hs : 0 ≤ s)
  have er (a : ℝ) (ha : c ^ l * a < 0) :
      root l c s a = √(-((c * s ^ 2) ^ l * a)) := by
    rw [← neg_sq_root c s a ha, neg_neg, Real.sqrt_sq]
    exact mul_nonneg (pow_nonneg hs _) (Real.sqrt_nonneg _)
  rw [er _ hx, er _ hy]; rfl

private theorem Branch.bridge (b : Branch B l z q) (H : AtFrame A h P safe B)
    {c : ℝ} {p : Plane} (hc : c ≠ 0) (hp : SamePatch B A h c p)
    (hx : c ^ l * z.1 < 0) (hy : c ^ l * z.2 < 0)
    (hu : QA (3 * l) (fun s => (q (c * s.1 ^ 2, s.2)).1) z)
    (hsign : ∀ᶠ t in 𝓝 (0, z), 0 < c * t.1 → 0 < c * (q t).1) :
    BridgeSide A h p (fun s y => (B.data (q (c * s ^ 2, y))).2) z := by
  have er : c * 0 ^ 2 = 0 := by simp
  refine ⟨(fun s y => B.wave (label l (c * s ^ 2, y)) (q (c * s ^ 2, y))), ?_, right ?_⟩
  · refine ⟨_, wave_qa (Q := fun s => q (c * s.1 ^ 2, s.2)) H b.pos hu ?_ hx hy⟩
    simp only [er, b.center, Prod.fst_zero]
  · filter_upwards [((ram_cAt c z).arrive (y := (0, z)) (Prod.ext er rfl)).eventually
        ((b.represent H hp).and hsign),
      (continuous_snd.fst.const_mul (c ^ l)).continuousAt.eventually (gt_mem_nhds hx),
      (continuous_snd.snd.const_mul (c ^ l)).continuousAt.eventually (gt_mem_nhds hy)] with
      ⟨s, y⟩ e hx hy (hs : 0 < s)
    have neg (a : ℝ) (ha : c ^ l * a < 0) : (c * s ^ 2) ^ l * a < 0 := by
      rw [mul_comm, mul_pow, ← mul_assoc, mul_comm a]
      exact mul_neg_of_neg_of_pos ha (pow_pos (pow_pos hs _) _)
    apply e.1 (neg y.1 hx) (neg y.2 hy)
    apply e.2
    change 0 < c * (c * s ^ 2)
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hc) (pow_pos hs _)

variable {d : ℝ → ℝ}

/-- Resolve at a given nonzero root v. If v is positive then at either hyperbolic
side, the base coordinate u in the construction will have sign c (away from the vertex). -/
theorem AtFrame.resolve (H : AtFrame A h P safe B) (hc : Contact B.G B.σ l d)
    {v : ℝ} (hv : v ≠ 0) (he : v ^ l * d 0 + (z.2 + B.σ * z.1) = 0) :
    ∃ F, Scaled P l F z ∧ (0 < v →
      ∀ {c : ℝ} {p : Plane}, c ≠ 0 → SamePatch B A h c p →
        c ^ l * z.1 < 0 → c ^ l * z.2 < 0 →
        BridgeSide A h p (fun s y => (F (c * s ^ 2) y).2) z) := by
  obtain ⟨f, rfl, hf, hgap, hqa⟩ := solve H.graph hc hv he
  let q (t : Tu) := (t.1 * f t, B.G (t.1 * f t, (label l t).2))
  have b : Branch B l z q := by
    refine ⟨hc.pos, ?_, ?_, hgap.mono fun t e => ⟨?_, rfl⟩⟩
    · simp only [q, zero_mul, label_zero hc.pos, Prod.snd_zero]
      exact Prod.ext rfl H.graph.zero
    · have : CAt ∞ (label l) (0, z) := by unfold label; cd
      unfold q
      cd [H.graph.smooth, hf, this]
      simp only [zero_mul, label_zero hc.pos]; rfl
    · change -B.σ * B.G (t.1 * f t, _) = B.G (B.σ * (t.1 * f t), _)
      unfold gap at e
      rcases H.sign with hs | hs
      · simp only [hs, label] at e ⊢
        linear_combination -e
      · simp only [hs, label] at e ⊢
        linear_combination e
  refine ⟨_, b.scaled H, ?_⟩
  intro hv c p cn hp hx hy
  refine b.bridge H cn hp hx hy ?_ ?_
  · have hm := QA.index (hqa c hx hy)
    exact post_qa (g := fun y => y.1 * y.2) (QA.prodMk
      (of_cd_qa hm (f := fun s => c * s.1 ^ 2) (by cd)) (hqa c hx hy)) (by cd)
  · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hv)] with t ht h
    exact (mul_pos h ht).trans_eq (mul_assoc _ _ _)

private theorem cap (H : AtFrame A h P safe B) (hc : Contact B.G B.σ l d)
    (ho : Odd l) (hz : z.2 + B.σ * z.1 ≠ 0) :
    ∃ F, Scaled P l F z := by
  obtain ⟨v, hv⟩ := odd_pow_surj ho (-(z.2 + B.σ * z.1) / d 0)
  change v ^ l = _ at hv
  have e := (eq_div_iff hc.unit).mp hv
  have vn : v ≠ 0 := by
    rintro rfl
    rw [zero_pow hc.pos.ne', zero_mul] at e
    exact hz (neg_eq_zero.mp e.symm)
  obtain ⟨F, hF, -⟩ := H.resolve (z := z) hc vn (by rw [e, neg_add_cancel])
  exact ⟨F, hF⟩

variable (H : AtFrame A h P safe B) (hc : Contact B.G B.σ l d)
include H hc

/-- Terminal bridge (odd order) -/
theorem AtFrame.last (ho : Odd l) (hx : 0 < z.1) (hy : 0 < z.2)
    (hz : d 0 + (z.2 + B.σ * z.1) = 0)
    {p₀ p : Plane} (ht : Travel A h p₀ p) (hp : SamePatch B A h (-1) p) :
    PathToDock A h p₀ P := by
  obtain ⟨F, hF, hs⟩ := H.resolve (z := z) hc one_ne_zero (by rw [one_pow, one_mul, hz])
  obtain ⟨L, hL⟩ := cap H hc ho (z := (0, 1)) (by simp)
  obtain ⟨R, hR⟩ := cap H hc ho (z := (1, 0)) (by rcases H.sign with e | e <;> simp [e])
  refine ⟨_, _, _, F, L, R, ht, hx, hy, ho, ?_, hF, hL, hR⟩
  have neg := ho.pow_neg (show (-1 : ℝ) < 0 by simp)
  simpa only [neg_one_mul] using hs one_pos (by simp) hp
    (mul_neg_of_neg_of_pos neg hx) (mul_neg_of_neg_of_pos neg hy)

/-- Non-terminal bridge (even order) -/
theorem AtFrame.across (he : Even l) (hx : z.1 < 0) (hy : z.2 < 0)
    (hz : d 0 + (z.2 + B.σ * z.1) = 0) {p p' : Plane}
    (hp : SamePatch B A h (-1) p) (hp' : SamePatch B A h 1 p') :
    Travel A h p p' := by
  obtain ⟨F, hF, hs⟩ := H.resolve (z := z) hc one_ne_zero (by rw [one_pow, one_mul, hz])
  have both {c : ℝ} {p : Plane} (cn : c ≠ 0) (hp : SamePatch B A h c p) :=
    hs one_pos cn hp (mul_neg_of_pos_of_neg (he.pow_pos cn) hx)
      (mul_neg_of_pos_of_neg (he.pow_pos cn) hy)
  refine Travel.across (M := fun t y => (F t y).2) (z := z) ?_ ?_ ?_
  · exact hF.1.mono fun _ h => h.snd
  · simpa only [neg_one_mul] using both (by simp) hp
  · simpa only [one_mul] using both one_ne_zero hp'

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Tangency

/-!
# Symmetric path through the tangencies

Travel up in the set of safe (hyperbolic) symmetric gates. At an obstruction
to further travel, we have by hypothesis local frame data of an isolated
double-parabolic symmetric tangency. The order of contact controls which
sides are hyperbolic. The resolution above lets us travel on or,
at an odd-order tangency, finish.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Tangency

open Set Filter Hol Blow
open scoped Topology ContDiff

variable {A : Atlas} {P : Dock} {h : ℝ} {safe : Set ℝ} {B : Frame} {p q : Plane}

private theorem patch_eq (e : q ∈ A.patch h p) : A.patch h p = A.patch h q :=
  connectedComponentIn_eq e

private theorem patch_nhds (H : IsOpen A.dom) (e : (h, p) ∈ A.dom) :
    A.patch h p ∈ 𝓝 p :=
  (H.preimage (continuous_const.prodMk continuous_id)).connectedComponentIn.mem_nhds
    (mem_connectedComponentIn e)

private theorem patch_range {f : ℝ → Plane} (hf : Continuous f)
    {s : Set ℝ} (hs : Convex ℝ s) (hd : ∀ u ∈ s, (h, f u) ∈ A.dom)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) :
    f v ∈ A.patch h (f u) :=
  (hs.isPreconnected.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hu) (by rintro _ ⟨x, hx, rfl⟩; exact hd x hx) (mem_image_of_mem _ hv)

private theorem slope (c : ℝ) : IsLinearMap ℝ (fun u : ℝ => c * u) :=
  ⟨mul_add c, fun _ _ => mul_left_comm ..⟩

private theorem good_convex (u : ℝ) : Convex ℝ {w | B.Good (u, w)} :=
  (convex_halfSpace_lt (slope (-B.σ)) (B.G (B.σ * u, 0))).inter (convex_Iio (B.G (u, 0)))

section
variable (H : AtFrame A h P safe B)
include H

/-- Vertically connect q to the anchor height w if both good. -/
private theorem vertical :
    ∀ᶠ w in 𝓝 0, ∀ᶠ q in 𝓝 0, B.Good q → B.Good (q.1, w) →
      B.pt q ∈ A.patch h (B.pt (q.1, w)) := by
  have e := H.dom
  rw [show (0 : Plane) = (0, 0) from rfl, nhds_prod_eq] at e
  obtain ⟨a, ha, b, hb, hd⟩ := eventually_prod_iff.mp e
  obtain ⟨i, j, ho, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
  have him := Ioo_mem_nhds ho.1 ho.2
  filter_upwards [him] with w hw
  filter_upwards [continuousAt_fst.eventually ha, continuousAt_snd him]
    with ⟨u, v⟩ hu hv gv gw
  exact patch_range (B.smooth_pt.continuous.comp (continuous_const.prodMk continuous_id))
    ((convex_Ioo i j).inter (good_convex u)) (fun _ h => hd hu (hsub h.1) h.2)
    ⟨hw, gw⟩ ⟨hv, gv⟩

private theorem horizontal {c : ℝ}
    (eg : ∀ᶠ u in 𝓝 0, 0 < c * u → B.Good (u, 0)) :
    ∀ᶠ u in 𝓝 0, 0 < c * u → SamePatch B A h c (B.pt (u, 0)) := by
  have ed := (continuousAt_id.prodMk_nhds continuousAt_const).eventually H.dom
  obtain ⟨i, j, ho, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eg.and ed)
  have him := Ioo_mem_nhds ho.1 ho.2
  filter_upwards [him] with u hu hc
  filter_upwards [(vertical H).self_of_nhds, continuousAt_fst him]
    with ⟨v, w⟩ e hv g gv
  have sub (x : ℝ) (hx : x ∈ Ioo i j ∩ {x | 0 < c * x}) :=
    (hsub hx.1).2 ((hsub hx.1).1 hx.2)
  have hp : B.pt (v, 0) ∈ A.patch h (B.pt (u, 0)) :=
    patch_range (B.smooth_pt.continuous.comp (continuous_id.prodMk continuous_const))
      ((convex_Ioo i j).inter (convex_halfSpace_gt (slope c) 0)) sub ⟨hu, hc⟩ ⟨hv, gv⟩
  rw [patch_eq hp]
  exact e g ((hsub hv).1 gv)

/-- Anchor on vertical axis. -/
private theorem vertical_patch (ho : IsOpen A.dom) :
    ∀ᶠ w in 𝓝 0, B.Good (0, w) → SamePatch B A h (-1) (B.pt (0, w)) := by
  filter_upwards [vertical H, (continuousAt_const.prodMk_nhds continuousAt_id).eventually H.dom]
    with w e d gw
  have hf : Tendsto (fun q : Plane => B.pt (q.1, w)) (𝓝 0) (𝓝 (B.pt (0, w))) :=
    (B.smooth_pt.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
  have hg : ∀ᶠ q in 𝓝 (0 : Plane), B.Good (q.1, w) := by
    have hc := H.graph.smooth.continuousAt
    have ht : Tendsto (fun q : Plane => (B.σ * q.1, (0 : ℝ))) (𝓝 0) (𝓝 0) := by
      simpa only [Prod.fst_zero, mul_zero] using!
        ((continuousAt_fst (p := (0 : Plane))).tendsto.const_mul B.σ).prodMk_nhds
          (tendsto_const_nhds (x := (0 : ℝ)))
    simp only [Frame.Good, mul_zero] at gw
    have ht' : Tendsto (fun q : Plane => (q.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      continuousAt_fst.prodMk_nhds continuousAt_const
    exact (ht.eventually (hc.eventually (lt_mem_nhds gw.1))).and
      (ht'.eventually
        (hc.eventually (lt_mem_nhds gw.2)))
  filter_upwards [e, hg, hf (patch_nhds ho (d gw))] with q e g hp gq _
  rw [patch_eq (show B.pt (q.1, w) ∈ A.patch h (B.pt (0, w)) from hp)]
  exact e gq g

variable [QALaws]
  (left : ∃ᶠ u in 𝓝[<] 0, B.r + u ∈ safe ∧ Travel A h p (B.r + u, 0))
include left

private theorem vertical_last (ho : IsOpen A.dom) (hs : B.σ = -1) :
    PathToDock A h p P := by
  obtain ⟨l, d, hc⟩ := H.graph.contact H.isolated
  have odd := Order.odd_of_odd hc (by
    intro u; simp only [gap, hs, neg_mul, one_mul, neg_neg, Prod.fst_zero, Prod.snd_zero]; ring)
  have ht : Tendsto (fun u => u / B.k) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_div, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const B.k
  obtain ⟨u, ⟨hu, he⟩, hp, ha⟩ := ((left.filter_mono nhdsWithin_le_nhds).and_eventually
    ((ht.eventually (vertical_patch H ho)).and
      ((tendsto_const_nhds.prodMk_nhds ht).eventually H.axis))).exists
  have eq : B.pt (0, u / B.k) = (B.r + u, 0) := by
    norm_num [Axes.pt, hs, mul_div_cancel₀ _ H.factor]
  rw [eq] at hp ha
  refine H.last hc (z := (|d 0| + d 0 + 1, |d 0| + 1)) odd ?_ ?_ ?_ he
    (hp ((ha rfl).mp hu))
  · dsimp; linarith only [neg_le_abs (d 0)]
  · exact add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  · rw [hs]; dsimp; ring

private theorem at_sup (ho : IsOpen A.dom)
    (upper : ∀ r ∈ safe, Travel A h p (r, 0) → r ≤ B.r) :
    PathToDock A h p P := by
  obtain hs | hs := H.sign
  case inr => exact vertical_last H left ho hs
  have pt (u) : B.pt (u, 0) = (B.r + u, 0) := by simp [Axes.pt, hs]
  have gap_pos (u) : 0 < gap B.G B.σ 0 u ↔ B.Good (u, 0) := by
    simp only [gap, Frame.Good, hs, Prod.snd_zero, Prod.fst_zero, one_mul, mul_zero, and_self]
    constructor <;> intro <;> linarith
  have axis : ∀ᶠ u in 𝓝 0, (B.r + u ∈ safe ↔ B.Good (u, 0)) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually H.axis).mono fun u hu => by
      simp only [id_eq, pt] at hu
      exact hu trivial
  obtain ⟨l, d, hc⟩ := H.graph.contact H.isolated
  obtain ⟨el, cases⟩ := Order.left hc
    ((left.and_eventually (axis.filter_mono nhdsWithin_le_nhds)).mono
      fun u hu => (gap_pos u).mpr (hu.2.mp hu.1.1))
  have ep := horizontal H (c := -1)
    ((eventually_nhdsWithin_iff.mp el).mono fun u hu h =>
      (gap_pos u).mp (hu (show u < 0 by simpa using h)))
  obtain ⟨u, ⟨⟨-, ht⟩, (hu : u < 0)⟩, hp⟩ :=
    ((frequently_nhdsWithin_iff.mp left).and_eventually ep).exists
  specialize hp (by simpa using hu)
  rw [pt] at hp
  let z : Plane := (-d 0 / 2, -d 0 / 2)
  have hz : d 0 + (z.2 + B.σ * z.1) = 0 := by rw [hs]; dsimp [z]; ring
  rcases cases with ⟨he, hd, er⟩ | ⟨odd, hd⟩
  · have eg := er.mono fun v => (gap_pos v).mp
    have ep := horizontal H (c := 1)
      ((eventually_nhdsWithin_iff.mp eg).mono fun v hv h =>
        hv (show 0 < v by simpa using h))
    obtain ⟨v, ⟨hg, (hv : 0 < v)⟩, hp', ha⟩ :=
      ((frequently_nhdsWithin_iff.mp eg.frequently).and_eventually (ep.and axis)).exists
    specialize hp' (by simpa using hv)
    rw [pt] at hp'
    have hn : z.1 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hd) two_pos
    have hac := H.across hc he hn hn hz hp hp'
    exact False.elim ((lt_add_of_pos_right B.r hv).not_ge
      (upper _ (ha.mpr hg) (ht.trans hac)))
  · have hn : 0 < z.1 := div_pos (neg_pos.mpr hd) two_pos
    exact H.last hc odd hn hn hz ht hp

end

/-- Given local frame data at rightward interruptions on the symmetry axis,
get finite travel from a safe seed and a bridge to the dock. Indeed, take
the supremum of reachable safe coordinates: we'd be able to travel further
across it (in the even-order case), or make the terminal bridge there (in
the odd-order case). -/
theorem path_to_dock [QALaws] (ho : IsOpen A.dom)
    (hs : IsOpen safe) (hb : BddAbove safe) (hd : ∀ r ∈ safe, (h, r, 0) ∈ A.dom)
    {r₀ : ℝ} (hl : ∀ r, r₀ ≤ r → r ∈ closure safe → r ∉ safe → ∃ B, AtFrame A h P safe B ∧ B.r = r)
    (h₀ : r₀ ∈ safe) :
    PathToDock A h (r₀, 0) P := by
  let s := {r ∈ safe | Travel A h (r₀, 0) (r, 0)}
  let r := sSup s
  have sub : s ⊆ safe := fun _ hx => hx.1
  have hn : s.Nonempty := ⟨r₀, h₀, .patch (mem_connectedComponentIn (hd _ h₀))⟩
  have hub : IsLUB s r := isLUB_csSup hn (hb.mono sub)
  have hf := mem_closure_iff_frequently.mp (hub.mem_closure hn)
  have nr : r ∉ safe := by
    intro e
    have eg : ∀ᶠ x in 𝓝 r, x ∈ safe ∧ (x, 0) ∈ A.patch h (r, 0) :=
      (hs.eventually_mem e).and
        ((tendsto_id.prodMk_nhds tendsto_const_nhds) (patch_nhds ho (hd _ e)))
    obtain ⟨x, ⟨-, ht⟩, -, hx⟩ := (hf.and_eventually eg).exists
    rw [patch_eq hx] at eg
    obtain ⟨y, (hy : r < y), he, hp⟩ :=
      ((eventually_mem_nhdsWithin (a := r) (s := Ioi r)).and
        (eg.filter_mono nhdsWithin_le_nhds)).exists
    exact hy.not_ge (hub.1 ⟨he, ht.trans (.patch hp)⟩)
  have lb : r₀ ≤ r := hub.1 ⟨h₀, .patch (mem_connectedComponentIn (hd _ h₀))⟩
  obtain ⟨B, H, eB⟩ := hl _ lb (closure_mono sub (hub.mem_closure hn)) nr
  refine at_sup H ?_ ho ?_
  · rw [frequently_nhdsWithin_iff, eB]
    intro e
    have ht : Tendsto (fun x => x - r) (𝓝 r) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 r)).sub_const r
    obtain ⟨x, hx, hnx⟩ := (hf.and_eventually (ht.eventually e)).exists
    simp only [add_sub_cancel] at hnx
    have lt : x < r := lt_of_le_of_ne (hub.1 hx) (fun e => nr (e ▸ hx.1))
    exact hnx ⟨hx, sub_neg.mpr lt⟩
  · rw [eB]
    exact fun x hx ht => hub.1 ⟨hx, ht⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Tangency
