module

public import OAI.NumberTheory.Langlands.BlochKato.Shade
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Power
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Vent
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Tame

/-!
# Error budgets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open _root_.MeasureTheory _root_.Filter

variable {Ω : Type} [MeasurableSpace Ω]

/-- An a.e. upper bound with a positive integrable budget. -/
def Budget (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop :=
  ∃ g : Ω → ℝ, (∀ z, 0 ≤ g z) ∧ Integrable g μ ∧ (∫ z, g z ∂μ) ≤ c ∧ f ≤ᵐ[μ] g

namespace Budget

variable {μ : Measure Ω} {f g : Ω → ℝ} {c d : ℝ}

theorem zero : Budget μ (fun _ => 0) 0 :=
  ⟨_, fun _ => le_rfl, integrable_zero _ _ _, (integral_zero ..).le, Eventually.of_forall fun _ => le_rfl⟩

theorem const [IsFiniteMeasure μ] (h : 0 ≤ c) : Budget μ (fun _ => c) (μ.real Set.univ * c) :=
  ⟨_, fun _ => h, integrable_const _, by rw [integral_const]; exact le_rfl, Eventually.of_forall fun _ => le_rfl⟩

theorem enlarge (hf : Budget μ f c) (e : c ≤ d) : Budget μ f d :=
  let ⟨g, p, i, h, l⟩ := hf; ⟨g, p, i, h.trans e, l⟩

theorem below (hf : Budget μ f c) (e : g ≤ᵐ[μ] f) : Budget μ g c :=
  let ⟨_, p, i, h, l⟩ := hf; ⟨_, p, i, h, e.trans l⟩

theorem integral_le (hf : Budget μ f c) (h : Integrable f μ) : (∫ z, f z ∂μ) ≤ c :=
  let ⟨_, _, i, b, l⟩ := hf; (integral_mono_ae h i l).trans b

theorem add (hf : Budget μ f c) (hg : Budget μ g d) :
    Budget μ (fun z => f z + g z) (c+d) :=
  let ⟨a, p, i, h, l⟩ := hf; let ⟨b, q, j, e, m⟩ := hg
  ⟨fun z => a z + b z, fun z => add_nonneg (p z) (q z), i.add j,
   (integral_add i j).trans_le (add_le_add h e),
   (l.and m).mono fun _ u => add_le_add u.1 u.2⟩

theorem mul (hf : Budget μ f c) (e : 0 ≤ d) :
    Budget μ (fun z => d * f z) (d*c) :=
  let ⟨a, p, i, h, l⟩ := hf
  ⟨fun z => d * a z, fun z => mul_nonneg e (p z), i.const_mul _,
   (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left h e),
   l.mono fun _ u => mul_le_mul_of_nonneg_left u e⟩

variable {ι : Type*} {w : ι → Ω → ℝ}

theorem sum (s : Finset ι) {b : ι → ℝ} (h : ∀ i, Budget μ (w i) (b i)) :
    Budget μ (fun z => ∑ i ∈ s, w i z) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem expect (p : FinLaw ι) (h : ∀ i, Budget μ (w i) c) :
    Budget μ (fun z => p.expect fun i => w i z) c := by
  rw [← p.expect_const c]
  simp only [FinLaw.expect_def]
  exact sum _ fun i => (h i).mul (p.nonneg i)

variable {s : Scale} {m n : ℤ}

theorem plus (hf : Budget μ f (s m)) (hg : Budget μ g (s n)) :
    Budget μ (fun z => f z + g z) (s (1+max m n)) :=
  (hf.add hg).enlarge ((s.cap _).add (s.cap _)).le

theorem times (hf : Budget μ f (s m)) (e : s.Cap n d) :
    Budget μ (fun z => d * f z) (s (n+m)) :=
  (hf.mul e.nonneg).enlarge (e.mul (s.cap _)).le

theorem widen (hf : Budget μ f (s m)) (n) (e : m ≤ n := by decide) : Budget μ f (s n) :=
  hf.enlarge (s.mono e)

end Budget
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## An umbral budget

Cost of ray depth at a cut.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

open _root_.MeasureTheory _root_.Filter

variable {s : Scale} {p : Nat.Primes} {r t : ℝ}

namespace FarRay

variable (w : FarRay B s p r t)
include w

theorem rpos : 0 < r := (s.pos _).trans_le w.slope.1

theorem rcap : s.Cap 1 r := ⟨w.rpos.le, w.slope.2⟩

theorem tpos : 0 < t := (s.pos _).trans_le w.depth

theorem pcap : s.Cap 1 (logPrime p) := ⟨(logPrime_pos p).le, w.size⟩

theorem mass : s.Cap 2 ((legMeasure G p).real Set.univ) := by
  have e : (legMeasure G p).real Set.univ = logPrime p ^2 := by
    rw [legMeasure, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [(logPrime_pos p).le, sq]
  rw [e]
  exact w.pcap.sq

theorem const {c n} (h : s.Cap n c) :
    Budget (legMeasure G p) (fun _ => c) (s (2+n)) :=
  (Budget.const h.nonneg).enlarge (w.mass.mul h).le

end FarRay

namespace Deck

variable {D : Deck F} (h : D.Valid) (w : FarRay B s p r t)

variable [F.Sound] [ChargeAPI] {x : F.Generic}

private theorem two_cut (hx : F.Regular x) (i) : F.Regular ((FlagChain.two x).cut i) := by
  fin_cases i
  · exact F.rr.regular_bot
  · exact hx
  · exact F.rr.regular_top

include h w
variable {M : F.Model}

private theorem two_defect (hm : M.Tame) (hx : F.Regular x) :
    Budget (legMeasure G p) (fun z => D.u^2 * D.radar.defect M (FlagChain.two x) p z)
      (D.split M x) := by
  have hc := two_cut hx
  refine ⟨_, fun z => mul_nonneg (sq_nonneg _) (D.radar.defect_nonneg ..),
    (h.defect_integrable hm _ hc w.good).const_mul _, ?_, Eventually.of_forall fun _ => le_rfl⟩
  rw [integral_const_mul]
  have e := h.defect_cost hm _ hc {p} (by simpa using w.good)
  rw [Finset.sum_singleton, Fin.sum_univ_two] at e
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans
  rw [mul_sub, mul_add]
  exact le_rfl

variable [Scope.SunAPI]

private theorem depth_bot (M : F.Model) (z) : D.radar.depth p r z ⊥ M = 0 := by
  rw [Radar.depth, Radar.shade, h.dark_bot w.good w.rpos, (h.ray_valid w.good w.rpos z).J_bot]
  have rel (y) : (D.radar.rel y).J ⊥ M = 0 := (h.rel_laws.reads y).valid.J_bot _
  have axis (i z) : (D.radar.axis i p z).J ⊥ M = 0 :=
    ((h.axis_laws i w.good).reads z).valid.J_bot _
  simp [Radar.pull, Surface.rayPull, rel, axis]

private theorem two_strain (M : F.Model) (x : F.Generic) (z)
    (m : Mesh) (mr : r ∈ m.rays) :
    D.radar.depth p r z x M ^ 2 ≤
      r * Radar.strain (FlagChain.two x) (D.radar.depthCurve m M p z) := by
  let f := D.radar.depthCurve m M p z
  have e := Curve.eval_le (f x - f ⊥) ⟨r, mr⟩
  have ev y : (f y).eval r = D.radar.depth p r z y M :=
    Curve.eval_valueEquiv_symm (M:=m) _ ⟨r, mr⟩
  rw [Curve.eval_sub, ev, ev, depth_bot h w, sub_zero] at e
  apply (sq_le_sq' (abs_le.mp e).1 (abs_le.mp e).2).trans
  rw [mul_pow, Real.sq_sqrt w.rpos.le]
  apply mul_le_mul_of_nonneg_left _ w.rpos.le
  rw [Radar.strain, Fin.sum_univ_two]
  apply le_add_of_le_of_nonneg _ (div_nonneg (sq_nonneg _) (FlagChain.mass_nonneg ..))
  change _ ≤ ‖f x - f ⊥‖^2 / (rk x - rk (⊥ : F.Generic))
  simp only [show rk (⊥ : F.Generic) = 0 by simp, sub_zero]
  rcases lt_or_ge 0 (rk x) with hp|hn
  · rw [le_div_iff₀ hp]
    exact mul_le_of_le_one_right (sq_nonneg _) ((rk_mono le_top).trans F.basic.rk_top.le)
  · have e : ⊥ = x := eq_of_le_of_rk_ge bot_le (by simpa)
    subst x; simp

theorem Valid.depth_cost (hm : M.Tame) (hm0 : F.free ≤ M) (hx : F.Regular x)
    (hs : D.split M x ≤ s (-3000)) :
    Budget (legMeasure G p) (fun z => D.u * D.radar.depth p r z x M) (s (-1400)) := by
  have sqc := ((two_defect h w hm hx).enlarge hs).times ((s.two.mul w.rcap).mul (s.cap 1500))
  apply (((w.const (s.cap (-1500))).plus sqc).widen (-1400)).below
  let m : Mesh := ⟨{r}, by simpa using w.rpos⟩
  filter_upwards [h.depth_strain hm hm0 m _ (two_cut hx) w.good] with z hz
  apply le_of_mul_le_mul_left _ (s.pos 1500)
  have ts := two_strain h w M x z m (Finset.mem_singleton_self _)
  have inv : s 1500 * s (-1500) = 1 := (s.mul ..).trans s.zero
  have := w.rpos
  generalize s 1500 = a, s (-1500) = b at inv ⊢
  linear_combination (a * D.u)^2 * ts + (a * D.u)^2 * r * hz +
    sq_nonneg (a * D.u * D.radar.depth p r z x M - 1/2) - inv

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Solar interaction via samples

By the same bounded aperture density argument as SunFlag.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  {K : ℝ} {p : FinLaw ℝ} {X : Score2 L}

theorem Samples.pairing_eq (h : Samples p K X.toScore) (Y : Score2 L) :
    pairing X Y = K * p.expect (fun i => pairing (.ind (X.ge i)) Y) := by
  simp only [pairing_comm _ Y, Score2.pairing_eq]
  exact h.pair_right Y.l2.l1

theorem Samples.mean_eq (h : Samples p K X.toScore) :
    X.mean = K * p.expect (fun i => (Score.ind (X.ge i)).mean) := by
  have e := h.pairing_eq (.ind ⊤)
  simp only [Score2.pairing_eq, Score2.toScore_ind, Score.pair_ind_top] at e
  exact e

variable [Scope.SunAPI] {R : Scope L W}

private theorem window_J (h : Samples p K X.toScore) (v : R.Valid) (w) (z : R.Win w) :
    R.J X z.val.val = K * p.expect (fun i => R.J (.ind (X.ge i)) z.val.val) := by
  have hs : Samples p K (R.view w X).toScore :=
    h.push _ ((v.vf w).ge X)
  simp only [(v.vf w).J_view, hs.pairing_eq, (v.vf w).ge, (v.vf w).ind, p.expect_const_mul]
  ring

theorem Samples.J (h : Samples p K X.toScore) (v : R.Valid) (q : R.Room) :
    R.J X q = K * p.expect (fun i => R.J (.ind (X.ge i)) q) := by
  induction q using (dense_isScalarBound (0 : R.Room)).induction with
  | isClosed =>
    simp only [FinLaw.expect_def]
    exact isClosed_eq (v.sf.lip_J_right _).continuous (continuous_const.mul
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (v.sf.lip_J_right _).continuous))
  | mem q hq =>
    obtain ⟨t, lo, hi⟩ := hq
    let w : PosReal := ⟨max (t+t) 1, zero_lt_one.trans_le (le_max_right ..)⟩
    have high : shift q t ≤ shift 0 w.val := by
      apply le_trans (shift_mono hi le_rfl)
      rw [shift_shift]
      exact shift_mono le_rfl (le_max_left ..)
    let z : R.Win w := ⟨⟨shift q t, le_shift_iff.mpr lo, high⟩⟩
    have e := window_J h v w z
    rw [show z.val.val = shift q t from rfl] at e
    simp only [v.sf.J_shift, h.mean_eq, p.expect_add, p.expect_const_mul, Score2.toScore_ind] at e
    linear_combination e

end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Torch scores

Positive finite exact scores to test in the exceptional lens arguments.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

open _root_.MeasureTheory _root_.Filter

/-- Nonnegative fresh test score in an exceptional lens. -/
structure Torch (s : Scale) (X : Score2 F.Generic) : Prop where
  fit : D.Fit X (s (-4000))
  range : X.InRange 0 (s 60)
  finite : X.FiniteStep

variable (s : Scale)

/-- Lovász readings on a torch via its survey law. -/
def wick (X : Score2 F.Generic) (f : F.Generic → ℝ) :=
  s 60 * (survey (s 60) X.toScore).expect (fun i => f (X.ge i))

def dusk (p r) (X) z := wick s X (fun x => D.u * D.radar.dark p r x z)

def shadow (p r) (M) (X) z := wick s X (fun x => D.u * D.radar.depth p r z x M)

variable {D s} {X : Score2 F.Generic}

theorem Torch.samples (hx : D.Torch s X) : Brief (s 60) X.toScore :=
  brief (s.pos _) hx.finite hx.range

theorem Torch.nn (hx : D.Torch s X) : 0 ≤ X := hx.range.1

theorem Torch.bdd (hx : D.Torch s X) : X.Bounded := hx.finite.bounded

variable [F.Sound] [VentAPI]

theorem Torch.norm (hx : D.Torch s X) : s.Cap 60 (dist X 0) :=
  ⟨dist_nonneg, bound_norm (s.nn _)
    ⟨(Score.constant_mono (neg_nonpos.mpr (s.nn _))).trans hx.range.1, hx.range.2⟩⟩

theorem Torch.reg (hx : D.Torch s X) (a) : F.Regular (X.ge a) := hx.fit.regular a

theorem Torch.act (hx : D.Torch s X) (a) : F.Actual (X.ge a) := (F.rr.regular_good (hx.reg a)).1

variable {p : Nat.Primes} {r t : ℝ} (h : D.Valid) (w : FarRay B s p r t)

include h w

theorem Valid.dusk_nn (hx : D.Torch s X) (z) : 0 ≤ D.dusk s p r X z :=
  mul_nonneg (s.nn _) (FinLaw.expect_nonneg _ fun _ _ =>
    mul_nonneg D.pos.le (h.dark_nonneg w.good w.rpos (hx.reg _) z))

variable {M : F.Model}

theorem Valid.shadow_nn (hx : D.Torch s X) (hm : M.Tame) (hm0 : F.free ≤ M) :
    ∀ᵐ z ∂legMeasure G p, 0 ≤ D.shadow s p r M X z := by
  let q := survey (s 60) X.toScore
  filter_upwards [ae_all_iff.mpr fun i : q.support =>
    h.depth_nonneg w.good w.rpos hm hm0 (hx.reg i)] with z hz
  exact mul_nonneg (s.nn _) (q.expect_nonneg fun i hi =>
    mul_nonneg D.pos.le (hz ⟨i, hi⟩))

theorem Valid.shadow_cost (hx : D.Torch s X) (hm : M.Tame) (hm0 : F.free ≤ M)
    (hs : ∀ a, D.split M (X.ge a) ≤ s (-3000)) :
    Budget (legMeasure G p) (D.shadow s p r M X) (s (-1300)) :=
  ((Budget.expect _ fun i => h.depth_cost w hm hm0 (hx.reg i) (hs i)).times (s.cap 60)).widen _

theorem Valid.dusk_cost (hx : D.Torch s X) :
    Budget (legMeasure G p) (D.dusk s p r X) (s (-1300)) := by
  have b := h.shadow_cost w hx (Model.Tame.free h.affine.toAdmFacts) le_rfl
    (fun i => (Safe.split (hx.fit.cut i)).trans ((s.two.mul (s.cap _).sq).atMost _))
  apply b.below
  filter_upwards [h.moor_free w.good w.rpos] with z hz
  have re (g : Gauge F) (v : g.Reads) x : g.J x F.free = 0 := by
    rw [Gauge.J, v.pt_free, v.valid.sf.J_zero_right]
  have rel y := re _ (h.rel_laws.reads y)
  have ax i y := re _ ((h.axis_laws i w.good).reads y)
  have depth x : D.radar.depth p r z x F.free = D.radar.dark p r x z := by
    simp [Radar.depth, Radar.shade, hz, (h.ray_valid w.good w.rpos z).sf.J_zero_right,
      Radar.pull, Surface.rayPull, rel, ax]
  simp [dusk, shadow, depth]

theorem Valid.dusk_inv (hx : D.Torch s X) {σ} (hg : D.radar.symm σ)
    {Y : Score2 F.Generic} (e : ∀ i, Y.ge i = σ.generic (X.ge i)) (z) :
    D.dusk s p r Y z = D.dusk s p r X z := by
  have sam := hx.samples.push σ.generic (Y := Y.toScore) e
  unfold dusk wick
  rw [sam.expect_survey (fun x => D.u * D.radar.dark p r x z)]
  congr 1
  apply FinLaw.expect_congr
  intro i _
  rw [e, h.dark_invariant w.good w.rpos hg (hx.reg _)]

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
