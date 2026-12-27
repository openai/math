module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Recipe
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Controlled window families

Support radius linear, derivatives of fixed orders exponential-linear,
in an arbitrary family size parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real Filter Topology
open scoped NNReal ContDiff

variable {I J : Type*} {u : I → ℝ} {v : J → ℝ}

def Radius (u : I → ℝ) (w : I → Window) : Prop :=
  ∃ L, Lin u L ∧ ∀ i t, 0 < w i t → |t| ≤ L i

structure Control (u : I → ℝ) (w : I → Window) : Prop where
  radius : Radius u w
  deriv (k : ℕ) : ∃ C, ExpLin u C ∧ ∀ i t, |iteratedDeriv k (w i) t| ≤ C i

/-- Smooth multipliers, controlled in the necessary range. -/
structure LocalSmooth (u : I → ℝ) (f : I → ℝ → ℝ) : Prop where
  smooth (i) : ContDiff ℝ ∞ (f i)
  deriv (k : ℕ) {t} : Lin u t → ExpLin u (fun i => iteratedDeriv k (f i) (t i))

private theorem infini (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

private theorem ef_sum {f : J → I → ℝ} (s : Finset J) (h : ∀ j, ExpLin u (f j)) :
    ExpLin u (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpLin.const u 0
  | insert j _ h' ih => simpa only [Finset.sum_insert h'] using (h j).add ih

namespace LocalSmooth

variable {f g : I → ℝ → ℝ}

lemma contDiff (h : LocalSmooth u f) (n : ℕ) (i : I) : ContDiff ℝ n (f i) :=
  (h.smooth _).of_le (infini _)

lemma congr (h : LocalSmooth u f) (e : ∀ i t, f i t = g i t) : LocalSmooth u g :=
  (show f = g by funext; apply e) ▸ h

lemma add (h : LocalSmooth u f) (h' : LocalSmooth u g) :
    LocalSmooth u (fun i t => f i t + g i t) :=
  ⟨fun i => (h.smooth i).add (h'.smooth i),
    fun k _ ht => ((h.deriv k ht).add (h'.deriv k ht)).congr fun i =>
      (iteratedDeriv_add (h.contDiff _ i).contDiffAt (h'.contDiff _ i).contDiffAt).symm⟩

lemma mul (h : LocalSmooth u f) (h' : LocalSmooth u g) :
    LocalSmooth u (fun i t => f i t * g i t) := by
  refine ⟨fun i => (h.smooth i).mul (h'.smooth i), fun k _ ht => ?_⟩
  exact (ef_sum (Finset.range (k+1)) fun j =>
    ((ExpLin.const u (k.choose j)).mul (h.deriv j ht)).mul (h'.deriv (k-j) ht)).congr fun i =>
      (iteratedDeriv_mul (h.contDiff _ i).contDiffAt (h'.contDiff _ i).contDiffAt).symm

lemma const {c} (hc : ExpLin u c) : LocalSmooth u (fun i _ => c i) := by
  refine ⟨fun _ => contDiff_const, fun k _ _ => ?_⟩
  simp only [iteratedDeriv_const]
  exact hc.ite _ (ExpLin.const ..)

lemma exp (c : ℝ) : LocalSmooth u (fun _ t => Real.exp (c * t)) := by
  refine ⟨fun _ => (contDiff_const.mul contDiff_id).exp, fun k _ ht => ?_⟩
  simp only [iteratedDeriv_exp_const_mul]
  exact (ExpLin.const ..).mul (ht.const_mul _).exp

lemma translate (h : LocalSmooth u f) {a} (ha : Lin u a) :
    LocalSmooth u (fun i t => f i (t + a i)) := by
  refine ⟨fun i => (h.smooth i).comp (contDiff_id.add contDiff_const), fun k _ ht => ?_⟩
  simp only [iteratedDeriv_comp_add_const]
  exact h.deriv k (ht.add ha)

lemma flip (h : LocalSmooth u f) : LocalSmooth u (fun i t => f i (-t)) := by
  refine ⟨fun i => (h.smooth i).comp contDiff_id.neg, fun k _ ht => ?_⟩
  simp only [iteratedDeriv_comp_neg, smul_eq_mul]
  exact (ExpLin.const ..).mul (h.deriv k ht.neg)

lemma transition {r} (hr : ExpLin u r) (a : I → ℝ) :
    LocalSmooth u (fun i t => smoothTransition (r i * (t + a i))) := by
  refine ⟨fun _ => smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const)), fun k _ _ => ?_⟩
  obtain ⟨c,_,hc⟩ := Schedule.base_exists k
  refine ((hr.pow k).abs.mul (ExpLin.const u c)).of_le' fun i => ?_
  rw [iteratedDeriv_comp_add_const k (fun t => smoothTransition (r i * t)),
    iteratedDeriv_comp_const_mul ((smoothTransition.contDiff (n := ⊤)).of_le (infini _)), abs_mul]
  exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

lemma plateau (a b : I → ℝ) {d : I → ℝ} (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    LocalSmooth u (fun i => Window.plateau (a i) (b i) (d i)) := by
  refine ((transition hi (fun i => d i - a i)).mul
    (transition hi.neg fun i => -(b i + d i))).congr ?_
  intro i t
  rw [plateau_apply (hd i)]
  ring_nf

end LocalSmooth

variable {w w' : I → Window}

namespace Radius

lemma mono (h : Radius u w) (e : ∀ i t, 0 < w' i t → 0 < w i t) : Radius u w' := by
  obtain ⟨L,hL,b⟩ := h
  exact ⟨L,hL,fun i t ht => b _ _ (e _ _ ht)⟩

lemma mul (h : Radius u w) (w' : I → Window) : Radius u (fun i => w i * w' i) :=
  h.mono fun i t ht => pos_of_mul_pos_left ht ((w' i).nonneg t)

lemma const (u : I → ℝ) (w : Window) : Radius u (fun _ => w) := by
  obtain ⟨_,h⟩ := w.support_bound
  exact ⟨_,Lin.const .., fun _ => h⟩

lemma add (h : Radius u w) (h' : Radius u w') : Radius u (fun i => w i + w' i) := by
  obtain ⟨L,hL,b⟩ := h
  obtain ⟨M,hM,c⟩ := h'
  refine ⟨_, hL.max hM, fun i t ht => ?_⟩
  rw [add_apply] at ht
  by_cases hw : 0 < w i t
  · exact le_max_of_le_left (b i t hw)
  · exact le_max_of_le_right (c i t (by linarith))

/-- Derivative maximum attained somewhere inside the radius (or zero throughout). -/
private lemma maxDeriv {w : Window} {L : ℝ} (b : ∀ t, 0 < w t → |t| ≤ L) (k : ℕ) :
    ∃ x, |x| ≤ |L| ∧ ∀ t, |iteratedDeriv k w t| ≤ |iteratedDeriv k w x| := by
  obtain ⟨x,hx,h⟩ := (isCompact_Icc (a := -|L|) (b := |L|)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith [abs_nonneg L]))
    ((w.smooth.of_le (infini k)).continuous_iteratedDeriv' k).abs.continuousOn
  refine ⟨x, abs_le.mpr hx, fun t => ?_⟩
  rcases le_or_gt |t| |L| with ht|ht
  · exact h (abs_le.mp ht)
  · have e : (w : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with s hs
      exact (w.nonneg s).eq_or_lt.resolve_right
        (fun hp => (hs.not_ge ((b s hp).trans (le_abs_self _)))) |>.symm
    rw [e.iteratedDeriv_eq,iteratedDeriv_const]
    simp

lemma control (h : Radius u w) (h' : LocalSmooth u fun i => w i) : Control u w where
  radius := h
  deriv k := by
    obtain ⟨L,hL,b⟩ := h
    choose x hx H using fun i => maxDeriv (b i) k
    exact ⟨_,(h'.deriv k (hL.of_le hx)).abs,H⟩

end Radius

namespace Control

lemma regular (h : Control u w) : LocalSmooth u (fun i => w i) := by
  refine ⟨fun i => (w i).smooth, fun k _ _ => ?_⟩
  obtain ⟨_,hC,b⟩ := h.deriv k
  exact hC.of_le' fun _ => b _ _

lemma const (u : I → ℝ) (w : Window) : Control u (fun _ => w) where
  radius := .const ..
  deriv k := by
    obtain ⟨_,h⟩ := w.support_bound
    obtain ⟨_,_,b⟩ := Radius.maxDeriv h k
    exact ⟨_, ExpLin.const .., fun _ => b⟩

lemma zero (u : I → ℝ) : Control u (fun _ => 0) := const u 0

lemma congr (h : Control u w) (e : ∀ i, w i = w' i) : Control u w' := funext e ▸ h

lemma reindex (h : Control u w) (r : J → I) (hr : Lin v (u ∘ r)) :
    Control v (fun j => w (r j)) where
  radius := by
    obtain ⟨_,hL,b⟩ := h.radius
    exact ⟨_, hr.trans (hL.comp r), fun _ => b _⟩
  deriv k := by
    obtain ⟨_,hC,b⟩ := h.deriv k
    exact ⟨_, (hC.comp r).mono hr, fun _ => b _⟩

lemma comp (h : Control u w) (r : J → I) :
    Control (fun j => u (r j)) (fun j => w (r j)) := h.reindex r (.refl _)

lemma mono (h : Control u w) {v} (hv : Lin v u) : Control v w := h.reindex id hv

lemma ite (h : Control u w) (h' : Control u w') (p : I → Prop) [DecidablePred p] :
    Control u (fun i => if p i then w i else w' i) where
  radius := by
    obtain ⟨_,hL,b⟩ := h.radius
    obtain ⟨_,hL',b'⟩ := h'.radius
    exact ⟨_, hL.ite p hL', fun i => by dsimp only; split; exact b i; exact b' i⟩
  deriv k := by
    obtain ⟨_,hC,b⟩ := h.deriv k
    obtain ⟨_,hC',b'⟩ := h'.deriv k
    exact ⟨_, hC.ite p hC', fun i => by split; exact b i; exact b' i⟩

lemma extend (p : I → Prop) {w : Subtype p → Window}
    (h : Control (fun i => u i.val) w) :
    ∃ w', Control u w' ∧ ∀ i, w' i.val = w i := by
  classical
  cases isEmpty_or_nonempty (Subtype p)
  · exact ⟨_, zero _, isEmptyElim⟩
  let d : Subtype p := Classical.ofNonempty
  let r (i : I) : Subtype p := if h : p i then ⟨i,h⟩ else d
  refine ⟨_, h.reindex r ?_, fun i => congrArg w (by simp [r,i.property])⟩
  exact ((Lin.refl u).ite p (.const u (u d))).congr fun i => by dsimp [r]; split <;> simp_all

lemma split (p : I → Prop)
    (h : Control (fun i : Subtype p => u i) (fun i => w i))
    (h' : Control (fun i : {i // ¬ p i} => u i) (fun i => w i)) :
    Control u w := by
  classical
  obtain ⟨_,a,e⟩ := extend _ h
  obtain ⟨_,b,f⟩ := extend _ h'
  refine (a.ite b p).congr fun i => ?_
  split
  · exact e ⟨i,‹_›⟩
  · exact f ⟨i,‹_›⟩

lemma add (h : Control u w) (h' : Control u w') : Control u (fun i => w i + w' i) :=
  (h.radius.add h'.radius).control (h.regular.add h'.regular)

/-- Multiply by multiplier without its own support bound. -/
lemma times (h : Control u w) {f} (hf : LocalSmooth u f)
    (e : ∀ i t, w i t * f i t = w' i t) : Control u w' :=
  (h.radius.mono (fun i t ht => ((w i).nonneg t).lt_of_ne'
    (left_ne_zero_of_mul (by rw [e i t]; exact ht.ne')))).control
      ((h.regular.mul hf).congr e)

lemma mul (h : Control u w) (h' : Control u w') : Control u (fun i => w i * w' i) :=
  h.times h'.regular (fun _ _ => rfl)

lemma smul (h : Control u w) {c : I → ℝ≥0} (hc : ExpLin u (fun i => (c i : ℝ))) :
    Control u (fun i => c i • w i) :=
  h.times (.const hc) (fun _ _ => mul_comm ..)

lemma mul_plateau (h : Control u w) (a b : I → ℝ) {d : I → ℝ}
    (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Control u (fun i => w i * plateau (a i) (b i) (d i)) :=
  h.times (.plateau _ _ hd hi) (fun _ _ => rfl)

lemma plateau {a b d : I → ℝ} (ha : Lin u a) (hb : Lin u b) (h : Lin u d)
    (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Control u (fun i => Window.plateau (a i) (b i) (d i)) := by
  refine Radius.control ⟨_, ((ha.neg).max hb).add h, fun i t ht => ?_⟩ (.plateau _ _ hd hi)
  obtain ⟨l,r⟩ := (plateau_pos (hd _)).mp ht
  rw [abs_le]
  exact ⟨by linarith [le_max_left (-a i) (b i)], by linarith [le_max_right (-a i) (b i)]⟩

lemma shift (h : Control u w) {a} (ha : Lin u a) :
    Control u (fun i => (w i).shift (a i)) := by
  refine Radius.control ?_ (h.regular.translate ha.neg)
  obtain ⟨_,hL,b⟩ := h.radius
  exact ⟨_, hL.add ha.abs, fun i t ht => (show |t| ≤ |t-a i| + |a i| from by simpa using abs_add_le (t-a i) (a i)).trans
    (add_le_add (b i _ ht) le_rfl)⟩

lemma transpose (h : Control u w) : Control u (fun i => (w i).transpose) := by
  refine Radius.control ?_ (((LocalSmooth.exp (-1)).mul h.regular.flip).congr fun _ _ => by simp)
  obtain ⟨_,hL,b⟩ := h.radius
  refine ⟨_, hL, fun i t ht => ?_⟩
  simpa using b i (-t) (pos_of_mul_pos_right ht (exp_pos _).le)

lemma eval (h : Control u w) (t : I → ℝ) : ExpLin u (fun i => w i (t i)) := by
  obtain ⟨_,hC,b⟩ := h.deriv 0
  exact hC.of_le' fun _ => by simpa using b _ _

open MeasureTheory in
lemma mass (h : Control u w) : ExpLin u (fun i => (w i).mass) := by
  obtain ⟨L,hL,b⟩ := h.radius
  obtain ⟨C,hC,e⟩ := h.deriv 0
  refine (hC.mul (hL.abs.sub hL.abs.neg).expLin).of_le' (fun i => ?_)
  rw [← volume_real_Icc_of_le (by linarith [abs_nonneg (L i)]),
    Window.mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (-|L i|) |L i|) (by
        intro t ht
        by_contra ne
        exact ht (abs_le.mp ((b i t (((w i).nonneg t).lt_of_ne' ne)).trans (le_abs_self _)))),
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun t _ => by simpa using e i t)

end Control

/-- Multiply the leaf density by a pure exponential. -/
def mulExp (w : Window) (c : ℝ) : Window where
  toFun t := w t * exp (c * t)
  nonneg' t := mul_nonneg (w.nonneg t) (exp_pos _).le
  compact' := w.compact.mul_right
  smooth' := w.smooth.mul (contDiff_const.mul contDiff_id).exp

@[simp]
lemma mulExp_apply (w : Window) (c t : ℝ) :
    w.mulExp c t = w t * exp (c * t) := rfl

lemma Control.mulExp (h : Control u w) (c : ℝ) :
    Control u (fun i => (w i).mulExp c) :=
  h.times (.exp c) (fun _ _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window
