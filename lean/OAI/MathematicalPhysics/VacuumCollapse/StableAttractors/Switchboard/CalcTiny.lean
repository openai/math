module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# A little bounded/infinitesimal calculus

Shorthand for `ordinary.Dom _ 1`, `Cv _ 0` and agreement up to
infinitesimals, with dot-notation APIs. In particular for comparing
operators; e.g. `Close.ap`, `Close.apBoth` (two infinitesimally close
operators applied to bounded data; also allow infinitesimal input
change for bounded operators).

Namespace `Switchboard` since this is particularly for the control
proof (there these estimates appear in `Second.Controller.Tests`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z u : ℋ E} {b c : ℋ F} {a : ℋ ℝ}

def Bound (x : ℋ E) := ordinary.Dom x 1

def Tiny (x : ℋ E) := Cv x 0

def Close (x y : ℋ E) := Tiny (x - y)

lemma Bound.dom (h : Bound x) : ordinary.Dom x 1 := h

lemma Bound.of_cv {p : E} (h : Cv x p) : Bound x := h.dom

lemma Bound.const (p : E) : Bound p := Gauge.Dom.const p

lemma Bound.zero : Bound (0 : ℋ E) := .const _

lemma Bound.congr (h : Bound x) (he : Ev (x = y)) : Bound y := h.dom.congr he

lemma Bound.add (h : Bound x) (k : Bound y) : Bound (x + y) := h.dom.add k

lemma Bound.sub (h : Bound x) (k : Bound y) : Bound (x - y) := h.dom.sub k

lemma Bound.neg (h : Bound x) : Bound (-x) := h.dom.neg

lemma Bound.norm (h : Bound x) : Bound ‖x‖ := h.dom.norm

lemma Bound.mono (h : Bound x) (he : Ev (‖b‖ ≤ ‖x‖)) : Bound b := h.dom.mono_left he

lemma Bound.of_le (h : Bound a) (he : Ev (‖x‖ ≤ a)) : Bound x :=
  h.mono (he.mono fun h => h.trans (le_abs_self _))

lemma Bound.cv [ProperSpace E] (h : Bound x) : ∃ a, Cv x a :=
  h.dom.exists_cv

lemma Bound.post [ProperSpace E] (hx : Bound x) {f : E → F} (hf : Continuous f) :
    Bound (f x) := by
  obtain ⟨_, h⟩ := hx.cv
  exact .of_cv (h.post hf.continuousAt)

lemma Bound.of_mem {s : Set E} (hs : IsCompact s) (h : Ev (x ∈ s)) : Bound x := by
  obtain ⟨_, -, h⟩ := exists_cv_mem hs h
  exact .of_cv h

lemma Bound.bound (hx : Bound x) : ∃ M : ℝ, 0 < M ∧ Ev (‖x‖ < M) := by
  obtain ⟨a, h⟩ := hx.norm.cv
  obtain ⟨M, hm⟩ := exists_gt (max a 0)
  obtain ⟨ha, hp⟩ := max_lt_iff.mp hm
  exact ⟨M, hp, h.ev (gt_mem_nhds ha)⟩

lemma Tiny.cv (h : Tiny x) : Cv x 0 := h

lemma Tiny.bound (h : Tiny x) : Bound x := h.cv.dom

lemma Tiny.zero : Tiny (0 : ℋ E) := cv_const

lemma Tiny.congr (h : Tiny x) (he : Ev (x = y)) : Tiny y := h.cv.congr_ev he

lemma Tiny.of_eq (he : Ev (x = 0)) : Tiny x :=
  Tiny.zero.congr (he.mono fun h => h.symm)

lemma Tiny.add (h : Tiny x) (k : Tiny y) : Tiny (x + y) := by
  simpa only [zero_add] using! h.cv.add k.cv

lemma Tiny.sub (h : Tiny x) (k : Tiny y) : Tiny (x - y) := by
  simpa only [sub_zero] using! h.cv.sub k.cv

lemma Tiny.neg (h : Tiny x) : Tiny (-x) := by
  simpa only [neg_zero] using! h.cv.neg

lemma Tiny.norm (h : Tiny x) : Tiny ‖x‖ := by
  simpa only [norm_zero] using! h.cv.norm

lemma Tiny.of_le (h : Tiny a) (he : Ev (‖x‖ ≤ a)) : Tiny x :=
  (Gauge.Dom.of_le (he.mono fun h => h.trans (le_abs_self _))).cv_zero h

lemma Tiny.lt (h : Tiny x) {r : ℝ} (hr : 0 < r) : Ev (‖x‖ < r) :=
  h.norm.cv.ev (gt_mem_nhds hr)

lemma Tiny.sub_cv {a : E} (hx : Cv x a) (hy : Cv y a) : Tiny (x - y) := by
  simpa only [sub_self] using! hx.sub hy

lemma Close.diff (h : Close x y) : Tiny (x - y) := h

lemma Close.of_cv {p : E} (h : Cv x p) : Close x p :=
  Tiny.sub_cv h cv_const

lemma Close.refl : Close x x := Tiny.of_eq (Ev.all (sub_self _))

lemma Close.of_eq (he : Ev (x = y)) : Close x y :=
  Tiny.of_eq (he.mono fun h => sub_eq_zero.mpr h)

lemma Close.symm (h : Close x y) : Close y x :=
  h.diff.neg.congr (Ev.all (neg_sub _ _))

lemma Close.trans (h : Close x y) (k : Close y z) : Close x z :=
  (h.diff.add k.diff).congr (Ev.all (sub_add_sub_cancel ..))

lemma Close.bound (h : Close x y) (k : Bound y) : Bound x :=
  (h.diff.bound.add k).congr (Ev.all (sub_add_cancel ..))

lemma Close.tiny (h : Close x y) (k : Tiny y) : Tiny x :=
  (h.diff.add k).congr (Ev.all (sub_add_cancel ..))

lemma Close.add (h : Close x y) (k : Close z u) : Close (x+z) (y+u) :=
  (h.diff.add k.diff).congr (Ev.all (sub_add_sub_comm ..))

lemma Close.sub (h : Close x y) (k : Close z u) : Close (x-z) (y-u) :=
  (h.diff.sub k.diff).congr (Ev.all (sub_sub_sub_comm ..))

lemma Tiny.close (h : Tiny x) : Close x 0 :=
  h.congr (Ev.all (sub_zero _).symm)

lemma Bound.mul (h : Bound a) {b : ℋ ℝ} (k : Bound b) : Bound (a*b) :=
  (h.dom.mul k).congr_right (Ev.all (one_mul _))

lemma Bound.mul_tiny (h : Bound a) {b : ℋ ℝ} (k : Tiny b) : Tiny (a*b) :=
  ((h.dom.mul Gauge.Dom.refl).congr_right (Ev.all (one_mul _))).cv_zero k

lemma Tiny.mul (h : Tiny a) {b : ℋ ℝ} (k : Bound b) : Tiny (a*b) :=
  (k.mul_tiny h).congr (Ev.all (mul_comm ..))

section
variable [NormedSpace ℝ E]

lemma Bound.smul (h : Bound a) (k : Bound x) : Bound (a • x) :=
  (h.dom.smul k).congr_right (Ev.all (one_mul _))

lemma Bound.smul_tiny (h : Bound a) (k : Tiny x) : Tiny (a • x) :=
  (h.norm.mul_tiny k.norm).of_le (Ev.all (norm_smul_le ..))

lemma Tiny.smul (h : Tiny a) (k : Bound x) : Tiny (a • x) :=
  (h.norm.mul k.norm).of_le (Ev.all (norm_smul_le ..))

lemma Bound.smul_close (h : Bound a) (k : Close x y) : Close (a • x) (a • y) :=
  (h.smul_tiny k.diff).congr (Ev.all (smul_sub ..))

variable [NormedSpace ℝ F] {A B : ℋ (E →L[ℝ] F)}

lemma Bound.ap (h : Bound A) (k : Bound x) : Bound (A x) :=
  (h.norm.mul k.norm).of_le (Ev.all (A.le_opNorm x))

lemma Bound.apTiny (h : Bound A) (k : Tiny x) : Tiny (A x) :=
  (h.norm.mul_tiny k.norm).of_le (Ev.all (A.le_opNorm x))

lemma Tiny.ap (h : Tiny A) (k : Bound x) : Tiny (A x) :=
  (h.norm.mul k.norm).of_le (Ev.all (A.le_opNorm x))

lemma Bound.apClose (h : Bound A) (k : Close x y) : Close (A x) (A y) :=
  (h.apTiny k.diff).congr (Ev.all (map_sub A x y))

lemma Close.ap (h : Close A B) (k : Bound x) : Close (A x) (B x) :=
  h.diff.ap k

lemma Close.apBoth (h : Close A B) (k : Close x y) (h' : Bound B) (k' : Bound y) :
    Close (A x) (B y) :=
  (h.ap (k.bound k')).trans (h'.apClose k)

lemma Bound.map (h : Bound x) (L : E →L[ℝ] F) : Bound (L x) :=
  (Bound.const L).ap h

lemma Tiny.map (h : Tiny x) (L : E →L[ℝ] F) : Tiny (L x) :=
  (Bound.const L).apTiny h

lemma Close.map (h : Close x y) (L : E →L[ℝ] F) : Close (L x) (L y) :=
  (Bound.const L).apClose h

end

variable {p q : ℋ (E × F)}

lemma Bound.fst (h : Bound p) : Bound p.1 :=
  h.mono (Ev.all (le_max_left _ _))

lemma Tiny.fst (h : Tiny p) : Tiny p.1 :=
  h.norm.of_le (Ev.all (le_max_left _ _))

lemma Close.fst (h : Close p q) : Close p.1 q.1 :=
  h.diff.fst

lemma Bound.snd (h : Bound p) : Bound p.2 :=
  h.mono (Ev.all (le_max_right _ _))

lemma Tiny.snd (h : Tiny p) : Tiny p.2 :=
  h.norm.of_le (Ev.all (le_max_right _ _))

lemma Close.snd (h : Close p q) : Close p.2 q.2 :=
  h.diff.snd

lemma Bound.pair (h : Bound x) (k : Bound b) : Bound (x, b) :=
  h.dom.prodMk k

lemma Tiny.pair (h : Tiny x) (k : Tiny b) : Tiny (x, b) :=
  h.cv.prodMk_nhds k.cv

lemma Close.pair (h : Close x y) (k : Close b c) : Close (x, b) (y, c) :=
  h.diff.pair k.diff

variable {ι : Type}

lemma Bound.sum {s : Finset ι} {f : ℋ (ι → E)} (h : ∀ i ∈ s, Bound (f i)) :
    Bound (∑ i ∈ s, f i) := Gauge.Dom.sum _ h

lemma Tiny.sum {s : Finset ι} {f : ℋ (ι → E)} (h : ∀ i ∈ s, Tiny (f i)) :
    Tiny (∑ i ∈ s, f i) := by
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum s (fun i hi => (h i hi).cv)

lemma Close.sum {s : Finset ι} {f g : ℋ (ι → E)} (h : ∀ i ∈ s, Close (f i) (g i)) :
    Close (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  simp only [Close, ← Finset.sum_sub_distrib]
  exact Tiny.sum h

variable [Fintype ι] {f g : ℋ (ι → E)}

lemma Bound.at_ (h : Bound f) (i : ℋ ι) : Bound (f i) :=
  h.mono (Ev.all (norm_le_pi_norm f i))

lemma Tiny.at_ (h : Tiny f) (i : ℋ ι) : Tiny (f i) :=
  h.norm.of_le (Ev.all (norm_le_pi_norm f i))

lemma Close.at_ (h : Close f g) (i : ℋ ι) : Close (f i) (g i) := h.diff.at_ i

lemma Tiny.pi (h : ∀ i, Tiny (f i)) : Tiny f :=
  tendsto_pi_nhds.mpr h

lemma Close.pi (h : ∀ i, Close (f i) (g i)) : Close f g :=
  Tiny.pi h

lemma Bound.pi (h : ∀ i, Bound (f i)) : Bound f := Gauge.Dom.pi h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
