module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spaces for the correction argument — definitions

Cf. Mf. Use torus graph atoms. A sup over dyads in spacetime and modulation
suffices. On the cylinder just impose all the local norms at once (no period
or twist needed).

* `Atom a C k m z` is the basic atom at spacetime frequency k and modulation m
  (sizes, not logs), with frequency margin C, and `a` the inverse metric.
* `Xt a w` and `Yt a w` are torus gauges with weight w.
* `X g w` and `Y g w` are cylinder gauges; here g is the **covariant** metric.
* `H s w` is the corresponding weighted Besov gauge (L², order s,
  sup over dyads), also defined via atoms.
* Use throughout on continuous or better fields; no completed spaces.
* In X,Y we always use the **norm metric** (not the trial).
* Elementary validity, CLM and test criteria are here too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Spaces
open scoped Extensions.Matrix

open MeasureTheory Set Micro Cyl Gauge Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Weights, always used at k ≥ 1 -/

def tau (r k : ℝ) : ℝ := 1 + r * k

def tw (r j k : ℝ) : ℝ := tau r k ^ j

def wt (r N J m i k : ℝ) : ℝ := tw r (J+i) k * tw (r/N) m k

/-! ## Norm metric on patches -/

abbrev Coeff := V 4 → Mat 4 4

/-- Working annulus (recentered). Here the patch metric needs no extension. -/
def ringSet : Set (V 4) := {x | rad x ∈ Icc (1/128) (1/5)}

/-- A mask compactly supported **in the interior** of our annulus. -/
structure TestMask (η : V 4 → ℝ) : Prop extends Mask η where
  supp : tsupport η ⊆ interior ringSet

/-- Radial mask (1 on annulus, supported [1/256, 9/40]). -/
def torMask (x : V 4) : ℝ :=
  Real.smoothTransition (256 * rad x - 1) * Real.smoothTransition (9 - 40 * rad x)

/-- Blend metric to flat. First spike `g₀₀` negatively, then interpolate. -/
def blend (t : ℝ) (g : Mat 4 4) : Mat 4 4 :=
  let u := Real.smoothTransition (2*t)
  let v := Real.smoothTransition (2*(1-t)) * (1 + g 0 0 ^ 2)
  u • (g - v • Matrix.single 0 0 1) + (1-u) • eta 4

/-- Patch metric. -/
def torMet (g : Coeff) (j : ℤ) : Coeff :=
  wrapFun fun y => blend (torMask y) (recenter j g y)

def torInv (g : Coeff) (j : ℤ) : Coeff := fun y => (torMet g j y)⁻¹

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Atoms -/

/-- Negative scalar wave in divergence form with respect to coordinate volume.
Acts componentwise on any value space. -/
def wave (a : Coeff) (u : V 4 → E) (x : V 4) : E :=
  -∑ i, ∑ j, (pd i a x i j • pd j u x + a x i j • pd i (pd j u) x)

/-- Frequency band with margin C. -/
def freqSet (C k : ℝ) : Set (Λ 4) := {n | brk (freq n) ∈ Icc (k / C) (C * k)}

/-- Bandlimited. -/
structure Band (C k : ℝ) (u : V 4 → E) : Prop where
  per : TPer u
  smooth : ContDiff ℝ ∞ u
  band (ℓ : E →L[ℝ] ℝ) : Function.support (rayAnalyze ℓ u) ⊆ freqSet C k

/-- One atom. L² refers to the unit cell. -/
structure Atom (a : Coeff) (C k m : ℝ) (z : V 4 → E) : Prop where
  m1 : 1 ≤ m
  mle : m ≤ k
  band : Band C k z
  size : L2 tvol z (√(k*m))⁻¹
  waveSize : L2 tvol (wave a z) √(k*m)

/-- Scalar test pairing on the torus. -/
def test (z : V 4 → ℝ) (u : V 4 → E) : E :=
  ∫ x, z x • u x ∂tvol

/-! ## Gauges -/

structure YBall (a : Coeff) (w : ℝ → ℝ) (u : V 4 → E) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  per : TPer u
  continuous : Continuous u
  bound {k m : ℝ} {z : V 4 → ℝ} : Atom a 4 k m z → |w k| * ‖test z u‖ ≤ R

def Yt (a : Coeff) (w : ℝ → ℝ) : Gauge (V 4 → E) := ⟨YBall a w⟩

def Ht (s : ℝ) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  Yt 0 fun k => k ^ (s + 1/2) * w k

def Xt (a : Coeff) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  (Ht (1/2) w).both ((Yt a w).pullOn (ContDiff ℝ 2) (wave a))

def cyl (G : ℤ → Gauge (V 4 → E)) : Gauge (V 4 → E) :=
  ⟨fun u R => u 0 = 0 ∧ ∀ j, G j (spot j u) R⟩

def Y (g : Coeff) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  cyl fun j => Yt (torInv g j) w

def H (s : ℝ) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  cyl fun _ => Ht s w

def X (g : Coeff) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  cyl fun j => Xt (torInv g j) w

/-! ## Wave and test algebra -/

section
open SmoothBranching.Extensions

variable {a : Coeff} {u v : V 4 → E}

lemma wave_def (a : Coeff) (u : V 4 → E) (x : V 4) :
    wave a u x = -∑ i, ∑ j, (pd i a x i j • pd j u x + a x i j • pd i (pd j u) x) :=
  rfl

attribute [irreducible] wave

lemma wave_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    wave a (u + v) = wave a u + wave a v := by
  funext x
  have h (j) : pd j (u + v) = pd j u + pd j v :=
    funext fun _ => pd_add (hu.differentiable (by decide) _) (hv.differentiable (by decide) _)
  have h₂ (i j) : pd i (pd j u + pd j v) x = pd i (pd j u) x + pd i (pd j v) x :=
    pd_add ((hu.pd (m := 1) _ le_rfl).differentiable one_ne_zero _)
      ((hv.pd (m := 1) _ le_rfl).differentiable one_ne_zero _)
  rw [Pi.add_apply, wave_def, wave_def, wave_def, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, h₂, Pi.add_apply, smul_add, smul_add, add_add_add_comm]

lemma wave_smul (c : ℝ) : wave a (c • u) = c • wave a u := by
  have h (j) : pd j (c • u) = c • pd j u := funext fun _ => pd_const_smul c
  funext x
  simp only [wave_def, h, pd_const_smul, Pi.smul_apply, smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add, smul_comm _ c, smul_comm (a x i j) c]

lemma wave_zero : wave a (0 : V 4 → E) = 0 := by
  simpa only [zero_smul] using wave_smul (u := (0 : V 4 → E)) (a := a) 0

lemma zero_wave : wave 0 u = 0 := by
  funext x
  simp [wave_def, pd_zero]

lemma wave_clm (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) :
    wave a (L ∘ u) = L ∘ wave a u := by
  funext x
  have h (j) : pd j (L ∘ u) = fun y => L (pd j u y) :=
    funext fun _ => pd_clm_comp L (hu.differentiable (by decide) _)
  have h₂ (i j) : pd i (fun y => L (pd j u y)) x = L (pd i (pd j u) x) :=
    pd_clm_comp L ((hu.pd (m := 1) _ le_rfl).differentiable one_ne_zero _)
  simp only [Function.comp_apply, wave_def, h, h₂, map_neg, map_sum, map_add, map_smul]

lemma test_def (z : V 4 → ℝ) (u : V 4 → E) :
    test z u = ∫ x, z x • u x ∂tvol :=
  rfl

attribute [irreducible] test

variable {z : V 4 → ℝ}

omit [NormedSpace ℝ E] in
private lemma int_torus (hu : Continuous u) : Integrable u tvol :=
  hu.continuousOn.integrableOn_compact isCompact_Icc

lemma test_zero : test z (0 : V 4 → E) = 0 := by simp [test_def]

lemma test_add (hz : Continuous z) (hu : Continuous u) (hv : Continuous v) :
    test z (u + v) = test z u + test z v := by
  simp only [test_def, Pi.add_apply, smul_add]
  exact integral_add (int_torus (hz.smul hu)) (int_torus (hz.smul hv))

lemma test_smul (c : ℝ) : test z (c • u) = c • test z u := by
  simp only [test_def, Pi.smul_apply, ← integral_smul]
  congr 1
  exact funext fun _ => smul_comm _ _ _

lemma smul_test (c : ℝ) : test (c • z) u = c • test z u := by
  simp only [test_def, Pi.smul_apply, smul_assoc, integral_smul]

lemma test_clm [CompleteSpace E] [CompleteSpace F]
    (hz : Continuous z) (hu : Continuous u) (L : E →L[ℝ] F) :
    test z (L ∘ u) = L (test z u) := by
  simp only [test_def]
  have h : Integrable (fun x => z x • u x) tvol := int_torus (hz.smul hu)
  rw [← L.integral_comp_comm h]
  simp only [Function.comp_apply, map_smul]

lemma Atom.k1 {C k m} (h : Atom a C k m u) : 1 ≤ k := h.m1.trans h.mle

lemma Atom.continuous {C k m} (h : Atom a C k m u) : Continuous u := h.band.smooth.continuous

/-! ## Validity -/

variable {w : ℝ → ℝ} {s : ℝ}

lemma yt_valid : (Yt (E := E) a w).Valid where
  nonneg {_ _} h := h.nonneg
  mono {_ _ _} h g := ⟨h.nonneg.trans g, h.per, h.continuous, fun hz => (h.bound hz).trans g⟩
  closed {u R} h := by
    obtain ⟨_, hp, hc, _⟩ := h _ (lt_add_one R)
    exact ⟨le_of_forall_gt_imp_ge_of_dense (fun s g => (h s g).nonneg),
      hp, hc, fun hz => le_of_forall_gt_imp_ge_of_dense (fun s g => (h s g).bound hz)⟩
  zero := ⟨le_rfl, TPer.zero, continuous_const, fun _ => by rw [test_zero, norm_zero, mul_zero]⟩
  add {_ _ _ _} hu hv :=
    ⟨add_nonneg hu.nonneg hv.nonneg, hu.per.add hv.per, hu.continuous.add hv.continuous,
      fun hz => by
        rw [test_add hz.continuous hu.continuous hv.continuous]
        apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans
        rw [mul_add]
        exact add_le_add (hu.bound hz) (hv.bound hz)⟩
  smul c {_ _} hu :=
    ⟨mul_nonneg (abs_nonneg _) hu.nonneg, hu.per.const_smul c, hu.continuous.const_smul c,
      fun hz => by
        rw [test_smul, norm_smul, Real.norm_eq_abs, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hu.bound hz) (abs_nonneg _)⟩

lemma ht_valid : (Ht (E := E) s w).Valid := yt_valid

lemma xt_valid : (Xt (E := E) a w).Valid := by
  refine ht_valid.both (yt_valid.pullOn contDiff_const (fun _ _ => ContDiff.add)
    (fun c _ h => h.const_smul c) (fun _ _ => wave_add) (fun c _ _ => wave_smul c))

variable {G : ℤ → Gauge (V 4 → E)} {g : Coeff}

lemma cyl_valid (hG : ∀ j, (G j).Valid) : (cyl G).Valid where
  nonneg {_ _} h := (hG 0).nonneg (h.2 0)
  mono {_ _ _} h e := ⟨h.1, fun j => (hG j).mono (h.2 j) e⟩
  closed {_ R} h :=
    ⟨(h _ (lt_add_one R)).1, fun j => (hG j).closed fun s e => (h s e).2 j⟩
  zero := ⟨rfl, fun j => by rw [map_zero]; exact (hG j).zero⟩
  add {_ _ _ _} hu hv :=
    ⟨by rw [Pi.add_apply, hu.1, hv.1, add_zero],
     fun j => by rw [map_add]; exact (hG j).add (hu.2 j) (hv.2 j)⟩
  smul c {_ _} hu :=
    ⟨by rw [Pi.smul_apply, hu.1, smul_zero],
     fun j => by rw [map_smul]; exact (hG j).smul c (hu.2 j)⟩

lemma y_valid : (Y (E := E) g w).Valid := cyl_valid fun _ => yt_valid
lemma h_valid : (H (E := E) s w).Valid := cyl_valid fun _ => ht_valid
lemma x_valid : (X (E := E) g w).Valid := cyl_valid fun _ => xt_valid

/-! ## Functoriality in value space -/

section

variable {R : ℝ} [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)

lemma yt_clm (h : Yt a w u R) : Yt a w (L ∘ u) (‖L‖ * R) where
  nonneg := mul_nonneg (norm_nonneg _) h.nonneg
  per := h.per.map L
  continuous := L.continuous.comp h.continuous
  bound hz := by
    rw [test_clm hz.continuous h.continuous]
    apply (mul_le_mul_of_nonneg_left (L.le_opNorm _) (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.bound hz) (norm_nonneg _)

lemma ht_clm (h : Ht s w u R) : Ht s w (L ∘ u) (‖L‖ * R) := yt_clm L h

lemma xt_clm (h : Xt a w u R) : Xt a w (L ∘ u) (‖L‖ * R) := by
  refine ⟨ht_clm L h.1, L.contDiff.comp h.2.1, ?_⟩
  rw [wave_clm h.2.1]
  exact yt_clm L h.2.2

omit [CompleteSpace E] [CompleteSpace F] in
private lemma cyl_clm {G' : ℤ → Gauge (V 4 → F)}
    (hL : ∀ j v, G j v R → G' j (L ∘ v) (‖L‖ * R))
    (h : cyl G u R) : cyl G' (L ∘ u) (‖L‖ * R) := by
  refine ⟨by rw [Function.comp_apply, h.1, map_zero], fun j => ?_⟩
  have e : spot j (L ∘ u) = L ∘ spot j u := funext fun x => by
    simp [spot, look_def, wrapFun]
  rw [e]
  exact hL _ _ (h.2 j)

lemma y_clm (h : Y g w u R) : Y g w (L ∘ u) (‖L‖ * R) :=
  cyl_clm L (fun _ _ => yt_clm L) h

lemma h_clm (h : H s w u R) : H s w (L ∘ u) (‖L‖ * R) :=
  cyl_clm L (fun _ _ => ht_clm L) h

lemma x_clm (h : X g w u R) : X g w (L ∘ u) (‖L‖ * R) :=
  cyl_clm L (fun _ _ => xt_clm L) h

end

/-! ## Weight comparison -/

section

variable {w' : ℝ → ℝ} {c R : ℝ} (hc : 0 ≤ c)
  (hw : ∀ k ≥ 1, |w' k| ≤ c * |w k|)

include hc hw

lemma yt_wmono (h : Yt a w u R) : Yt a w' u (c * R) :=
  ⟨mul_nonneg hc h.nonneg, h.per, h.continuous, fun hz => by
    apply (mul_le_mul_of_nonneg_right (hw _ hz.k1) (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound hz) hc⟩

lemma ht_wmono (h : Ht s w u R) : Ht s w' u (c * R) := by
  refine yt_wmono hc ?_ h
  intro k hk
  rw [abs_mul, abs_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hw k hk) (abs_nonneg _)

lemma xt_wmono (h : Xt a w u R) : Xt a w' u (c * R) :=
  ⟨ht_wmono hc hw h.1, h.2.1, yt_wmono hc hw h.2.2⟩

lemma y_wmono (h : Y g w u R) : Y g w' u (c * R) :=
  ⟨h.1, fun j => yt_wmono hc hw (h.2 j)⟩

lemma h_wmono (h : H s w u R) : H s w' u (c * R) :=
  ⟨h.1, fun j => ht_wmono hc hw (h.2 j)⟩

lemma x_wmono (h : X g w u R) : X g w' u (c * R) :=
  ⟨h.1, fun j => xt_wmono hc hw (h.2 j)⟩

end

end

/-! ## Asymptotic test criteria and wrappers -/

variable {a g : Hy Coeff} {s : Hy ℝ} {w w' : Hy (ℝ → ℝ)}

lemma yt_ok : EvValid (Yt (E := E) a w) := .of_forall yt_valid
lemma ht_ok : EvValid (Ht (E := E) s w) := .of_forall ht_valid
lemma xt_ok : EvValid (Xt (E := E) a w) := .of_forall xt_valid
lemma y_ok : EvValid (Y (E := E) g w) := .of_forall y_valid
lemma h_ok : EvValid (H (E := E) s w) := .of_forall h_valid
lemma x_ok : EvValid (X (E := E) g w) := .of_forall x_valid

variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} {t : Hy ℝ} {u : Hy (V 4 → E)}

section

variable [hr : GRel R B]
include hr

lemma yt_iff :
    GBound R (Yt a w) u t ↔
      Ev (TPer u) ∧ Ev (Continuous u) ∧
      ∀ ⦃k m : Hy ℝ⦄ ⦃z : Hy (V 4 → ℝ)⦄, Ev (Atom a 4 k m z) →
        R (w k * ‖test z u‖) t := by
  constructor
  · rintro ⟨s, h, hs⟩
    refine ⟨h.mono fun e => e.per, h.mono fun e => e.continuous, fun k m z hz => ?_⟩
    refine GRel.pre (B.of_bound (.of_abs_le ?_)) hs
    filter_upwards [h, hz] with i h hz
    rw [abs_mul, abs_norm]
    exact (h.bound hz).trans (le_abs_self _)
  · rintro ⟨hp, hc, h⟩
    obtain ⟨C, hb, hpos, hh⟩ := GRel.uniform (R := R)
      (fun p : ℝ × ℝ × (V 4 → ℝ) => Atom a 4 p.1 p.2.1 p.2.2)
      (fun p => w p.1 * ‖test p.2.2 u‖) (fun _ => t) (fun _ hz => h hz)
    refine ⟨C * |t|, ?_, GRel.scale hb t⟩
    filter_upwards [hp, hc, hpos, hh] with i hp hc hpos hh
    refine ⟨mul_nonneg hpos.le (abs_nonneg _), hp, hc, ?_⟩
    intro k m z hz
    simpa only [abs_mul, abs_norm] using hh (k,m,z) hz

lemma xt_iff :
    GBound R (Xt a w) u t ↔
      GBound R (Ht (1/2) w) u t ∧ Ev (ContDiff ℝ 2 u) ∧
      GBound R (Yt a w) (wave a u) t := by
  constructor
  · rintro ⟨s, h, hs⟩
    exact ⟨⟨s, h.mono And.left, hs⟩, h.mono fun e => e.2.1,
      ⟨s, h.mono fun e => e.2.2, hs⟩⟩
  · rintro ⟨⟨s, hh, hs⟩, hc, ⟨r, hy, hr⟩⟩
    refine ⟨s+r, ?_, GRel.add hs hr⟩
    filter_upwards [hh, hc, hy] with i hh hc hy
    exact ⟨ht_valid.mono hh (le_add_of_nonneg_right hy.nonneg), hc,
      yt_valid.mono hy (le_add_of_nonneg_left hh.nonneg)⟩

lemma cyl_iff {G : Hy (ℤ → Gauge (V 4 → E))} (hG : Ev (∀ j, (G j).Valid)) :
    GBound R (cyl G) u t ↔
      Ev (u 0 = 0) ∧ ∀ j : Hy ℤ, GBound R (G j) (spot j u) t := by
  constructor
  · rintro ⟨s, h, hs⟩
    exact ⟨h.mono And.left, fun j => ⟨s, h.mono fun e => e.2 j, hs⟩⟩
  · rintro ⟨hz, h⟩
    obtain ⟨C, hb, _, hh⟩ := gbound_uniform (R := R) (fun _ => True) G (fun j => spot j u)
      (fun _ => t) (hG.mono fun e j _ => e j) (fun j _ => h j)
    refine ⟨C * |t|, ?_, GRel.scale hb t⟩
    filter_upwards [hz, hh] with i hz hh using ⟨hz, fun j => hh j trivial⟩

lemma y_iff :
    GBound R (Y g w) u t ↔
      Ev (u 0 = 0) ∧ ∀ j : Hy ℤ, GBound R (Yt (torInv g j) w) (spot j u) t :=
  cyl_iff (.of_forall (fun _ => yt_valid))

lemma h_iff :
    GBound R (H s w) u t ↔
      Ev (u 0 = 0) ∧ ∀ j : Hy ℤ, GBound R (Ht s w) (spot j u) t :=
  cyl_iff (.of_forall (fun _ => ht_valid))

lemma x_iff :
    GBound R (X g w) u t ↔
      Ev (u 0 = 0) ∧ ∀ j : Hy ℤ, GBound R (Xt (torInv g j) w) (spot j u) t :=
  cyl_iff (.of_forall (fun _ => xt_valid))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma weight_step {G G' : Hy (Gauge (V 4 → E))} {d : Hy ℝ}
    (h : GBound R G u t) (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k)
    (step : Ev (∀ c : ℝ, 0 ≤ c → (∀ k ≥ 1, |w' k| ≤ c * |w k|) →
      ∀ s, G u s → G' u (c*s))) :
    GBound R G' u (d*t) := by
  obtain ⟨C, hb, hpos, hh⟩ := B.uniform (fun k => 1 ≤ k) w' (fun k => d * w k) hw
  obtain ⟨s, h, hs⟩ := h
  refine ⟨C * |d| * s, ?_, GRel.mul_right (GRel.scale ((B.bound_one).mpr hb) d) hs⟩
  filter_upwards [step, hh, h, hpos] with i step hh h hpos
  exact step _ (mul_nonneg hpos.le (abs_nonneg _))
    (fun k hk => by rw [mul_assoc, ← abs_mul]; exact hh k hk) _ h

private lemma clm_step {G : Hy (Gauge (V 4 → E))} {G' : Hy (Gauge (V 4 → F))}
    (h : GBound R G u t) (L : E →L[ℝ] F)
    (step : Ev (∀ s, G u s → G' (L ∘ u) (‖L‖ * s))) :
    GBound R G' (L ∘ u) t := by
  obtain ⟨s, h, hs⟩ := h
  refine ⟨‖L‖ * s, ?_, ?_⟩
  · filter_upwards [step, h] with i step h using step _ h
  · simpa only [one_mul] using GRel.mul_right (B.of_bound (Bound.const ‖L‖)) hs

variable {d : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.ytWeight (h : GBound R (Yt a w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (Yt a w') u (d*t) :=
  weight_step h hw (.of_forall fun _ hc hw _ => yt_wmono hc hw)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.ytMono (h : GBound R (Yt a w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (Yt a w') u t := by
  simpa only [one_mul] using h.ytWeight (w' := w') (d := 1)
    (fun k hk => by simpa only [one_mul] using hw k hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.htWeight (h : GBound R (Ht s w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (Ht s w') u (d*t) :=
  weight_step h hw (.of_forall fun _ hc hw _ => ht_wmono hc hw)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.htMono (h : GBound R (Ht s w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (Ht s w') u t := by
  simpa only [one_mul] using h.htWeight (w' := w') (d := 1)
    (fun k hk => by simpa only [one_mul] using hw k hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xtWeight (h : GBound R (Xt a w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (Xt a w') u (d*t) :=
  weight_step h hw (.of_forall fun _ hc hw _ => xt_wmono hc hw)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xtMono (h : GBound R (Xt a w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (Xt a w') u t := by
  simpa only [one_mul] using h.xtWeight (w' := w') (d := 1)
    (fun k hk => by simpa only [one_mul] using hw k hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.yWeight (h : GBound R (Y g w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (Y g w') u (d*t) :=
  weight_step h hw (.of_forall fun _ hc hw _ => y_wmono hc hw)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.yMono (h : GBound R (Y g w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (Y g w') u t := by
  simpa only [one_mul] using h.yWeight (w' := w') (d := 1)
    (fun k hk => by simpa only [one_mul] using hw k hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hWeight (h : GBound R (H s w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (H s w') u (d*t) :=
  weight_step h hw (.of_forall fun _ hc hw _ => h_wmono hc hw)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hMono (h : GBound R (H s w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (H s w') u t := by
  simpa only [one_mul] using h.hWeight (w' := w') (d := 1)
    (fun k hk => by simpa only [one_mul] using hw k hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xWeight (h : GBound R (X g w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (X g w') u (d*t) :=
  weight_step h hw (.of_forall fun _ hc hw _ => x_wmono hc hw)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xMono (h : GBound R (X g w) u t)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (X g w') u t := by
  simpa only [one_mul] using h.xWeight (w' := w') (d := 1)
    (fun k hk => by simpa only [one_mul] using hw k hk)

variable [CompleteSpace E] [CompleteSpace F]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.ytClm (h : GBound R (Yt a w) u t) (L : E →L[ℝ] F) :
    GBound R (Yt a w) (L ∘ u) t :=
  clm_step h L (.of_forall fun _ => yt_clm L)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.htClm (h : GBound R (Ht s w) u t) (L : E →L[ℝ] F) :
    GBound R (Ht s w) (L ∘ u) t :=
  clm_step h L (.of_forall fun _ => ht_clm L)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xtClm (h : GBound R (Xt a w) u t) (L : E →L[ℝ] F) :
    GBound R (Xt a w) (L ∘ u) t :=
  clm_step h L (.of_forall fun _ => xt_clm L)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.yClm (h : GBound R (Y g w) u t) (L : E →L[ℝ] F) :
    GBound R (Y g w) (L ∘ u) t :=
  clm_step h L (.of_forall fun _ => y_clm L)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hClm (h : GBound R (H s w) u t) (L : E →L[ℝ] F) :
    GBound R (H s w) (L ∘ u) t :=
  clm_step h L (.of_forall fun _ => h_clm L)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xClm (h : GBound R (X g w) u t) (L : E →L[ℝ] F) :
    GBound R (X g w) (L ∘ u) t :=
  clm_step h L (.of_forall fun _ => x_clm L)

end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xtHt (h : GBound R (Xt a w) u t) :
    GBound R (Ht (1/2) w) u t :=
  h.map (.of_forall (fun _ e => e.1))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xtYt (h : GBound R (Xt a w) u t) :
    GBound R (Yt a w) (wave a u) t :=
  h.map (.of_forall (fun _ e => e.2.2))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xH (h : GBound R (X g w) u t) :
    GBound R (H (1/2) w) u t :=
  h.map (.of_forall (fun _ e => ⟨e.1, fun j => (e.2 j).1⟩))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xSpot (h : GBound R (X g w) u t) (j : Hy ℤ) :
    GBound R (Xt (torInv g j) w) (spot j u) t :=
  h.map (.of_forall (fun _ e => e.2 _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.ySpot (h : GBound R (Y g w) u t) (j : Hy ℤ) :
    GBound R (Yt (torInv g j) w) (spot j u) t :=
  h.map (.of_forall (fun _ e => e.2 _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hSpot (h : GBound R (H s w) u t) (j : Hy ℤ) :
    GBound R (Ht s w) (spot j u) t :=
  h.map (.of_forall (fun _ e => e.2 _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.ytTest [GRel R B] {k m : Hy ℝ} {z : Hy (V 4 → ℝ)}
    (h : GBound R (Yt a w) u t) (hz : Ev (Atom a 4 k m z)) :
    R (w k * ‖test z u‖) t :=
  (yt_iff.mp h).2.2 hz

end Rig.Spaces

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
