module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.Pose
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.LocalFourierGaugeOnHorizontalPlots
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Purifier stroke: physical scene and panel gauge

Workhorse setup for the PM proofs. A `Scene` is a single trajectory with
all the hypotheses from `Transcript`. A `Panel` measures gauge costs of
fields; fixing a center determines a plot on which costs are read.

* `Panel.Quote`: instantaneous price and algebra
* `Scene`: fields on a stroke, transformations by the screen
* `Scene.Now`: at a fixed time and for a given panel width, a choice of
  frame capturing placement, jets and prices.

The conversions here are used both ways: e.g., read a pair estimate
to control pressure, or read a field on physical space to control the
dynamics on the panel.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

/-! ## The spectral gauge on a panel

We measure costs on fixed horizontal plots, using this wrapper also for
absolute estimates (the trivial gauge). The algebra, including limits
and integrals, is what makes it possible to infer spectral propagation
directly from the equation on the panel. The MVT for costs is helpful
for right derivatives: no time measurability of costs or optimizer needed.
-/

section
open VortexLayer.Spec

variable {p : TierBudgets}

/-- The choice of marked axes and spectral weight. -/
structure Panel (p : TierBudgets) where
  m : Mark
  w : Weight
  nice : Nice p w

namespace Panel

variable (n : Panel p) {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Control on the whole plot (label cell coordinates) in the spectral gauge. -/
def Quote (X : R3) (f : R3 → E) (A : ℝ) := Bound n.w n.m X f A

abbrev wide := n.m ≠ Mark.x
abbrev embed := n.m.embed

/-- Footprint of the plot. -/
def face (X : R3) := (fun z => X + n.embed z) '' cube2 2

lemma center (X) : X ∈ n.face X :=
  ⟨0, ⟨by simp, by simp⟩, by simp⟩

lemma embed_plane (v) : n.embed v 2 = 0 := by
  unfold embed
  cases n.m <;> simp [Mark.embed]

lemma embed_axis (v) (h : ¬n.wide) : n.embed v 1 = 0 := by
  simp [embed, not_not.mp h, Mark.embed]

lemma face_norm {X y} (hy : y ∈ n.face X) : ‖y - X‖ ≤ 4 := by
  rcases hy with ⟨v, hv, rfl⟩
  rw [add_sub_cancel_left]
  exact (n.m.embed_bound hv).trans (by norm_num)

abbrev gauge := sheet n.w (cube2 2)

lemma const (X) (c : E) : n.Quote X (fun _ => c) ‖c‖ := n.gauge.const c

lemma tiny {X} {f : R3 → E} {A} (hA : 0 ≤ A)
    (hf : ∀ y ∈ n.face X, ‖f y‖ ≤ A * Real.exp (-n.w.cap)) : n.Quote X f A :=
  sheet_tiny hA (fun z => hf _ ⟨_, z.2, rfl⟩)

variable {n} {X : R3} {f : R3 → E} {A B : ℝ}

namespace Quote

lemma sheet (h : n.Quote X f A) :
    n.gauge.Bounds (fun z => f (X + n.embed z)) A := h

lemma nonneg (h : n.Quote X f A) : 0 ≤ A := h.sheet.nonneg

lemma at_face (h : n.Quote X f A) {y} (hy : y ∈ n.face X) : ‖f y‖ ≤ A := by
  rcases hy with ⟨v, hv, rfl⟩
  exact h.sheet.norm_le ⟨v, hv⟩

lemma norm_le (h : n.Quote X f A) : ‖f X‖ ≤ A := h.at_face (n.center X)

lemma mono (h : n.Quote X f A) (hle : A ≤ B) : n.Quote X f B := h.sheet.mono hle

lemma congr (h : n.Quote X f A) {g} (he : EqOn g f (n.face X)) : n.Quote X g A :=
  h.sheet.congr (fun z => he.symm ⟨_, z.2, rfl⟩)

lemma shift {u : R3} (h : n.Quote (X + u) f A) : n.Quote X (fun y => f (y + u)) A :=
  h.sheet.congr (fun _ => congrArg _ (add_right_comm ..))

lemma add {g} (h : n.Quote X f A) (hg : n.Quote X g B) :
    n.Quote X (fun y => f y + g y) (A + B) := h.sheet.add hg.sheet

lemma sub {g} (h : n.Quote X f A) (hg : n.Quote X g B) :
    n.Quote X (fun y => f y - g y) (A + B) := h.sheet.sub hg.sheet

lemma csmul (h : n.Quote X f A) (c : ℝ) : n.Quote X (fun y => c • f y) (|c| * A) :=
  h.sheet.csmul c

lemma map_le (h : n.Quote X f A) (L : E →L[ℝ] F) {c} (hc : ‖L‖ ≤ c) :
    n.Quote X (fun y => L (f y)) (c * A) := h.sheet.map_le L hc

lemma bil {g : R3 → F} (h : n.Quote X f A) (hg : n.Quote X g B)
    (L : E →L[ℝ] F →L[ℝ] G) (hc : ‖L‖ ≤ 1) :
    n.Quote X (fun y => L (f y) (g y)) (A * B) := by
  have hh := h.sheet.bilin_one hg.sheet L hc
  rw [show n.gauge.loss = 1 from rfl, one_mul] at hh
  exact hh

lemma smul {k : R3 → ℝ} (hk : n.Quote X k A) (h : n.Quote X f B) :
    n.Quote X (fun y => k y • f y) (A * B) :=
  hk.bil h (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le

lemma app {g : R3 → E →L[ℝ] F} (hg : n.Quote X g A) (h : n.Quote X f B) :
    n.Quote X (fun y => g y (f y)) (A * B) :=
  hg.bil h (ContinuousLinearMap.id ℝ _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp)

lemma eval {g : R3 → E →L[ℝ] F} (hg : n.Quote X g A) (u : E) :
    n.Quote X (fun y => g y u) (A * ‖u‖) := hg.app (n.const X u)

lemma comp {g : R3 → F →L[ℝ] G} {f : R3 → E →L[ℝ] F}
    (hg : n.Quote X g A) (h : n.Quote X f B) :
    n.Quote X (fun y => (g y).comp (f y)) (A * B) :=
  hg.bil h (ContinuousLinearMap.compL ℝ E F G)
    (ContinuousLinearMap.norm_compL_le ..)

lemma mat {g f : R3 → Mat 3 3} (hg : n.Quote X g A) (h : n.Quote X f B) :
    n.Quote X (fun y => g y * f y) (A * B) := hg.comp h

lemma cross {g f : R3 → R3} (hg : n.Quote X g A) (h : n.Quote X f B) :
    n.Quote X (fun y => cross (g y) (f y)) (A * B) := hg.bil h (crossCLM ℝ) norm_crossCLM_le

lemma transp {f : R3 → Mat 3 3} (h : n.Quote X f A) :
    n.Quote X (fun y => transp (f y)) A :=
  h.sheet.map_one (transpCLM ℝ) norm_transpCLM_le

lemma sum {ι : Type*} {s : Finset ι} {f : ι → R3 → E} {a : ι → ℝ}
    (h : ∀ i ∈ s, n.Quote X (f i) (a i)) :
    n.Quote X (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, a i) :=
  n.gauge.sum (fun i hi => (h i hi).sheet)

lemma three {f : Fin 3 → R3 → E} (h : ∀ i, n.Quote X (f i) A) :
    n.Quote X (fun y => ∑ i, f i y) (3 * A) :=
  (sum (fun i _ => h i)).mono (by simp)

lemma integral [CompleteSpace E] {ι : Type} [MeasurableSpace ι] {μ : Measure ι}
    {f : ι → R3 → E} {a : ι → ℝ}
    (hi : ∀ y ∈ n.face X, Integrable (fun t => f t y) μ) (ha : Integrable a μ)
    (h : ∀ᵐ t ∂μ, n.Quote X (f t) (a t)) :
    n.Quote X (fun y => ∫ t, f t y ∂μ) (∫ t, a t ∂μ) :=
  n.gauge.integral (h.mono (fun _ h => h.sheet)) (fun z => hi _ ⟨_, z.2, rfl⟩) ha

lemma cheaper (h : n.Quote X f A) {n' : Panel p} (he : n'.m = n.m)
    (hc : Cheaper n'.w n.w B) :
    n'.Quote X f (B * A) := by
  unfold Panel.Quote
  rw [he]
  exact hc.sheet h

end Quote

/-! ### MVT in the gauge -/

lemma increment {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → R3 → E} {v v' : ℝ → ℝ}
    (hf : ∀ y ∈ n.face X, HasDerivR (fun t => f t y) (fun t => f' t y) (Icc a b))
    (hv : HasDerivR v v' (Icc a b))
    (h : ∀ t ∈ Icc a b, n.Quote X (f' t) (v' t)) :
    n.Quote X (fun y => f b y - f a y) (v b - v a) := by
  exact n.gauge.increment hab (fun z => hf _ ⟨_, z.property, rfl⟩) hv h

/-! ### Cutting a weight -/

variable (n)

def clip (j : ℕ) : Panel p where
  m := n.m
  w := n.w.truncate (Nat.cast_nonneg j)
  nice := {
    cap := le_trans (min_le_left ..) n.nice.cap
    allows := fun k hk => min_le_of_left_le (n.nice.allows k hk)
    lattice := fun hk => n.nice.lattice (Finset.mem_filter.mp hk).1
  }

lemma clip_cap (j) : (n.clip j).w.cap = min n.w.cap j := rfl
lemma clip_cost (j k) : (n.clip j).w.cost k = min (n.w.cost k) j := rfl

variable {n}

lemma Quote.clip (h : n.Quote X f A) (j) : (n.clip j).Quote X f A :=
  (h.cheaper (n' := n.clip j) rfl
    (Cheaper.one (min_le_left ..) (fun _ _ => min_le_left ..))).mono (one_mul _).le

lemma Quote.finish {j} (h : (n.clip j).Quote X f A) (hj : n.w.cap ≤ j) :
    n.Quote X f A :=
  (h.cheaper (n' := n) rfl (Cheaper.one (le_min le_rfl hj)
    (fun _ _ => le_min le_rfl ((n.w.cost_le _).trans hj)))).mono (one_mul _).le

private lemma diff (x : ℝ) (j : ℕ) :
    min x (j + 1 : ℕ) ≤ min x j + 1 := by
  rw [Nat.cast_add, Nat.cast_one, ← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right zero_le_one) le_rfl

lemma Quote.next {j} (h : (n.clip j).Quote X f A) : (n.clip (j + 1)).Quote X f (4 * A) :=
  h.cheaper rfl ⟨1, ⟨diff .., fun _ _ => diff ..⟩, Real.exp_one_lt_three.le.trans (by norm_num)⟩

lemma basic (hz : n.w.cap ≤ 0) (hf : ∀ y ∈ n.face X, ‖f y‖ ≤ A) : n.Quote X f A := by
  refine n.tiny ((norm_nonneg _).trans (hf _ (n.center X))) ?_
  rw [hz.antisymm n.w.cap_nonneg, neg_zero, Real.exp_zero, mul_one]
  exact hf

def basicPanel (p : TierBudgets) : Panel p where
  m := .x
  w := .trivial
  nice := Nice.trivial p

lemma initial (hf : ∀ y ∈ n.face X, ‖f y‖ ≤ A) : (n.clip 0).Quote X f A :=
  basic (by rw [clip_cap, Nat.cast_zero]; exact min_le_right ..) hf

lemma negligible (hA : 0 ≤ A)
    (h : ∀ y ∈ n.face X, ‖f y‖ ≤ A / p.bond 155000) : n.Quote X f A := by
  refine n.tiny hA fun y hy => (h y hy).trans ?_
  rw [div_eq_mul_inv, p.bond_eq, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg n.nice.cap)) hA

/-! ### Passing from Gevrey estimates -/

variable [FeeRule p] [CompleteSpace E]

lemma gev {R} (hr : 1 ≤ R) (hr' : R ≤ p.tierBudget 226000)
    (ha : Allows n.w (p.tierBudget 159990 * R))
    (h : ∀ k z, z ∈ cube2 3 → JetBoundAt k 2 R⁻¹ (fun t => f (X + n.embed t)) z A) :
    n.Quote X f (p.tierBudget 227000 * A) := by
  refine FeeRule.gev n.nice hr hr' ha (fun k z hz => (h k z hz).weaken ?_)
    (fun z hz => (h 0 z hz).norm_le)
  payfund [(h k z hz).nonneg]

end Panel
end

/-- Positive regularization at the final time (also used for pressure kernels). -/
def dust (p : TierBudgets) := (p.bond 155500)⁻¹

attribute [trop_rule] dust.eq_1

/-! ## The scene -/

open LocalizedVorticity LocalizedVorticity.Lens Screen
variable {p : TierBudgets}

/-- Single stroke, with all input hypotheses and a choice of the driving fields. -/
structure Scene (p : TierBudgets) extends Projector where
  s : Setting p
  o : Op
  load : Bool
  legal : LegalPath s
  valid : toProjector.Valid s o load
  ν : ℝ
  v : ℝ → R3 → R3
  err : ℝ → R3 → R3
  driven : toProjector.Driven p ν v err

namespace Scene

variable (l : Scene p)

abbrev d := l.toProjector.tape l.s

-- abbreviations for placement, diffusion frame Y, and fields
def J := l.S.D l.F
def Φ := l.S.place l.F
def Y := l.S.Y p l.F
def cut := l.o.radius p

/-- Ambient velocity (in physical units V⁻¹). -/
def amb (t : ℝ) (X : R3) := p.V • l.v t (l.Φ t X)
def wind (t : ℝ) (X : R3) := l.Y t X (l.amb t X)

/-- Self velocity in the same units. `wind` and `u` are in cell coordinates. -/
def selfVec (t : ℝ) (X : R3) := p.V • l.vel t (l.Φ t X)
def u : ℝ → R3 → R3 := l.d.u
def Z (j : Bool) : ℝ → R3 → R3 := fun t => (l.d.Z t).get j

variable {t : ℝ} {X : R3}

@[scoped trop_rule] lemma pitch : Tropical.Trop.Trigger l.s.h
    (p.V ^ (-2 / 3 : ℝ) * p.E / p.tierBudget 159000 ≤ l.s.h ∧
      l.s.h ≤ p.V ^ (-2 / 3 : ℝ) * p.E * p.tierBudget 159000) := ⟨l.legal.hmin, l.legal.hmax⟩

attribute [scoped trop_rule] cut.eq_1

lemma h_pos : 0 < l.s.h := by payfund []

lemma le : l.a ≤ l.b := sub_nonneg.mp l.valid.time.1
lemma L_pos : 0 < l.L := zero_lt_one.trans_le l.valid.L.1

lemma regular : l.S.Regular l.s.h :=
  l.valid.toRegular

structure Snap (wide : Prop) (t : ℝ) (q : Depth) (σ : ℝ)
    : Prop extends Slot p l.o wide l.s.h q σ where
  view : l.S.View p l.s.h l.F t q
  time : t ∈ l.I

lemma snap (ht : t ∈ l.I) {wide} (hw : permits l.o wide l.a l.b t) :
    ∃ q σ, l.Snap wide t q σ := by
  obtain ⟨q, σ, v, j⟩ := select l.legal.toPitchOK l.valid.pose ht hw
  exact ⟨q, σ, j, v, ht⟩

lemma snap_any (ht : t ∈ l.I) : ∃ q σ, l.Snap False t q σ := l.snap ht False.elim

/-! ### Placement -/

variable {y : R3}

lemma smooth_Φ (t) (hy : y ∈ l.S.dom) :
    ContDiffAt ℝ ∞ (l.Φ t) y :=
  (l.regular.smooth_place l.F t).contDiffAt (l.valid.domain.mem_nhds hy)

lemma has_Φ (t) (hy : y ∈ l.S.dom) :
    HasFDerivAt (l.Φ t) (l.J t y) y :=
  ((l.smooth_Φ t hy).differentiableAt (by simp)).hasFDerivAt

lemma smooth_J (t) (hy : y ∈ l.S.dom) :
    ContDiffAt ℝ ∞ (l.J t) y :=
  (l.smooth_Φ t hy).fderiv_right (by simp)

lemma det (t) (hy : y ∈ l.S.dom) : (l.J t y).det = l.s.h ^ 3 := l.regular.det_D _ _ hy
lemma det_ne (t) (hy : y ∈ l.S.dom) : (l.J t y).det ≠ 0 := l.regular.det_ne _ _ hy

lemma C1 (ht : t ∈ l.I) : ContDiff ℝ 1 (l.m t) :=
  (l.valid.reg.slice t ht).smooth.of_le (by decide)

/-! ### Cell/physical conversions

`pre`, `co`: pointwise physical → cell impulse, curl.
`upM`, `upW`, `up`: pull impulse, curl, vector field.
Thus `pre` folds in the amplitude factor and the volume unit
`h³`, so the Cartan algebra carries over literally.
-/

def adjust := (p.a * l.s.h ^ 3)⁻¹
def pre (t : ℝ) (y : R3) : Mat 3 3 := l.adjust • transp (l.J t y)
def co (t : ℝ) (y : R3) : Mat 3 3 := p.a⁻¹ • (l.J t y).inverse

def upM (t) (f : R3 → R3) := fun y => l.pre t y (f (l.Φ t y))
def upW (t) (f : R3 → R3) := fun y => l.co t y (f (l.Φ t y))
def up (t) (f : R3 → R3) := fun y => (l.J t y).inverse (f (l.Φ t y))

attribute [scoped trop_rule] adjust.eq_1

lemma ZM (t) : l.Z false t = l.upM t (l.m t) := rfl
lemma ZW (t) : l.Z true t = l.upW t (curl (l.m t)) := rfl
lemma u_def (t) : l.u t = l.up t (l.vel t) := rfl

lemma Y_apply (t y v) : l.Y t y (p.V • v) = (l.J t y).inverse v := by
  rw [Y, Screen.Y, smul_apply, map_smul, smul_smul, inv_mul_cancel₀ (by payfund []),
    one_smul]; rfl

lemma u_eq (t) : l.u t = fun y => l.Y t y (l.selfVec t y) :=
  (l.u_def t).trans (funext (fun _ => (l.Y_apply ..).symm))

lemma wind_eq (t) : l.wind t = l.up t (l.v t) :=
  funext (fun _ => l.Y_apply ..)

lemma pre_cross (t) (hy : y ∈ l.S.dom) (v w : R3) :
    l.pre t y (cross v w) = cross (l.co t y v) ((l.J t y).inverse w) := by
  have hw : l.J t y ((l.J t y).inverse w) = w := by
    rw [← mul_apply_eq_comp, mat_mul_inverse (l.det_ne t hy)]; rfl
  conv_lhs => rw [← hw]
  rw [pre, smul_apply, transp_cross_right, adjug_eq_inverse (l.det_ne t hy),
    l.det t hy, smul_apply, cross_smul_left, smul_smul,
    show l.adjust * _ = p.a⁻¹ by payfund [], co, smul_apply, cross_smul_left]

/-- Undo the impulse conversion at a point. -/
def unroll (t : ℝ) (x : R3) : Mat 3 3 :=
  (p.a * l.s.h ^ 3) • transp (l.J t x).inverse

lemma undo (t) (hy : y ∈ l.S.dom) (v) :
    l.unroll t y (l.pre t y v) = v := by
  rw [unroll, pre, smul_apply, smul_apply, map_smul, ← mul_apply_eq_comp,
    ← transp_mul, mat_mul_inverse (l.det_ne t hy), transp_one, one_apply_eq_self,
    smul_smul, adjust, mul_inv_cancel₀ (by payfund []), one_smul]

lemma restore_m (t) (hy : y ∈ l.S.dom) :
    l.m t (l.Φ t y) = l.unroll t y (l.Z false t y) :=
  (l.undo t hy _).symm

lemma restore_cross (t) (hy : y ∈ l.S.dom) (v : R3) :
    cross (curl (l.m t) (l.Φ t y)) (l.J t y v) = l.unroll t y (cross (l.Z true t y) v) := by
  refine (l.undo t hy _).symm.trans ?_
  rw [l.pre_cross t hy, ← mul_apply_eq_comp, mat_inverse_mul (l.det_ne t hy)]
  rfl

/-! ### Instantaneous snapshot and geometry bounds -/

variable {l} {n : Panel p}

/-- Snapshot with all geometric data. -/
structure Now (l : Scene p) (n : Panel p) (t : ℝ) where
  q : Depth
  σ : ℝ
  snap : l.Snap n.wide t q σ

lemma now (l : Scene p) (n : Panel p) (ht : t ∈ l.I)
    (hw : permits l.o n.wide l.a l.b t) : Nonempty (l.Now n t) := by
  obtain ⟨q, σ, j⟩ := l.snap ht hw
  exact ⟨⟨q, σ, j⟩⟩

namespace Now
variable (j : l.Now n t)

abbrev lift := Screen.lift l.s.h j.q
abbrev low := lower l.s.h j.q
abbrev R := l.S.R l.s.h j.q l.F t
abbrev β := bleach p l.s.h j.q
abbrev beam := l.s.h * j.σ
abbrev size := l.s.h * j.q.m

lemma ord : j.q.Ordered := j.snap.view.ordered

@[scoped trop_rule]
lemma beam_cost : Tropical.Trop.Trigger j.beam
    (p.V⁻¹ ≤ j.beam ∧ j.beam ≤ p.V ^ (-0.24 : ℝ)) :=
  ⟨by unfold beam; payfund [j.snap.cap, j.ord.pos, j.snap.toSlot.σ_lo], j.snap.short⟩

@[scoped trop_rule]
lemma size_cost : Tropical.Trop.Trigger j.size
    (0 < j.size ∧ j.size ≤ p.tierBudget 170000) :=
  ⟨by unfold size; payfund [j.ord.one_le], j.snap.span⟩

@[scoped trop_rule]
lemma bleach_cost : Tropical.Trop.Trigger j.β (0 < j.β ∧ j.β ≤ 1) :=
  ⟨by unfold β; payfund [j.ord.pos], j.snap.cap.trans (by payfund [])⟩

lemma norm_low : ‖j.low‖ ≤ j.size := norm_lower l.h_pos j.ord

lemma mark : ‖j.low.comp n.embed‖ ≤ 2 * j.beam :=
  (j.snap.toSlot.mark_map l.h_pos n.embed_plane n.embed_axis).trans
    (by change j.beam * _ ≤ _; payfund [n.m.embed_norm])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Shot := Screen.Shot (E := E) l.s.h j.q
abbrev dev := Screen.dev (E := E) l.s.h j.q

variable {A r : ℝ} {f : R3 → E}

/-- Even when the prefactor on stretched jets is huge, a sharp
supremum bound suffices. Both are tested on the enlarged plot;
the jet radii need only cover the instantaneous beam. -/
lemma slow_sup [FeeRule p] [CompleteSpace E] (hr : 2 * j.beam ≤ r)
    (h : ∀ z ∈ cube2 3, ‖X + n.embed z - X‖ ≤ 6 →
      ‖f (X + n.embed z)‖ ≤ A ∧ j.Shot r f (X + n.embed z) (p.tierBudget 299999 * A)) :
    n.Quote X f (p.tierBudget 227000 * A) := by
  have hh z hz := h z hz
    (by rw [add_sub_cancel_left]; exact (n.m.embed_bound hz).trans (by norm_num))
  refine FeeRule.gev n.nice le_rfl (by payfund []) (n.nice.allows.mono (by payfund []))
    ?_ (fun z hz => (hh z hz).1)
  rw [inv_one]
  exact fun _ z hz => (hh z hz).2.pull
    l.h_pos j.ord _ _ _ _ rfl (by rw [mul_one]; exact j.mark.trans hr)

/-- Slow variation along the mark yields a quote. -/
lemma slow [FeeRule p] [CompleteSpace E] (hr : 2 * j.beam ≤ r)
    (h : ∀ y, ‖y - X‖ ≤ 6 → j.Shot r f y A) :
    n.Quote X f (p.tierBudget 227000 * A) :=
  j.slow_sup hr <| fun _ _ hy =>
    ⟨(h _ hy).norm_le, (h _ hy).mono le_rfl (by payfund [(h _ hy).nonneg])⟩

lemma shot_R (hy : y ∈ l.S.dom) :
    j.Shot (geo p)⁻¹ j.R y (geo p) := j.snap.view.shot hy

lemma shot_inv_R (hy : y ∈ l.S.dom) :
    j.Shot (geo p)⁻¹ (fun y => (j.R y).inverse) y (geo p) :=
  j.snap.view.shot_inv hy

lemma det_ne (hy : y ∈ l.S.dom) : (j.R y).det ≠ 0 :=
  l.regular.det_R_ne _ _ hy j.ord

lemma J_eq (x) : l.J t x = j.R x * j.low := j.snap.view.D_eq l.h_pos x

lemma shot_J (hy : y ∈ l.S.dom) :
    j.Shot (geo p)⁻¹ (l.J t) y (p.tierBudget 170100) := by
  rw [funext j.J_eq]
  intro k
  exact ((j.shot_R hy k).clm_comp (JetBoundAt.const j.low)).weaken (by payfund [j.norm_low])

end Now
end Scene

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
