module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj.Quant
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp

/-!
# Weighted integral estimates

Use L² gauges, also L² masses as numbers for continuous periodic fields.
The beam estimate is a version of kernel boundedness with temperate weights.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra _root_.Filter _root_.Set
open Complex (I)
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped FastInstances FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise Speed

sb_fix_matrix

open Gauge MeasureTheory Micro

abbrev Weight := X4 → ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def tint (W : Weight) (u : X4 → E) : X4 → E :=
  fun x => √(W x) • u x

def mass (W : Weight) (u : X4 → E) : ℝ :=
  (L2 tvol).norm (tint W u)

@[simp] lemma tint_one (u : X4 → E) : tint 1 u = u := by
  ext; simp [tint]

lemma mass_one (u : X4 → E) : mass 1 u = (L2 tvol).norm u := by simp [mass]

section

variable {W : Weight} {u v : X4 → E}

lemma mass_nonneg (W : Weight) (u : X4 → E) : 0 ≤ mass W u := L_valid.norm_nonneg _

lemma norm_tint (x : X4) : ‖tint W u x‖ = √(W x) * ‖u x‖ := by
  simp [tint, norm_smul]

lemma FieldOK.tint (hu : FieldOK u) (hw : FieldOK W) : FieldOK (tint W u) :=
  (hw.comp Real.continuous_sqrt).smul hu

omit [NormedSpace ℝ E] in
lemma FieldOK.mem (hu : FieldOK u) : (L2 tvol).mem u :=
  (L2_mem hu.cont.aestronglyMeasurable).mpr (memLp_tvol hu.cont _)

lemma mass_add (hw : FieldOK W) (hu : FieldOK u) (hv : FieldOK v) :
    mass W (u+v) ≤ mass W u + mass W v := by
  rw [mass, show tint W (u+v) = tint W u + tint W v from funext fun _ => smul_add ..]
  exact L_valid.norm_add_le (hu.tint hw).mem (hv.tint hw).mem

lemma mass_smul (hw : FieldOK W) (hu : FieldOK u) (r : ℝ) :
    mass W (r • u) = |r| * mass W u := by
  rw [mass, show tint W (r • u) = r • tint W u from funext fun _ => smul_comm ..]
  exact L_valid.norm_smul r (hu.tint hw).mem

@[simp] lemma mass_zero (W : Weight) : mass W (0 : X4 → E) = 0 := by
  rw [mass, show tint W (0 : X4 → E) = 0 from funext fun _ => smul_zero _]
  exact L_valid.norm_zero

lemma mass_sq (hw : FieldOK W) (hp : ∀ x, 0 ≤ W x) (hu : FieldOK u) :
    mass W u ^ 2 = ∫ x, W x * ‖u x‖ ^ 2 ∂tvol := by
  rw [mass, L2_norm_sq (integrable_tvol ((hu.tint hw).cont.norm.pow 2))]
  simp_rw [norm_tint, mul_pow, Real.sq_sqrt (hp _)]

lemma mass_sq_tp (hw : FieldOK W) (hp : ∀ x, 0 ≤ W x) {u : Vec} (hu : FieldOK u) :
    mass W u ^ 2 = tp u (fun x => W x • u x) := by
  rw [mass_sq hw hp hu, tp_eq hu.cont (hw.smul hu).cont]
  simp [real_inner_smul_right]

lemma mass_pull (hw : FieldOK W) (hu : FieldOK u)
    {t} (ht : Covering t) (s : X4) :
    mass (pull t s W) (pull t s u) = mass W u := by
  apply (sq_eq_sq₀ (mass_nonneg ..) (mass_nonneg ..)).mp
  rw [mass, mass, L2_norm_sq (integrable_tvol (((hu.pull ht s).tint (hw.pull ht s)).cont.norm.pow 2)),
    L2_norm_sq (integrable_tvol ((hu.tint hw).cont.norm.pow 2))]
  exact pull_integral ((hu.tint hw).comp (continuous_norm.pow 2)) ht s

lemma mass_slide (hw : FieldOK W) (hu : FieldOK u) (s : X4) :
    mass (slide s W) (slide s u) = mass W u := by
  simpa only [show @pull _ 1 (-s) W = slide s W from by ext; simp [pull, cover, slide, sub_eq_add_neg],
    show @pull _ 1 (-s) u = slide s u from by ext; simp [pull, cover, slide, sub_eq_add_neg]] using
    mass_pull hw hu (t := 1) ⟨one_pos, 1, by simp⟩ (-s)

end

variable {b : Budget}

namespace Mass

variable {W V : Hy Weight} {u : Hy (X4 → E)} {v : Hy (X4 → F)}
variable {r s : Hy ℝ}

lemma ball {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (hw : Ev (FieldOK W)) (hu : Ev (FieldOK u)) :
    GBound R (L2 tvol) (tint W u) r ↔ R (mass W u) r :=
  L_ev.iff.trans (and_iff_right ((hw.and hu).mono fun p => (p.2.tint p.1).mem))

lemma tinted (b : Budget) (hw : Ev (FieldOK W)) (hu : Ev (FieldOK u)) :
    tint W u ≲g[b, L2 tvol] mass W u :=
  (ball hw hu).mpr (.refl _)

lemma plain {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] (hu : Ev (FieldOK u)) :
    GBound R (L2 tvol) u r ↔ R (mass 1 u) r := by
  simpa using ball (R:=R) (W:=1) (r:=r) (.of_forall (FieldOK.const _)) hu

lemma scale (hw : Ev (FieldOK W)) (hu : Ev (FieldOK u))
    (h : ∀ x : Hy X4, √(V x) * ‖v x‖ ≲[b] r * (√(W x) * ‖u x‖)) :
    mass V v ≲[b] r * mass W u :=
  L_ev.norm ((tinted b hw hu).lscale (g := tint V v) fun x => by simpa only [norm_tint] using h x)

lemma same (hw : Ev (FieldOK W)) (hu : Ev (FieldOK u))
    (h : ∀ x : Hy X4, ‖v x‖ ≲[b] r * ‖u x‖) :
    mass W v ≲[b] r * mass W u :=
  scale hw hu fun x => by ugrow [h x]

lemma add {z : Hy (X4 → E)} (hw : Ev (FieldOK W)) (hu : Ev (FieldOK u)) (hz : Ev (FieldOK z))
    (h : mass W u ≲[b] r) (g : mass W z ≲[b] r) : mass W (u+z) ≲[b] r :=
  .trans (b.of_bound (.of_le (.of_forall (mass_nonneg ..))
    (((hw.and hu).and hz).mono fun p => mass_add p.1.1 p.1.2 p.2))) (h.add g)

lemma pair (hw : Ev (FieldOK W)) (hv : Ev (FieldOK V))
    (hp : ∀ x : Hy X4, 1 ≲[b] √(W x) * √(V x))
    {u v : Hy Vec} (hu : Ev (FieldOK u)) (hv' : Ev (FieldOK v)) :
    tp u v ≲[b] mass W u * mass V v := by
  have e : Ev (tp u v = ∫ x, ⟪u x, v x⟫ ∂tvol) :=
    (hu.and hv').mono fun p => tp_eq p.1.cont p.2.cont
  have a := ((tinted b hw hu).lcs (h := fun x => ⟪u x, v x⟫) (tinted b hv hv') (fun x => by
    simp only [norm_tint]
    have i : ‖⟪u x, v x⟫‖ ≲ ‖u x‖ * ‖v x‖ :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_inner_le_norm ..))
    ugrow [i, hp x])).lintegral_real
  ugrow [a, e]

end Mass

def rc (k : ℝ) (s : X4) := 1 + k * ‖s‖

def rain (k : ℝ) (j : ℕ) (s : X4) := k^4 / rc k s ^ j

lemma rc_one {k : Hy ℝ} (h : Ev (0 < k)) (s : Hy X4) : Ev (1 ≤ rc k s) :=
  h.mono fun h => le_add_of_nonneg_right (mul_nonneg h.le (norm_nonneg _))

structure PositiveWeight (W : Hy Weight) : Prop where
  ok : Ev (FieldOK W)
  positive : Ev (∀ x, 0 < W x)

/-- Temperate on the scale `1/k`. -/
structure Temper (b : Budget) (k : Hy ℝ) (W : Hy Weight) : Prop extends PositiveWeight W where
  kp : Ev (0 < k)
  shift (x s : Hy X4) : W x ≲[b] (rc k s)^10 * W (x-s)

variable {W : Hy Weight} {k : Hy ℝ}

namespace PositiveWeight

variable (h : PositiveWeight W)
include h

lemma pos (x : Hy X4) : Ev (0 < W x) :=
  h.positive.mono (· x)

lemma inv : PositiveWeight (W⁻¹) := by
  refine ⟨?_, h.positive.mono fun g x => inv_pos.mpr (g _)⟩
  filter_upwards [h.ok, h.positive] with i hw hp
  exact ⟨hw.per.map (·⁻¹), hw.cont.inv₀ fun x => (hp x).ne'⟩

lemma cs (b : Budget) {u v : Hy Vec} (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v)) :
    tp u v ≲[b] mass W u * mass (W⁻¹) v :=
  Mass.pair h.ok h.inv.ok (fun x => by simp only [Pi.inv_apply]; ugrow [h.pos x]) hu hv

lemma dual {u : Hy Vec} {a : Hy ℝ} (hu : Ev (FieldOK u))
    (g : ∀ v : Hy Vec, Ev (FieldOK v) → tp v u ≲[b] mass W⁻¹ v * a) :
    mass W u ≲[b] a := by
  let v : Hy Vec := fun x => W x • u x
  have hv : Ev (FieldOK v) := (h.ok.and hu).mono fun p => p.1.smul p.2
  have m : mass W⁻¹ v ≲[b] 1 * mass W u := by
    apply Mass.scale h.ok hu
    intro x
    simp only [v, Pi.inv_apply, norm_smul, Real.norm_eq_abs]
    ugrow [h.pos x]
  have e : Ev (mass W u ^ 2 = tp v u) := by
    filter_upwards [h.ok, h.positive, hu] with i hw hp hu
    rw [mass_sq_tp hw (fun x => (hp x).le) hu, tp_comm]
  ugrow [g v hv, m, e]

omit h in
lemma one : PositiveWeight 1 :=
  ⟨.of_forall (.const _), .of_forall fun _ => one_pos⟩

end PositiveWeight

namespace Temper

variable (h : Temper b k W)
include h

lemma slide {u : Hy (X4 → E)} (hu : Ev (FieldOK u)) (s : Hy X4) :
    mass W (slide s u) ≲[b] (rc k s)^5 * mass W u := by
  have e : Ev (mass (Adj.slide s W) (Adj.slide s u) = mass W u) :=
    (h.ok.and hu).mono fun p => mass_slide p.1 p.2 _
  have z : mass W (Adj.slide s u) ≲[b] (rc k s)^5 * mass (Adj.slide s W) (Adj.slide s u) := by
    apply Mass.scale (h.ok.mono fun g => g.slide s) (hu.mono fun g => g.slide s)
    intro x
    unfold Adj.slide
    ugrow [rc_one h.kp s, h.shift x s, h.pos x, h.pos (x-s)]
  ugrow [z, e]

lemma back (x s : Hy X4) : W (x-s) ≲[b] (rc k s)^10 * W x := by
  simpa [rc] using h.shift (x-s) (-s)

lemma inv : Temper b k W⁻¹ :=
  ⟨h.toPositiveWeight.inv, h.kp, fun x s => by
    simp only [Pi.inv_apply]
    ugrow [h.back x s, h.pos x, h.pos (x-s)]⟩

lemma mono {t : Hy ℝ} (tp : Ev (0 < t)) (g : k ≲[b] t) : Temper b t W :=
  ⟨h.toPositiveWeight, tp, fun x s => by
    have s' := h.shift x s
    unfold rc at *
    ugrow [s', h.kp, tp, g, (show Ev (0 ≤ ‖s‖) from .of_forall (norm_nonneg _))]⟩

lemma mono_budget {b' : Budget} (l : b ≤ b') : Temper b' k W :=
  ⟨h.toPositiveWeight, h.kp, fun x s => (h.shift x s).mono l⟩

omit h in
lemma one (b : Budget) (hk : Ev (0 < k)) : Temper b k 1 :=
  ⟨.one, hk, fun x s => by simp only [Pi.one_apply]; ugrow [rc_one hk s]⟩

end Temper

/-! ## Integrating tails -/

private def drop (s : X4) := ((1+‖s‖)^6)⁻¹

private lemma drop_int : Integrable drop := by
  have h := integrable_one_add_norm (E := X4) (μ := volume) (r := (6:ℕ)) (by norm_num [X4])
  unfold drop
  simpa only [ Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)), Real.rpow_natCast] using h

private lemma drop_scale {k : ℝ} (h : 0 < k) :
    (fun s => k^4 • drop (k • s)) = rain k 6 := by
  funext
  simp [drop, rain, rc, norm_smul, abs_of_pos h, div_eq_mul_inv]

lemma rain_int {k : ℝ} (h : 0 < k) : Integrable (rain k 6) := by
  rw [← drop_scale h]
  exact (drop_int.comp_smul h.ne').smul (k^4)

lemma rain_pos {k : ℝ} (h : 0 < k) (j) (s) : 0 < rain k j s := by
  unfold rain rc
  positivity

lemma rain_gauge (b : Budget) (h : Ev (0 < k)) :
    rain k 6 ≲g[b, L1 volume] 1 := by
  refine .lof_integral (h.mono fun h => (rain_int h).norm) ?_
  have e : Ev ((∫ x, ‖rain k 6 x‖) = ∫ x, drop x) := by
    filter_upwards [h] with i h
    simp_rw [Real.norm_of_nonneg (rain_pos h _ _).le, ← drop_scale h]
    exact shrink_integral drop h
  ugrow [e, b.const (∫ x, drop x)]

lemma rain_integral {f : Hy (X4 → E)} {a : Hy ℝ} (h : Ev (0 < k))
    (g : ∀ x : Hy X4, ‖f x‖ ≲[b] a * rain k 6 x) :
    ‖∫ x, f x‖ ≲[b] a := by
  simpa only [mul_one] using ((rain_gauge b h).lscale (s:=a) (g:=f) fun x => by
    simp only [Real.norm_eq_abs]
    ugrow [g x]).lintegral

lemma rain_int_real {f : Hy (X4 → ℝ)} {a : Hy ℝ} (h : Ev (0 < k))
    (g : ∀ x : Hy X4, f x ≲[b] a * rain k 6 x) :
    (∫ x, f x) ≲[b] a := by
  have q := rain_integral (b:=b) (a:=a) (f:=f) h fun x => by
    simp only [Real.norm_eq_abs]; ugrow [g x]
  simp only [Real.norm_eq_abs] at q
  ugrow [q]

omit [NormedSpace ℝ E] in
lemma ripe_of_rain {f : Hy (X4 → X4 → E)} {a : Hy ℝ} (h : Ev (0 < k))
    (hp : Ev (∀ s, TPer (f s))) (hc : Ev (Continuous (Function.uncurry f)))
    (g : ∀ s x : Hy X4, ‖f s x‖ ≲[b] a * rain k 6 s) :
    Ev (Ripe f) := by
  obtain ⟨C, _, _, hC⟩ := GRel.uniform (R:=b.Bound) (fun _ : Phase => True)
    (fun z => ‖f z.1 z.2‖) (fun z => a * rain k 6 z.1) fun z _ => g z.1 z.2
  filter_upwards [h, hp, hc, hC] with i h hp hc hb
  refine ⟨hp, hc, _, ((rain_int h).const_mul a).abs.const_mul C, fun s x => ?_⟩
  simpa only [abs_norm] using hb (s, x) trivial

omit [NormedSpace ℝ E] in
lemma ok_bound {u : Hy (X4 → E)} (hu : Ev (FieldOK u)) :
    ∃ c : Hy ℝ, ∀ x : Hy X4, ‖u x‖ ≲ c := by
  obtain ⟨c, h⟩ := ev_exists.mp (hu.mono FieldOK.bound)
  exact ⟨c, fun x => .of_le (.of_forall (norm_nonneg _)) (h.mono fun q => q.2 x)⟩

lemma pile_test {f : Hy (X4 → Vec)} {v : Hy Vec} {a : Hy ℝ}
    (h : Ev (0 < k)) (hf : Ev (Ripe f)) (hv : Ev (FieldOK v))
    (g : ∀ s : Hy X4, tp v (f s) ≲[b] a * rain k 6 s) :
    tp v (pile f) ≲[b] a := by
  have e : Ev (tp v (pile f) = ∫ s, tp v (f s)) :=
    (hf.and hv).mono fun p => p.1.test p.2
  ugrow [e, rain_int_real (f:=fun s => tp v (f s)) h g]

lemma pile_mass {f : Hy (X4 → Vec)} {a : Hy ℝ}
    (hw : PositiveWeight W) (h : Ev (0 < k)) (hf : Ev (Ripe f))
    (g : ∀ s : Hy X4, mass W (f s) ≲[b] a * rain k 6 s) :
    mass W (pile f) ≲[b] a := by
  apply hw.dual (hf.mono Ripe.pile_ok)
  intro v hv
  apply pile_test h hf hv
  intro s
  have z := hw.inv.cs b hv (hf.mono fun q => q.ok s)
  simp only [inv_inv] at z
  ugrow [g s, z]

/-! ## Kernel estimate -/

structure Beam (b : Budget) (k : Hy ℝ) (W : Hy Weight) (a : Hy ℝ)
    (u : Hy Vec) (f : Hy (X4 → Vec)) : Prop where
  kp : Ev (0 < k)
  carrier : Ev (FieldOK u)
  weight : Ev (FieldOK W)
  per : Ev (∀ s, TPer (f s))
  cont : Ev (Continuous (Function.uncurry f))
  bound (s x : Hy X4) : ‖f s x‖ ≲[b] a * W x * rain k 20 s * ‖u (x-s)‖

namespace Beam

variable {a : Hy ℝ} {u : Hy Vec} {f : Hy (X4 → Vec)} (h : Beam b k W a u f)
include h

lemma ripe : Ev (Ripe f) := by
  obtain ⟨c, hc⟩ := ok_bound h.carrier
  obtain ⟨d, hd⟩ := ok_bound h.weight
  simp only [Real.norm_eq_abs] at hd
  refine ripe_of_rain (a:=a*d*c) (b:=b) h.kp h.per h.cont fun s x => ?_
  have z := h.bound s x
  unfold rain at *
  ugrow [z, hc (x-s), hd x, rc_one h.kp s]

lemma pile_ok : Ev (FieldOK (pile f)) := h.ripe.mono Ripe.pile_ok

lemma estimate {V T : Hy Weight} (hv : PositiveWeight V) (ht : Temper b k T)
    (e : ∀ x : Hy X4, √(V x) * W x ≲[b] √(T x)) :
    mass V (pile f) ≲[b] a * mass T u := by
  apply pile_mass hv h.kp h.ripe
  intro s
  have m : mass V (f s) ≲[b] (a * rain k 20 s) * mass T (slide s u) := by
    apply Mass.scale ht.ok (h.carrier.mono fun g => g.slide s)
    intro x; unfold slide
    ugrow [e x, h.bound s x]
  unfold rain at *
  ugrow [m, ht.slide h.carrier s, rc_one h.kp s]

lemma down (hw : Temper b k W) : mass W⁻¹ (pile f) ≲[b] a * mass W u :=
  h.estimate hw.inv.toPositiveWeight hw fun x => by
    simp only [Pi.inv_apply]
    ugrow [hw.pos x]

omit h in
lemma keep (h : Beam b k 1 a u f) (hw : Temper b k W) :
    mass W (pile f) ≲[b] a * mass W u :=
  h.estimate hw.toPositiveWeight hw fun x => by
    simp only [Pi.one_apply, mul_one]; exact .refl _

lemma test (hw : Temper b k W) {v : Hy Vec} (hv : Ev (FieldOK v)) :
    tp v (pile f) ≲[b] a * mass W v * mass W u := by
  ugrow [hw.cs b hv h.pile_ok, h.down hw]

end Beam

/-- Common kernel bound for quantization. -/
structure Trail (b : Budget) (k : Hy ℝ) (W : Hy Weight) (a : Hy ℝ) (A : Hy Code) : Prop where
  kp : Ev (0 < k)
  weight : Ev (FieldOK W)
  per : Ev (∀ s, TPer (kern A s))
  cont : Ev (Continuous (Function.uncurry (kern A)))
  bound (s x : Hy X4) : ‖kern A s x‖ ≲[b] a * W x * rain k 80 s

namespace Trail

variable {a : Hy ℝ} {A : Hy Code} {u v : Hy Vec} (h : Trail b k W a A)
include h

lemma ripe : Ev (Ripe (kern A)) := by
  obtain ⟨d, hd⟩ := ok_bound h.weight
  simp only [Real.norm_eq_abs] at hd
  refine ripe_of_rain (a:=a*d) (b:=b) h.kp h.per h.cont fun s x => ?_
  have z := h.bound s x
  unfold rain at *
  ugrow [z, hd x, rc_one h.kp s]

lemma beam (hu : Ev (FieldOK u)) : Beam b k W a u (shot A u) := by
  have r : Ev (Ripe (shot A u)) := (h.ripe.and hu).mono fun p => ripe_shot p.1 p.2
  refine ⟨h.kp, hu, h.weight, r.mono Ripe.per, r.mono Ripe.cont, fun s x => ?_⟩
  have z := h.bound s x
  unfold shot post slide
  unfold rain at *
  have ac : ‖kern A s x (u (x-s))‖ ≲ ‖kern A s x‖ * ‖u (x-s)‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall ((kern A s x).lin.le_opNorm _))
  ugrow [z, ac, rc_one h.kp s]

lemma ok (hu : Ev (FieldOK u)) : Ev (FieldOK (paint A u)) := by
  simp_rw [paint_eq]
  exact (h.beam hu).pile_ok

lemma down (hw : Temper b k W) (hu : Ev (FieldOK u)) :
    mass W⁻¹ (paint A u) ≲[b] a * mass W u := by
  simp_rw [paint_eq]
  exact (h.beam hu).down hw

omit h in
lemma keep (h : Trail b k 1 a A) (hw : Temper b k W) (hu : Ev (FieldOK u)) :
    mass W (paint A u) ≲[b] a * mass W u := by
  simp_rw [paint_eq]
  exact (h.beam hu).keep hw

lemma test (hw : Temper b k W) (hv : Ev (FieldOK v)) (hu : Ev (FieldOK u)) :
    tp v (paint A u) ≲[b] a * mass W v * mass W u := by
  simp_rw [paint_eq]
  exact (h.beam hu).test hw hv

omit h in
lemma act_bound (M : Hy CM) (v : Hy CV) : ‖M v‖ ≲ ‖M‖ * ‖v‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (M.lin.le_opNorm _))

omit h in
lemma plane_err (η s : Hy X4) : ‖plane η s - 1‖ ≲ ‖η‖ * ‖s‖ := by
  have d : η ⬝ᵥ s ≲ ‖η‖ * ‖s‖ :=
    Bound.sum fun i _ => by vgrow []
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro i; simpa [plane_eq, cis] using norm_cis_sub_le (η ⬝ᵥ s) 0))) d.abs

lemma fshift (η : Hy X4) : Trail b k W a (fshift A η) := by
  have e : Ev (kern (Adj.fshift A η) = (fun s x => plane η s • kern A s x)) :=
    .of_forall (funext fun s => funext fun x => kern_fshift ..)
  refine ⟨h.kp, h.weight, ?_, ?_, ?_⟩
  · filter_upwards [e, h.per] with i e g
    rw [e]
    exact fun s => (g s).map _
  · filter_upwards [e, h.cont] with i e g; rw [e]
    exact ((cd_plane (n:=0) η).continuous.comp continuous_fst).smul g
  · intro s x
    simpa [kern_fshift, norm_smul] using h.bound s x

omit h in
lemma s_cost (hk : Ev (0 < k)) (s : Hy X4) : ‖s‖ ≲ k⁻¹ * rc k s := by
  unfold rc
  ugrow [hk, show Ev (0 ≤ ‖s‖) from .of_forall (norm_nonneg _)]

lemma price (hw : Temper b k W) (hu : Ev (FieldOK u)) (η : Hy X4) :
    tp u (paint (Adj.fshift A η) u) - tp u (paint A u)
      ≲[b] a * (‖η‖ / k) * mass W u ^ 2 := by
  let f : Hy (X4 → Vec) := shot (Adj.fshift A η) u - shot A u
  have z : Beam b k W (a * (‖η‖ / k)) u f := by
    have h1 := (h.fshift η).beam hu
    have h0 := h.beam hu
    refine ⟨h.kp, hu, h.weight,
      (h1.per.and h0.per).mono fun p s => (p.1 s).sub (p.2 s),
      (h1.cont.and h0.cont).mono fun p => p.1.sub p.2,
      fun s x => ?_⟩
    have bd := h.bound s x
    unfold rain at *
    have e : Ev (‖f s x‖ = ‖plane η s - 1‖ * ‖kern A s x (u (x-s))‖) :=
      .of_forall (by
        intro i
        simp only [f, Pi.sub_apply, shot, post, slide, kern_fshift, CM.csmul_apply,
          ← norm_smul, sub_smul, one_smul])
    ugrow [bd, e, act_bound (kern A s x) (u (x-s)), plane_err η s,
      s_cost h.kp s, rc_one h.kp s]
  have e : Ev (tp u (paint (Adj.fshift A η) u) - tp u (paint A u) = tp u (pile f)) :=
    .of_forall (by
      intro i
      rw [← map_sub, paint_eq, paint_eq]
      exact congrArg (tp u) (funext fun x => (mint_sub ..).symm))
  ugrow [z.test hw hu, e]

end Trail

/-! ## Taylor and commutation estimates -/

lemma Temper.segment (hw : Temper b k W) (x s : Hy X4) {t : Hy ℝ}
    (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    W (x + t • -s) ≲[b] (rc k s)^10 * W x := by
  have z := hw.back x (t • s)
  have m : rc k (t • s) ≲ rc k s := by
    simp only [rc, norm_smul, Real.norm_eq_abs]
    ugrow [hw.kp, ht.mono (·.1), ht.mono (·.2),
      show Ev (0 ≤ ‖s‖) from .of_forall (norm_nonneg _)]
  simp only [smul_neg, ← sub_eq_add_neg]
  ugrow [z, m]

structure Gentle (b : Budget) (W : Hy Weight) (a : Hy ℝ) (M : Hy (X4 → E)) : Prop where
  per : Ev (TPer M)
  diff : Ev (Differentiable ℝ M)
  bound (i : Ix4) (x : Hy X4) : ‖pd i M x‖ ≲[b] a * W x

variable {a : Hy ℝ}

namespace Gentle

variable {M : Hy (X4 → E)}

lemma ok (h : Gentle b W a M) : Ev (FieldOK M) :=
  (h.per.and h.diff).mono fun p => ⟨p.1, p.2.continuous⟩

lemma change (h : Gentle b W a M) (hw : Temper b k W) (s x : Hy X4) :
    ‖M (x-s) - M x‖ ≲[b] (a/k) * W x * (rc k s)^11 := by
  have z := line_le (b:=b) (f:=M) (x:=x) (v:=-s)
    (A:=a * ((rc k s)^10 * W x))
    (fun t ht => ⟨h.diff.mono fun d => d _, fun i =>
      (h.bound i _).trans (.mul (.refl _) (hw.segment x s ht))⟩)
    (t:=1) (.of_forall ⟨zero_le_one, le_rfl⟩)
  simp only [one_smul, ← sub_eq_add_neg, norm_neg] at z
  ugrow [z, Trail.s_cost hw.kp s]

lemma lift (h : Gentle b W a M) (L : E →L[ℝ] F) :
    Gentle b W a (fun x => L (M x)) := by
  refine ⟨h.per.mono fun g => g.map _, h.diff.mono fun g => L.differentiable.comp g, fun i x => ?_⟩
  have e : Ev (pd i (fun x => L (M x)) x = L (pd i M x)) :=
    h.diff.mono fun g => pd_clm_comp L (g _)
  vgrow [e, h.bound i x]

lemma diag {m : Hy Weight} (h : Gentle b W a m) : Gentle b W a (diag m) :=
  h.lift (ContinuousLinearMap.id ℝ ℝ |>.smulRight (1:CM))

end Gentle

structure Third (b : Budget) (W : Hy Weight) (a : Hy ℝ) (M : Hy MatFn) : Prop where
  per : Ev (TPer M)
  cd : Ev (ContDiff ℝ 3 M)
  bound (i j l : Ix4) (x : Hy X4) : ‖pd l (pd j (pd i M)) x‖ ≲[b] a * W x

lemma Third.err {M : Hy MatFn} (h : Third b W a M) (hw : Temper b k W) (s x : Hy X4) :
    ‖rem M s x‖ ≲[b] (a/k^3) * W x * (rc k s)^13 := by
  have z := taylor_two (b:=b) (f:=M) (x:=x) (v:=-s)
    (A:=a * ((rc k s)^10 * W x))
    (fun t ht => ⟨h.cd.mono fun d => d.contDiffAt, fun i j l =>
      (h.bound i j l _).trans (.mul (.refl _) (hw.segment x s ht))⟩)
  simp only [norm_neg, ← sub_eq_add_neg] at z
  unfold rem
  ugrow [z, Trail.s_cost hw.kp s]

lemma rem_per {M : MatFn} (h : TPer M) (s : X4) : TPer (rem M s) := by
  intro x n
  simp [rem, taylorTwo, add_sub_right_comm, h _, h.pd _ _, (h.pd _).pd _ _]

lemma rem_cont {M : X4 → CM} (h : ContDiff ℝ 3 M) : Continuous (Function.uncurry (rem M)) := by
  have p i := h.pd i (show 2+1 ≤ _ by decide)
  have c i := (p i).continuous
  have d i j := ((p i).pd j (show 1+1 ≤ _ by decide)).continuous
  have m := h.continuous
  unfold Function.uncurry rem taylorTwo
  fun_prop

def reacted (r : X4 → MatFn) (A : Code) (u : Vec) : X4 → Vec :=
  fun s => post (fun x => kern A s x * r s x) (slide s u)

namespace Trail

variable {c : Hy ℝ} {A : Hy Code} {M : Hy MatFn} {u : Hy Vec} (h : Trail b k 1 a A)
include h

lemma react {r : Hy (X4 → MatFn)} (hw : Temper b k W)
    (hp : Ev (∀ s, TPer (r s))) (hc : Ev (Continuous (Function.uncurry r)))
    (hb : ∀ s x : Hy X4, ‖r s x‖ ≲[b] c * W x * (rc k s)^13)
    (hu : Ev (FieldOK u)) : Beam b k W (a*c) u (reacted r A u) := by
  refine ⟨h.kp, hu, hw.ok, ?_, ?_, fun s x => ?_⟩
  · filter_upwards [h.per, hp, hu] with i hk hp hu
    intro s
    exact ((hk s).map₂ (hp s) (· * ·)).map₂ (hu.slide s).per fun m v => m v
  · filter_upwards [h.cont, hc, hu] with i hk hc hu
    exact cont_act (hk.mul hc) (hu.cont.comp (continuous_snd.sub continuous_fst))
  · have z := h.bound s x
    simp only [Pi.one_apply] at z
    simp only [reacted, post, slide, CM.mul_apply]
    unfold rain at *
    ugrow [act_bound (kern A s x) (r s x (u (x-s))), act_bound (r s x) (u (x-s)),
      z, hb s x, rc_one h.kp s]

lemma spilled (hw : Temper b k W) (hM : Third b W c M)
    (hu : Ev (FieldOK u)) :
    Ev (FieldOK (spill A M u)) ∧ mass W⁻¹ (spill A M u) ≲[b] (a*(c/k^3)) * mass W u := by
  have z := h.react hw (hM.per.mono rem_per) (hM.cd.mono rem_cont) (hM.err hw) hu
  exact ⟨z.pile_ok, z.down hw⟩

omit h in
lemma comm_eq {M : MatFn} {A : Code} (u : Vec)
    (hc : ∀ s x, kern A s x * M x = M x * kern A s x) :
    paint A (post M u) - post M (paint A u) =
      pile (reacted (fun s => slide s M - M) A u) := by
  ext x
  simp only [Pi.sub_apply, paint_def, post, pile, reacted, slide, mul_sub, hc, CM.sub_apply, CM.mul_apply, mint_sub]
  rw [show mint volume (fun s => M x (kern A s x (u (x-s)))) = _ from
    mint_clm volume (act (M x)) (fun s => kern A s x (u (x-s)))]
  rfl

lemma comm (hw : Temper b k W) (hM : Gentle b W c M)
    (hc : Ev (∀ s x, kern A s x * M x = M x * kern A s x))
    (hu : Ev (FieldOK u)) :
    mass W⁻¹ (paint A (post M u) - post M (paint A u)) ≲[b] (a*(c/k)) * mass W u := by
  let r : Hy (X4 → MatFn) := fun s => slide s M - M
  have z : Beam b k W (a*(c/k)) u (reacted r A u) := by
    refine h.react hw ?_ ?_ ?_ hu
    · exact hM.ok.mono fun g s => ((g.slide s).sub g).per
    · exact hM.ok.mono fun g =>
        (g.cont.comp (continuous_snd.sub continuous_fst)).sub (g.cont.comp continuous_snd)
    · intro s x
      simp only [r, Pi.sub_apply, slide]
      ugrow [hM.change hw s x, rc_one h.kp s]
  have e : Ev (mass W⁻¹ (paint A (post M u) - post M (paint A u))
      = mass W⁻¹ (pile (reacted r A u))) :=
    hc.mono fun g => congrArg (mass W⁻¹) (comm_eq _ g)
  ugrow [z.down hw, e]

end Trail

def veil (m : Weight) (u : Vec) : Vec := fun x => m x • u x

lemma diag_post (m : Weight) (u : Vec) : post (diag m) u = veil m u := by
  ext; simp [post, diag, veil]

lemma Trail.veil {u : Hy Vec} {c : Hy ℝ} {A : Hy Code}
    (h : Trail b k 1 a A) (hw : Temper b k W)
    {m : Hy Weight} (hm : Gentle b W c m) (hu : Ev (FieldOK u)) :
    mass W⁻¹ (paint A (veil m u) - veil m (paint A u)) ≲[b] (a*(c/k)) * mass W u := by
  simp only [← diag_post]
  exact h.comm hw hm.diag (.of_forall (by intro i s x; simp [diag])) hu

structure Tune (b : Budget) (k : Hy ℝ) (m : Hy Weight) : Prop where
  nice : Ev (Nice m)
  trail : Trail b k 1 1 (flag m)

namespace Tune

variable {m : Hy Weight} (h : Tune b k m) {u : Hy Vec}
include h

lemma ok (hu : Ev (FieldOK u)) : Ev (FieldOK (filterOp m u)) :=
  h.trail.ok hu

lemma kp : Ev (0 < k) := h.trail.kp

lemma slide (ξ : Hy X4) : Tune b k (slide ξ m) :=
  ⟨h.nice.mono fun g => g.slide _, h.trail.fshift ξ⟩

lemma keep (hw : Temper b k W) (hu : Ev (FieldOK u)) :
    mass W (filterOp m u) ≲[b] mass W u := by
  simpa only [one_mul] using h.trail.keep hw hu

lemma plain (hu : Ev (FieldOK u)) : mass 1 (filterOp m u) ≲[b] mass 1 u :=
  h.keep (.one b h.kp) hu

lemma comm (hw : Temper b k W) {M : Hy MatFn}
    (hM : Gentle b W a M) (hu : Ev (FieldOK u)) :
    mass W⁻¹ (filterOp m (post M u) - post M (filterOp m u)) ≲[b] (a/k) * mass W u := by
  simpa only [one_mul] using h.trail.comm hw hM (h.nice.mono fun g s x => by simp [g.kern_eq]) hu

lemma twice (hw : Temper b k W) {M : Hy MatFn} (hM : Gentle b W a M) (hu : Ev (FieldOK u)) :
    tp (filterOp m u) (post M (filterOp m u))
      - tp u (post M (filterOp m (filterOp m u))) ≲[b] (a/k) * mass W u ^ 2 := by
  let v : Hy Vec := filterOp m u
  let z : Hy Vec := filterOp m (post M v) - post M (filterOp m v)
  have hz : Ev (FieldOK z) := by
    filter_upwards [h.nice, hM.ok, h.ok hu] with i g hm hv
    exact (g.ok (hm.post hv)).sub (hm.post (g.ok hv))
  have e : Ev (tp v (post M v) - tp u (post M (filterOp m v)) = tp u z) := by
    filter_upwards [h.nice, hM.ok, h.ok hu, hu] with i g hm hv hu
    rw [show z = _ from rfl, map_sub, g.adj hu (hm.post hv)]
  ugrow [hw.cs b hu hz, h.comm hw hM (h.ok hu), h.keep hw hu, e]

end Tune

/-! ## From symbol estimates to kernel estimates -/

private lemma decay_unit {R : ℝ} (hR : 0 ≤ R) {f : Hy MatFn}
    (hs : Ev (tsupport f ⊆ Metric.closedBall 0 R))
    (hj : ∀ y : Hy X4, JetAt b 80 a f y) (s : Hy X4) :
    ‖ift f s‖ * brk s ^ 80 ≲[b] a := by
  have cd : Ev (ContDiff ℝ (80:ℕ) f) := by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun y => (hj y).cd
  obtain ⟨C, hC, _, h⟩ := b.uniform (fun t : List Ix4 × X4 => t.1.length ≤ 80)
    (fun t => ‖pds t.1 f t.2‖) (fun _ => a) fun t ht =>
      (JetAt.pds (k:=0) t.1 ((hj t.2).of_le (by simpa using ht))).val
  have d : ‖ift f s‖ * brk s ^ 80 ≲
      (1 + (Fintype.card Ix4 : ℝ))^80 * (C * |a|) * (2*R)^4 := by
    apply Bound.of_le (.of_forall (mul_nonneg (norm_nonneg _) (pow_nonneg (brk_nonneg _) _)))
    filter_upwards [cd, h, hs] with i cd h hs
    simpa [Ix4] using norm_ift_decay zero_lt_one hR cd hs (B:=C*|a|) (fun l hl y => by
      simpa using h (l, y) hl) s
  ugrow [d, b.bound_one.mpr hC, b.const (2*R), b.const (1 + (Fintype.card Ix4 : ℝ))]

lemma decay (hk : Ev (0 < k)) {R : ℝ} (hR : 0 ≤ R) {f : Hy MatFn}
    (hs : Ev (∀ y, y ∉ Metric.closedBall 0 (R*k) → f y = 0))
    (hj : ∀ y : Hy X4, SJ b 80 (sc k) y a f) (s : Hy X4) :
    ‖ift f s‖ ≲[b] a * rain k 80 s := by
  let g : Hy MatFn := fun y => f (k • y)
  have hs' : Ev (tsupport g ⊆ Metric.closedBall 0 R) := by
    filter_upwards [hs, hk] with i hs hk
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra hn
    apply hy
    apply hs
    simpa [Metric.mem_closedBall, norm_smul, abs_of_pos hk, mul_comm R k, hk] using hn
  have d := decay_unit hR hs' (fun y =>
    (SJ.sc_dilate (hk.mono (·.ne')) (.of_forall rfl)).mp (hj _)) (k • s)
  have e : Ev (‖ift g (k • s)‖ = |(k^4)⁻¹| * ‖ift f s‖) := by
    filter_upwards [hk] with i hk
    simp [g, ift_comp_smul _ hk, inv_smul_smul₀ hk.ne', norm_smul]
  have r : rc k s ≲ brk (k • s) := by
    have m : Ev (k * ‖s‖ ≤ brk (k • s)) := by
      filter_upwards [hk] with i hk
      simpa [norm_smul, abs_of_pos hk] using norm_le_brk (k • s)
    exact Bound.add (.of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _)))
      (.of_le (hk.mono fun h => mul_nonneg h.le (norm_nonneg _)) m)
  unfold rain
  ugrow [d, e, r, hk, rc_one hk s]

structure Stow (k : Hy ℝ) (A : Hy Code) : Prop where
  kp : Ev (0 < k)
  per : Ev (∀ ξ, TPer (fun x => A (x, ξ)))
  supp : ∃ R : ℝ, 0 ≤ R ∧ Ev (FreqSupp A (Metric.closedBall 0 (R*k)))

structure Ledger (b : Budget) (δ k : Hy ℝ) (n : ℕ) (W : Hy Weight)
    (a : Hy ℝ) (A : Hy Code) : Prop extends Stow k A where
  dp : Ev (0 < δ)
  weight : Ev (FieldOK W)
  sj (z : Hy Phase) : SJ b n (sc2 δ k) z (a * W z.1) A

variable {A : Hy Code} {δ : Hy ℝ} {n : ℕ}

lemma Stow.dx (h : Stow k A) (i) : Stow k (dx i A) := by
  obtain ⟨R, p, hs⟩ := h.supp
  exact ⟨h.kp, h.per.mono fun g ξ => (g ξ).pd i, R, p, hs.mono fun g => g.dx i⟩

namespace Ledger

variable (h : Ledger b δ k n W a A)
include h

lemma ready : Ev (Ready n A) := by
  obtain ⟨R, _, hs⟩ := h.supp
  have cd : Ev (∀ z, ContDiffAt ℝ n A z) := ev_forall.mpr fun z => (h.sj z).cd
  filter_upwards [h.per, hs, cd] with i hp hs cd
  exact ⟨hp, ⟨_, isCompact_closedBall .., hs⟩, contDiff_iff_contDiffAt.mpr cd⟩

lemma lower {j} (l : j ≤ n := by decide) : Ledger b δ k j W a A :=
  ⟨h.toStow, h.dp, h.weight, fun z => (h.sj z).lower l⟩

lemma mono {a'} (l : a ≲[b] a') : Ledger b δ k n W a' A :=
  ⟨h.toStow, h.dp, h.weight, fun z => (h.sj z).mono (l.mul (.refl _))⟩

lemma plays (l : 8 ≤ n := by decide) : Ev (Plays (paint A) A) :=
  h.ready.mono fun g => g.plays l

lemma trail (l : 80 ≤ n := by decide) : Trail b k W a A := by
  obtain ⟨R, p, hs⟩ := h.supp
  refine ⟨h.kp, h.weight, h.ready.mono Ready.per_kern,
    h.ready.mono fun g => g.cd_kern.continuous, fun s x => ?_⟩
  simp only [kern]
  exact decay h.kp p (hs.mono fun g => g x) (fun y => ((h.sj (x, y)).lower l).slice_snd) s

lemma dx (i : Ix4) {j} (l : j+1 ≤ n := by decide) :
    Ledger b δ k j W (δ⁻¹ * a) (dx i A) :=
  ⟨h.toStow.dx _, h.dp, h.weight, fun z =>
    (((h.sj z).lower l).dx (h.dp.mono (·.ne')) i).mono (by ugrow [])⟩

lemma gentle (η : Hy X4) (l : 1 ≤ n := by decide) :
    Gentle b W (δ⁻¹ * a) (fun x => A (x, η)) :=
  ⟨h.per.mono (· _), h.ready.mono (fun g => (g.spatial η).differentiable (by exact_mod_cast (show n ≠ 0 by omega))),
    fun i x => ((h.dx i l).sj (x, η)).val⟩

end Ledger

/-! ## Standard shapes -/

def shape (m : Weight) (k : ℝ) : Weight := fun ξ => m (k⁻¹ • ξ)

namespace Nice

variable {m : Weight} (h : Nice m)
include h

lemma square : Nice (fun ξ => m ξ ^ 2) :=
  ⟨h.cd.pow _, h.compact.comp_left (g:=fun x => x^2) (by simp)⟩

lemma shape_ok {t : ℝ} (ht : 0 < t) : Nice (shape m t) :=
  ⟨h.cd.comp ((contDiff_const (c:=t⁻¹)).smul contDiff_id),
    h.compact.comp_homeomorph (.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))⟩

lemma shape_supp : ∃ R : ℝ, 0 ≤ R ∧ ∀ {t}, 0 < t → ∀ ξ, ξ ∉ Metric.closedBall 0 (R*t) →
    shape m t ξ = 0 := by
  obtain ⟨R, g⟩ := h.compact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right .., fun {t} ht ξ hn => ?_⟩
  by_contra h
  apply hn
  have z := g (show t⁻¹ • ξ ∈ tsupport m from subset_closure h)
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos ht, inv_mul_le_iff₀ ht] at z ⊢
  exact z.trans (by rw [mul_comm]; gcongr; exact le_max_left ..)

lemma jet (y : Hy X4) : JetAt b n 1 m y := by
  by_cases g : Ev (y ∈ tsupport m)
  · exact .of_compact h.compact (fun _ _ => (h.cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) g
  · exact JetAt.zero.congr ((ev_not.mpr g).mono notMem_tsupport_iff_eventuallyEq.mp)

lemma sj (hk : Ev (0 < k)) (ξ : Hy X4) : SJ b n (sc k) ξ 1 (shape m k) := by
  apply (SJ.sc_dilate (hk.mono (·.ne')) (y:=k⁻¹ • ξ) (hk.mono fun p => smul_inv_smul₀ p.ne' _)).mpr
  refine (h.jet _).congr ?_
  filter_upwards [hk] with i hk
  exact .of_forall fun _ => by simp [shape, inv_smul_smul₀ hk.ne']

lemma tune (b : Budget) (hk : Ev (0 < k)) : Tune b k (shape m k) := by
  refine ⟨hk.mono h.shape_ok, ?_⟩
  apply Ledger.trail (δ:=1) (n:=80)
  refine ⟨⟨hk, .of_forall fun _ _ _ => rfl, ?_⟩, .of_forall one_pos, .of_forall (.const _), ?_⟩
  · obtain ⟨R, p, g⟩ := h.shape_supp
    exact ⟨R, p, hk.mono fun p x ξ hn => by simp [flag, diag, g p _ hn]⟩
  · intro z
    refine SJ.of_snd ?_
    simp only [Pi.one_apply]
    exact (h.sj hk _).smul (.const (.const _))

end Nice

/-! ## One-sided estimates -/

/-- Real number bounded below, up to the indicated error. -/
def Above (b : Budget) (a x : Hy ℝ) : Prop :=
  ∃ e : Hy ℝ, e ≲[b] a ∧ Ev (e ≤ x)

namespace Above

variable {x y a' : Hy ℝ}

lemma of_bound (h : x ≲[b] a) : Above b a x := ⟨_, h, .of_forall le_rfl⟩

lemma nonneg (h : Ev (0 ≤ x)) : Above b a x := ⟨0, by ugrow [], h⟩

lemma up (h : Above b a x) (g : Ev (x ≤ y)) : Above b a y :=
  let ⟨_, r, p⟩ := h; ⟨_, r, (p.and g).mono fun t => t.1.trans t.2⟩

lemma mono (h : Above b a x) (l : a ≲[b] a') : Above b a' x :=
  let ⟨_, r, p⟩ := h; ⟨_, r.trans l, p⟩

lemma congr (h : Above b a x) (e : Ev (x = y)) : Above b a y := h.up (e.mono (·.le))

lemma add (h : Above b a x) (g : Above b a y) : Above b a (x+y) :=
  let ⟨_, r, p⟩ := h
  let ⟨_, s, q⟩ := g
  ⟨_, r.add s, (p.and q).mono fun t => add_le_add t.1 t.2⟩

lemma of_diff (h : Above b a x) (g : x - y ≲[b] a) : Above b a y :=
  (h.add (.of_bound g.neg)).congr (.of_forall (by simp))

lemma smul (h : Above b a x) (p : Ev (0 ≤ y)) : Above b (y*a) (y*x) :=
  let ⟨_, r, t⟩ := h
  ⟨_, .mul (.refl _) r, (p.and t).mono fun g => mul_le_mul_of_nonneg_left g.2 g.1⟩

lemma of_smul (p : Ev (0 < y)) (h : Above b (y*a) (y*x)) : Above b a x :=
  ((h.smul (p.mono fun p => (inv_pos.mpr p).le)).mono (by ugrow [p])).congr
    (p.mono fun p => inv_mul_cancel_left₀ p.ne' _)

lemma negPart (h : Above b a x) : x⁻ ≲[b] a := by
  obtain ⟨e, r, t⟩ := h
  exact (.trans (b.of_bound (.of_le (.of_forall (negPart_nonneg _)) (t.mono fun g =>
    max_le ((neg_le_neg g).trans (neg_le_abs _)) (abs_nonneg _)))) r.abs)

end Above

lemma ball_integral (kp : Ev (0 < k)) {f : Hy Weight}
    (hs : ∀ s : Hy X4, Ev (f s ≠ 0) → ‖s‖ ≲[b] k)
    (hb : ∀ s : Hy X4, f s ≲[b] a) :
    (∫ s, f s) ≲[b] k^4 * a := by
  apply rain_int_real (kp.mono fun p => inv_pos.mpr p)
  intro s
  by_cases e : Ev (f s = 0)
  · ugrow [e]
  unfold rain rc
  ugrow [hb s, hs s (ev_not.mpr e), kp, show Ev (0 ≤ ‖s‖) from .of_forall (norm_nonneg _)]

lemma Above.ball (kp : Ev (0 < k)) {f : Hy Weight} (hi : Ev (Integrable f))
    (hs : ∀ s : Hy X4, Ev (f s ≠ 0) → ‖s‖ ≲[b] k)
    (hb : ∀ s : Hy X4, Above b a (f s)) :
    Above b (k^4 * a) (∫ s, f s) := by
  have g := ball_integral (f:=fun s => (f s)⁻) kp
    (fun s h => hs s (h.mono fun p e => p (by simp [e]))) fun s => (hb s).negPart
  refine ⟨_, g.neg, ?_⟩
  filter_upwards [hi] with i hi
  rw [← integral_neg]
  exact integral_mono hi.neg_part.neg hi (fun _ => neg_le.mp (le_max_left ..))

/-! ## Positivity by frequency freezing -/

def GoodSign (A : Code) : Prop := ∀ z v, 0 ≤ ⟪v, A z v⟫

lemma GoodSign.test {A : Code} (h : GoodSign A) (hc : Continuous A) {u : Vec}
    (hu : Continuous u) (η : X4) :
    0 ≤ tp u (post (fun x => A (x, η)) u) := by
  rw [tp_eq hu]
  · exact integral_nonneg fun x => h _ _
  · exact cont_act (hc.comp (continuous_id.prodMk continuous_const)) hu

namespace Ledger

variable {m : Hy ℝ} {u : Hy Vec} {φ : Weight} {Ω : Hy (Set X4)}

private lemma lens_support (h : Stow k A) {ψ : Hy Weight} (η : Hy X4)
    (ne : Ev (tp u (lens A ψ u η) ≠ 0)) : ‖η‖ ≲[b] k := by
  obtain ⟨R, _, hs⟩ := h.supp
  have r : Ev (‖η‖ ≤ R*k) := by
    filter_upwards [hs, ne] with i hs ne
    by_contra ht
    apply ne
    have e : lens A ψ u η = 0 := by
      ext x
      simp [lens, post, hs x η (by simpa [Metric.mem_closedBall] using ht)]
    rw [e, map_zero]
  ugrow [r, show Ev (0 ≤ ‖η‖) from .of_forall (norm_nonneg _), b.const R]

private lemma shape_freq (hφ : Nice φ) (mp : Ev (0 < m)) (η : Hy X4)
    (ne : Ev (shape φ m η ≠ 0)) : ‖η‖ ≲[b] m := by
  obtain ⟨R, _, hs⟩ := hφ.shape_supp
  have r : Ev (‖η‖ ≤ R*m) := by
    filter_upwards [mp, ne] with i mp ne
    by_contra ht
    exact ne (hs mp η (by simpa [Metric.mem_closedBall] using ht))
  ugrow [r, show Ev (0 ≤ ‖η‖) from .of_forall (norm_nonneg _), b.const R]

private def alteration (A : Code) (ψ : Weight) (u : Vec) (η : X4) :=
  ψ η ^ 2 * (tp u (paint (fshift A η) u) - tp u (paint A u))

private lemma freeze {A : Code} (hA : Ready 80 A) {u : Vec} {Ω} (hu : Built Ω u)
    (hφ : Nice φ) {m : ℝ} (mp : 0 < m) :
    Integrable (fun η => tp u (lens A (shape φ m) u η)) ∧
    (∫ η, tp u (lens A (shape φ m) u η)) - (∫ η, alteration A (shape φ m) u η) =
      (m^4 * ∫ η, φ η ^ 2) * tp u (paint A u) := by
  let ψ := shape φ m
  have hψ := hφ.shape_ok mp
  obtain ⟨hl, hi, e⟩ := freeze_eq (fun x => hA.slice x) hA.cd.continuous hψ (hu.cd 0).continuous hu
  have hs : Integrable (fun η => ψ η ^ 2) :=
    hψ.square.cd.continuous.integrable_of_hasCompactSupport hψ.square.compact
  refine ⟨hl, ?_⟩
  simp only [alteration, mul_sub]
  rw [e, integral_sub hi (hs.mul_const _), sub_sub_cancel, integral_mul_const]
  have t := shrink_integral (fun η => ψ η ^ 2) mp
  simp only [ψ, shape, inv_smul_smul₀ mp.ne', smul_eq_mul, integral_const_mul] at t
  rw [t]
  rfl

private lemma change_cost (h : Trail b k W a A) (hw : Temper b k W) (hu : Ev (FieldOK u))
    (hφ : Nice φ) (mp : Ev (0 < m)) :
    (∫ η, alteration A (shape φ m) u η)
      ≲[b] m^4 * (a * (m/k) * mass W u ^ 2) := by
  apply ball_integral mp
  · intro η ne
    exact shape_freq hφ mp η (ne.mono fun t e => t (by simp [alteration, e]))
  · intro η
    by_cases t : Ev (shape φ m η = 0)
    · unfold alteration; ugrow [t]
    · have v := (hφ.sj (b:=b) (n:=0) mp η).val
      simp only [Real.norm_eq_abs] at v
      unfold alteration
      ugrow [v, shape_freq (b:=b) hφ mp η (ev_not.mpr t), h.price hw hu η]

private lemma lens_cost (h : Ledger b δ k 80 W a A) (hs : Ev (GoodSign A))
    {ψ : Hy Weight} (ht : Tune b m ψ) (hw : Temper b m W) (hu : Ev (FieldOK u))
    (η : Hy X4) :
    Above b ((δ⁻¹*a/m) * mass W u ^ 2) (tp u (lens A ψ u η)) := by
  have g := ht.slide η
  refine Above.of_diff (.nonneg ?_) (g.twice hw (h.gentle η) hu)
  filter_upwards [hs, h.ready, g.ok hu] with i hs hc hv
  exact hs.test hc.cd.continuous hv.cont η

/-- Positivity of the quantization up to a volume-ratio and a shift cost.
Take e.g. `m/k ≍ (δ*k)^(-1/10)`. -/
lemma garding (h : Ledger b δ k n W a A) (hs : Ev (GoodSign A))
    (hw : Temper b m W) (mk : m ≲[b] k)
    (hu : Ev (FieldOK u)) (hb : Ev (Built Ω u))
    (hφ : Nice φ) (h0 : φ 0 ≠ 0) {c : Hy ℝ}
    (lc : δ⁻¹*a/m * (k/m)^4 ≲[b] c) (sc : a * (m/k) ≲[b] c)
    (l : 80 ≤ n := by decide) :
    Above b (c * mass W u ^ 2) (tp u (paint A u)) := by
  let C := ∫ η, φ η ^ 2
  have p : 0 < C := integral_pos_of_integrable_nonneg_nonzero hφ.square.cd.continuous
    (hφ.square.cd.continuous.integrable_of_hasCompactSupport hφ.square.compact)
    (fun _ => sq_nonneg _) (pow_ne_zero 2 h0)
  have r : 1 ≲ C := by ugrow [p]
  have e := (((h.lower l).ready.and hb).and hw.kp).mono fun t => freeze t.1.1 t.1.2 hφ t.2
  have lower := Above.ball h.kp e.left (lens_support h.toStow)
    ((h.lower l).lens_cost hs (hφ.tune b hw.kp) hw hu)
  have err := change_cost (h.trail l) (hw.mono h.kp mk) hu hφ hw.kp
  apply Above.of_smul (y:=m^4 * C) (hw.kp.mono fun t => mul_pos (pow_pos t _) p)
  refine Above.congr ?_ e.right
  exact (lower.mono (by ugrow [lc, r, hw.kp])).add (.of_bound (by ugrow [err, sc, r]))

end Ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj
