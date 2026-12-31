module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard.CkTunes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard.CkLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoBeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# The dangerous source

Given a field and an actual slow background, we cut out from the
nonlinearity the terms that may pollute high frequencies. This source
is quadratically small; we show how to approximate it by Taylor terms
so as to apply the coloring rules.

We can then solve the **reconstruction equation** for the high field
(the field taking the two primary inputs plus light-treated sources).
This is a simple fixed point with a strict gain on the ball.

The delicate point is what to say **after** reconstruction. Using light
transport and the coloring induction we obtain the Forecast certificate,
now without any coupled induction or fixed point issues. In particular,
certain prices *have already been paid by sources*, so can be used freely
in solving the primary equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix CArith Ultra.ShowStd Ultra.UPar

section
open Ultra Param WJ EAlg Filter Finset
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

@[upar_def] def pivot : Hy ℝ := 0.25 * b0 * S

variable [Clock] [Drum]

/-- Enlarged state for coefficient comparisons: at the slow field
but with environment from the actual field. -/
def plus : Hy (Fld → Fld → V 4 → State) :=
  fun n u x => (env u x, j2 (Z n) x)

def resid : Hy ((V 4 → State) → Fld) :=
  coat Reduced.form.resid

def danger : Hy (Fld → Fld → Fld) :=
  fun n u => lWave n (u - Z n) - resid (state u) + resid (plus n u)

def Mild (n u : Hy Fld) : Prop :=
  ValidN n ∧ Ch 1 pivot (u - Z n)

variable {n u : Hy Fld} {p a c : Hy ℝ}

omit [Clock] [Drum] in
lemma satin_resid : Satin Reduced.form.resid :=
  fun _ h => Reduced.form_resid_cd contDiffAt_id h

variable [ClockOK] [DrumOK] [CbLow]

lemma wave (hn : ValidN n) (hu : Ch p a u) (ge : Ev (b0 ≤ p)) :
    Ch p (a - 2 * p) (lWave n u) := by
  have := Ch.bilinear (LC.residL _ _) (hn.ch_lc.mono_p ge) (hu.j2 (by upar [ge]))
  simpa only [zero_add] using! this

lemma wave_path [Scale] {n u : Hy (ℝ → Fld)} (hn : ChPath c n) (hu : ChPath c u)
    (valid : ∀ t : Hy ℝ, Lim t → ValidN (n t))
    (fields : ∀ t : Hy ℝ, Lim t → Ch 1 a (u t))
    (sa : Std YY a) :
    ChPath c (fun t => lWave (n t) (u t)) := by
  intro x hx zn
  let := hx.ok.fact
  exact Regular.bilinear (LC.residL _ _) (hn.lc valid x hx zn)
    (hu.j2 fields (.const _) sa (.of_forall zero_le_one) x hx zn)

omit [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] in
lemma jet_sub {v : Hy Fld} (hu : Ev (ContDiff ℝ ∞ u)) (hv : Ev (ContDiff ℝ ∞ v)) :
    Ev (j2 (u - v) = j2 u - j2 v) :=
  (hu.and hv).mono fun h => funext fun _ =>
    (j2_sub_germ (h.1.contDiffAt.of_le (by decide)) (h.2.contDiffAt.of_le (by decide))).eq_of_nhds

namespace Mild
variable (h : Mild n u)
include h

lemma button : Buttoned 1 u := by
  refine ⟨.const _, .of_forall zero_le_one, ?_, ?_⟩
  · exact ((h.2.mono_cost (by upar)).add (h.1.ch_z.mono_p (by upar))).congr
      (.of_forall (sub_add_cancel _ _))
  · intro _ x hx
    let := hx.ok.fact
    refine (h.1.buttoned.firm hx).perturb (a := pivot - 2) (by upar) (by upar)
      (((h.2.typed hx).jet (.const 2)).mono_each (.of_forall ?_))
    intro _ i hi
    simpa using sub_le_sub_left (by exact_mod_cast hi : (i : ℝ) ≤ 2) (pivot)

lemma jets : Ch 1 (pivot - 2) (j2 u - j2 (Z n)) :=
  ((h.2.j2 (.of_forall zero_le_one)).mono_cost (by upar)).congr
    (jet_sub h.button.ch.1 h.1.z_cd)

lemma sensor : Ch 0 (pivot - 2) (env u - env (Z n)) :=
  Ch.mk (((env_cd u).and (env_cd _)).mono fun h => h.1.sub h.2) fun _ hx =>
    env_lip hx.alive (h.button.snug hx).ready (h.1.buttoned.snug hx).ready
      fun _ e => (h.jets.fst.typed (e.inCh hx.alive)).val

lemma diff : Ch b0 (pivot - 2) (plus n u - state (Z n)) :=
  ((h.sensor.mono_p (by upar)).prodMk .zero).congr
    (.of_forall (by
      intro
      exact funext fun _ => Prod.ext rfl (sub_self _).symm))

lemma plus_base : Base b0 (plus n u) :=
  ⟨(h.button.ch_env.mono_p (by upar)).prodMk h.1.buttoned.ch_state.snd,
    fun hx => warm_state (env_lim hx.alive (h.button.snug hx).ready)
      (h.1.buttoned.firm hx).lim (h.1.buttoned.firm hx).good⟩

lemma extra : Ch b0 0 (resid (plus n u)) := satin_resid.ch h.plus_base

lemma crude : Ch 1 0 (danger n u) :=
  (((wave h.1 h.2 (by upar)).mono_cost (by upar)).sub (satin_resid.ch (base h.button))).add
    (h.extra.mono_p (by upar))

lemma correct [Scale] {x : Hy (V 4)} (hx : InCh x) :
    Ev (accel u =ᶠ[𝓝 x] resid (state u)) :=
  ((accel_germ u x).and (satin_resid.germ (base h.button) hx)).mono
    fun h => h.1.trans h.2.symm

lemma glaze : Glaze (pivot - 2) (rows (plus n u) - rows (state (Z n))) :=
  fun k i j =>
    ((satin_row k i j).change (base h.1.buttoned) h.plus_base
      (by upar) (by upar) h.diff).map Complex.ofRealCLM

end Mild

lemma danger_path [Scale] {n u : Hy (ℝ → Fld)}
    (hn : ChPath c n) (hu : ChPath c u)
    (h : ∀ t : Hy ℝ, Lim t → Mild (n t) (u t)) :
    ChPath c (fun t => danger (n t) (u t)) := by
  refine .add (.sub (wave_path hn (hu.sub hn.z) (fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2) (by upar))
    (satin_resid.path (fun t ht => base (h t ht).button)
      (hu.state fun t ht => (h t ht).button))) ?_
  exact satin_resid.path (fun t ht => (h t ht).plus_base)
    ((hu.env fun t ht => (h t ht).button).prodMk
      (hn.z.j2 (fun t ht => (h t ht).1.ch_z) (.const _) (.const _) (by upar)))

end

section
open Ultra Param WJ EAlg Filter Finset
open scoped ContDiff FastInstances

/-! ## Taylor costs -/

variable [Clock] {I : Type} [Fintype I] {a : Hy (Rows I)} {d e : Hy ℝ}

omit [Fintype I] in
lemma Glaze.weaken (h : Glaze e a) (le : Ev (d ≤ e)) : Glaze d a :=
  fun n i j => (h n i j).mono_cost le

variable {v : Hy (V 4 → I → ℂ)}

lemma ch_axis (h : Ch 1 d v) (j : Cc.JetIx I) :
    Ch 1 (d - 2) (fun x => diffJet x v j) :=
  (((h.j2 (.of_forall zero_le_one)).map (coord j)).mono_cost (by upar)).congr
    (h.1.mono fun cd => funext fun _ =>
      congrFun (diffJet_eq (cd.contDiffAt.of_le (by decide))).symm j)

lemma times {J : Type} {f : Hy (V 4 → ℂ)} {g : Hy (V 4 → J → ℂ)}
    (hf : Ch 1 e f) (hg : ∀ i, Ch 1 d (fun x => g x i)) (s : Finset J) :
    Ch 1 (e + s.card * d) (fun x => f x * ∏ i ∈ s, g x i) := by
  induction s using cons_induction with
  | empty =>
    simpa only [prod_empty, mul_one, card_empty, Nat.cast_zero, zero_mul, add_zero] using! hf
  | cons i s h ih =>
    simp only [prod_cons, card_cons]
    exact (((hg i).mul ih).mono_cost
      (.of_forall (by intro; push_cast; exact le_of_eq (by ring)))).congr
      (.of_forall (funext fun _ => mul_left_comm ..))

lemma Glaze.cost (h : Glaze e a) (hv : Ch 1 d v) (pos : Ev (2 ≤ d)) (m n : ℕ) :
    Ch 1 (e + m * (d - 2)) (diagonal (Icc m n) a v) := by
  refine .short_sum fun k hk => .short_sum fun i _ => .pi fun j => ?_
  have coat := (h k i j).mono_p (by upar : Ev (b0 ≤ 1))
  unfold atom
  refine (times coat (fun l => ch_axis hv (i l)) univ).mono_cost (pos.mono fun le => ?_)
  rw [card_univ, Fintype.card_fin]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_Icc.mp hk).1) (sub_nonneg.mpr le))

end

section
open scoped Ultra.Grow
open Ultra Param EAlg WJ Filter Finset
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

lemma segment [Scale] [Fact Scale.Ok] {s : Hy State} {j : Hy (Jet2 (Ten ℝ))}
    (h : Warm State.Good s) (cost : ‖j‖ ≲[sub] hh ^ (pivot - 2))
    (k : ℕ) :
    Ev (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ k Reduced.form.resid (s + t • (0, j)) ∧
      ‖iteratedFDeriv ℝ k Reduced.form.resid (s + t • (0, j))‖ ≤ hh ^ (-1 : ℝ)) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have m : Mic (pivot - 2) s (s + t • (0, j)) := by
    refine .of_pos (by upar) (by upar) ?_
    have le : Ev (|t| ≤ 1) := ht.mono fun h => (abs_of_nonneg h.1).le.trans h.2
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    refine (Budget.Bound.of_le (.of_forall (by intro; positivity)) ?_).trans cost
    exact le.mono fun le => by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) le
  have b := ((h.perturb m.tiny).typed (.const _) state_resid_cd).jet (.const k)
  have bd := b.2 k (.of_forall le_rfl)
  simp only [mul_zero, sub_zero] at bd
  have ok : Scale.Ok := Fact.out
  have lt := (ok.rpow_lt_rpow (.const 0) (.const (-1))).mpr (.of_forall (by norm_num))
  exact b.1.and (by vgrow [bd, lt, ok.rpow_pos (-1)])

def Deep (d : ℕ) : Prop :=
  4 ≤ d ∧ Ev (2 * (S : ℝ) ≤ -1 + pivot / 2 * ((d + 1 : ℕ) : ℝ))

lemma exists_deep : ∃ d, Deep d := ⟨10 ^ 30, by norm_num, by upar⟩

lemma tiny_tail [Scale] [Fact Scale.Ok] {j : Hy (Jet2 (Ten ℝ))}
    (cost : ‖j‖ ≲[sub] hh ^ (pivot - 2))
    {d : ℕ} (hd : Deep d) :
    Ev (hh ^ (-1 : ℝ) * ‖j‖^(d + 1) / (d + 1).factorial ≤ hh ^ (2 * (S : ℝ))) := by
  have ok : Scale.Ok := Fact.out
  have lt : hh ^ (pivot - 2) ≺[sub] hh ^ (pivot / 2) :=
    (ok.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
  have le : Ev (‖j‖ ≤ hh ^ (pivot / 2)) := by vgrow [cost, lt, ok.rpow_pos (pivot / 2)]
  filter_upwards [ok.pos, ok.lt_one, le, hd.2] with i pos one le hi
  refine (div_le_self (by positivity) (by exact_mod_cast (d + 1).factorial_pos)).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge pos one.le hi)
  rw [Real.rpow_add pos, Real.rpow_mul_natCast pos.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) (by positivity)

variable [Clock] [ClockOK] {x : Hy (V 4)}

lemma Base.model [Scale] {p : Hy ℝ} {y : Hy (V 4 → State)}
    (h : Base p y) (hx : InCh x) (d : ℕ) :
    Ev ((rows y).Model Reduced.form (y x) x d) :=
  (eventually_all_finite (Set.finite_le_nat d)).mpr fun k _ =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (satin_row k i j).eq h hx

variable [Drum] [DrumOK] [CbLow]

def principal (d : ℕ) : Hy (Fld → Fld → CFld) :=
  fun n u => diagonal (Icc 2 d) (rows (state (Z n))) (toCFld (u - Z n))

def correction (d : ℕ) : Hy (Fld → Fld → CFld) :=
  fun n u => diagonal (Icc 1 d) (rows (plus n u) - rows (state (Z n))) (toCFld (u - Z n))

namespace Mild

variable {n u : Hy Fld} (h : Mild n u)
include h

lemma state_shift :
    Ev (∀ x, plus n u x + (0, j2 (u - Z n) x) = state u x) :=
  (jet_sub h.button.ch.1 h.1.z_cd).mono fun e x => by
    rw [e]
    exact Prod.ext (add_zero _) (add_sub_cancel _ _)

lemma point [Scale] (hx : InCh x) {d : ℕ} (hd : Deep d) :
    Ev (‖toCFld (danger n u) x - principal d n u x - correction d n u x‖ ≤ hh ^ (2 * (S : ℝ))) := by
  have := hx.ok.fact
  have baseZ := base h.1.buttoned
  have cost : ‖j2 (u - Z n) x‖ ≲[sub] hh ^ (pivot - 2) :=
    (((h.2.j2 (.of_forall zero_le_one)).typed hx).mono_cost (by upar)).val
  have hd' : 1 ≤ d := le_trans (by decide) hd.1
  filter_upwards [baseZ.model hx d, h.plus_base.model hx d,
    (baseZ.warm hx).ev_state, segment (h.plus_base.warm hx) cost (d + 1),
    h.2.1, tiny_tail cost hd, (h.1.atZ hx).lc_eq, satin_resid.eq (base h.button) hx,
    satin_resid.eq h.plus_base hx, h.state_shift]
    with i ma mb good seg cd cap lc act plus shift
  have key := (tail_bound ma mb (Reduced.form_smoothAt good)
    (fun t ht => (seg t ht).1) (fun t ht => (seg t ht).2)
    hd' (diffJet_complexify (cd.contDiffAt.of_le (by decide)))).trans cap
  rw [shift, ← lc, ← act, ← plus] at key
  exact key

lemma glaze_main : Glaze 0 (rows (state (Z n))) := (base h.1.buttoned).matte

lemma ch_main (d : ℕ) : Ch 1 (2 * (pivot - 2)) (principal d n u) :=
  (h.glaze_main.cost h.2.cfld (by upar) _ _).mono_cost (by upar)

lemma ch_correction (d : ℕ) : Ch 1 (2 * (pivot - 2)) (correction d n u) :=
  (h.glaze.cost h.2.cfld (by upar) _ _).mono_cost (by upar)

lemma remainder {d : ℕ} (hd : Deep d) :
    Ch 1 (2 * S) (toCFld (danger n u) - principal d n u - correction d n u) :=
  have crude := (h.crude.cfld.sub ((h.ch_main d).mono_cost (by upar))).sub
    ((h.ch_correction d).mono_cost (by upar))
  (crude.legal (.const _)).sharpen (by upar) fun _ hx =>
    .of_le (.of_forall (norm_nonneg _)) (h.point hx hd)

lemma expansion : Expansion (rows (state (Z n))) (toCFld (u - Z n)) (toCFld (danger n u)) := by
  obtain ⟨d, hd⟩ := exists_deep
  exact ⟨h.glaze_main, _, _, hd.1, h.glaze.weaken (by upar), h.remainder hd⟩

lemma quadratic : Ch 1 (2 * (pivot - 2)) (danger n u) := by
  obtain ⟨d, hd⟩ := exists_deep
  have c : Ch 1 (2 * (pivot - 2)) (toCFld (danger n u)) :=
    ((((h.remainder hd).mono_cost (by upar)).add (h.ch_correction d)).add
      (h.ch_main d)).congr (.of_forall (by intro; simp only [Pi.sub_apply, sub_add_cancel]))
  exact c.rfld

end Mild

end

section
open Ultra Param
open scoped ContDiff Topology FastInstances

/-! ## Setting up the reconstruction -/

/-- Data given by the outer problem. -/
structure Seed where
  R : Fld
  f : Fld
  w : Terms

/-- Input including primary fields (pinned and red). -/
structure Lift extends Seed where
  P : Fld
  J : Fld

/-- Including the high field. -/
structure Run extends Lift where
  H : Fld

abbrev Primary := Fld × Fld
def inject (z : Seed) (pj : Primary) : Lift := ⟨z, pj.1, pj.2⟩

variable [Cal.Device] [Drum] [Built] [Badges] [Ribbons] {c : Hy ℝ}

structure Allowed (z : Hy Seed) : Prop where
  force : Force A z.R
  impulse : Ch 1 (10 * S) z.f
  signal : SignalBall 0 z.w

structure Ready (z : Hy Lift) : Prop extends Allowed z.toSeed where
  pin : pBall 0 z.P
  red : jBall 0 z.J

structure Small (z : Hy Run) : Prop extends Ready z.toLift where
  ch_H : Ch 1 pivot z.H

section
variable [Scale]

structure SeedPath (c : Hy ℝ) (z : Hy (ℝ → Seed)) : Prop where
  alive : Alive c
  path_R : ChPath c (fun t => (z t).R)
  path_f : ChPath c (fun t => (z t).f)
  path_w : SignalPath c (fun t => (z t).w)

structure LiftPath (c : Hy ℝ) (z : Hy (ℝ → Lift)) : Prop
    extends SeedPath c (fun t => (z t).toSeed) where
  path_P : ChPath c (fun t => (z t).P)
  path_J : ChPath c (fun t => (z t).J)

structure Stream (c : Hy ℝ) (z : Hy (ℝ → Run)) : Prop
    extends LiftPath c (fun t => (z t).toLift) where
  path_H : ChPath c (fun t => (z t).H)
  small (t : Hy ℝ) : Lim t → Small (z t)

end

omit [Drum] [Built] [Badges] [Ribbons] in
lemma Allowed.path [Scale] {z : Hy Seed} (h : Allowed z) (ac : Alive c) :
    SeedPath c (fun _ => z) :=
  ⟨ac, .const (by upar) h.force.1, .const (by upar) h.impulse,
    fun j => .const (.const _) (h.signal j)⟩

lemma Ready.path [Scale] {z : Hy Lift} (h : Ready z) (ac : Alive c) :
    LiftPath c (fun _ => z) :=
  ⟨h.toAllowed.path ac, .const (by upar) h.pin.1, .const (by upar) h.red.1⟩

variable [Servo]

def bg : Hy (Run → Fld) :=
  fun z => softN z.R

def whole : Hy (Run → Fld) :=
  fun z => pickup (Bsoft z.R) z.H

def high : Hy (Run → Fld) :=
  fun z => whole z - Z (bg z)

def hot : Hy (Run → Fld) :=
  fun z => danger (bg z) (whole z)

def source : Hy (Run → Fld) :=
  fun z => z.R + z.f + hot z

variable [Soft]

namespace Small
variable {z : Hy Run} (h : Small z)
include h

lemma soft : SoftLaw z.R := Soft.law h.force

lemma valid : ValidN (bg z) := h.soft.valid

lemma mix : Ch 1 0 (Bsoft z.R - z.H) :=
  (h.soft.bound.mono_p (by upar)).sub (h.ch_H.mono_cost (by upar))

variable [ClockOK]

lemma v : Ch b pivot (Vsoft z.R) :=
  h.soft.v_bound.sharpen (.const _) (by upar) (by upar) fun x hx =>
    (Scaled.now h.soft.v_close x hx).val.trans (hx.ok.rpow_le (by upar))

variable [CbLow] [DrumOK]

lemma slow : Ch b pivot (high z - z.H) := by
  have eq : Ev (low b (Bsoft z.R - z.H) - Z (bg z) = high z - z.H) :=
    .of_forall (by intro; unfold high whole pickup; abel)
  have init : Ch b 0 (low b (Bsoft z.R - z.H) - Z (bg z)) :=
    (h.mix.low (.const _) (by upar)).sub (h.valid.ch_z.mono_p (by upar))
  have model := h.v.sub (h.ch_H.low (.const _) (by upar : Ev (0 < b)))
  refine (Ch.mk init.1 ?_).congr eq
  intro _ x hx
  have g := (low_at (.const _) (by upar : Ev (0 < b)) hx.alive).sub
    (fun _ _ => h.soft.bound.1.mono fun cd => cd.continuous.continuousAt)
    (fun _ _ => h.ch_H.1.mono fun cd => cd.continuous.continuousAt)
  refine (model.typed hx).congr (g.mono fun e => Filter.Eventually.mono e fun y e => ?_)
  exact (congrArg (· - Z (bg z) y) e).trans (sub_right_comm ..)

lemma mild : Mild (bg z) (whole z) :=
  ⟨h.valid, ((h.slow.mono_p (by upar)).add h.ch_H).congr (.of_forall (sub_add_cancel _ _))⟩

lemma ch_high : Ch 1 pivot (high z) := h.mild.2

lemma ch_hot : Ch 1 (2 * (pivot - 2)) (hot z) := h.mild.quadratic

lemma ch_source : Ch 1 A (source z) :=
  ((h.force.1.mono_p (by upar)).add (h.impulse.mono_cost (by upar))).add
    (h.ch_hot.mono_cost (by upar))

end Small

namespace Stream

variable [Scale] {z : Hy (ℝ → Run)} (h : Stream c z)
include h

lemma path_bg : ChPath c (fun t => bg (z t)) :=
  (Soft.path h.alive (fun t ht => (h.small t ht).force) h.path_R).1

variable [ClockOK] [CbLow] [DrumOK]

lemma path_hot : ChPath c (fun t => hot (z t)) := by
  refine danger_path h.path_bg ?_ (fun t ht => (h.small t ht).mild)
  have bs := (Soft.path h.alive (fun t ht => (h.small t ht).force) h.path_R).2.1
  exact h.path_H.add ((bs.sub h.path_H).low (.const _) (by upar) (.const _)
    (fun t ht => (h.small t ht).mix))

lemma path_source : ChPath c (fun t => source (z t)) :=
  (h.path_R.add h.path_f).add h.path_hot

end Stream

end

section
open Ultra Param Test
open scoped FastInstances

/-! ## Soft prices -/

variable [Clock] [Drum] [Scale]
  {f g : Hy Fld} {j : Hy Beam} {a d r : Hy ℝ}

lemma ping_plane (hx : InCh j.x) (sd : Std YY d) :
    Ping plane (toCFld f) j d ↔ FoundR 0 f j.x j.k d :=
  ⟨fun p => (found_toCFld hx.ok).mp p.wf,
   fun h => ⟨hx, sd, (found_toCFld hx.ok).mpr h⟩⟩

namespace Ping

variable {l : Test}

lemma of_radd (p : Ping l (toCFld (f + g)) j d) :
    Ping l (toCFld f) j d ∨ Ping l (toCFld g) j d :=
  of_add (p.congr (.of_forall (funext fun _ => map_add includeTen ..)))

lemma of_rsub (p : Ping l (toCFld (f - g)) j d) :
    Ping l (toCFld f) j d ∨ Ping l (toCFld g) j d :=
  of_sub (p.congr (.of_forall (funext fun _ => map_sub includeTen ..)))

variable [ClockOK] [FocusTheory]

lemma disk {m : Hy ℕ} (p : Ping plane (toCFld f) j d) (fr : Freq j.k r)
    (h : DiskJet m 0 a f) (sm : Std YY m) (sa : Std YY a) :
    Ev (a + m * r ≤ d) := by
  have := FocusTheory.decay ((ping_plane p.hx p.std).mp p) p.ok
    (.const _) (.of_forall le_rfl) p.std (.const _) sa sm
    (fun y t => Scaled.now h y (p.hx.mic t)) fr.1 fr.2.2
  simpa only [max_self, mul_zero, sub_zero, add_zero] using this

omit [FocusTheory] in
lemma of_soft [CbLow] (p : Ping plane (toCFld (CPU.low b f)) j d) (h : Legal f) :
    Ping plane (toCFld f) j d :=
  (ping_plane p.hx p.std).mpr <|
    (low_at (.const b) (by upar) p.hx.alive).found ((ping_plane p.hx p.std).mp p)
      (.const _) (.of_forall le_rfl) (by upar) p.std ((h.mic p.hx).mod p.ok)

end Ping
end

section
open Ultra Param Test
open scoped FastInstances

variable [Cal.Device] [ClockOK] [Drum] [DrumOK] [CbLow]
  [Built] [Badges] [Ribbons] [Servo] [Soft]
  [FocusTheory] [Scale]

/-- To price the crossover to the soft field, we reduce to replaying
a (low) price on the high field. -/
lemma Small.cross {z : Hy Run} {j : Hy Beam} {d r : Hy ℝ} {u v : ℝ}
    (h : Small z)
    (p : Ping plane (toCFld (high z - z.H)) j d)
    (fr : Freq j.k r) (fu : Freq0 r u) (price : Price0 d v)
    (hi : cutoff ≤ u) :
    u ≤ v ∨ (Ev (r ≤ b) ∧ Ping plane (toCFld z.H) j d) := by
  have lo := p.low fr h.slow.cfld (by upar) (by unfold b; norm_num)
  have eq : Ev (high z - z.H = low b (Bsoft z.R - z.H) - Z (bg z)) :=
    .of_forall (by intro; unfold high whole pickup; abel)
  rcases (p.congr (eq.mono (congrArg toCFld))).of_rsub with g | g
  · rcases (g.of_soft (h.mix.legal (.const _))).of_rsub with g | g
    · have d₀ := g.disk fr h.soft.healthy std_health (.const _)
      have eqh : Ev ((health : ℝ) * r = ((S : ℝ) - 1000) * r) :=
        (show Ev ((health : ℝ) = (S : ℝ) - 1000) by upar).mono (congrArg (· * r))
      have d₁ : Ev (r * S - 1000 ≤ d) := by upar [d₀, lo, eqh]
      exact .inl (by carith [d₁, fu, price])
    · exact .inr ⟨lo, g⟩
  · have := g.low fr h.valid.ch_z.cfld (.const _) positive.le
    exfalso
    carith [this, cutoff_gap, fu, hi]

end

section
open Ultra Param
open scoped FastInstances

variable [Clock]

/-- A convenience wrapper for our uses of the solver. Parameter paths
are denoted by `Q`; we want a solution preserving them. -/
lemma strict [ClockOK] {D E : Type} [AddCommGroup E] [Module ℝ E]
    {B : Hy ℝ → Hy E → Prop}
    {P : [Scale] → Hy ℝ → Hy (ℝ → E) → Prop}
    {a : Hy ℝ} (h : Sound B P) (sa : Std YY a)
    (good : Hy D → Prop) (Q : [Scale] → Hy ℝ → Hy (ℝ → D) → Prop)
    (f : Hy (D → E → E))
    (const : ∀ [Scale] {c : Hy ℝ} {r : Hy D}, good r → Alive c → Q c (fun _ => r))
    (gain : ∀ {r : Hy D} {x : Hy E}, good r → B a x → B (a + 1) (f r x))
    (path : ∀ [Scale] {c : Hy ℝ} {r : Hy (ℝ → D)} {z : Hy (ℝ → E)},
      Q c r → P c z → (∀ t : Hy ℝ, Lim t → good (r t) ∧ B a (z t)) →
      P c (fun t => f (r t) (z t))) :
    ∃ sol : Hy (D → E),
      (∀ {r : Hy D}, good r → B a (sol r) ∧
        ∀ d : Hy ℝ, Std YY d → B d (sol r - f r (sol r))) ∧
      ∀ [Scale] {c : Hy ℝ} {r : Hy (ℝ → D)}, Alive c → Q c r →
        (∀ t : Hy ℝ, Lim t → good (r t)) → P c (fun t => sol (r t)) := by
  have s : Std YY (a + 1) := by show_std [sa]
  obtain ⟨sol, mem, eq, p⟩ := h.solve good f 1 sa (.const 1) (by upar)
    (fun _ g _ b => h.mono s sa (by upar) (gain g b))
    (fun _ g _ _ ac _ b z => path (const g ac) z fun t ht => ⟨g, b t ht⟩)
    (fun _ g _ b => h.sub s (gain g b) (gain g (h.zero sa)))
  exact ⟨sol, fun g => ⟨mem _ g, fun _ sd => h.symm sd (eq _ g _ sd)⟩,
    fun ac q g => p _ ac _ g fun _ b z => path q z fun t ht => ⟨g t ht, b t ht⟩⟩

variable {f g : Hy Fld} {n : Hy Fld} {d : Hy ℝ}

def Dust (f : Hy Fld) := ∀ d : Hy ℝ, Std YY d → Ch 1 d f

lemma Dust.add (h : Dust f) (k : Dust g) : Dust (f + g) :=
  fun d s => (h d s).add (k d s)

lemma Dust.sub (h : Dust f) (k : Dust g) : Dust (f - g) :=
  fun d s => (h d s).sub (k d s)

lemma Dust.congr (h : Dust f) (e : Ev (f = g)) : Dust g :=
  fun d s => (h d s).congr e

section
variable [Drum] [ClockOK] [BoxChartAPI] [Scale] {l : Test} {j : Hy Beam}

lemma Ping.dust (p : Ping l (toCFld f) j d) (h : Dust f) : False := by
  have s : Std YY (d + 1) := by show_std [p.std]
  exact ev_const.mp (by upar [p.price (h _ s).cfld s])

lemma Ping.shift (p : Ping l (toCFld f) j d) (h : Dust (f - g)) :
    Ping l (toCFld g) j d :=
  have q : Ping l (toCFld ((f - g) + g)) j d :=
    p.congr (.of_forall (congrArg _ (sub_add_cancel ..).symm))
  q.of_radd.resolve_left (fun r => r.dust h)
end

lemma Legal.plus (h : Legal f) (k : Legal g) : Legal (f + g) := by
  obtain ⟨_, s, f⟩ := h
  obtain ⟨_, t, g⟩ := k
  exact ⟨_, s.map₂ t min,
    (f.mono_cost (.of_forall (min_le_left ..))).add
      (g.mono_cost (.of_forall (min_le_right ..)))⟩

lemma Legal.minus (h : Legal f) (k : Legal g) : Legal (f - g) := by
  obtain ⟨_, s, g⟩ := k
  simp only [sub_eq_add_neg]
  exact h.plus (g.neg.legal s)

lemma Legal.win {y : Hy CFld} (h : Legal y) [Scale] {c : Hy ℝ} :
    WaveWindow c y := by
  obtain ⟨_, s, y⟩ := h
  exact y.waveWindow s

variable {G : Hy (Fld → CFld →ₗ[ℂ] CFld)} {fee : Hy ℝ} (law : GreenLaw G fee)

lemma Legal.green {y : Hy CFld} (h : Legal y) (vn : ValidN n)
    (law : GreenLaw G fee) : Legal (G n y) := by
  obtain ⟨_, s, y⟩ := h
  exact (law.ch vn s y).legal (s.map₂ law.fee_std (· - ·))

include law

lemma Legal.back (h : Legal f) (vn : ValidN n) :
    Legal (restrictG (G n) f) := by
  obtain ⟨_, s, f⟩ := h.cfld.green vn law
  exact f.rfld.legal s

lemma Dust.back (h : Dust f) (vn : ValidN n) : Dust (restrictG (G n) f) := by
  intro d s
  have sd : Std YY (d + fee) := s.map₂ law.fee_std (·+·)
  exact ((law.ch vn sd (h _ sd).cfld).rfld).mono_cost (by upar)

lemma back_eq : Ev (toCFld (restrictG (G n) f) = G n (toCFld f)) :=
  law.conj.mono fun h => toCFld_restrictG (h _) _

lemma Ping.back [Drum] [Scale] {l : Test} {b : Hy Beam}
    (p : Ping l (toCFld (restrictG (G n) f)) b d) :
    Ping l (G n (toCFld f)) b d :=
  p.congr (back_eq law)

lemma path_back [Scale] {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Fld)} {c : Hy ℝ}
    (ac : Alive c) (sd : Std YY d)
    (h : ∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ Ch 1 d (f t))
    (hn : ChPath c n) (hf : ChPath c f) :
    ChPath c (fun t => restrictG (G (n t)) (f t)) :=
  (law.path ac sd (fun t ht => ⟨(h t ht).1, (h t ht).2.cfld⟩) hn hf.cfld).rfld

end

section
open Ultra Param Test
open scoped FastInstances

variable [Clock] [Drum]
  {n f : Hy Fld} {y : Hy CFld} {d r : Hy ℝ} {j : Hy Beam}

lemma light_ping [Scale] {k : Hy Beam} {s : Hy ℝ}
    (l : LightStep y j k r s d) (sd : Std YY d) :
    Ping bent y j (d + packetFee) :=
  ⟨l.chamber, by show_std [sd], l.narrow⟩

variable [GreenOps] [Ribbons] [Built] [Badges] [DemuxAPI]

lemma Ping.g0_band [Scale] (p : Ping bent (green0 n y) j d)
    (vn : ValidN n) (h : Legal y) (fr : Freq j.k r) :
    Ev (0.445 ≤ r) := by
  obtain ⟨_, _, _, l⟩ := green0_narrow vn h.win p.hx p.std p.box
  upar [l.high, fr.unique p.ok l.freq']

variable [GreenAPI] [ClockOK] [BoxChartAPI] [FocusTheory]

lemma Ping.g0_high [NarrowAPI] [Scale] (p : Ping plane (green0 n y) j d)
    (vn : ValidN n) (h : Legal y) (fr : Freq j.k r) :
    Ev (0.445 ≤ r) := by
  obtain ⟨_, fr, q⟩ := p.bend_of (h.green vn green0_law) fr fun _ _ q fr =>
    .inr (by upar [q.g0_band vn h fr])
  exact q.g0_band vn h fr

lemma g0_vanish (vn : ValidN n) (h : Force A f) :
    Dust (restrictG (green0 n) f) := by
  have hf : Legal (toCFld f) := (h.1.mono_p (by upar)).cfld.legal (by upar)
  intro _ s
  refine Ch.rfld ((hf.green vn green0_law).test bent s ?_)
  intro _ _ _ p
  obtain ⟨_, _, _, l⟩ := green0_narrow vn hf.win p.hx p.std p.box
  have lo := (light_ping l p.std).low_box l.freq h.1.cfld (by upar)
    (by unfold b; norm_num) (by unfold b; norm_num)
  upar [lo, l.high, l.range]

end

section
open Ultra Param Test
open scoped FastInstances

/-! ## Solving for the high field -/

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges] [Servo] [GreenOps]

def fringe : Hy (Run → Fld) :=
  fun z => restrictG (green0 (bg z)) (z.R + z.f)

def rebuild : Hy (Run → Fld) :=
  fun z => z.P + z.J + restrictG (green0 (bg z)) (source z)

structure Stable (z : Hy Run) : Prop extends Small z where
  steady : Dust (z.H - rebuild z)

structure Builder (H : Hy (Lift → Fld)) : Prop where
  stable {z : Hy Lift} : Ready z → Stable ⟨z, H z⟩
  path [Scale] {c : Hy ℝ} {z : Hy (ℝ → Lift)} :
    LiftPath c z → (∀ t : Hy ℝ, Lim t → Ready (z t)) → ChPath c (fun t => H (z t))

variable [Soft] [ClockOK] [GreenAPI]
  {z : Hy Run}

section
variable [DrumOK] [CbLow]

omit [GreenOps] [GreenAPI] in
lemma Small.legal (h : Small z) : Legal (source z) :=
  h.ch_source.legal (by upar)

lemma Stream.path_rebuild [Scale] {z : Hy (ℝ → Run)} {c : Hy ℝ}
    (h : Stream c z) :
    ChPath c (fun t => rebuild (z t)) :=
  (h.path_P.add h.path_J).add
    (path_back green0_law h.alive (by upar)
      (fun t ht => ⟨(h.small t ht).valid, (h.small t ht).ch_source⟩)
      h.path_bg h.path_source)

end

variable [DemuxAPI] [BoxChartAPI] [FocusTheory]

lemma Small.fringe_cost (h : Small z) : Ch 1 (9 * S) (fringe z) := by
  simp only [fringe, map_add]
  exact (g0_vanish h.valid h.force _ (by upar)).add
    ((green0_law.ch h.valid (by upar) h.impulse.cfld).rfld.mono_cost (by upar))

variable [DrumOK] [CbLow]

lemma Small.rebuild_gain (h : Small z) :
    Ch 1 (pivot + 1) (rebuild z) := by
  refine ((h.pin.1.mono_cost (by upar)).add (h.red.1.mono_cost (by upar))).add ?_
  have eq : Ev (fringe z + restrictG (green0 (bg z)) (hot z) =
      restrictG (green0 (bg z)) (source z)) := .of_forall (map_add ..).symm
  exact ((h.fringe_cost.mono_cost (by upar)).add
    ((green0_law.ch h.valid (by upar) h.ch_hot.cfld).rfld.mono_cost (by upar))).congr eq

lemma exists_builder : ∃ H, Builder H := by
  obtain ⟨H, mem, path⟩ := strict (Ch.sound (by upar)) (a := pivot) (by upar) Ready LiftPath
    (fun z h => rebuild ⟨z, h⟩) Ready.path
    (fun r h => Small.rebuild_gain ⟨r, h⟩)
    (fun q p h => Stream.path_rebuild ⟨q, p, fun t ht => ⟨(h t ht).1, (h t ht).2⟩⟩)
  exact ⟨H, fun r => ⟨⟨r, (mem r).1⟩, (mem r).2⟩,
    fun q h => path q.alive q h⟩

variable [NarrowAPI]

lemma Stable.j_at_low [Scale] {j : Hy Beam} {d r : Hy ℝ}
    (h : Stable z) (p : Ping plane (toCFld z.H) j d)
    (fr : Freq j.k r) (lo : Ev (r ≤ b)) :
    Ping plane (toCFld z.J) j d := by
  rcases (p.shift h.steady).of_radd with pins | g
  · refine pins.of_radd.resolve_left (fun q => ev_const.mp ?_)
    upar [Shadow.self.plane h.pin h.pin.solid.legal q fr, lo]
  · have hi := (g.back green0_law).g0_high h.toSmall.valid h.toSmall.legal.cfld fr
    exact False.elim (ev_const.mp (by upar [lo, hi]))

variable [EventKit] [EventKitOK] {bank : Event.Bank} {clr : Event.Color}

/-- Base price: except for the pin and the light transport of
the dangerous source, fields have the natural Merit. -/
lemma Stable.base_merit (h : Stable z) :
    Merit bank False 1200 clr
      (toCFld (high z) - toCFld z.P - green0 (bg z) (toCFld (hot z))) := by
  let M : Hy Fld → Prop := fun f => Merit bank False 1200 clr (toCFld f)
  have cross : M (high z - z.H) := by
    have c := (h.toSmall.slow.cfld.mono_p (by upar)).solid (by upar)
    refine Merit.natural c ?_
    rintro _ _ _ _ _ p ⟨r, fr, _, fu⟩ price hi
    rcases h.toSmall.cross p fr fu price hi with done|⟨lo, q⟩
    · exact done
    · carith [price, fu, h.red.2.j_price (h.j_at_low q fr lo) fr]
  have j : M z.J := by
    refine Merit.natural h.red.solid ?_
    rintro _ _ _ _ _ p ⟨r, fr, _, fu⟩ price _
    carith [price, fu, h.red.2.j_price p fr]
  have ext : M (fringe z) := Merit.huge (h.toSmall.fringe_cost.cfld.mono_cost (by upar))
  have err : M (z.H - rebuild z) := Merit.huge (h.steady _ (by upar)).cfld
  refine (Merit.add (Merit.add cross err) (Merit.add j ext)).congr ?_
  have e := back_eq (n := bg z) (f := hot z) green0_law
  exact e.mono fun e => by
    rw [← e]
    unfold rebuild fringe source
    simp only [map_add, map_sub]
    abel

end

open Ultra Param Test Event
open scoped FastInstances

/-! ## Light transport of the certificates -/

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges]
  [EventKit] [EventKitOK]
  {bank : Bank} {c c' : Color} {u v s : ℝ} {j k : Hy Beam}

variable {f g : Hy CFld}

section
variable [Scale] {d r r' : Hy ℝ}

/-- The freedom to recolor a source getting through the elliptic
remainder comes from its absence on the elliptic plateau. -/
lemma move_track (l : LightStep f j k r r' d) (fu : Freq0 r' u)
    (src : Note j u) (dst : Note k u) (hi : 430 < u)
    (choice : c = c' ∨ beamSym k ≲[sub] hh ^ (-1.85 : ℝ))
    (t : Tracks (scene j.x) bank True c (tone j.k) v) :
    Tracks (scene k.x) bank False c' (tone k.k) v := by
  have ok := src.ch.ok
  rcases l.relation with eq|⟨cone, cone', sm, big⟩
  · change @j = @k at eq
    subst k
    rcases choice with rfl | rem
    · exact t.weaken
    · refine t.reframe False.elim fun _ _ few many ell => False.elim ?_
      have rev := (src.ell (ell (many trivial) (few.resolve_left id))).2
      exact ((ok.rpow_lt_rpow (.const _) (.const _)).mpr (by upar)) (rev.trans rem)
  · apply t.shift src.rules ((tone_iff dst).mpr hi)
    exact src.shift dst hi cone cone' (sm.of_le ok (by upar))
      (fun h => (big (by carith [fu, h])).of_le ok (by upar))
      (fun h => (big (by carith [fu, h])).of_le ok (by upar))

end

variable [ClockOK] [BoxChartAPI] [FocusTheory] [NarrowAPI]

lemma Merit.move (h : Merit bank True s c f) (sg : Solid g)
    (step : ∀ [Scale] {k : Hy Beam} {d : Hy ℝ}, Ping bent g k d →
      (c = c' ∨ beamSym k ≲[CPU.sub] hh ^ (-1.85 : ℝ)) ∧
        ∃ (j : Hy Beam) (r r' : Hy ℝ), LightStep f j k r r' d) :
    Merit bank False s c' g := by
  refine ⟨sg, ?_⟩
  intro _ l k d v p price cap
  cases l with
  | plane =>
      intro u sp cut
      obtain ⟨_, fr, _, fu⟩ := sp
      obtain ⟨k, fr, p⟩ := p.bend_of sg.legal fr fun _ _ q fr =>
        .inr (by
          obtain ⟨_, _, _, l⟩ := (step q).2
          upar [l.high, fr.unique q.ok l.freq'])
      obtain ⟨j, r, r', l⟩ := (step p).2
      obtain ⟨_, fr₁, q⟩ := (light_ping l p.std).unbend h.solid.legal l.freq
        (by upar [l.high, l.range])
      have upstream : Freq0 r u := by
        carith [fu, fr.unique p.ok l.freq', l.range, l.change_bound]
      exact (h.score q (by carith [price]) cap
        ⟨_, fr₁, l.range.mono And.right, upstream⟩ cut).weaken
  | bent =>
      intro _
      obtain ⟨ch, j, r, r', l⟩ := step p
      obtain ⟨u, sp⟩ := p.span sg.legal
      have dst := sp.note p.hx
      obtain ⟨_, fr, _, fu⟩ := sp
      have coarse : Freq0 r' u := by carith [fu, fr.unique p.ok l.freq']
      have upstream : Freq0 r u := by carith [coarse, l.range, l.change_bound]
      have src : Note j u := ⟨l.chamber, ⟨_, l.freq, upstream⟩, dst.cap⟩
      have hi : 430 < u := by carith [coarse, l.high]
      exact move_track l coarse src dst hi ch
        (h.score (light_ping l p.std) (by carith [price]) cap ((tone_iff src).mpr hi))

variable {n : Hy Fld}

omit [Drum] [Ribbons] [Built] [Badges] [EventKit] [EventKitOK]
  [ClockOK] [BoxChartAPI] [FocusTheory] [NarrowAPI] in
lemma Solid.transport (h : Solid f) (vn : ValidN n)
    {G : Hy (Fld → CFld →ₗ[ℂ] CFld)} (law : GreenLaw G packetFee) :
    Solid (G n f) := by
  obtain ⟨_, s, p, t⟩ := h
  exact ⟨_, s.map₂ law.fee_std (· - ·), by carith [p], law.ch vn s t⟩

variable [GreenOps] [GreenAPI]

lemma Merit.ell (h : Merit bank True s c f) (vn : ValidN n) :
    Merit bank False s c (elliptic n f) := by
  refine h.move (h.solid.transport vn elliptic_law) ?_
  intro _ k d p
  obtain ⟨box, r, fr, band⟩ := elliptic_narrow vn h.solid.legal.win p.hx p.std p.box
  exact ⟨.inl rfl, k, r, r, p.hx, .refl _, by upar [band], by upar [band],
    by upar, fr, fr, box, .inl rfl⟩

variable [DemuxAPI]

lemma Merit.light (h : Merit bank True s c f) (vn : ValidN n) :
    Merit bank False s c (green0 n f) :=
  h.move (h.solid.transport vn green0_law)
    (fun p => ⟨.inl rfl, green0_narrow vn h.solid.legal.win p.hx p.std p.box⟩)

lemma Merit.away (h : Merit bank True s c f) (vn : ValidN n) :
    Merit bank False s c' (green0 n f - elliptic n f) := by
  refine h.move ((h.light vn).solid.sub (h.ell vn).solid) ?_
  intro _ k d p
  obtain ⟨small, step⟩ := green0_sub_elliptic vn h.solid.legal.win p.hx p.std p.box
  exact ⟨.inr small, step⟩

open EAlg Ledger

variable [Servo] [Soft] [CbLow] [DrumOK]
  [Quartic] [Signals] [Touch] [TouchAPI] [StampOK] [RecipeSpec]

lemma Stable.forecast {z : Hy Run} (h : Stable z) (bank : Bank) :
    Forecast bank (bg z) z.P (high z) (hot z) := by
  have root : @Quartic.qRoot _ = (fun n => (recipe n).root : Hy (Fld → Terms → CFld)) :=
    RecipeSpec.root
  refine ⟨(recipe (bg z)), recipe_real, by rw [root]; exact .of_forall rfl, ?_⟩
  let p : Hy (Palette SymIx) :=
    setup (recipe (bg z)) bank.shelf z.P (toCFld (high z)) (toCFld (hot z))
  have vn := h.toSmall.valid

  have vm (o : Bool) (T : Arms) : Solid ((recipe (bg z)).vm (p.branch o) T) := by
    rcases Finset.eq_empty_or_nonempty T with rfl | ht
    · exact Solid.zero.congr (vm_empty.mono Eq.symm)
    have rates : RatesOK (fun _ => 0.24 * S) (p.branch o) := by
      have c := twig_cost bank.shelf h.pin o
      cases o <;> exact ⟨fun _ => by upar, c⟩
    refine (rates.vm vn).solid ?_
    have card : 1 ≤ (T.card : ℝ) := by exact_mod_cast ht.card_pos
    upar [due_const (T := T) (a := 0.24 * S) (r := 10), Ev.of_forall card]

  refine concert (p := @p) ?_ h.toSmall.mild.expansion ?_
  · rintro (_|⟨o, T⟩)
    · exact (h.toSmall.ch_high.cfld.solid (by upar)).sub (.sum fun _ _ => vm _ _)
    · exact vm o T
  intro s le src
  have pin : Choir bank False s p.pins :=
    (pins _ bank h.pin _ _).lower le
  rintro (_ | t)
  · refine Merit.congr ?_ (.of_forall (p.fields_none (green0 (bg z))).symm)
    exact (((h.base_merit.lower le).add (pin none)).add ((src none).light vn)).add
      (.sum fun t _ => (src (some t)).away vn)
  · simp only [Palette.fields_some]
    exact (pin (some t)).add ((src (some t)).ell vn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard
