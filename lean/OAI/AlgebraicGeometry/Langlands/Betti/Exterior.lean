module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Weight
public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Subst

/-!
The exterior derivative. Calculated on plots by flat differentiation.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
open scoped ContDiff
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {m n : ℕ}

namespace Raw

/-- A raw form on coordinates from a blade-valued function. -/
def chart (a : V n → Blade n) : Raw (V n) :=
  fun _ p => Blade.subst p a

lemma chart_id (a : V n → Blade n) (x) : chart a _ id x = a x :=
  Blade.subst_id ..

lemma regular_chart {a : V n → Blade n} {x}
    (ha : ContDiffAt ℝ ∞ a x) : Regular (chart a) x where
  cd := by
    rintro _ p z rfl hp
    exact Blade.subst_cd hp.analyticAt.restrictScalars.contDiffAt ha
  rule := by
    intro _ _ p q h z _ hp hh hq
    unfold chart
    rw [Blade.subst_congr hq,
      Blade.subst_comp hp.analyticAt.restrictScalars.differentiableAt
        hh.restrictScalars.differentiableAt]
    rfl

/-- Exterior derivative on raw forms. -/
def d (a : Raw X) : Raw X :=
  fun n p => Blade.δ .id (a n p)

lemma d_agree {a b : Raw X} {x} (h : ∀ᶠ y in 𝓝 x, Agree a b y) :
    Agree a.d b.d x := by
  rintro _ p z rfl hp
  apply Blade.δ_congr
  filter_upwards [hp.continuousAt.eventually h, hp.eventually] with w hw hp'
  exact hw rfl hp'

lemma d_regular {a : Raw X} {x} (ha : ∀ᶠ y in 𝓝 x, Regular a y) :
    Regular a.d x where
  cd _ _ _ e hp := Blade.δ_cd _ (ha.self_of_nhds.cd e hp)
  rule := by
    rintro m n p q h z rfl hp hh hq
    have e : a m q =ᶠ[𝓝 z] Blade.subst h (a n p) := by
      filter_upwards [hh.eventually_analyticAt,
        hh.continuousAt.eventually hp.eventually,
        (hp.continuousAt.comp hh.continuousAt).eventually ha,
        eventually_eventually_nhds.mpr hq]
        with w hw hpw haw hqw
      exact haw.rule rfl hpw hw hqw
    exact (Blade.δ_congr _ e).trans
      (Blade.d_subst
        (hh.eventually_analyticAt.mono fun _ h => h.restrictScalars.contDiffAt)
        (ha.self_of_nhds.cd rfl hp))

end Raw

namespace Form

variable {p : V n → X} {z : V n}

/-- A form on coordinates from a smooth blade-valued function. -/
def chart {a : V n → Blade n} (ha : ContDiff ℝ ∞ a) : Form (V n) :=
  (Raw.chart a).form fun _ => Raw.regular_chart ha.contDiffAt

lemma ev_chart {a : V n → Blade n} (ha : ContDiff ℝ ∞ a) (x) :
    (chart ha).ev id x = a x :=
  ((Raw.chart a).form_ev _ (plot_id x)).trans (Raw.chart_id a x)

lemma coord_rule (a : Form (V n)) {p : V m → V n} {z} (hp : Plot p z) :
    a.ev p z = Blade.pull (fderiv ℝ p z) (a.ev id (p z)) :=
  a.rule (plot_id _) hp.analyticAt EventuallyEq.rfl

lemma coord_ext {a b : Form (V n)} (h : ∀ x, a.ev id x = b.ev id x) :
    a = b :=
  ext fun _ _ _ hp => by rw [a.coord_rule hp, b.coord_rule hp, h]

/-- Parity operator. -/
def flip : Form X →ₗ[ℂ] Form X := paint fun p q => (-1)^(p+q)

@[simp] lemma ev_flip (a : Form X) (p : V n → X) (z) :
    (flip a).ev p z = Blade.flip (a.ev p z) := by
  rw [flip, ev_paint, Blade.flip_eq]

lemma flip_mul (a b : Form X) : flip (a*b) = flip a * flip b :=
  ext fun _ _ _ _ => by simp

lemma flip_flip (a : Form X) : flip (flip a) = a :=
  ext fun _ _ _ _ => by rw [ev_flip, ev_flip, Blade.flip_flip]

lemma flip_of_grade {a : Form X} {k} (ha : a ∈ grade X k) :
    flip a = (-1 : ℂ)^k • a :=
  paint_eq_of_mem_band ha (by rintro _ _ rfl; rfl)

private def d' (a : Form X) : Form X :=
  a.raw.d.form fun _ => Raw.d_regular (Eventually.of_forall a.regular)

private lemma ev_d' (a : Form X) (hp : Plot p z) :
    (d' a).ev p z = Blade.δ .id (a.ev p) z :=
  a.raw.d.form_ev _ hp

/-- Exterior derivative on forms. -/
@[no_expose] def d : Form X →ₗ[ℂ] Form X where
  toFun := d'
  map_add' a b := ext fun _ _ _ hp => by
    rw [ev_d' _ hp, ev_add, ev_d' _ hp, ev_d' _ hp]
    exact Blade.δ_add _ (a.cd hp) (b.cd hp)
  map_smul' r a := ext fun _ _ _ hp => by
    rw [ev_d' _ hp, ev_smul, ev_d' _ hp]
    exact Blade.δ_const_smul _ r (a.cd hp)

lemma ev_d (a : Form X) (hp : Plot p z) :
    (d a).ev p z = Blade.δ .id (a.ev p) z :=
  ev_d' a hp

@[simp] lemma d_one : d (1 : Form X) = 0 :=
  ext fun n _ _ hp => by
    rw [ev_d _ hp, ev_zero]
    exact Blade.δ_const _ (1 : Blade n) _

@[simp] lemma d_d (a : Form X) : d (d a) = 0 :=
  ext fun _ _ _ hp => by
    rw [ev_d _ hp, Blade.δ_congr _ (hp.eventually.mono fun _ => ev_d a),
      Blade.δ_δ _ (a.cd hp), ev_zero]

lemma d_mul (a b : Form X) :
    d (a*b) = d a * b + flip a * d b :=
  ext fun _ _ _ hp => by
    rw [ev_d _ hp, ev_add, ev_mul, ev_mul, ev_flip, ev_d _ hp, ev_d _ hp]
    exact Blade.δ_mul _ (a.cd hp) (b.cd hp)

lemma d_mul_grade {a : Form X} {k} (ha : a ∈ grade X k) (b : Form X) :
    d (a*b) = d a * b + (-1 : ℂ)^k • (a * d b) := by
  rw [d_mul, flip_of_grade ha, smul_mul_assoc]

lemma d_cc (a : Form X) : d (cc a) = cc (d a) :=
  ext fun _ p _ hp => by
    rw [ev_d _ hp, ev_cc, ev_d _ hp,
      show (cc a).ev p = fun x => Blade.cc (a.ev p x) from funext (ev_cc a p)]
    exact Blade.d_cc (a.cd hp)

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
