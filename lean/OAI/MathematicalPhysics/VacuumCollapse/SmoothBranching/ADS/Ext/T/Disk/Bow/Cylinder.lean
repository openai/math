module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Disc stability of a cylinder of approximate solutions

A small utility for the private illuminated tube estimates in ADS
(`tprivate`). We will write a ray as a trial trajectory plus a small
error governed by an ODE on a tiny tube. At nominal parameters we need
ordinary stability estimates; to propagate derivative prices we also
track dependence on microscopic parameter variations. In this
file:

* hypotheses `Cylinder`;
* `flow` for existence and under parameter variations;
* `base` for ordinary bounds, `sec` for secant estimates;
* `stable`: stability, in particular analyticity,
  with respect to parameters.

This is an application of the general symbolic ODE API. A useful
trick: even though we need a good Lipschitz bound at the microscopically
perturbed parameters, we can obtain it indirectly, from stability at
the base parameters (via the Schwarz estimate `Stable.rectangle`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open ZoomCalc.Cart (size_nonneg size_zero)
open ZoomCalc.BigZ Set

/-- Symmetric time interval. -/
def unitI : Set K := Icc (-1) 1

theorem unitI.iff {t : K} : t ∈ unitI ↔ |t| ≤ 1 := abs_le.symm

theorem unitI.zero : (0 : K) ∈ unitI := iff.mpr ((abs_zero).trans_le zero_le_one)

theorem unitI.one : (1 : K) ∈ unitI := iff.mpr abs_one.le

theorem unitI.conn : (unitI : Set K).OrdConnected := ordConnected_Icc

variable {A P R : Type}
  [AddCommGroup A] [Module K A] [Arcs A] [Prices A] [Cart A]
  [Reps A R]
  [AddCommGroup P] [Module K P] [Arcs P] [Prices P] [Cart P]

/-- The hypotheses for the cylinder argument in this file.
`F` is a parametrized vector field, `b` the seed (initial value). -/
structure Cylinder (g : Grade) (w : ℝ) (o : P) (F : P → K → A → A) (b : P → A) : Prop where
  low : Low w (g.pow 5000)
  lifts {p} : p ∈ disc w o →
    LiftsOn (Function.uncurry (F p)) (tubeZ unitI (fun _ => {x | size x ≤ g.pow 5000}))
  seed : size (b o) ≤ g.pow 5200
  stable_seed : Stable w o b
  center {t} : t ∈ unitI → size (F o t 0) ≤ g.pow 5200
  lip {t x y} : t ∈ unitI → size x ≤ g.pow 5000 → size y ≤ g.pow 5000 →
    size (F o t x - F o t y) ≤ 5 * size (x-y)
  stable_field {t x} : t ∈ unitI → size x ≤ g.pow 5100 →
    Stable w (o,x) (fun z => F z.1 t z.2)

namespace Cylinder
open scoped KArith

variable {t : K}

/-! ## Scalar and integral bounds -/

private theorem six {a b : K} (hab : uIcc a b ⊆ unitI) :
    |∫ᶻ _ in a..b, (6 : K)| ≤ K.real 12 := by
  have ha := hab left_mem_uIcc
  have hb := hab right_mem_uIcc
  rw [integralZ_const, boxZ_mass_k, smul_eq_mul, map_ofNat]
  exact abs_le.mpr ⟨by karith [ha.2, hb.1], by karith [ha.1, hb.2]⟩

private theorem growth (ht : t ∈ unitI) : growthZ (fun _ => 6) 0 t ≤ 10^10 := by
  have h : Real.exp 12 ≤ 10^10 := by
    rw [show (12:ℝ) = ((12:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 12).trans (by karith)
  refine (K.exp_le_exp (.real 12) (six (unitI.conn.uIcc_subset unitI.zero ht))).trans ?_
  rw [K.exp_real]
  simpa only [map_pow, map_ofNat] using K.real_strictMono.monotone h

private theorem soft {f : K → A → A} {D : K → Set A}
    (hl : LiftsOn (Function.uncurry f) (tubeZ unitI D))
    (hp : ∀ t ∈ unitI, ∀ x ∈ D t, ∀ y ∈ D t, size (f t x - f t y) ≤ 6 * size (x-y)) :
    FlowSoftZ f unitI D (fun _ => 6) :=
  .of_limited hl hp (.const _) (fun _ _ => by karith) (fun _ _ hab => ⟨_, six hab⟩)

private theorem box_subset (ht : t ∈ unitI) : (boxZ 0 t).set ⊆ unitI := by
  rw [boxZ_set_k]
  exact unitI.conn.uIcc_subset unitI.zero ht

private theorem mass (ht : t ∈ unitI) : |(boxZ 0 t).mass| ≤ 1 := by
  rw [boxZ_mass_k, sub_zero]; exact unitI.iff.mp ht

variable [GenericTheory] [IntegrationTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

private theorem int_size {f : K → A} {d : K} (ht : t ∈ unitI)
    (hl : LiftsOn f unitI) (hp : ∀ s ∈ unitI, size (f s) ≤ d) :
    size (∫ᶻ s in (0:K)..t, f s) ≤ d :=
  (size_integralZ_le (hl.mono (box_subset ht))
    (fun s hs => hp s (box_subset ht hs))).trans
    (mul_le_of_le_one_left ((size_nonneg _).trans (hp _ ht)) (mass ht))

private theorem int_high {f : K → A} {w : ℝ} (ht : t ∈ unitI)
    (hl : LiftsOn f unitI) (hp : ∀ s ∈ unitI, High w (f s)) :
    High w (∫ᶻ s in (0:K)..t, f s) := by
  rw [← zero_add w]
  exact high_integralZ_finite (price_of_abs ((mass ht).trans (by karith)))
    (hl.mono (box_subset ht)) (fun s hs => hp s (box_subset ht hs))

/-! ## At nominal parameters -/

variable {g : Grade} {w : ℝ} {F : P → K → A → A} {b : P → A} {o p : P}
local notation:max "sol " p:arg => flowZ (F p) 0 (b p)

variable (h : Cylinder g w o F b)
include h

private theorem defect (ht : t ∈ unitI) :
    size (defectZ (F o) 0 (b o) (fun _ => 0) t) ≤ 2 * g.pow 5200 := by
  have hl : LiftsOn (fun s => F o s 0) unitI :=
    (h.lifts mem_disc_self).comp ((LiftsOn.id).pair (.const 0))
      (fun _ hs => ⟨hs, size_zero.trans_le (g.nn _)⟩)
  rw [defectZ, two_mul, zero_sub]
  exact (size_sub_le ..).trans (add_le_add ((Cart.size_neg _).trans_le h.seed)
    (int_size ht hl (fun _ ht => h.center ht)))

variable [SolveTheory]

private theorem nominal :
    FlowZ (F o) (sol o) unitI ∧ ∀ s ∈ unitI, size (sol o s) < g.pow 5100 := by
  let D (_ : K) := {x : A | size (x-0) ≤ g.pow 5100}
  have sub {x} (hx : x ∈ D 0) : size x ≤ g.pow 5000 := by
    rw [← sub_zero x]
    exact le_trans hx (g.mono (by decide))
  have lip : FlowLipZ (F o) unitI D (fun _ => 6) := by
    refine (soft ((h.lifts mem_disc_self).mono (fun _ hh => ⟨hh.1, sub hh.2⟩))
      (fun _ hs _ hx _ hy => (h.lip hs (sub hx) (sub hy)).trans
        (mul_le_mul_of_nonneg_right (by karith) (size_nonneg _)))).toFlowLipZ
  have hr a (ha : a ∈ unitI) s (hs : s ∈ uIcc 0 a) :
      size (defectZ (F o) 0 (b o) (fun _ => 0) s) * growthZ (fun _ => 6) 0 a < g.pow 5100 := by
    refine (mul_le_mul_of_nonneg_left (growth ha) (size_nonneg _)).trans_lt ?_
    karith [h.defect (unitI.conn.uIcc_subset unitI.zero ha hs),
      g.drop (show (5100:ℤ) < 5200 by decide), g.pp 5100]
  simpa only [sub_zero] using
    lip.ivp_ball unitI.conn unitI.zero (.const _) (.const _) hr

/-- Ordinary estimate at nominal parameters. -/
theorem base (ht : t ∈ unitI) : size (flowZ (F o) 0 (b o) t) ≤ g.pow 5100 :=
  (h.nominal.2 t ht).le

/-! ## Under microscopic variations -/

local notation "D" => fun t => disc w (sol o t)

private theorem sub {x} (ht : t ∈ unitI) (hx : x ∈ D t) : size x ≤ g.pow 5000 := by
  apply (size_le_size_sub_add x (sol o t)).trans
  karith [tiny_size (mem_disc.mp hx) h.low (g.nn _), h.base ht, g.nn 5000,
    g.drop (show (5000:ℤ) < 5100 by decide)]

private theorem diff_lifts (hp : p ∈ disc w o) :
    LiftsOn (fun s => F p s (sol o s) - F o s (sol o s)) unitI :=
  ((h.lifts hp).comp (LiftsOn.id.pair h.nominal.1.lifts)
    (fun _ hs => ⟨hs,h.sub hs mem_disc_self⟩)).sub h.nominal.1.lifts_rhs

private theorem diff_defect (p : P) (ht : t ∈ unitI) :
    defectZ (F p) 0 (b p) (sol o) t =
    -(b p - b o) - ∫ᶻ s in 0..t, (F p s (sol o s) - F o s (sol o s)) := by
  rw [integralZ_sub, ← h.nominal.1.sub (unitI.conn.uIcc_subset unitI.zero ht), defectZ]
  rw [flowZ_self]
  abel

variable [ArcTheory]

/-- Lipschitz on the variation disc, using rectangle stability. -/
private theorem var_soft (hp : p ∈ disc w o) :
    FlowSoftZ (F p) unitI D (fun _ => 6) := by
  apply soft ((h.lifts hp).mono (fun _ hh => ⟨hh.1, h.sub hh.1 hh.2⟩))
  intro t ht x hx y hy
  have h1 := (h.stable_field ht (h.base ht)).rectangle hp hx hy
  have h2 := h.lip ht (h.sub ht hx) (h.sub ht hy)
  exact (size_le_size_sub_add ..).trans ((add_le_add h1 h2).trans (by karith))

/-- Perturbed IVP. -/
private theorem var (hp : p ∈ disc w o) :
    FlowZ (F p) (sol p) unitI ∧ ∀ t ∈ unitI, sol p t ∈ D t := by
  apply (h.var_soft hp).ivp_disc unitI.conn unitI.zero h.nominal.1.lifts
  intro t ht
  rw [h.diff_defect p ht]
  exact ((h.stable_seed.inc hp).neg).sub (int_high ht (h.diff_lifts hp) fun s hs =>
    (h.stable_field hs (h.base hs)).inc (y := (p,sol o s))
      ((mem_disc.mp hp).pair (mem_disc.mp mem_disc_self)))

/-- Existence and uniqueness. -/
theorem flow (hp : p ∈ disc w o) : FlowZ (F p) (sol p) unitI :=
  (h.var hp).1

/-- Solution stays in the cylinder. -/
theorem mem (hp : p ∈ disc w o) (ht : t ∈ unitI) :
    size (sol p t) ≤ g.pow 5000 :=
  h.sub ht ((h.var hp).2 t ht)

/-- Parameter secant estimate. -/
theorem sec (hp : p ∈ disc w o) (ht : t ∈ unitI) {d : K}
    (hb : size (b p - b o) ≤ d)
    (hf : ∀ s ∈ unitI, ∀ x, size x ≤ g.pow 5000 → size (F p s x - F o s x) ≤ d) :
    size (sol p t - sol o t) ≤ 10^20 * d := by
  have hsub := unitI.conn.uIcc_subset unitI.zero ht
  have hd := (size_nonneg _).trans hb
  refine ((h.var_soft hp).bound (M := d+d) (h.flow hp).toSolvesZ (h.var hp).2
    h.nominal.1.lifts (fun _ _ => mem_disc_self) hsub ?_).trans
    ((mul_le_mul_of_nonneg_left (growth ht) (add_nonneg hd hd)).trans (by karith [hd]))
  intro s hs
  rw [flowZ_self, h.diff_defect p (hsub hs)]
  exact (size_sub_le ..).trans (add_le_add ((Cart.size_neg _).trans_le hb)
    (int_size (hsub hs) (h.diff_lifts hp)
      (fun _ hs => hf _ hs _ (h.sub hs mem_disc_self))))

/-- Stability in parameters. -/
theorem stable (ht : t ∈ unitI) :
    Stable w o (fun p => sol p t) := by
  refine ⟨?_, fun _ hp => (h.var hp).2 t ht⟩
  intro p hp pm
  have hs := unitI.conn.uIcc_subset unitI.zero ht
  refine arc_solution (y := fun u => sol (p u)) (c := fun _ => sol o) (d := w)
    (fun u hu => (h.flow (pm hu)).toSolvesZ.mono hs)
    (fun _ hu => ⟨_, (h.var_soft (pm hu)).restrict_time hs⟩)
    (fun _ _ => h.nominal.1.lifts.mono hs)
    (fun _ hu _ ht => (h.var (pm hu)).2 _ (hs ht))
    (fun _ _ => .const _) ?_ ?_
  · intro s hs' z hz zm
    exact (h.stable_field (hs hs') (h.base (hs hs'))).hol (hp.pair hz)
      (fun u hu => (mem_disc.mp (pm hu)).pair (mem_disc.mp (zm u hu)))
  · simpa only [flowZ_self] using h.stable_seed.hol hp pm

end Cylinder

/-! ## Changing frame

The cylinder argument will be used on an *error* ODE for rays.
To transform back to ray coordinates we collect here some changes
of variables. In each case we are interested not just in producing
solutions of the transformed ODE, but in transporting suffix and prefix
uniqueness too, ultimately for rendering rays without needing to
render the changes of variables.
-/

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R] [SolveTheory]
variable {I : Set K}

/-! ### Translation -/

section

variable {F G : K → A → A} {c v y : K → A}

/-- If `c` solves the ODE `v`, and the error `y` solves
the transformed ODE, then `c+y` solves the original. -/
theorem translate_flow
    (hc : SolvesZ (fun t _ => v t) c I)
    (hy : FlowZ F y I)
    (e : ∀ t x, G t (c t + x) = v t + F t x) :
    FlowZ G (fun t => c t + y t) I := by
  refine ⟨?_, ?_⟩
  · apply SolvesZ.of_hasDifZ (hc.lifts.add hy.lifts)
    · simp only [e]; exact hc.lifts_rhs.add hy.lifts_rhs
    · intro t ht
      rw [e]
      exact (hc.hasDifZ ht).add (hy.toSolvesZ.hasDifZ ht)
  · intro a b z hs hz ha
    have hx t : F t (z t - c t) = G t (z t) - v t := by
      rw [eq_sub_iff_add_eq', ← e, add_sub_cancel]
    have sol : SolvesZ F (fun t => z t - c t) (uIcc a b) := by
      apply SolvesZ.of_hasDifZ (hz.lifts.sub (hc.lifts.mono hs))
      · simp only [hx]; exact hz.lifts_rhs.sub (hc.lifts_rhs.mono hs)

      · intro t ht
        rw [hx]
        exact (hz.hasDifZ ht).sub ((hc.mono hs).hasDifZ ht)
    exact sub_eq_iff_eq_add'.mp (hy.unique hs sol (sub_eq_iff_eq_add'.mpr ha))

omit [SolveTheory] in
theorem affine_sol (x v : A) :
    SolvesZ (fun _ _ => v) (fun t => x + t • v) I := by
  refine ⟨(LiftsOn.const _).add (LiftsOn.id.smul (.const _)), .const _, ?_⟩
  intro a b _
  rw [integralZ_const, boxZ_mass_k, sub_smul]
  abel

end

/-! ### Change of momenta -/

section

variable {d : A → A} {S : Set A}

/-- Phase uses shifted momenta internally; to convert to
ordinary phase coordinates add the correction to the momenta. -/
def boost (d : A → A) (x : A × A) : A × A :=
  (x.1, x.2 + d x.1)

/-- Change a phase vector field to shifted momenta. -/
def tilt (d : A → A) (F : A × A → A × A) (x : A × A) : A × A :=
  let v := F (boost d x)
  (v.1, v.2 - difZ d x.1 v.1)

/-- Regularity hypothesis to transform the ODE. -/
structure Boostable (d : A → A) (S : Set A) : Prop where
  lifts : LiftsOn d S
  hol {x} : x ∈ S → HolAt d x
  tangent : LiftsOn (fun z : A × A => difZ d z.1 z.2) {z | z.1 ∈ S}

variable [ArcTheory]
variable {F : A × A → A × A} {y : K → A × A} {s : K}

private theorem boosted (hd : Boostable d S)
    (hy : SolvesZ (fun _ x => s • tilt d F x) y I)
    (hm : ∀ t ∈ I, (y t).1 ∈ S) :
    SolvesZ (fun _ z => s • F z) (fun t => boost d (y t)) I := by
  let v t := s • tilt d F (y t)
  have he t (ht : t ∈ I) :
      ((v t).1, (v t).2 + difZ d (y t).1 (v t).1) = s • F (boost d (y t)) := by
    refine Prod.ext rfl ?_
    simp only [v, tilt, Prod.smul_fst, Prod.smul_snd, (hd.hol (hm t ht)).difZ_dir_smul,
      smul_sub, sub_add_cancel]

  apply SolvesZ.of_hasDifZ
  · exact hy.lifts.fst.pair (hy.lifts.snd.add (hd.lifts.comp hy.lifts.fst (fun t => hm t)))
  · have hl : LiftsOn v I := hy.lifts_rhs
    exact (hl.fst.pair (hl.snd.add
      (hd.tangent.comp (hy.lifts.fst.pair hl.fst) (fun t => hm t)))).congr he
  · intro t ht
    rw [← he t ht.mem]
    have h := hy.hasDifZ ht
    exact h.fst.pair (h.snd.add (h.fst.comp (hd.hol (hm t ht.mem))))

private theorem tilted (hd : Boostable d S)
    (hy : SolvesZ (fun _ z => s • F z) y I)
    (hm : ∀ t ∈ I, (y t).1 ∈ S) :
    SolvesZ (fun _ x => s • tilt d F x) (fun t => ((y t).1, (y t).2 - d (y t).1)) I := by
  let v t := s • F (y t)
  have he t (ht : t ∈ I) :
      ((v t).1, (v t).2 - difZ d (y t).1 (v t).1) =
        s • tilt d F ((y t).1, (y t).2 - d (y t).1) := by
    simp only [tilt, boost, v, sub_add_cancel, Prod.mk.eta, Prod.smul_fst, Prod.smul_snd,
      (hd.hol (hm t ht)).difZ_dir_smul, ← smul_sub]
    rfl
  apply SolvesZ.of_hasDifZ
  · exact hy.lifts.fst.pair (hy.lifts.snd.sub (hd.lifts.comp hy.lifts.fst (fun t => hm t)))
  · have hl : LiftsOn v I := hy.lifts_rhs
    exact (hl.fst.pair (hl.snd.sub
      (hd.tangent.comp (hy.lifts.fst.pair hl.fst) (fun t => hm t)))).congr he
  · intro t ht
    rw [← he t ht.mem]
    have h := hy.hasDifZ ht
    exact h.fst.pair (h.snd.sub (h.fst.comp (hd.hol (hm t ht.mem))))

/-- Return to ordinary momenta after solving with shifted momenta. -/
theorem boost_flow [GenericTheory] (hd : Boostable d S)
    (hy : FlowZ (fun _ x => s • tilt d F x) y I)
    (hm : TubeRoomZ I (fun _ => S) (fun t => (y t).1)) :
    FlowZ (fun _ z => s • F z) (fun t => boost d (y t)) I := by
  obtain ⟨r, hr, hm⟩ := hm
  have sol := boosted hd hy.toSolvesZ
    (fun t ht => hm t ht _ (by rw [sub_self, size_zero]; exact hr.le))
  apply FlowZ.of_tube (D := fun _ => {z | z.1 ∈ S}) sol
  · exact ⟨r,hr,fun t ht z hx =>
      hm t ht _ ((size_fst_le (z - boost d (y t))).trans hx)⟩
  · intro a b hab z hz e hmem
    have ha : ((z a).1, (z a).2 - d (z a).1) = y a := by
      rw [e]; simp only [boost, add_sub_cancel_right, Prod.mk.eta]
    have hb := hy.unique hab (tilted hd hz hmem) ha
    rw [← hb]
    simp only [boost, sub_add_cancel, Prod.mk.eta]

end

/-! ### Rescaling time -/

variable {s : K} {F : A → A} {y : K → A}

/-- Time scales can have either sign. -/
theorem unscale_flow
    (h : FlowZ (fun _ x => s • F x) y unitI) (hs : s ≠ 0) :
    FlowZ (fun _ => F) (fun t => y (t/s)) (Icc (-|s|) |s|) := by
  have hm : MapsTo (fun t => 0 + t * s⁻¹) (Icc (-|s|) |s|) unitI := by
    intro t ht
    simp only [zero_add, unitI.iff, ← div_eq_mul_inv, abs_div]
    exact (div_le_one (abs_pos.mpr hs)).mpr (abs_le.mpr ht)
  simpa only [zero_add, div_eq_mul_inv, smul_smul, inv_mul_cancel₀ hs, one_smul] using
    h.affine hm

/-- The corresponding statement for the canonical endpoint flow. -/
theorem unscale_flowZ
    (h : FlowZ (fun _ x => s • F x) y unitI) (hs : s ≠ 0) :
    FlowZ (fun _ => F) (flowZ (fun _ => F) 0 (y 0)) (Icc (-|s|) |s|) := by
  have hm := abs_nonneg s
  simpa only [zero_div] using
    (unscale_flow h hs).flow ordConnected_Icc ⟨neg_nonpos.mpr hm, hm⟩

/-- If we solve with a time scale, the endpoint agrees with
the endpoint of the canonical flow, even for zero time scale. -/
theorem unscale_end (h : FlowZ (fun _ x => s • F x) y unitI) :
    flowZ (fun _ => F) 0 (y 0) s = y 1 := by
  by_cases hs : s = 0
  · subst s
    have hx := h.sub (unitI.conn.uIcc_subset unitI.zero unitI.one)
    simp only [zero_smul, integralZ_zero] at hx
    exact (flowZ_self ..).trans (sub_eq_zero.mp hx).symm
  · have hm : uIcc 0 s ⊆ Icc (-|s|) |s| :=
      ordConnected_Icc.uIcc_subset ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
        (abs_le.mp le_rfl)
    simpa only [zero_div, div_self hs] using (unscale_flow h hs).flow_eq hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
