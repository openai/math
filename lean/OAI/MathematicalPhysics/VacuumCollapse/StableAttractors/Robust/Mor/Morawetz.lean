module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor.Multiplier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcProbe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local energy with singular coefficients

[V] L2.1, L4.4. After `Multiplier`:

* `Mor.estimateSlab`: integrate the current in the normalized frame.
  Compact spatial support; no time differentiation of lower-order errors.
  The slab can vary; propagate forward from arbitrary initial data.
* `ret_through`, `ret_sink`: retarded estimates. Convert to the norms of
  `Node`. The application on `Radar` charts instead uses `estimateSlab`
  itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price
open scoped Accelerate FastAdditive
open Set Filter Topology

section
open scoped Est
open MeasureTheory Coord

variable {E : Type}

/-! ## Integration -/

/-- Compact spatial support. -/
def SCompact [Zero E] (u : X 4 → E) :=
  ∃ Q : Set (X 3), IsCompact Q ∧ ∀ x, x.tail ∉ Q → u x = 0

lemma SCompact.of_cpt [Zero E] {u : X 4 → E} (hu : HasCompactSupport u) :
    SCompact u :=
  ⟨_, hu.image X.continuous_tail,
    fun x hx => by_contra fun h => hx ⟨x, subset_tsupport _ h, rfl⟩⟩

lemma SCompact.mono {F : Type} [Zero E] [Zero F] {u : X 4 → E} {v : X 4 → F}
    (hu : SCompact u) (h : ∀ x, u =ᶠ[𝓝 x] 0 → v x = 0) : SCompact v := by
  obtain ⟨Q, hQ, hz⟩ := hu
  refine ⟨Q, hQ, fun x hx => h x ?_⟩
  filter_upwards [X.continuous_tail.continuousAt.eventually (hQ.isClosed.isOpen_compl.mem_nhds hx)]
    with y hy
  exact hz y hy

/-- Slice integral. -/
def row (f : X 4 → ℝ) (t : ℝ) := ∫ y, f (X.cons t y)

structure RowReg (k : ℕ∞) (t : ℝ) (f : X 4 → ℝ) : Prop where
  compact : SCompact f
  reg (y) : CAt k f (X.cons t y)

namespace RowReg

variable {k : ℕ∞} {t : ℝ} {f : X 4 → ℝ}

private lemma rep (h : RowReg k t f) :
    IntJet k volume (fun r y => f (X.cons r y)) t := by
  obtain ⟨⟨Q, hQ, hz⟩, hr⟩ := h
  refine intJet_compact_support hQ
    (fun y _ => (hr y).chain (x := (t, y)) (f := fun z => X.cons z.1 z.2) X.contDiff_cons.contDiffAt) ?_
  exact .of_forall fun r y hy => by_contra fun he => hy (hz _ (by simpa using he))

lemma integrable (h : RowReg k t f) : Integrable fun y => f (X.cons t y) :=
  h.rep.int [] (by simp)

lemma row_cont (h : RowReg k t f) : ContinuousAt (row f) t := h.rep.reg.continuousAt

lemma regpd (h : RowReg 1 t f) (i) : RowReg 0 t (pd i f) :=
  ⟨h.compact.mono (fun x hx => by rw [pd_congr _ hx]; simp [pd]),
    fun y => (h.reg y).pd _ (by simp)⟩

lemma time (h : RowReg 1 t f) : HasDerivAt (row f) (row (pd 0 f) t) t := by
  have hd : DifferentiableAt ℝ (row f) t := h.rep.reg.diff1
  have he : deriv (row f) t = row (pd 0 f) t :=
    (h.rep.pds [()] (by simp)).trans (integral_congr_ae
      (.of_forall fun y => (Wave.hasDerivAt_slice (h.reg y).diff1).deriv))
  rw [← he]
  exact hd.hasDerivAt

lemma space (h : RowReg 1 t f) (i : Fin 3) : row (pd i.succ f) t = 0 := by
  have he : pd i (Wave.slice f t) = fun y => pd i.succ f (X.cons t y) :=
    funext fun y => Wave.pd_slice i (h.reg y).diff1
  rw [row, ← he]
  exact integral_pd_zero (fun y => (Wave.cAt_slice (h.reg y)).diff1)
    h.integrable (he.symm ▸ (h.regpd _).integrable)

lemma divergence {J : Idx → X 4 → ℝ} (h : ∀ i, RowReg 1 t (J i)) :
    Integrable (fun y => div J (X.cons t y)) ∧
      HasDerivAt (row (J 0)) (row (div J) t) t := by
  have hi (i) := ((h i).regpd i).integrable
  constructor
  · exact integrable_finsetSum _ (fun i _ => hi i)
  · have he : row (div J) t = ∑ i, row (pd i (J i)) t :=
      integral_finsetSum _ (fun i _ => hi i)
    rw [he, Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => (h i.succ).space i), add_zero]
    exact (h 0).time

end RowReg

lemma gronwall {a b C : ℝ} (hab : a ≤ b) (hc : 0 ≤ C)
    (e sink source : ℝ → ℝ)
    (h : ∀ t ∈ Icc a b, CAt 1 e t ∧ ContinuousAt sink t ∧ ContinuousAt source t ∧
      0 ≤ sink t ∧ 0 ≤ source t ∧
      deriv e t + sink t ≤ C * (e t + source t)) :
    e b + (∫ t in Ioc a b, sink t) ≤
      Real.exp (C * (b-a)) * (e a + C * ∫ t in Ioc a b, source t) := by
  let w (t) := Real.exp (C * (b-t))
  let f (t) := w t * e t
  have hd (t) (ht : t ∈ Icc a b) :
      HasDerivAt f (w t * (C*(0-1)) * e t + w t * deriv e t) t :=
    (((hasDerivAt_const t b).sub (hasDerivAt_id' t)).const_mul C).exp.mul
      (h t ht).1.diff1.hasDerivAt
  have hs : IntegrableOn sink (Icc a b) :=
    ContinuousOn.integrableOn_Icc fun t ht => (h t ht).2.1.continuousWithinAt
  have hr : IntegrableOn (fun t => (w a*C) * source t) (Icc a b) :=
    ContinuousOn.integrableOn_Icc fun t ht =>
      continuousWithinAt_const.mul (h t ht).2.2.1.continuousWithinAt
  have ineq : f b - f a ≤ ∫ t in a..b, (w a*C) * source t - sink t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) (hr.sub hs) ?_
    intro t ht
    obtain ⟨-, -, -, hs0, hr0, he⟩ := h t (Ioo_subset_Icc_self ht)
    have hw : 1 ≤ w t := Real.one_le_exp_iff.mpr (by price only [hc, ht.2])
    calc
      _ ≤ (w t*C) * source t - w t * sink t := by
        price! only [mul_le_mul_of_nonneg_left he (zero_le_one.trans hw)]
      _ ≤ _ := by
        have : w t ≤ w a := Real.exp_le_exp.mpr (by price only [hc, ht.1])
        price only [hw, this, hs0, hr0, hc]
  rw [intervalIntegral.integral_of_le hab, integral_sub (hr.mono_set Ioc_subset_Icc_self)
    (hs.mono_set Ioc_subset_Icc_self), integral_const_mul] at ineq
  simp only [f, w, sub_self, mul_zero, Real.exp_zero, one_mul] at ineq
  price! only [ineq]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {k ε : ℝ} {u : X 4 → E} {f : X 4 → ℝ} {x : X 4}

lemma plain_nonneg : 0 ≤ plain u x := jetSq_nonneg ..
lemma strong_nonneg : 0 ≤ strong k u x := jetSq_nonneg ..
lemma sink_nonneg (hk : 1 ≤ k) : 0 ≤ sink k u x :=
  mul_nonneg (inv_pos.mpr (R_pos hk _)).le strong_nonneg

@[local est] lemma cat_norm (hu : CAt 0 u x) : CAt 0 (fun x => ‖u x‖) x := by
  exact ((contDiff_zero (𝕜 := ℝ)).mpr continuous_norm).contDiffAt.comp _ hu

lemma jet_reg {r : X 4 → ℝ} (hu : CAt 2 u x) (hr : CAt 0 r x) (he : r x ≠ 0) :
    CAt 0 (fun x => jetSq (r x) u x) x := by
  unfold jetSq; est

lemma plain_reg (hu : CAt 2 u x) : CAt 0 (plain u) x :=
  jet_reg hu contDiffAt_const one_ne_zero

lemma strong_reg (hk : 1 ≤ k) (hu : CAt 2 u x) : CAt 0 (strong k u) x :=
  jet_reg hu (reg_R hk 0 _) (R_pos hk _).ne'

lemma sink_reg (hk : 1 ≤ k) (hu : CAt 2 u x) : CAt 0 (sink k u) x :=
  ((reg_R hk 0 _).inv (R_pos hk _).ne').mul (strong_reg hk hu)

/-- Slice regularity for the main estimate with forcing density `f`. -/
structure Row (t : ℝ) (G : Princip) (u : X 4 → E) (f : X 4 → ℝ) : Prop where
  metric (y) : CAt 1 G (X.cons t y)
  reg (y) : CAt 2 u (X.cons t y)
  compact : SCompact u
  source : RowReg 0 t f
  nn (x : X 4) : 0 ≤ f x

variable {t : ℝ} {G : Princip}
namespace Row

variable (h : Row t G u f)
include h

lemma r_plain : RowReg 0 t (plain u) :=
  ⟨h.compact.mono (fun _ hz => jet_zero hz _), fun y => plain_reg (h.reg y)⟩

lemma r_strong (hk : 1 ≤ k) : RowReg 0 t (strong k u) :=
  ⟨h.compact.mono (fun _ hz => jet_zero hz _), fun y => strong_reg hk (h.reg y)⟩

lemma r_sink (hk : 1 ≤ k) : RowReg 0 t (sink k u) :=
  ⟨h.compact.mono (fun _ hz => by simp only [sink, strong, jet_zero hz, mul_zero]),
    fun y => sink_reg hk (h.reg y)⟩

variable [FiniteDimensional ℝ E] {p : Profile}

lemma rJ (g : p.Good) (i) : RowReg 1 t (J p G u i) :=
  ⟨h.compact.mono (fun _ hz => (current_zero p G hz i).1),
    fun y => cJ g (h.metric y) (h.reg y) i⟩

lemma rH (g : p.Good) (i) : RowReg 1 t (H p u i) :=
  ⟨h.compact.mono (fun _ hz => (current_zero p G hz i).2),
    fun y => cH g (h.reg y) i⟩

end Row

variable [FiniteDimensional ℝ E]

def energy (k ε : ℝ) (G : Princip) (u : X 4 → E) := row (J (profile k ε) G u 0)

variable {C : ℝ}

lemma Pointwise.mono (h : Pointwise k ε C G u f x) {C' : ℝ} (hle : C ≤ C') :
    Pointwise k ε C' G u f x := by
  refine ⟨h.source, h.low, h.high, h.diff.trans ?_⟩
  have : 0 ≤ corrected (profile k ε) G u x :=
    nonneg_of_mul_nonneg_right (strong_nonneg.trans h.low) (by price [cpos E])
  exact mul_le_mul_of_nonneg_right hle (add_nonneg this h.source)

lemma integrate (hk : 1 ≤ k) (he : ε ∈ Ioc 0 1) (h : Row t G u f)
    (hp : ∀ y, Pointwise k ε C G u f (X.cons t y)) :
    row (strong k u) t ≤ (2*c E) * energy k ε G u t ∧
    energy k ε G u t ≤ 1000*c E * row (plain u) t ∧
    deriv (energy k ε G u) t + k ^ (-ε) * row (sink k u) t ≤
      C * (energy k ε G u t + row f t) := by
  have g := good hk he
  obtain ⟨ih, dh⟩ := RowReg.divergence (h.rH g)
  obtain ⟨ij, dj⟩ := RowReg.divergence (h.rJ g)
  rw [H_zero] at dh
  have hz := dh.deriv.symm
  unfold row at hz; simp only [Pi.zero_apply, integral_zero, deriv_const'] at hz
  unfold energy row
  have i := (h.rJ g 0).integrable
  refine ⟨?_, ?_, ?_⟩
  · have h' := integral_mono (h.r_strong hk).integrable
      ((i.add ih).const_mul (2*c E)) (fun y => (hp y).low)
    rw [integral_const_mul, integral_add' i ih, hz, add_zero] at h'
    exact h'
  · have h' := integral_mono (i.sub ih)
      (h.r_plain.integrable.const_mul (1000*c E)) (fun y => (hp y).high)
    rw [integral_const_mul, integral_sub' i ih, hz, sub_zero] at h'
    exact h'
  · have is := (h.r_sink hk).integrable.const_mul (k ^ (-ε))
    have ir := h.source.integrable
    have h' := integral_mono (ij.add is) (((i.add ih).add ir).const_mul C)
      (fun y => (hp y).diff)
    rw [integral_const_mul, integral_add' (i.add ih) ir, integral_add' i ih,
      integral_add' ij is, integral_const_mul, hz, add_zero] at h'
    unfold row at dj
    rw [dj.deriv]
    exact h'

omit [FiniteDimensional ℝ E] in
lemma row_nonneg {g : X 4 → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ row g t :=
  integral_nonneg (fun _ => hg _)

lemma bound {a b T : ℝ} (hk : 1 ≤ k) (he : ε ∈ Ioc 0 1) (hc : 0 ≤ C)
    (hab : a ≤ b) (ht : b-a ≤ T)
    (h : ∀ t ∈ Icc a b, Row t G u f)
    (hp : ∀ x, x 0 ∈ Icc a b → Pointwise k ε C G u f x) :
    row (strong k u) b + k ^ (-ε) * (∫ t in Ioc a b, row (sink k u) t) ≤
      2*c E * Real.exp (C*T) * (1000*c E + C) *
        (row (plain u) a + ∫ t in Ioc a b, row f t) := by
  rw [← integral_const_mul]
  have hb (t) (ht : t ∈ Icc a b) :=
    integrate hk he (h t ht) (fun y => hp _ (by simpa using ht))
  have hsn (t) : 0 ≤ k ^ (-ε) * row (sink k u) t :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hk) _) (row_nonneg fun _ => sink_nonneg hk)
  have hrn (t) : 0 ≤ row f t := row_nonneg (h a ⟨le_rfl, hab⟩).nn
  have hc1 : 1 ≤ 2*c E := by unfold c; price
  have hg := gronwall hab hc (energy k ε G u) _ _ fun t ht =>
    ⟨((h t ht).rJ (good hk he) 0).rep.reg,
     continuousAt_const.mul ((h t ht).r_sink hk).row_cont, (h t ht).source.row_cont,
     hsn t, hrn t, (hb t ht).2.2⟩
  calc
    _ ≤ 2*c E * (energy k ε G u b + ∫ t in Ioc a b, k ^ (-ε) * row (sink k u) t) := by
      rw [mul_add]
      exact add_le_add (hb b ⟨hab, le_rfl⟩).1
        (le_mul_of_one_le_left (integral_nonneg hsn) hc1)
    _ ≤ _ := by
      rw [mul_assoc (2*c E*_) _ _, mul_assoc (2*c E)]
      refine mul_le_mul_of_nonneg_left (hg.trans ?_) (by price only [hc1])
      have h1 : 0 ≤ row (plain u) a := row_nonneg (fun _ => plain_nonneg)
      have h2 : 0 ≤ ∫ t in Ioc a b, row f t := integral_nonneg hrn
      have cpos := cpos E
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hc)) (by positivity))
      price! only [h1, h2, hc1, hc, (hb a ⟨le_rfl, hab⟩).2.1]

lemma zero_case (hn : 0 ≤ f x) (hz : u =ᶠ[𝓝 x] 0) :
    Pointwise k ε 0 G u f x := by
  let p := profile k ε
  have zh (i) : H p u i =ᶠ[𝓝 x] 0 :=
    hz.eventuallyEq_nhds.mono (fun y hy => (current_zero _ G hy i).2)
  have zj (i) : J p G u i =ᶠ[𝓝 x] 0 :=
    hz.eventuallyEq_nhds.mono (fun y hy => (current_zero _ G hy i).1)
  unfold p at *
  refine ⟨hn, ?_, ?_, ?_⟩
  all_goals
    simp only [corrected, div, sink, strong, plain, jet_zero hz,
      pd_congr _ (zh _), pd_congr _ (zj _), (zj 0).eq_of_nhds]
    simp [pd]

private lemma split_dom {a b r : ℋ ℝ} (C : ℝ) (h : Ev (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ r ∧ a+b ≤ C*r)) :
    ordinary.Dom a r ∧ ordinary.Dom b r :=
  ⟨⟨C, h.mono (fun h => by rw [Real.norm_of_nonneg h.1, abs_of_nonneg h.2.2.1]; price)⟩,
   ⟨C, h.mono (fun h => by rw [Real.norm_of_nonneg h.2.1, abs_of_nonneg h.2.2.1]; price)⟩⟩

/-- Morawetz estimate on varying bounded slabs. The endpoint conclusion
also includes a Hardy term. The local principal hypotheses `Here` are
needed only at spacetime points in the support. -/
theorem estimateSlab {K : Scale} (he : ε ∈ Ioc 0 1)
    {a b : ℋ ℝ} {G : ℋ Princip} {u : ℋ (X 4 → E)} {f : ℋ (X 4 → ℝ)}
    (hab : Ev (a ≤ b)) (ht : ∃ T : ℝ, Ev (b-a ≤ T))
    (h : Ev (∀ t ∈ Icc a b, Row t G u f))
    (hlocal : ∀ x : ℋ (X 4), Ev (x 0 ∈ Icc a b) → Ev (x ∈ tsupport u) →
      Here K ε G u x (f x)) :
    ordinary.Dom (row (strong K.val u) b) (row (plain u) a + ∫ t in Ioc a b, row f t) ∧
    ordinary.Dom (K.val ^ (-ε) * ∫ t in Ioc a b, row (sink K.val u) t)
      (row (plain u) a + ∫ t in Ioc a b, row f t) := by
  let Q (n : ℕ) (x : ℋ (X 4)) := Ev (Pointwise K.val ε n G u f x)
  have hex (x : ℋ (X 4)) (hx : Ev (x 0 ∈ Icc a b)) : ∃ n, Q n x := by
    have hn : Ev (0 ≤ f x) := by evt [h, hx]; exact (h _ hx).nn _
    by_cases hz : Ev (x ∈ tsupport u)
    swap
    · refine ⟨0, ?_⟩
      evt [Ev.not_iff.mpr hz, hn] with hz hn
      rw [Nat.cast_zero]
      exact zero_case hn (notMem_tsupport_iff_eventuallyEq.mp hz)
    have hl := hlocal x hx hz
    have hG : Ev (CAt 1 G x) := by
      evt [h, hx]; simpa using (h _ hx).metric x.tail
    have hu : Ev (CAt 2 u x) := by
      evt [h, hx]; simpa using (h _ hx).reg x.tail
    obtain ⟨C, hd⟩ := hl.pointwise he hG hu hn
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact ⟨n, hd.mono fun h => h.mono hn.le⟩
  obtain ⟨n, hn⟩ := Sat.uniform (Sat.ev (fun x : X 4 => x 0 ∈ Icc a b)) (Q := Q)
    (fun n => (Sat.ev (fun x => ¬ Pointwise K.val ε n G u f x)).iff (fun _ => Ev.not_iff))
    (fun x i j hij hi => hi.mono (fun hp => hp.mono (by exact_mod_cast hij)))
    hex
  have hp : Ev (∀ x, x 0 ∈ Icc a b → Pointwise K.val ε n G u f x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (hn x)
  obtain ⟨T, ht⟩ := ht
  refine split_dom (2*c E * Real.exp ((n : ℝ)*T) * (1000*c E + n)) ?_
  evt [h, hp, hab, ht]
  exact ⟨row_nonneg (fun _ => strong_nonneg),
    mul_nonneg (Real.rpow_nonneg K.pos.le _) (integral_nonneg fun _ =>
      row_nonneg fun _ => sink_nonneg K.one_lt.le),
    add_nonneg (row_nonneg fun _ => plain_nonneg)
      (integral_nonneg fun _ => row_nonneg (h a ⟨le_rfl, hab⟩).nn),
    bound K.one_lt.le he (by positivity) hab ht h hp⟩

lemma subpower {K : Scale} {x y : ℋ ℝ} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ ε ∈ Ioc 0 δ, ordinary.Dom (K.val ^ (-ε) * x) y) :
    K.g.Dom x y := by
  intro θ ht
  let ε := min (θ/2) δ
  have he : ε ∈ Ioc 0 δ := ⟨by unfold ε; positivity, min_le_right ..⟩
  have he' : ε < θ := (min_le_left ..).trans_lt (by price)
  dominance only [he', h ε he]

end

/-! ## Retarded node estimates. Here support is compact also in time. -/

open MeasureTheory
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X 4 → E}
variable {k a b : ℝ}

lemma cat {u : X 4 → E} (h : Cpt u) {x n} : CAt n u x :=
  h.smooth.contDiffAt.of_le (by simp)

lemma cpt_of_cat (hr : ∀ x, CAt ⊤ u x) (hs : HasCompactSupport u) : Cpt u :=
  ⟨contDiff_iff_contDiffAt.mpr hr, hs⟩

lemma cpt_pd (h : Cpt u) (i) : Cpt (pd i u) :=
  cpt_of_cat (fun _ => (cat (n := ⊤) h).pd _ (by simp)) (h.supp.fderiv_apply ℝ _)

def cut (b : ℝ) (x : X 4) := Real.smoothTransition (b + 1 - x 0)

lemma cut_reg (b : ℝ) (x : X 4) (n : ℕ∞) : CAt n (cut b) x := by
  unfold cut
  exact Real.smoothTransition.contDiff.contDiffAt.comp _ (by fun_prop)

lemma cpt_stop (h : Cpt u) (b) : Cpt (stop b u) :=
  cpt_of_cat (fun x => (cut_reg b x _).smul (cat h))
    (h.supp.mono fun x hx hz => hx (by simp [stop, hz]))

lemma cut_bounds (b : ℝ) (x) : 0 ≤ cut b x ∧ cut b x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma stop_eq {x : X 4} (hx : x 0 ≤ b) : stop b u x = u x := by
  rw [stop, Real.smoothTransition.one_of_one_le (x := b+1-x 0) (by price), one_smul]

lemma stop_zero {x : X 4} (hx : b + 1 ≤ x 0) : stop b u x = 0 := by
  rw [stop, Real.smoothTransition.zero_of_nonpos (x := b+1-x 0) (by price), zero_smul]

lemma time_open_lt (b : ℝ) : IsOpen {x : X 4 | x 0 < b} :=
  isOpen_lt (continuous_apply _) continuous_const
lemma time_open_gt (b : ℝ) : IsOpen {x : X 4 | b < x 0} :=
  isOpen_lt continuous_const (continuous_apply _)

lemma stop_right {x : X 4} (hx : b + 1 < x 0) : stop b u =ᶠ[𝓝 x] 0 :=
  Eventually.mono ((time_open_gt _).mem_nhds hx) fun _ hy => stop_zero (LT.lt.le hy)
lemma stop_left {x : X 4} (hx : x 0 < b) : stop b u =ᶠ[𝓝 x] u :=
  Eventually.mono ((time_open_lt _).mem_nhds hx) fun _ hy => stop_eq (LT.lt.le hy)

omit [NormedSpace ℝ E] in
lemma past_zero (hp : RP a u) {x : X 4} (hx : x 0 < a) : u =ᶠ[𝓝 x] 0 :=
  Eventually.mono ((time_open_lt _).mem_nhds hx) fun _ hy => hp _ (LT.lt.le hy)

lemma sink_zero {x : X 4} (hz : u =ᶠ[𝓝 x] 0) : sink k u x = 0 := by
  simp only [sink, strong, Coord.jet_zero hz, mul_zero]

lemma sink_int (hk : 1 ≤ k) (hu : Cpt u) : Integrable (sink k u) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact continuous_iff_continuousAt.mpr fun _ => (sink_reg hk (cat hu)).continuousAt
  · exact .of_support_subset_isCompact hu.supp fun x hx =>
      by_contra fun he => hx (sink_zero (notMem_tsupport_iff_eventuallyEq.mp he))

section
variable {u : ℋ (X 4 → E)} {x : ℋ (X 4)} {r : ℋ ℝ}

lemma jet_pd_dom (i) : ordinary.Dom (pd i u x) (√(jetSq r u x)) :=
  .of_le (Ev.all (le_trans (Real.le_sqrt_of_sq_le (le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖pd j u x‖) (Finset.mem_univ i))
    (sq_nonneg _))) (le_abs_self _)))

lemma jet_val : ordinary.Dom (‖u x‖ / r) (√(jetSq r u x)) :=
  .of_le (Ev.all (le_trans (Real.le_sqrt_of_sq_le (by
    rw [Real.norm_eq_abs, sq_abs]
    unfold jetSq
    exact le_add_of_nonneg_left (by positivity))) (le_abs_self _)))

/-- Jet control as a first-order symbol of cost one.
Convenient e.g. to multiply by a smooth cutoff. -/
lemma jet_sym (hr : Ev (r ∈ Ioc 0 1)) (hu : Ev (CAt 1 u x)) :
    ordinary.Sym 1 u x (fun _ => 1) (√(jetSq r u x)) :=
  Gauge.Drift.sym
    (.build1 (.of_ev hu) fun i => (jet_pd_dom i).congr_right (Ev.all (mul_one _).symm))
    ((Gauge.Dom.of_le (hr.mono fun h =>
      (le_div_self (norm_nonneg _) h.1 h.2).trans (le_abs_self _))).trans jet_val)

lemma jet_dom {s : ℋ ℝ}
    (hu : ordinary.Sym 1 u x (fun _ => 1) s)
    (hv : ordinary.Dom (‖u x‖ / r) s) :
    ordinary.Dom (jetSq r u x) (s ^ 2) :=
  .add (.sum _ fun i _ =>
    ((hu.drift.p1 le_rfl i).norm.pow 2).congr_right (Ev.all (by simp))) (hv.pow 2)

lemma radius (K : Scale) (x : ℋ (X 4)) : Ev (R K.val x ∈ Ioc 0 1) :=
  Ev.all ⟨R_pos K.one_lt.le _, (radii K.one_lt.le _).2.2.1⟩

variable {K : Scale} {A B : ℋ ℝ}

lemma sink_pd (h : K.g.Dom (sink K.val u x) (A^2 * B^2)) (i) :
    K.g.Dom (pd i u x) (√(R K.val x) * A * B) := by
  refine (jet_pd_dom (r := R K.val x) i).of_ordinary.trans ?_
  unfold sink strong at h
  dominance only [h, (radius K x).mono (fun h => h.1), Ev.all (jetSq_nonneg (R K.val x) u x)]

lemma sink_val (h : K.g.Dom (sink K.val u x) (A^2 * B^2)) :
    K.g.Dom ((√(R K.val x)^3)⁻¹ • u x) (A*B) := by
  unfold sink strong at h
  dominance only [h, jet_val (r := R K.val x) (u := u) (x := x),
    (radius K x).mono (fun h => h.1), Ev.all (jetSq_nonneg (R K.val x) u x)]

lemma dom_Z (h : K.g.OneProbe volume (sink K.val u) (A^2)) :
    K.g.Dom (Z K.val u) A := by
  refine .add (Gauge.LTwo.norm2 (h.mono fun _ => sink_val)) (.sum _ fun i _ =>
    Gauge.LTwo.norm2 (h.mono fun z h => ?_))
  refine (Gauge.Dom.refl.smul (sink_pd h i)).congr_right (Ev.all ?_)
  intro
  rw [← mul_assoc, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (R_pos K.one_lt.le _)).ne']

lemma stop_sink (K : Scale) (hu : Ev (Cpt u)) :
    ordinary.Dom (sink K.val (stop b u) x) (sink K.val u x) := by
  refine Gauge.Dom.refl.mul ?_
  have hc : ordinary.Sym 1 (cut b) x (fun _ => 1) 1 :=
    ((Gauge.Drift.const _).sub (.coord_self 0 (by simp only [mul_one]; exact .refl))).smoothTransition
  have h := jet_sym (x := x) (radius K x) (hu.mono fun h => cat h)
  refine (jet_dom (hc.smul h) ?_).congr_right (Ev.all ?_)
  · exact (hc.val.norm.mul jet_val).congr (Ev.all (by intro; rw [norm_smul, mul_div_assoc]))
  · intro; rw [one_mul]; exact Real.sq_sqrt strong_nonneg

end

lemma spacetime {f : X 4 → ℝ} (hf : Integrable f) :
    (∫ t in Ioc a b, row f t) = ∫ x in {x : X 4 | x 0 ∈ Ioc a b}, f x := by
  rw [← (volume_cons 3).setIntegral_preimage_emb (measurableEmbedding_cons 3)]
  have he : (fun z : ℝ × X 3 => X.cons z.1 z.2) ⁻¹' {x : X 4 | x 0 ∈ Ioc a b} =
      Ioc a b ×ˢ (univ : Set (X 3)) := by ext; simp
  rw [he, ← Measure.prod_restrict, integral_prod, Measure.restrict_univ]
  · rfl
  rw [Measure.prod_restrict]
  exact ((volume_cons 3).integrable_comp_of_integrable hf).restrict

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Data fed into the slab estimate, charged to `D` with small-power loss. -/
def data (k ε : ℝ) (f : X 4 → F) (x) :=
  k^ε * ‖√(R k x) • f x‖^2

lemma data_nn (hk : 0 < k) (ε : ℝ) (f : X 4 → F) (x) : 0 ≤ data k ε f x := by
  unfold data; positivity

lemma data_reg (hk : 1 ≤ k) (ε : ℝ) {f : X 4 → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (data k ε f) ∧ HasCompactSupport (data k ε f) :=
  ⟨continuous_const.mul ((((continuous_iff_continuousAt.mpr fun _ =>
      (reg_R hk 0 _).continuousAt).sqrt.smul hf).norm).pow _),
    hc.mono (fun x hx hz => hx (by simp [data, hz]))⟩

lemma data_D (hk : 1 ≤ k) (ε : ℝ) {f : X 4 → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ t in Ioc a b, row (data k ε f) t) ≤ k^ε * D k f ^ 2 := by
  obtain ⟨hr, hs⟩ := data_reg hk ε hf hc
  have hi : Integrable (data k ε f) := hr.integrable_of_hasCompactSupport hs
  rw [spacetime hi, D, n2, norm2_sq, ← integral_const_mul]
  exact setIntegral_le_integral hi (.of_forall (data_nn (by price) ε f))

variable {K : Scale} {G : ℋ Princip}

lemma dom_W (K : Scale) {ε δ : ℝ} (h : ε ≤ δ) (x : ℋ (X 4)) :
    ordinary.Dom (W K.val δ x) (W K.val ε x) := by
  unfold W
  dominance only [h, (radius K x).mono fun h => h.1.le]

def size (k : ℝ) (u : X 4 → E) (x) :=
  (∑ i, ‖pd i u x‖) + ‖u x‖ / R k x

lemma size_nonneg (hk : 1 ≤ k) (x) : 0 ≤ size k u x := by
  have := R_pos hk x
  unfold size
  positivity

lemma force_bound {x : ℋ (X 4)} {v : ℋ (X 4 → E)} {f : ℋ (X 4 → F)}
    {ε δ : ℝ} (hle : ε ≤ δ)
    (h : ordinary.Dom (principal G v x) (‖f x‖ + W K.val δ x * size K.val v x)) :
    ordinary.Dom (‖principal G v x‖^2)
      (W K.val ε x * data K.val ε f x + W K.val ε x^2 * jetSq (R K.val x) v x) := by
  have hd : ordinary.Dom (size K.val v x) (√(jetSq (R K.val x) v x)) :=
    .add (.sum _ fun i _ => (jet_pd_dom i).norm) jet_val
  have hf : ordinary.Dom (‖f x‖^2) (W K.val ε x * data K.val ε f x) := by
    unfold W data
    dominance only [(radius K x).mono fun h => h.1]
  dominance only [h, hf, hd, dom_W K hle x,
    Ev.all (data_nn K.pos ε f x),
    Ev.all (zero_le_one.trans (W_one K.one_lt.le ε x)),
    Ev.all (jetSq_nonneg (R K.val x) v x)]

variable [FiniteDimensional ℝ E] {v : ℋ (X 4 → E)} {f : ℋ (X 4 → F)}

lemma ret_integral (hg : GoodG K G) (hu : Ev (Cpt v)) (hp : Ev (RP a v))
    (hf : Ev (Continuous f ∧ HasCompactSupport f))
    (h : WaveBound K G v f b) {l : ℝ} (ha : l < a) (hab : l ≤ b) :
    K.g.Dom (∫ t in Ioc l b, row (sink K.val v) t) (D K.val f ^ 2) := by
  obtain ⟨δ, hδ, hw⟩ := h
  obtain ⟨η, hη, hd⟩ := hg.bounds
  refine subpower (δ := min 1 (min δ η)) (by positivity) ?_
  rintro θ ⟨he0, he⟩
  let ε := θ/2
  obtain ⟨he, heδ, heη⟩ : ε ∈ Ioc 0 1 ∧ ε ≤ δ ∧ ε ≤ η := by
    unfold ε; price only [he, he0]
  let s : ℋ (X 4 → ℝ) := data K.val ε f
  have hr : Ev (∀ t ∈ Icc l b, Row t G v s) := by
    evt [hg.basic, hu, hf] with hG hu hf
    intro t _
    obtain ⟨hc, hs⟩ := data_reg K.one_lt.le ε hf.1 hf.2
    exact ⟨fun _ => hG.smooth.contDiffAt.of_le (by simp), fun _ => cat hu, .of_cpt hu.supp,
      ⟨.of_cpt hs, fun _ => (contDiff_zero.mpr hc).contDiffAt⟩, data_nn K.pos ε f⟩
  have hl (x : ℋ (X 4)) (hx : Ev (x 0 ∈ Icc l b)) (_ : Ev (x ∈ tsupport v)) :
      Here K ε G v x (s x) := by
    refine ⟨hg.basic.mono (fun hg => hg.symm _), hg.basic.mono (fun hg => hg.close _),
      ?_, ?_, force_bound heδ (hw x (hx.mono fun h => h.2))⟩
    · intro hR
      have hk : Cv (K.val ^ (-η)) 0 :=
        (tendsto_rpow_neg_atTop hη).comp (tendsto_atTop.2 K.large)
      have hm := (hd x).1.cv_zero (by simpa using hR.add hk)
      simpa using hm.add_const flat
    · intro i
      exact ((hd x).2 i).trans (dom_W K heη x)
  have hc := (estimateSlab he (Ev.all hab) ⟨_, Ev.all le_rfl⟩ hr hl).2
  suffices hz : ordinary.Dom
      (K.val ^ (-ε) * ∫ t in Ioc l b, row (sink K.val v) t)
      (K.val ^ ε * D K.val f ^ 2) by
    unfold ε at hz
    dominance only [hz]
  refine hc.mono ?_
  evt [hp, hf]
  have hz : row (plain v) l = 0 :=
    integral_eq_zero_of_ae (.of_forall fun y =>
      Coord.jet_zero (past_zero hp (by simpa using ha)) _)
  rw [hz, zero_add, abs_of_nonneg (integral_nonneg
    (fun _ => row_nonneg (data_nn K.pos ε f)))]
  exact (data_D K.one_lt.le ε hf.1 hf.2).trans (le_abs_self _)

/-- Budget for dissipated density through the sharp time horizon.
`Through K b v A` stands for control of the L¹ norm of `sink` through
`b` by `A²` (with subpower loss), in the form of a pointwise bound
at a generic L² probe. -/
def Through (K : Scale) (b : ℝ) (v : ℋ (X 4 → E)) (A : ℋ ℝ) :=
  ∀ᶠ z in lProbe (α := X 4) volume, Ev (z.x 0 ≤ b) → K.g.Dom (sink K.val v z.x) (A^2 * z.b^2)

theorem ret_through (hg : GoodG K G) (hu : Ev (Cpt v)) (hp : Ev (RP a v))
    (hf : Ev (Continuous f ∧ HasCompactSupport f))
    (h : WaveBound K G v f b) :
    Through K b v (D K.val f) := by
  let l := min a b - 1
  have ha : l < a := by unfold l; price
  let s := {x : X 4 | x 0 ∈ Ioc l b}
  have hs : MeasurableSet s := measurableSet_Ioc.preimage (continuous_apply _).measurable
  have he : K.g.OneProbe volume (s.indicator (sink K.val v)) (D K.val f ^ 2) := by
    refine .of_nonneg
      (Ev.all fun x => indicator_nonneg (fun _ _ => sink_nonneg K.one_lt.le) x)
      (hu.mono fun hu => (sink_int K.one_lt.le hu).indicator hs)
      ((ret_integral hg hu hp hf h ha (by unfold l; price)).congr ?_)
    evt [hu]; rw [integral_indicator hs]; exact spacetime (sink_int K.one_lt.le hu)
  refine he.mono fun z hz ht => hz.congr ?_
  evt [hp, ht]
  by_cases hx : l < z.x 0
  · exact indicator_of_mem (show z.x ∈ s from ⟨hx, ht⟩) _
  · rw [indicator_of_notMem (fun h => hx h.1), sink_zero (past_zero hp ((not_lt.mp hx).trans_lt ha))]

/-- Node estimate, smooth truncation with unit buffer. -/
theorem ret_sink (hg : GoodG K G) (hu : Ev (Cpt v)) (hp : Ev (RP a v))
    (hf : Ev (Continuous f ∧ HasCompactSupport f))
    (h : WaveBound K G v f (b+1)) :
    K.g.OneProbe volume (sink K.val (stop b v)) (D K.val f ^ 2) := by
  refine Eventually.mono (ret_through hg hu hp hf h) fun z hz => ?_
  by_cases hx : Ev (z.x 0 ≤ b+1)
  · exact (stop_sink K hu).of_ordinary.trans (hz hx)
  · exact Gauge.Dom.zero.congr ((Ev.not_iff.mpr hx).mono fun h =>
      (sink_zero (stop_right (not_le.mp h))).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor
