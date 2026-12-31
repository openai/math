module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Light
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity

/-! ### Abstract spaces -/

namespace One

abbrev Powers := EReal × EReal
abbrev Lifetime : Type := Ioi (0 : ℝ)

/-- Three kinds of outcome. The factors carry their ordinary topologies (order topology,
including at infinity, on powers). -/
abbrev Outcome := Unit ⊕ (Powers ⊕ (Lifetime × Powers))

namespace Outcome

abbrev normal : Outcome := .inl ()
abbrev super (p : Powers) : Outcome := .inr (.inl p)
abbrev explosive (t : Lifetime) (p : Powers) : Outcome := .inr (.inr (t, p))

end Outcome

/-- Superhyperbolic column of Table 1. -/
def superInterval (n d : ℕ) : Set EReal :=
  if n < 5 then ∅
  else if n = 5 ∧ d = 3 then Icc 1 ((6 / 5 : ℝ) : EReal)
  else Ici 1

/-- Explosive column of Table 1. -/
def explInterval (n d : ℕ) : Set EReal :=
  if n < 6 then ∅
  else if n = 6 ∧ d = 3 then Ici 3
  else Ici 0

/-- Strict finite interior for superhyperbolic prescriptions. -/
def superInterior (n d : ℕ) : Set ℝ :=
  if n < 5 then ∅
  else if n = 5 ∧ d = 3 then Ioo 1 (6 / 5)
  else Ioi 1

/-- Strict finite interior for explosive prescriptions. -/
def explInterior (n d : ℕ) : Set ℝ :=
  if n < 6 then ∅
  else if n = 6 ∧ d = 3 then Ioi 3
  else Ioi 0

def triangle (A : Set EReal) : Set Powers :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2}

/-- Allowed outcome space `𝓢` in Theorem A. -/
def allowed (n d : ℕ) : Set Outcome :=
  {o | match o with
       | .inl _ => True
       | .inr (.inl p) => p ∈ triangle (superInterval n d)
       | .inr (.inr tp) => tp.2 ∈ triangle (explInterval n d)}

/-- Prescriptions for rates at anomalous ends, Theorem B. -/
inductive Law
  | finite (lo hi : ℝ)
  | unbounded (lo : ℝ)
  | stretched (β : ℝ)
  | exp
  | doubleExp

namespace Law

def lower : Law → EReal
  | .finite lo _ | .unbounded lo => lo
  | _ => ⊤

def upper : Law → EReal
  | .finite _ hi => hi
  | _ => ⊤

abbrev powers (l : Law) : Powers := (l.lower, l.upper)

/-- Law is valid in the given interval; exponential and double-exponential laws only for
superhyperbolic escape. -/
def Valid (l : Law) (n : ℕ) (interior : Set ℝ) (isSuper : Prop) : Prop :=
  match l with
  | .finite lo hi =>
    lo ∈ interior ∧ hi ∈ interior ∧ lo ≤ hi ∧
    ((IsAlgebraic ℚ lo ∧ IsAlgebraic ℚ hi) ∨ (lo = hi ∧ Light lo))
  | .unbounded lo => 6 ≤ n ∧ lo ∈ interior ∧ IsAlgebraic ℚ lo
  | .stretched β => 6 ≤ n ∧ 0 < β ∧ IsAlgebraic ℚ β
  | .exp | .doubleExp => 6 ≤ n ∧ isSuper

/-- Extra rate requirements (besides the lower and upper powers).
`D` is diameter; `s` elapsed time or reciprocal remaining time, toward endpoint `F`. -/
def Rate (l : Law) (D s : ℝ → ℝ) (F : Filter ℝ) : Prop :=
  match l with
  | .finite lo hi => lo = hi → D =Θ[F] (fun t => s t ^ lo)
  | .unbounded _ => True
  | .stretched β => ∃ c, 0 < c ∧ Tendsto (fun t => Real.log (D t) / s t ^ β) F (𝓝 c)
  | .exp => ∃ c, 0 < c ∧ D =Θ[F] (fun t => Real.exp (c * s t))
  | .doubleExp => ∃ c, 0 < c ∧ Tendsto (fun t => Real.log (Real.log (D t)) / s t) F (𝓝 c)

end Law

inductive Prescription
  | normal
  | super (law : Law)
  | explosive (law : Law) (window : Set ℝ)

namespace Prescription

def Valid (p : Prescription) (n d : ℕ) : Prop :=
  match p with
  | .normal => True
  | .super l => l.Valid n (superInterior n d) True
  | .explosive l window =>
    l.Valid n (explInterior n d) False ∧
    window ⊆ Ioi 0 ∧ MeasurableSet window ∧ 0 < volume window

/-- Outcomes compatible with a prescription (just at the level of the data recorded). -/
def outcomes : Prescription → Set Outcome
  | .normal => {Outcome.normal}
  | .super l => {Outcome.super l.powers}
  | .explosive l w => {o | ∃ t : Lifetime, (t : ℝ) ∈ w ∧ o = Outcome.explosive t l.powers}

end Prescription

end One

/-! ### On motions -/

open OAI.MathematicalPhysics.NewtonianGravity.One
section

variable {ι : Type} [Fintype ι] (m : Mass ι) {d : ℕ}

namespace Mass

variable (s : Side) (z : Phase ι d)

/-- Time scale used to measure growth: elapsed time at a complete end, inverse remaining
time at a finite end. -/
def endScale (t : ℝ) : ℝ :=
  if (m.vf d).life s z = ⊤ then t else (((m.vf d).life s z).toReal - t)⁻¹

def endDiam (t : ℝ) : ℝ :=
  diameter ((m.vf d).flow (s.time t) z).1

/-- Log-log growth statistic `G(t)`. -/
def power (t : ℝ) : ℝ :=
  Real.log (m.endDiam s z t) / Real.log (m.endScale s z t)

def lowerPower : EReal :=
  liminf (fun t => (m.power s z t : EReal)) ((m.vf d).endFilter s z)

def upperPower : EReal :=
  limsup (fun t => (m.power s z t : EReal)) ((m.vf d).endFilter s z)

/-- At explosive ends the lifetime, as a point of `(0,∞)`. Arbitrary fallback otherwise. -/
def lifeParam : Lifetime :=
  if h : 0 < ((m.vf d).life s z).toReal then
    ⟨((m.vf d).life s z).toReal, h⟩ else ⟨1, mem_Ioi.mpr zero_lt_one⟩

/-- The statistics are defined on a class of ends that will have full measure. -/
def Classified : Prop :=
  m.Normal s z ∨ m.Super s z ∨ m.Explosive s z

open Classical in
/-- Outcome (with an arbitrary fallback for unclassified ends). -/
def outcome : Outcome :=
  if m.Super s z then .super (m.lowerPower s z, m.upperPower s z)
  else if m.Explosive s z then
    .explosive (m.lifeParam s z) (m.lowerPower s z, m.upperPower s z)
  else .normal

/-- Recorded past and future statistics (past first). -/
def outcomePair : Outcome × Outcome :=
  (m.outcome .past z, m.outcome .future z)

end Mass

namespace One

/-- The powers and rate, if any, are as prescribed by the law. -/
def Law.Holds (l : Law) (m : Mass ι) (s : Side) (z : Phase ι d) : Prop :=
  m.lowerPower s z = l.lower ∧ m.upperPower s z = l.upper ∧
  l.Rate (m.endDiam s z) (m.endScale s z) ((m.vf d).endFilter s z)

/-- The end meets all requirements. -/
def Prescription.Holds (p : Prescription) (m : Mass ι) (s : Side) (z : Phase ι d) : Prop :=
  match p with
  | .normal => m.Normal s z
  | .super l => m.Super s z ∧ l.Holds m s z
  | .explosive l w =>
    m.Explosive s z ∧ l.Holds m s z ∧ ((m.vf d).life s z).toReal ∈ w

end One

namespace Mass

variable (s : Side) (z : Phase ι d)

/-! ### General power bounds -/

theorem endScale_tendsto :
    Tendsto (m.endScale s z) ((m.vf d).endFilter s z) atTop := by
  unfold endScale VF.endFilter endFilter
  split
  · exact tendsto_id
  · set T := ((m.vf d).life s z).toReal
    have ht : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_right nhdsWithin_le_nhds
    have hs := ht.const_sub T
    rw [sub_self] at hs
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs, eventually_mem_nhdsWithin.mono fun _ h => mem_Ioi.mpr (sub_pos.mpr h)⟩)

theorem endDiam_nonneg (t : ℝ) : 0 ≤ m.endDiam s z t :=
  Metric.diam_nonneg

theorem lowerPower_le_upperPower : m.lowerPower s z ≤ m.upperPower s z := by
  have : ((m.vf d).endFilter s z).NeBot := by
    unfold VF.endFilter endFilter
    split <;> infer_instance
  unfold lowerPower upperPower
  exact liminf_le_limsup

variable {m s z}

theorem le_lowerPower_of_eventually {a : ℝ}
    (h : ∀ᶠ t in (m.vf d).endFilter s z, m.endScale s z t ^ a ≤ m.endDiam s z t) :
    (a : EReal) ≤ m.lowerPower s z := by
  refine le_liminf_of_le (h := ?_)
  refine ((m.endScale_tendsto s z).eventually (eventually_gt_atTop 1) |>.and h).mono ?_
  rintro t ⟨hs, hd⟩
  have hs' := zero_lt_one.trans hs
  refine EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Real.log_pos hs)).mpr ?_)
  rw [← Real.log_rpow hs']
  exact Real.log_le_log (Real.rpow_pos_of_pos hs' _) hd

private theorem complete_scale (h : (m.vf d).life s z = ⊤) :
    (m.vf d).endFilter s z = atTop ∧ m.endScale s z = id :=
  ⟨ite_eq_left h, funext (fun _ => ite_eq_left h)⟩

theorem Super.one_le_lowerPower (h : m.Super s z) :
    1 ≤ m.lowerPower s z := by
  refine le_lowerPower_of_eventually (a := 1) ?_
  obtain ⟨hf, hs⟩ := complete_scale h.2.1
  simp only [hf, hs, id, Real.rpow_one]
  exact ((eventually_gt_atTop 0).and (h.2.2.eventually (eventually_ge_atTop 1))).mono
    fun _ ht => (one_le_div₀ ht.1).mp ht.2

theorem Explosive.zero_le_lowerPower (h : m.Explosive s z) :
    0 ≤ m.lowerPower s z := by
  refine le_lowerPower_of_eventually (a := 0) ?_
  simp only [Real.rpow_zero]
  exact h.2.2.eventually (eventually_ge_atTop 1)

theorem tendsto_of_lt_lowerPower {a : ℝ} (ha : 0 ≤ a)
    (h : (a : EReal) < m.lowerPower s z) :
    Tendsto (fun t => m.endDiam s z t / m.endScale s z t ^ a)
      ((m.vf d).endFilter s z) atTop := by
  obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real h
  have hab' := EReal.coe_lt_coe_iff.mp hab
  have hb' := eventually_lt_of_lt_liminf hb
  have hs := m.endScale_tendsto s z
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (sub_pos.mpr hab')).comp hs)
  refine ((hs.eventually (eventually_gt_atTop 1)).and hb').mono ?_
  rintro t ⟨ht, hd⟩
  have ht' := zero_lt_one.trans ht
  have hl := (lt_div_iff₀ (Real.log_pos ht)).mp (EReal.coe_lt_coe_iff.mp hd)
  have hd' : 0 < Real.log (m.endDiam s z t) :=
    (mul_pos (ha.trans_lt hab') (Real.log_pos ht)).trans hl
  have hp : 0 < m.endDiam s z t := by
    apply lt_of_le_of_ne (m.endDiam_nonneg _ _ _)
    intro e
    rw [← e, Real.log_zero] at hd'
    exact lt_irrefl _ hd'
  rw [Function.comp_apply, Real.rpow_sub ht']
  apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos ht' _).le
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos ht' _) hp, Real.log_rpow ht']
  exact hl.le

theorem super_of_one_lt_lowerPower (hz : z ∈ ordinary) (hT : (m.vf d).life s z = ⊤)
    (h : 1 < m.lowerPower s z) : m.Super s z := by
  refine ⟨hz, hT, ?_⟩
  obtain ⟨hf, hs⟩ := complete_scale hT
  simpa only [endDiam, hf, hs, id, Real.rpow_one] using tendsto_of_lt_lowerPower zero_le_one h

theorem explosive_of_zero_lt_lowerPower (hz : z ∈ ordinary) (hT : (m.vf d).life s z ≠ ⊤)
    (h : 0 < m.lowerPower s z) : m.Explosive s z := by
  refine ⟨hz, hT, ?_⟩
  simpa only [endDiam, Real.rpow_zero, div_one] using tendsto_of_lt_lowerPower le_rfl h

end Mass

end

/-! ### Allowed set -/

namespace One

variable {n d : ℕ}

private theorem Law.Valid.six_or {l : Law} {J : Set ℝ} {P : Prop}
    (h : l.Valid n J P) : 6 ≤ n ∨ J.Nonempty := by
  cases l with
  | finite lo hi => exact .inr ⟨lo, h.1⟩
  | _ => exact .inl h.1

theorem Law.Valid.five_le {l : Law} (h : l.Valid n (superInterior n d) True) :
    5 ≤ n := by
  rcases h.six_or with h6 | hJ
  · exact Nat.le_trans (by decide) h6
  · exact not_lt.mp fun hn => hJ.ne_empty (ite_eq_left hn)

theorem Law.Valid.six_le {l : Law} (h : l.Valid n (explInterior n d) False) :
    6 ≤ n := by
  rcases h.six_or with h6 | hJ
  · exact h6
  · exact not_lt.mp fun hn => hJ.ne_empty (ite_eq_left hn)

theorem Prescription.Valid.five_le {p : Prescription} (h : p.Valid n d)
    (hp : p ≠ .normal) : 5 ≤ n := by
  cases p with
  | normal => exact absurd rfl hp
  | super l => exact Law.Valid.five_le h
  | explosive l _ => exact Nat.le_trans (by decide) h.1.six_le

theorem isClosed_superInterval : IsClosed (superInterval n d) := by
  unfold superInterval
  split
  · exact isClosed_empty
  split
  · exact isClosed_Icc
  · exact isClosed_Ici

theorem isClosed_explInterval : IsClosed (explInterval n d) := by
  unfold explInterval
  split
  · exact isClosed_empty
  split <;> exact isClosed_Ici

theorem isClosed_triangle {A : Set EReal} (hA : IsClosed A) : IsClosed (triangle A) :=
  (hA.preimage continuous_fst).inter
    ((hA.preimage continuous_snd).inter (isClosed_le continuous_fst continuous_snd))

theorem isClosed_allowed : IsClosed (allowed n d) :=
  isClosed_sum_iff.mpr ⟨isClosed_univ, isClosed_sum_iff.mpr
    ⟨isClosed_triangle isClosed_superInterval,
      (isClosed_triangle isClosed_explInterval).preimage continuous_snd⟩⟩

/-! ### Density -/

private def good (J : Set ℝ) : Set EReal :=
  {x | ∃ r : ℝ, r ∈ J ∧ IsAlgebraic ℚ r ∧ (r : EReal) = x}

private lemma closure_subset_closure_good {W : Set EReal} {J : Set ℝ} (hW : IsOpen W)
    (h : ∀ r : ℝ, (r : EReal) ∈ W → r ∈ J) :
    closure W ⊆ closure (good J) := by
  refine closure_minimal (fun x hx => mem_closure_iff.mpr ?_) isClosed_closure
  intro u hu hxu
  obtain ⟨_, ⟨hq, hq'⟩, q, rfl⟩ := Dense.inter_open_nonempty EReal.denseRange_ratCast
    (u ∩ W) (hu.inter hW) ⟨x, hxu, hx⟩
  exact ⟨_, hq, q, h _ hq', isAlgebraic_algebraMap q, rfl⟩

private lemma Ici_subset_closure_good (a : ℝ) :
    Ici (a : EReal) ⊆ closure (good (Ioi a)) := by
  rw [← closure_Ioi' ⟨⊤, EReal.coe_lt_top a⟩]
  exact closure_subset_closure_good isOpen_Ioi (fun _ => EReal.coe_lt_coe_iff.mp)

private lemma Icc_subset_closure_good (a b : ℝ) (hab : a < b) :
    Icc (a : EReal) b ⊆ closure (good (Ioo a b)) := by
  rw [← closure_Ioo (EReal.coe_lt_coe_iff.mpr hab).ne]
  exact closure_subset_closure_good isOpen_Ioo
    fun _ h => ⟨EReal.coe_lt_coe_iff.mp h.1, EReal.coe_lt_coe_iff.mp h.2⟩

private lemma super_subset_closure :
    superInterval n d ⊆ closure (good (superInterior n d)) := by
  unfold superInterval superInterior
  split
  · exact empty_subset _
  split
  · exact Icc_subset_closure_good 1 _ (by norm_num)
  · exact Ici_subset_closure_good 1

private lemma expl_subset_closure :
    explInterval n d ⊆ closure (good (explInterior n d)) := by
  unfold explInterval explInterior
  split
  · exact empty_subset _
  split
  · exact Ici_subset_closure_good 3
  · exact Ici_subset_closure_good 0

private lemma triangle_subset_closure {A B : Set EReal} (h : A ⊆ closure B) :
    triangle A ⊆ closure (triangle B) := by
  let f (p : Powers) := (p.1, max p.1 p.2)
  have hm : MapsTo f (B ×ˢ B) (triangle B) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨hx, max_rec (fun _ => hx) (fun _ => hy), le_max_left x y⟩
  have hc : Continuous f :=
    continuous_fst.prodMk (continuous_fst.max continuous_snd)
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  have hf : f (x, y) = (x, y) := Prod.ext rfl (max_eq_right hxy)
  rw [← hf]
  apply hm.closure hc
  rw [closure_prod_eq]
  exact ⟨h hx, h hy⟩

private lemma exists_law {A : Set EReal} {J : Set ℝ} (h : A ⊆ closure (good J))
    {p : Powers} (hp : p ∈ triangle A) {V : Set Powers} (hV : V ∈ 𝓝 p)
    (n : ℕ) (isSuper : Prop) :
    ∃ l : Law, l.Valid n J isSuper ∧ l.powers ∈ V := by
  obtain ⟨⟨_, _⟩, hv, ha, hb, hab⟩ :=
    mem_closure_iff_nhds.mp (triangle_subset_closure h hp) V hV
  rcases ha with ⟨a, ha, ha', rfl⟩
  rcases hb with ⟨b, hb, hb', rfl⟩
  exact ⟨.finite a b, ⟨ha, hb, EReal.coe_le_coe_iff.mp hab, Or.inl ⟨ha', hb'⟩⟩, hv⟩

/-- Any neighborhood of an allowed outcome contains a valid prescription. -/
theorem exists_prescription {o : Outcome} (ho : o ∈ allowed n d)
    {U : Set Outcome} (hU : U ∈ 𝓝 o) :
    ∃ p : Prescription, p.Valid n d ∧ p.outcomes ⊆ U := by
  rcases o with _ | p | ⟨t, p⟩
  · exact ⟨.normal, trivial, singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩
  · have hv : Outcome.super ⁻¹' U ∈ 𝓝 p :=
      (continuous_inr.comp continuous_inl).continuousAt hU
    obtain ⟨l, hl, hlv⟩ := exists_law super_subset_closure ho hv n True
    exact ⟨.super l, hl, singleton_subset_iff.mpr hlv⟩
  · have hv : (Sum.inr ∘ Sum.inr) ⁻¹' U ∈ 𝓝 (t, p) :=
      (continuous_inr.comp continuous_inr).continuousAt hU
    obtain ⟨W, hW, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hv
    obtain ⟨l, hl, hlv⟩ := exists_law expl_subset_closure ho hV n False
    obtain ⟨g, hg, hgo, htg⟩ := mem_nhds_iff.mp hW
    have ow := isOpen_Ioi.isOpenMap_subtype_val g hgo
    refine ⟨.explosive l (Subtype.val '' g),
      ⟨hl, image_subset_iff.mpr (fun s _ => s.property), ow.measurableSet,
        ow.measure_pos _ ⟨_, t, htg, rfl⟩⟩, ?_⟩
    rintro _ ⟨s, ⟨r, hr, e⟩, rfl⟩
    obtain rfl := Subtype.ext e
    exact hsub ⟨hg hr, hlv⟩

end One
end OAI.MathematicalPhysics.NewtonianGravity
