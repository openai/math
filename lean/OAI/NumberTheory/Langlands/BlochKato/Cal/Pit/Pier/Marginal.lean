module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Unroll

/-!
# Marginal formulas

First, a relative meter gives the correct marginal if its arc leg
is selected according to a test, its partner footprint is constant,
and for each leg the weighted multiplicity of the test satisfies
a numerical relation.

Dual exact marginal for an axis meter, if all legs selected and
the relative pull factor is right.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory TimeGroup Set Pump Surface


def Close (δ x y : ℝ) := |x - y| ≤ δ * y

lemma Close.refl {δ x : ℝ} (d : 0 ≤ δ) (h : 0 ≤ x) : Close δ x x := by
  simpa [Close] using mul_nonneg d h

lemma Close.scale {δ x y c} (h : Close δ x y) (p : 0 ≤ c) : Close δ (x*c) (y*c) := by
  unfold Close
  rw [← sub_mul,abs_mul,abs_of_nonneg p, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h p

lemma Close.zero (δ) : Close δ 0 0 := by simp [Close]

lemma Close.integral {A : Type} [MeasurableSpace A] {m : Measure A}
    {f g : A → ℝ} {δ} (hf : Integrable f m) (hg : Integrable g m)
    (h : ∀ x, Close δ (f x) (g x)) :
    Close δ (∫ x, f x ∂m) (∫ x, g x ∂m) := by
  rw [Close, ← integral_sub hf hg, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono ((hf.sub hg).abs) (hg.const_mul _) h)

abbrev Near (s : Scale) := Close (s (-10000))

variable {μ : Mission} {k : ℕ}

namespace Arc

open Analysis.Langlands

variable (b : Arc μ k)

/-- Footprint/gauge-density ratio. -/
def lure (s) (x : Step μ k) := route s x / tint b.i (pitch μ x)

lemma lure_mul (s x) : b.lure s x * tint b.i (pitch μ x) = route s x :=
  div_mul_cancel₀ _ (tint_pos ..).ne'

lemma lure_density (s x) : b.lure s x * b.density b.i (pitch μ x) = b.foot s x := by
  rw [density, ← mul_assoc,lure_mul,Arc.foot]

variable {b}

lemma Framed.meter (h : b.Framed) {s} (sp : 0 < s)
    {P : ℝ → (Ray μ k → ℝ) → Prop}
    (pay : ∀ (f : Step μ k → ℝ), Strip b f → Strip b (fun x => b.lure s x * f x) →
      0 ≤ f → P (∫ x, f x ∂kappa _) (fun i => b.lure s (b.ray i) * f (b.ray i)))
    (c) :
    Pump.Meter (μ.B k) b.i s P (b.band.d c) := by
  refine .rel (h.nn _) (h.short _) ?_
  intro g m p d
  let f := fun x => tint b.i (pitch μ x) * g x
  have pos : 0 ≤ f := fun x => mul_nonneg (tint_pos ..).le (p x)
  have z x (e : x ∉ b.zone) : g x = 0 :=
    le_antisymm ((d x).trans_eq (h.miss e _)) (p x)
  have o (x) : b.lure s x * f x = route s x * g x := by rw [← lure_mul,mul_assoc]
  have st : Strip b f := by
    refine ⟨(stroke_int b.i (b.age {c})).mono' ?_ ?_,fun x n => by simp [f,z x n]⟩
    · refine (AEMeasurable.mul ?_ m).aestronglyMeasurable
      have e : Measurable fun x : Step μ k => tint b.i (pitch μ x) := by
        cases b.i
        · exact measurable_const
        · exact Age.continuous_u.measurable
      exact e.aemeasurable
    · exact .of_forall fun x => by
        rw [Real.norm_of_nonneg (pos x)]
        exact mul_le_mul_of_nonneg_left (d x) (tint_pos ..).le
  have tt : Strip b (fun x => b.lure s x * f x) := by
    simp_rw [o]
    refine ⟨(stroke_int false (b.age {c})).mono' ?_ ?_,fun x n => by simp [z x n]⟩
    · have e : Measurable (route (μ := μ) (k := k) s) :=
        (continuous_const.min (continuous_const.mul Age.continuous_u)).measurable
      exact (e.aemeasurable.mul m).aestronglyMeasurable
    · exact .of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (route_pos sp x).le (p x))]
        exact mul_le_mul (min_le_left ..) (d x) (p x) zero_le_one
  change P _ (pull s g)
  rw [show pull s g = _ from funext fun i => (pull_eq z s).trans (o (b.ray i)).symm]
  exact pay f st tt pos

variable (b) (w : Match μ k)

/-- Selection criterion in terms of this arc. -/
structure Captures (v : Nat.Primes → Set (Step μ k)) : Prop where
  meas (p) : MeasurableSet (v p)
  sel (i : Ray μ k) : i.p ∈ w.primes →
    (i.z ∈ w.sel i.p ↔ b.ray i ∈ b.zone ∧ b.ray i ∈ v i.p)

open scoped Classical in
def visits (v : Nat.Primes → Set (Step μ k)) (x) :=
  ∑ p ∈ w.primes with x ∈ v p, logPrime p

variable {b w} {v : Nat.Primes → Set (Step μ k)}

lemma Captures.caught (h : b.Captures w v) : b.Caught w :=
  fun i l => ⟨_,((h.sel i l.1).mp l.2).1⟩

lemma Framed.marginal (h : b.Framed) (r : w.Good) (c : b.Captures w v)
    {a : Band (μ.B k)} {M}
    (m : ∀ i, w.Live i → w.foot a.D i = M)
    {s} (n : ∀ x ∈ b.zone, Near s (visits w v x * (M / w.s * b.lure w.s x)) a.T) :
    w.Marginal s b.band a := by
  classical
  apply h.meter r.pos
  intro f sf tf p
  let g := fun x => M / w.s * (b.lure w.s x * f x)
  let u := fun i => b.lure w.s (b.ray i) * f (b.ray i)
  have sg : Strip b g := tf.scale _
  let l := fun p x => logPrime p * (v p).indicator g x
  have t q (hq : q ∈ w.primes) : Integrable (l q) (kappa _) :=
    (sg.clip (c.meas q)).1.const_mul _
  have e : w.bill a.D u = ∫ x, ∑ q ∈ w.primes, l q x ∂kappa _ := by
    rw [bill_sum, integral_finsetSum _ t]
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp only [l]
    rw [integral_const_mul]
    refine (sg.clip (c.meas q)).send (r.meas q hq) ?_ ?_
    · intro z hz
      rw [indicator_of_mem (((c.sel ⟨q,z⟩ hq).mp hz).2),ticket,m _ ⟨hq,hz⟩]
    · intro z hz
      rw [indicator_apply]
      split
      · exact sg.2 _ (fun d => hz ((c.sel ⟨q,z⟩ hq).mpr ⟨d,by assumption⟩))
      · rfl
  change Near s (w.bill a.D u) _
  rw [e, ← integral_const_mul]
  refine Close.integral (integrable_finsetSum _ t) (sf.1.const_mul _) ?_
  intro x
  have i : ∑ q ∈ w.primes, l q x = visits w v x * g x := by
    simp [l,indicator_apply,visits,Finset.sum_mul, Finset.sum_filter]
  rw [i]
  dsimp only [g]
  rw [← mul_assoc (M / w.s), ← mul_assoc]
  by_cases d : x ∈ b.zone
  · exact (n x d).scale (p x)
  · rw [sf.2 x d,mul_zero,mul_zero]
    exact Close.zero _

def Net (b : Arc μ k) (w : Match μ k) := b.Captures w (fun _ => univ)

lemma Net.caught (c : b.Net w) : b.Caught w := Captures.caught c

lemma Net.sel (c : b.Net w) (i) (h : Sky.p i ∈ w.primes) :
    i.z ∈ w.sel i.p ↔ b.ray i ∈ b.zone :=
  (Captures.sel c i h).trans (and_iff_left (mem_univ _))

lemma Framed.strip (h : b.Framed) (j) : Strip b (stroke j b.whole) :=
  ⟨stroke_int .., fun x e => by rw [h.tracks,indicator_of_notMem e]⟩

end Arc

namespace Pole

variable {w : Match μ k} {a : Pole μ k}

lemma meter (e : a.Shares w) {d : (μ.B k).D} {P : ℝ → ℝ → Prop}
    (pay : ∀ p ∈ w.primes, ∀ g, Integrable g (poleLaw μ k p) → 0 ≤ g →
      ∀ u, (∀ z, u ⟨p,z⟩ = ratio a.i w.s * g (pole a.i ⟨p,z⟩)) →
        P (∫ y, g y ∂poleLaw μ k p) (lineBill w d u p))
    (c) :
    Pump.Meter (μ.B k) a.i w.s (fun t f => P t (w.bill d f)) (a.band.d c) := by
  refine .axis (a.u.good c.1) (a.nn _ _) ?_
  intro g m n h
  have t : Integrable g (poleLaw μ k c.1) :=
    ((a.mask c.1 c.2).integrable ((μ.B k).m_le c.1)).mono
      m.aestronglyMeasurable (.of_forall fun y => by
        rw [Real.norm_of_nonneg (n y)]
        exact (h y).trans (le_abs_self _))
  have p : c.1.val ∈ w.primes := e.symm ▸ c.1.property
  rw [bill_sum,Finset.sum_eq_single_of_mem _ p]
  · refine pay _ p g t n _ ?_
    intro z
    simp only [↓reduceDIte]
    simp only [ratio,pole]
    split <;> simp
  · intro q _ v
    simp [lineBill,ticket,Ne.symm v]

/-- Slope right for an exact axis vs rel test. -/
def Paired (w : Match μ k) (b : Arc μ k) (a : Pole μ k) :=
  ∀ x ∈ b.zone, ratio a.i w.s / w.s * b.lure w.s x = 1

variable {b : Arc μ k}

lemma left (e : a.Shares w) (h : b.Framed) (r : w.Good) (c : b.Net w) (q : Paired w b a)
    (s) : w.Marginal s b.band a.band := by
  classical
  refine h.marginal r c (M := a.foot w.s)
    (fun i l => a.footprint (e ▸ l.1)) ?_
  intro x d
  have : a.foot w.s / w.s * b.lure w.s x = a.b := by
    rw [Pole.foot,mul_comm _ a.b,mul_div_assoc,mul_assoc,q x d,mul_one]
  have v : Arc.visits w (fun _ => univ) x = a.u.total := by
    simp [Arc.visits,show w.primes = a.u.s from e,Pool.total]
  rw [this,v,a.cost,mul_comm]
  exact Close.refl (s.pos _).le a.T_pos.le

lemma right (e : a.Shares w) (h : b.Framed) (r : w.Good) (c : b.Net w) (q : Paired w b a)
    (s) : w.Marginal s a.band b.band := by
  refine meter e (P := fun t v => Near s v (b.band.T * t)) ?_
  intro p d g t n u v
  rw [(h.strip b.i).push t a.i (r.meas p d)]
  · rw [integral_stroke,h.moment,h.T]
    exact Close.refl (s.pos _).le (mul_nonneg (b.mass_pos _).le (integral_nonneg n))
  · intro z m
    have l := c.caught (i := ⟨p,z⟩) ⟨d,m⟩
    rw [ticket,h.footprint l,v,h.tracks,indicator_of_mem l.in_zone,← b.lure_density]
    conv_rhs => rw [← one_mul (b.density ..), ← q _ l.in_zone]
    ring
  · intro z m
    exact (h.strip _).2 _ (mt (c.sel ⟨p,z⟩ d).mpr m)

end Pole

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
