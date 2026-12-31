module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Tame low estimates for regular jet expressions

Given a low norm through `n` derivatives and cheaper control on values,
interpolate in slope (using view regularity). Apply the jet symbol calculus at
that slope. Thus expression and Taylor estimates pay for the low norm only
once, beyond the fixed loss from values. Throughout the band, the same
argument at each finite order returns the same reserve.

The metric slots are assumed to stay compactly temporal, in the sense of
`hcv` below: convergence at every test point to a temporal value. We
can thus test them with no size loss. Other slots can grow.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.TaylorCost

set_option autoImplicit false

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Scale} {d : View K E}
  {f : Inp ℝ → F} {N : ℕ}
  {p q : ℋ (E → Inp ℝ)}
  {n : ℕ} {x b c B : ℝ}

/-! ## Slope version of a pair of bounds

Cost `B` through `n` derivatives corresponds to slope `B/n` (for `n=0`,
no cost and we just take zero slope).
-/

private abbrev tilt (K : Scale) (n : ℕ) (B : ℝ) : ℋ (ι → ℝ) :=
  fun _ => K.val ^ (B / n)

private lemma to_tilt {u : ℋ (E → F)} (hr : d.Reg 0)
    (hb : d.bare.Bd b u) (h : d.bare.Low n (b + B) u) (hB : 0 ≤ B)
    (y : ℋ E) (hy : d.has y) :
    K.g.Sym n u y (tilt K n B) (K.val ^ b) := by
  have hx : 0 ≤ B/n := div_nonneg hB (Nat.cast_nonneg _)
  have hl : d.bare.Low n (b + n * (B/n)) u := by
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine .intro h.uc ?_
      intro w hw
      obtain rfl : w = [] := by simpa using hw
      exact hb
    · rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  simpa only [View.bare, View.weigh, one_mul] using
    (hr.bare.mono hx).sym_of_low hx hb hl y hy

omit [Finite ι] in
private lemma of_tilt {u : ℋ (E → F)} (hB : 0 ≤ B)
    (h : ∀ y : ℋ E, d.has y →
      K.g.Sym n u y (tilt K n B) (K.val ^ b)) :
    d.bare.Low n (b + B) u := by
  obtain ⟨hu, ha⟩ := (View.sym_iff_jet (d := d.bare) (k := n) (x := B/n) (b := b) (f := u)).mp
    (fun y hy => by simpa only [View.bare, View.weigh, one_mul] using h y hy)
  refine .intro hu fun w hw => (ha w (Nat.cast_le.mpr hw)).mono ?_
  refine add_le_add_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
    (div_nonneg hB (Nat.cast_nonneg n))).trans ?_) _
  by_cases hn : n = 0
  · simpa only [hn, Nat.cast_zero, zero_mul]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-! ## Low estimates -/

section Low
open scoped Dominance

private def metr : Inp ℝ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (IdI.g i)

variable (hf : TaylorCost E f N) (hr : d.Reg 0)
  (hp : d.bare.Low n B p) (hp' : d.bare.Bd b p) (hb : 0 ≤ b) (hB : 0 ≤ B)
  (hcv : ∀ y : ℋ E, d.has y → ∃ a, Cv (p y).g a ∧ Temporal (unpack a))
include hf hr hp hp' hb hB hcv

omit hf in
/-- Test at slope `B/n`: cost `b` for the jet, zero for the metric. -/
private lemma jet (y : ℋ E) (hy : d.has y) :
    JetSym K.g n p y (tilt K n B) (K.val ^ b) := by
  refine ⟨by dominance only [hb], to_tilt hr hp'
    (hp.grow (le_add_of_nonneg_left hb)) hB y hy, ?_, hcv y hy⟩
  have gm : d.bare.Bd 0 (fun y => (p y).g) := View.bd_bare.mpr fun z hz => by
    obtain ⟨_, ha, _⟩ := hcv z hz
    exact .of_dom (by simpa only [Real.rpow_zero] using ha.dom.of_ordinary (G := K.g))
  simpa only [Real.rpow_zero] using
    to_tilt hr gm (by rw [zero_add]; exact hp.map metr) hB y hy

/-- Expression estimate. `B` through `n`, `b` on values → `N*b+B` through `n`. -/
theorem low : d.bare.Low n (N*b + B) (fun y => f (p y)) :=
  of_tilt hB fun y hy =>
    (hf.single (jet hr hp hp' hb hB hcv y hy)).mono (by dominance only)

variable (hd : d.bare.Low n (c + B) (q - p)) (hd' : d.bare.Bd c (q - p)) (hc : c < 0)
include hd hd' hc

omit hf in
/-- Same slope works in Taylor tests from `p` to `q`. -/
private lemma low_pair {u : ℋ (E → F)} {e : ℝ}
    (h : ∀ y : ℋ E,
      JetSym K.g n p y (tilt K n B) (K.val ^ b) →
      JetSym K.g n q y (tilt K n B) (K.val ^ b) →
      Cv ((q y).g - (p y).g) 0 →
      K.g.Sym n (fun z => q z - p z) y (tilt K n B) (K.val ^ c) →
      K.g.Sym n u y (tilt K n B) (K.val ^ e)) :
    d.bare.Low n (e + B) u := by
  refine of_tilt hB fun y hy => ?_
  have jp := jet hr hp hp' hb hB hcv y hy
  have sd := to_tilt hr hd' hd hB y hy
  have hz : K.Bd c (q y - p y) := hd'.bare_val y hy
  have hm : Cv (q y - p y) 0 := cv_zero_iff.mpr (by dominance only [hz, hc])
  have cv : Cv ((q y).g - (p y).g) 0 := by
    simpa only [map_zero] using! hm.post metr.continuous.continuousAt
  refine h y jp ⟨jp.size, ?_, ?_, ?_⟩ cv sd
  · simpa only [Pi.sub_apply, add_sub_cancel] using
      jp.sym.add (sd.mono (by dominance only [hc, hb]))
  · have hdg : K.g.Sym n (fun z => (q z).g - (p z).g) y (tilt K n B) 1 :=
      (sd.clm metr).mono (by dominance only [hc])
    simpa only [add_sub_cancel] using jp.metric.add hdg
  · obtain ⟨a, ha, ht⟩ := jp.cv
    exact ⟨a, by simpa only [add_sub_cancel, add_zero] using ha.add cv, ht⟩

theorem low_diff :
    d.bare.Low n (c + N*b + B) (fun y => f (q y) - f (p y)) :=
  low_pair hr hp hp' hb hB hcv hd hd' hc fun _ jp jq cv sd =>
    (hf.diff jp jq cv sd).mono (by dominance only)

theorem low_quad :
    d.bare.Low n (2*c + N*b + B) (fun y => f (q y) - f (p y) -
      fderiv ℝ f (p y) (q y - p y)) :=
  low_pair hr hp hp' hb hB hcv hd hd' hc fun _ jp jq cv sd =>
    (hf.quad jp jq cv sd).mono (by dominance only)

theorem low_cubic :
    d.bare.Low n (3*c + N*b + B) (fun y => f (q y) - f (p y) -
      fderiv ℝ f (p y) (q y - p y) -
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) (p y) (q y - p y) (q y - p y)) :=
  low_pair hr hp hp' hb hB hcv hd hd' hc fun _ jp jq cv sd =>
    (hf.cubic jp jq cv sd).mono (by dominance only)

end Low

/-! ## Band estimates -/

variable (hf : TaylorCost E f N) (hr : d.Reg 0)
  (hp : d.bare.Band n x b p) (hb : 0 ≤ b)
  (hcv : ∀ y : ℋ E, d.has y → ∃ a, Cv (p y).g a ∧ Temporal (unpack a))
include hf hr hp hb hcv

theorem band : d.bare.Band n x (N*b + b) (fun y => f (p y)) := by
  intro m
  rw [add_assoc]
  exact hf.low hr (hp m) hp.bd hb (by positivity) hcv

variable (hd : d.bare.Band n x c (q - p)) (hc : c < 0)
include hd hc

omit hf hr hcv hc [Finite ι] in
/-- Through each order take `B` to be the band cost for `p`. -/
private lemma band_pair {u : ℋ (E → F)} {e : ℝ}
    (h : ∀ {m : ℕ} {B : ℝ}, 0 ≤ B → d.bare.Low m B p → d.bare.Low m (c + B) (q - p) →
      d.bare.Low m (e + B) u) :
    d.bare.Band n x (e + b) u := by
  intro m
  rw [add_assoc]
  exact h (by positivity) (hp m)
    ((hd m).grow (add_le_add_right (le_add_of_nonneg_left hb) _))

theorem band_diff :
    d.bare.Band n x (c + N*b + b) (fun y => f (q y) - f (p y)) :=
  band_pair hp hb hd fun hB lp ld =>
    hf.low_diff hr lp hp.bd hb hB hcv ld hd.bd hc

theorem band_quad :
    d.bare.Band n x (2*c + N*b + b) (fun y => f (q y) - f (p y) -
      fderiv ℝ f (p y) (q y - p y)) :=
  band_pair hp hb hd fun hB lp ld =>
    hf.low_quad hr lp hp.bd hb hB hcv ld hd.bd hc

theorem band_cubic :
    d.bare.Band n x (3*c + N*b + b) (fun y => f (q y) - f (p y) -
      fderiv ℝ f (p y) (q y - p y) -
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) (p y) (q y - p y) (q y - p y)) :=
  band_pair hp hb hd fun hB lp ld =>
    hf.low_cubic hr lp hp.bd hb hB hcv ld hd.bd hc

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.TaylorCost
