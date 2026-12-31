module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Emits
public import OAI.NumberTheory.Langlands.EN.Em.Lattice
public import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Rank gap and emitter lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab MeasureTheory

variable {K : LabelKit} {G : Geo K} {X : Type} [Lattice X]
    {g : Geometry X} [g.Laws] {w : ℝ} {D : ALab K}

namespace Emulates

variable {f : X → State G D.lab} (h : Emulates w D g f) {x y : X}
variable [EmCore G]

theorem rk_em (hx : g.valid x) :
    rk (h.em hx) = w * g.cost x :=
  h.lon hx

theorem em_gap_le (hx : g.valid x) (hy : g.valid y) :
    gap (h.em hy) (h.em hx) ≤ w * g.gap x y := by
  have hv := g.valid_inf hx hy
  have hd : h.em hy ⊔ h.em hx ≤ h.em hv :=
    sup_le (h.antitone hy hv inf_le_right) (h.antitone hx hv inf_le_left)
  rw [gap_eq, ← g.gap_inf hx hy, g.gap_eq_cost_sub hv hx
    (g.gap_of_le hv hx inf_le_left), mul_sub, ← h.rk_em hx, ← h.rk_em hv]
  exact sub_le_sub (rk_mono hd) le_rfl


private lemma cmp (hx : g.valid x) (hy : g.valid y) (t : ℝ) :
    gap (h.em hy) (shift (h.em hx) t) ≤ w * g.gap (g.delta t x) y := by
  rw [Em.shift_eq, ← h.em_delta]
  exact h.em_gap_le ..

private lemma cmpInt (hx : g.valid x) (hy : g.valid y) :
    (∫ t in Set.Ioi (0:ℝ), gap (h.em hy) (shift (h.em hx) t)) ≤
      w * ∫ t in Set.Ioi (0:ℝ), g.gap (g.delta t x) y := by
  rw [← integral_const_mul]
  exact integral_mono (integrableOn_gap_shift ..)
    ((g.integrableOn_gap_delta hx hy _).const_mul _) (h.cmp hx hy)

variable [BTMetric (Em G D)]

/-- Digit gap *equals* emitter gap (in reverse order) by integral comparison
and the given isometry. -/
theorem em_gap (hx : g.valid x) (hy : g.valid y) :
    gap (h.em hy) (h.em hx) = w * g.gap x y := by
  have he : (fun t => gap (h.em hy) (shift (h.em hx) t)) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun t => w * g.gap (g.delta t x) y) := by
    apply (integral_eq_iff_of_ae_le (integrableOn_gap_shift ..)
      ((g.integrableOn_gap_delta hx hy _).const_mul _)
      (Filter.Eventually.of_forall (h.cmp hx hy))).mp
    rw [integral_const_mul]
    have k : dist (h.em hx) (h.em hy) ^ 2 = w * g.dSq x y := h.dSq hx hy
    rw [dist_eq_d₂, d₂_sq, sqGap, sqGap, g.dSq_split hx hy] at k
    linarith [h.cmpInt hx hy, h.cmpInt hy hx]
  have h₁ := continuous_gap_shift (h.em hy) (h.em hx)
  have h₂ := (g.continuous_gap_delta hx hy).const_mul w
  have he' := Measure.eqOn_of_ae_eq he h₁.continuousOn h₂.continuousOn (by
    rw [isOpen_Ioi.interior_eq]
    exact subset_closure)
  simpa only [shift_zero, g.delta_zero] using he'.closure h₁ h₂
    (show (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) from by rw [closure_Ioi]; exact Set.self_mem_Ici)

theorem em_rdist (hx : g.valid x) (hy : g.valid y) :
    rdist (h.em hx) (h.em hy) = w * g.rank x y := by
  rw [rdist, em_gap, em_gap, Geometry.rank, mul_add, add_comm]

theorem em_inf (hx : g.valid x) (hy : g.valid y) :
    h.em (g.valid_inf hx hy) = h.em hx ⊔ h.em hy := by
  symm
  refine eq_of_le_of_rk_ge
    (sup_le (h.antitone hx _ inf_le_left) (h.antitone hy _ inf_le_right)) (ge_of_eq ?_)
  have k := h.em_gap hy hx
  rw [gap_eq, ← g.gap_inf hy hx, inf_comm,
    g.gap_eq_cost_sub (g.valid_inf hx hy) hy (g.gap_of_le (g.valid_inf hx hy) hy inf_le_right),
    mul_sub, ← h.rk_em hy, ← h.rk_em (g.valid_inf hx hy)] at k
  exact sub_left_inj.mp k

theorem em_sup (hx : g.valid x) (hy : g.valid y) :
    h.em (g.valid_sup hx hy) = h.em hx ⊓ h.em hy := by
  refine eq_of_le_of_rk_ge
    (le_inf (h.antitone _ hx le_sup_left) (h.antitone _ hy le_sup_right)) (ge_of_eq ?_)
  rw [← add_right_inj (rk (h.em hx ⊔ h.em hy)), rk_sup_add_rk_inf, ← h.em_inf]
  simp only [h.rk_em, ← mul_add, g.cost_inf_add_cost_sup hx hy]

end Emulates


/-!
### Recovering nonsplit emitter grades

An auxiliary product with the quotient *label* suffices: put a hot anchor on the
extra label and apply the quotient shear. Take the infimum of this pair with the
unsheared original pair. By the preceding lattice identities we can compute it
in the digit model. But if we tensor the original input with its true emitter
quotient grade then it is also below both pairs: this tensor is fixed by shear.
This gives the needed comparison with the quotient prediction. The two easier
comparisons follow by emission tests; the fourth follows by the longitude sum.
-/

variable {A Q : ALab K} [EmCore G]

lemma meter_grade (F : ALab.Flag A D Q) (x : Em G D) (v : Em G A) (u : Em G Q)
    (hu : Emit Q F.p.toMap x.state u.state)
    (hv : Emit D F.i.toMap v.state x.state)
    (hl : lon v.state + lon u.state = lon x.state)
    (meet : ∀ t, ∃ y : Em G (D.prod Q),
      y.state = push (shear Q F.p.toMap) (x.pair (Em.c G Q t)).state ∧
      y ⊓ x.pair (Em.c G Q t) = x.pair (u ⊓ Em.c G Q t)) :
    F.ker x.state = v.state ∧ F.quot x.state = u.state := by
  have huq := (Em.le_quot F).mpr hu
  have hkv := (Em.ker_le F).mpr hv
  let q := x.quot F
  let e := shear Q F.p.toMap
  obtain ⟨_, t, _, _, hqh⟩ := q.bounded
  obtain ⟨y, hy, hy'⟩ := meet t
  have hxq : x.pair q ≤ x.pair (Em.c G Q t) := Em.pair_mono le_rfl hqh
  have hpair : x.pair q ≤ x.pair u := by
    rw [inf_eq_left.mpr (huq.trans hqh)] at hy'
    rw [← hy']
    refine le_inf (Em.le_def.mpr ?_) hxq
    have hf : push e (x.pair q).state = (x.pair q).state := x.emit_quot F
    rw [hy, ← hf]
    refine (Em.le_def.mp hxq).transport (D.prod Q) (.id _) e e ?_
    rintro ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
    refine Prod.ext rfl ?_
    change y₂ + x₂ + F.p (y₁ + x₁) = (y₂ + F.p y₁) + (x₂ + F.p x₁)
    rw [map_add, add_add_add_comm]
  have hul := rk_mono hpair
  rw [Em.rk_eq, Em.rk_eq, Em.lon_pair, Em.lon_pair, add_le_add_iff_left] at hul
  have hu : x.quot F = u := (eq_of_le_of_rk_ge huq hul).symm
  have hv : x.ker F = v := by
    apply eq_of_le_of_rk_ge hkv
    have hx := x.lon_quot_add_ker F
    rw [hu] at hx
    rw [Em.rk_eq, Em.rk_eq]
    linarith
  exact ⟨congrArg Em.state hv, congrArg Em.state hu⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
