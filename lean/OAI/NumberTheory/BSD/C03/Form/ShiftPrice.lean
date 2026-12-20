module

public import OAI.NumberTheory.BSD.C03.Form.Close
public import OAI.NumberTheory.BSD.C03.Form.Shift

/-!
# Shifts: prices and closed integrality
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y : A.G.Obj}

@[expose] public section

namespace ShiftDatum

variable (v : A.ShiftDatum)

theorem close_shift (t : ℝ) (L : A.Form X) : (v.shift t L).Close L :=
  ⟨_, v.monotone_shift L (le_max_left t 0), v.le_shift (le_max_right t 0) L⟩

theorem shift_meet (t : ℝ) {L M : A.Form X} (h : L.Close M) :
    v.shift t (L.meet M) = (v.shift t L).meet (v.shift t M) :=
  h.map_meet (v.shiftOrderIso t)

theorem shift_join (t : ℝ) {L M : A.Form X} (h : L.Close M) :
    v.shift t (L.join M) = (v.shift t L).join (v.shift t M) :=
  h.map_join (v.shiftOrderIso t)

section

variable (t : ℝ) (L : A.Form X)

@[simp] theorem good_shift (U : X.Cut) : (v.shift t L).Good U ↔ L.Good U :=
  (v.close_shift t L).good_iff

theorem shift_sub (U : X.Cut) (h : L.Good U) :
    v.shift t (L.sub U h) = (v.shift t L).sub U ((v.good_shift t L U).mpr h) := by
  apply eq_of_forall_le_iff
  intro N
  rw [le_shift_iff, Form.le_sub_iff, Form.le_sub_iff, v.integral_shift_iff]

theorem shift_quot (U : X.Cut) (h : L.Good U) :
    v.shift t (L.quot U h) = (v.shift t L).quot U ((v.good_shift t L U).mpr h) := by
  apply eq_of_forall_ge_iff
  intro N
  rw [shift_le_iff, Form.quot_le_iff, Form.quot_le_iff, v.shift_integral_iff]

theorem price_shift {U : X.Cut} (h : L.Good U) :
    (v.shift t L).price U = L.price U + v.n * t * len U := by
  rw [← Form.mass_sub _ U ((v.good_shift t L U).mpr h), ← v.shift_sub t L U h,
      v.mass_shift, Form.mass_sub, Cut.vol_sub]

theorem deg_shift (U : X.Cut) :
    (v.shift t L).deg U = L.deg U + ↑(v.n * t * len U) := by
  by_cases h : L.Good U
  · rw [Form.deg_eq _ ((v.good_shift t L U).mpr h), h.deg_eq, v.price_shift t L h,
        WithBot.coe_add]
  · rw [Form.deg_of_not_good _ (mt (v.good_shift t L U).mp h), Form.deg_of_not_good _ h,
        WithBot.bot_add]

end

/-- If the arrow is integral after decreasing the source by each positive
duration, it is integral.

Use the form `N` of the graph (identified generically with the source).
It is the largest form under the source from which the map is integral;
hence its mass can't be strictly smaller. -/
theorem integral_of_shift_forall_pos {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y}
    (h : ∀ t, 0 < t → (v.shift (-t) L).Integral M f) :
    L.Integral M f := by
  let i := X.id.prod f
  have hi : Injective i := fun _ _ e => congrArg Prod.fst e
  have k (t : ℝ) (ht : 0 < t) : (v.shift (-t) L).Integral (L.prod M) i :=
    (Form.le_def.mp (v.shift_le (neg_nonpos.mpr ht.le) L)).prod (h t ht)
  have hg := (k 1 one_pos).good_range
  let N := (L.prod M).pullSub i hi hg
  have hN : N ≤ L ∧ N.Integral M f :=
    Form.integral_prod_iff.mp ((L.prod M).integral_pullSub i hi hg)
  have d (t : ℝ) (ht : 0 < t) : L.mass + v.n * -t * X.vol ≤ N.mass := by
    rw [← v.mass_shift]
    exact Form.mass_mono ((Form.le_pullSub_iff hi hg).mpr (k t ht))
  have d0 : L.mass + v.n * -0 * X.vol ≤ N.mass :=
    have cont : Continuous (fun t => L.mass + v.n * -t * X.vol) := by fun_prop
    le_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (Filter.eventually_of_mem self_mem_nhdsWithin d)
  have e : N = L := Form.eq_of_le_of_mass_le hN.1 (by simpa using d0)
  exact hN.2.mono e.ge le_rfl

theorem integral_of_forall_pos {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y}
    (h : ∀ t, 0 < t → L.Integral (v.shift t M) f) :
    L.Integral M f :=
  v.integral_of_shift_forall_pos fun t ht => v.integral_shift_iff.mp (h t ht)

theorem le_of_shift_forall_pos {L M : A.Form X} (h : ∀ t, 0 < t → v.shift (-t) L ≤ M) :
    L ≤ M :=
  v.integral_of_shift_forall_pos h

theorem le_of_forall_pos {L M : A.Form X} (h : ∀ t, 0 < t → L ≤ v.shift t M) :
    L ≤ M :=
  v.integral_of_forall_pos h

end ShiftDatum

namespace BarePlace

variable (v : A.BarePlace) (t : ℝ) (B : A.Bundle)

@[simp] theorem good_tw (U : B.Cut) : (v.tw t B).Good U ↔ B.Good U := by
  rw [← Bundle.form_good, form_tw, v.good_shift, Bundle.form_good]

theorem price_tw {U : B.Cut} (h : B.Good U) :
    (v.tw t B).price U = B.price U + v.n * t * len U := by
  rw [← Bundle.form_price, form_tw, v.price_shift t B.form ((B.form_good U).mpr h),
      Bundle.form_price]

theorem deg_tw (U : B.Cut) :
    (v.tw t B).deg U = B.deg U + ↑(v.n * t * len U) := by
  rw [← Bundle.form_deg, form_tw, v.deg_shift, Bundle.form_deg]

end BarePlace

end
end OAI.NumberTheory.BSD.AC
