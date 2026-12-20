module

public import OAI.NumberTheory.BSD.C04.Face.Basis
import OAI.NumberTheory.BSD.C04.Face.Gram
import OAI.NumberTheory.BSD.C04.Herm.Schur

/-!
# Determinant and positivity on appending a wall

The raw capacity `F.val` is affine in a transverse rank-one direction,
with coefficient the raw capacity for the bigger face (unit thickness
of new wall). This gives positive-part formulas for capacity, and
padding: effective positivity means ordinary positivity after
sufficiently adding the costs of the listed walls.

Method: Work in coordinates adapted using `Free.extend_tangent`.
-/

public section

namespace OAI.NumberTheory.BSD

open Matrix

lemma Herm.det_update_first {ι R : Type*} [Finite ι] [DecidableEq ι] [CommRing R]
    [StarRing R] [TrivialStar R] (A : Herm (Unit ⊕ ι) R) (t : R) :
    (A + t • Herm.outer (Pi.single (.inl () : Unit ⊕ ι) (1 : R))).det = A.det + t * (A.res Sum.inr).det := by
  let := Fintype.ofFinite ι
  let o : Unit ⊕ ι := .inl ()
  have ha : (A + t • Herm.outer (Pi.single o (1 : R))).mat =
      A.mat.updateRow o (A.mat o + Pi.single o t) := by
    ext i j
    rw [add_apply, smul_apply, outer_apply, star_trivial, updateRow_apply]
    by_cases hi : i = o
    · subst i
      rw [ite_eq_left rfl, Pi.add_apply, Pi.single_eq_same, one_mul]
      by_cases hj : j = o <;> simp [hj]
    · simp [hi]

  have hb : A.mat.updateRow o (Pi.single o t) =
      Matrix.fromBlocks (.of fun _ _ => t) 0 A.mat.toBlocks₂₁ (A.res Sum.inr).mat := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [o]
    · simp [o]
    · rw [updateRow_apply, ite_eq_right (by simp [o])]; rfl
    · rw [updateRow_apply, ite_eq_right (by simp [o])]; rfl
  rw [det_eq, det_eq, det_eq, ha, det_updateRow_add, updateRow_eq_self, hb,
      det_fromBlocks_zero₁₂, det_unique (n := Unit)]
  rfl

namespace Face

variable {ι R : Type*}
    [Field R] [StarRing R] [LinearOrder R] [StarOrderedRing R]
    {F : Face ι R} {A : Herm ι R} {w : Wall ι} {s : R}

section
variable [Finite ι]

namespace Free

section
variable (hw : F.Free w) (hs : 0 < s)
include hw hs

private lemma append (A : Herm ι R) :
    (F.PD A ↔ (F.add w s).PD A ∧ 0 < F.val A) ∧
      ∀ t, F.val (A + (t*s) • w.sq R) = F.val A + t * (F.add w s).val A := by
  let := Fintype.ofFinite ι
  let T := (F.add w s).tangent R
  have ht : (F.add w s).IsTangent T := (F.add w s).isTangent_tangent R
  have pt := gramDet_pos ht.indep
  obtain ⟨U,hu,hr,hw',hg⟩ := hw.extend_tangent hs ht
    (gramDet_pos (F.normals_indep R)).ne' pt.ne'
  have pu := gramDet_pos hu.indep
  constructor
  · rw [hu.pd_iff, Herm.pd_iff_res_det, Herm.res_push, hr, ht.pd_iff,
        hu.val_eq, mul_pos_iff_of_pos_left (div_pos F.b_pos pu)]
  have h : (F.add w s).b / gramDet T = s * (F.b / gramDet U) := by
    rw [← mul_div_assoc, div_eq_div_iff pt.ne' pu.ne', b, b, hw.prodThick_add hs]
    rw [mul_assoc (s * F.prodThick), mul_comm _ (gramDet U), hg]
    ring
  intro t
  rw [hu.val_eq, Herm.push_add, Herm.push_smul, ← Wall.sq_col, Col.sq_eq, Herm.push_outer,
      hw', Herm.det_update_first, Herm.res_push, hr, hu.val_eq, ht.val_eq, h]
  ring

lemma pd_iff : F.PD A ↔ (F.add w s).PD A ∧ 0 < F.val A :=
  (hw.append hs A).1

lemma val_ray (A : Herm ι R) (t : R) :
    F.val (A + (t*s) • w.sq R) = F.val A + t * (F.add w s).val A :=
  (hw.append hs A).2 t

lemma val_add (A : Herm ι R) :
    (F.add w s).val A = F.val (A + s • w.sq R) - F.val A := by
  have h := hw.val_ray hs A 1
  rw [one_mul, one_mul] at h
  rw [h, add_sub_cancel_left]

lemma eff_add (A : Herm ι R) (t : R) :
    (F.add w s).eff (A + t • w.sq R) = (F.add w s).eff A := by
  rw [Face.eff_add, eff_smul, eff_support ((hw.mem_support_add hs).mpr (.inl rfl)),
      smul_zero, _root_.add_zero]

lemma pd_eff_add (t : R) :
    (F.add w s).PD (A + t • w.sq R) ↔ (F.add w s).PD A :=
  pd_congr (hw.eff_add hs A t)

lemma pd_ray (t : R) :
    F.PD (A + (t*s) • w.sq R) ↔
      (F.add w s).PD A ∧ 0 < F.val A + t * (F.add w s).val A := by
  rw [hw.pd_iff hs, hw.pd_eff_add hs, hw.val_ray hs]

lemma cap_eq_max (h : (F.add w s).PD A) : F.cap A = max (F.val A) 0 := by
  by_cases ha : F.PD A
  · rw [ha.cap_eq_val, max_eq_left ha.val_pos.le]
  · rw [cap_of_not ha, max_eq_right]
    exact not_lt.mp (fun hn => ha ((hw.pd_iff hs).mpr ⟨h,hn⟩))

lemma cap_ray_of_pd (h : (F.add w s).PD A) (t : R) :
    F.cap (A + (t*s) • w.sq R) = max (F.val A + t * (F.add w s).cap A) 0 := by
  rw [hw.cap_eq_max hs ((hw.pd_eff_add hs _).mpr h), hw.val_ray hs, h.cap_eq_val]

lemma cap_ray (A : Herm ι R) (t : R) :
    F.cap (A + (t*s) • w.sq R) =
      (F.add w s).cap A * max (F.val A / (F.add w s).cap A + t) 0 := by
  by_cases h : (F.add w s).PD A
  · rw [hw.cap_ray_of_pd hs h, mul_max_of_nonneg _ _ h.cap_pos.le, mul_zero, mul_add,
        mul_div_cancel₀ _ h.cap_pos.ne', mul_comm t]
  · rw [cap_of_not h, zero_mul]
    exact cap_of_not (fun hn => h ((hw.pd_ray hs t).mp hn).1)

lemma cap_add (ha : F.PD A) :
    (F.add w s).cap A = F.cap (A + s • w.sq R) - F.cap A := by
  have h' : F.PD (A + s • w.sq R) := ha.add_nonneg (smul_nonneg hs.le (w.sq_nonneg R))
  rw [(ha.of_le (F.le_add w s)).cap_eq_val, h'.cap_eq_val, ha.cap_eq_val, hw.val_add hs]

lemma cap_sub (A : Herm ι R) :
    F.cap (A - s • w.sq R) = max (F.cap A - (F.add w s).cap A) 0 := by
  by_cases ha : F.PD A
  · have h := hw.cap_ray_of_pd hs (ha.of_le (F.le_add w s)) (-1)
    rw [neg_one_mul, neg_smul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← ha.cap_eq_val] at h
    exact h
  · have hn : ¬ F.PD (A - s • w.sq R) := fun h =>
      ha (h.mono (sub_le_self _ (smul_nonneg hs.le (w.sq_nonneg R))))
    rw [cap_of_not hn, cap_of_not ha, max_eq_right (sub_nonpos.mpr (cap_nonneg _ _))]

lemma cap_sub_of_pd (ha : F.PD (A - s • w.sq R)) :
    F.cap (A - s • w.sq R) = F.cap A - (F.add w s).cap A := by
  have hp := ha.cap_pos
  rw [hw.cap_sub hs] at hp ⊢
  exact max_eq_left ((lt_max_iff.mp hp).resolve_right (lt_irrefl _)).le

open Filter in
lemma eventually_pd_ray (h : (F.add w s).PD A) :
    ∀ᶠ t : R in atTop, F.PD (A + (t*s) • w.sq R) := by
  refine (eventually_gt_atTop (-F.val A / (F.add w s).val A)).mono fun t ht => ?_
  exact (hw.pd_ray hs t).mpr ⟨h, neg_lt_iff_pos_add'.mp ((div_lt_iff₀ h.val_pos).mp ht)⟩

end

variable (hw : F.Free w)
include hw

lemma val_ray_one (A : Herm ι R) (t : R) :
    F.val (A + t • w.sq R) = F.val A + t * (F.add w 1).val A := by
  simpa only [mul_one] using hw.val_ray one_pos A t

lemma cap_ray_one (A : Herm ι R) (t : R) :
    F.cap (A + t • w.sq R) =
      (F.add w 1).cap A * max (F.val A / (F.add w 1).cap A + t) 0 := by
  simpa only [mul_one] using hw.cap_ray one_pos A t

lemma val_add_scale (hs : 0 < s) (A : Herm ι R) :
    (F.add w s).val A = s * (F.add w 1).val A := by
  rw [hw.val_add hs, hw.val_ray_one, add_sub_cancel_left]

lemma pd_add_scale (hs : 0 < s) : (F.add w s).PD A ↔ (F.add w 1).PD A := by
  classical
  exact pd_support_congr ((hw.support_add hs).trans (hw.support_add one_pos).symm)

lemma cap_add_scale (hs : 0 < s) (A : Herm ι R) :
    (F.add w s).cap A = s * (F.add w 1).cap A := by
  by_cases ha : (F.add w s).PD A
  · rw [ha.cap_eq_val, ((hw.pd_add_scale hs).mp ha).cap_eq_val, hw.val_add_scale hs]
  · rw [cap_of_not ha, cap_of_not ((hw.pd_add_scale hs).not.mp ha), mul_zero]

lemma b_add_scale (hs : 0 < s) : (F.add w s).b = s * (F.add w 1).b := by
  simpa only [val_one] using hw.val_add_scale hs 1

open Filter in
lemma eventually_pd (hs : 0 < s) (h : (F.add w s).PD A) :
    ∀ᶠ t : R in atTop, F.PD (A + t • w.sq R) := by
  simpa only [mul_one] using hw.eventually_pd_ray one_pos ((hw.pd_add_scale hs).mp h)

lemma val_curve (hs : 0 < s) (h : F.dim = 1) :
    F.val (s • w.sq R) = (F.add w s).b := by
  have hd : (F.add w s).dim = 0 := by have := hw.dim_add hs; omega
  rw [← val_dim_zero hd 1, hw.val_add hs, val_add_dim_one h, add_sub_cancel_left]

end Free

open Filter

lemma PD.eventually_pd_cost (h : F.PD A) :
    ∀ᶠ t : R in atTop, (A + t • F.cost).PD := by
  induction F using Face.induction generalizing A with
  | empty =>
    exact Eventually.of_forall fun t => by
      rw [cost_bot, smul_zero, _root_.add_zero]
      exact bot_pd_iff.mp h
  | append F w s ih hw hs =>
    obtain ⟨u,hu⟩ := (hw.eventually_pd_ray hs h).exists
    refine ((ih hu).and (eventually_ge_atTop u)).mono ?_
    rintro t ⟨ht,ht'⟩
    apply ht.mono
    rw [hw.cost_add hs.le, smul_add, smul_smul, ← add_assoc, add_right_comm]
    exact add_le_add_right
      (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hs.le) (w.sq_nonneg R)) _

lemma pd_iff_exists_pd_cost :
    F.PD A ↔ ∃ t : R, (A + t • F.cost).PD := by
  refine ⟨fun h => h.eventually_pd_cost.exists, ?_⟩
  rintro ⟨t,ht⟩
  refine (pd_congr ?_).mp (F.pd_of_pd ht)
  rw [eff_add, eff_smul, eff_cost, smul_zero, _root_.add_zero]

lemma PD.exists_nonneg_pd_cost (h : F.PD A) :
    ∃ t : R, 0 ≤ t ∧ (A + t • F.cost).PD :=
  ((eventually_ge_atTop 0).and h.eventually_pd_cost).exists

end

lemma Transverse.cap_add_span [Fintype ι] {κ : Type*} [Finite κ]
    {c} (hc : F.Transverse c) (i : ℤ) (hs : 0 < s) (ha : F.PD A)
    {T : Matrix κ ι R} (hT : F.IsTangent T) :
    (F.add (c.wall i) s).cap A = s * F.cap A / (A.push T).span (T *ᵥ c.vec R) := by
  have hw : F.Free (c.wall i) := free_wall.mpr hc
  have ht := hT.pd_iff.mp ha
  have hn := (hT.mulVec_ne_zero c).mpr hc
  rw [(ha.of_le (F.le_add _ s)).cap_eq_val, ha.cap_eq_val, hw.val_add hs,
      hT.val_eq, hT.val_eq, Herm.push_add, Herm.push_smul, Wall.sq_wall, Col.sq_eq,
      Herm.push_outer, ht.det_add_outer _ hn,
      mul_add ((A.push T).det / _), div_mul_cancel₀ _ (ht.span_pos hn).ne']
  ring

lemma cap_bot_add [Finite ι] (c : Col ι) (i : ℤ) (hs : 0 < s) (ha : A.PD) :
    ((⊥ : Face ι R).add (c.wall i) s).cap A = s * A.delta / A.span (c.vec R) := by
  classical
  let := Fintype.ofFinite ι
  rw [(bottom_transverse c).cap_add_span i hs (bot_pd_iff.mpr ha) (isTangent_bot R),
      cap_bot, Herm.push_one, one_mulVec]

end Face

end OAI.NumberTheory.BSD
