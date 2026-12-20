module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Exchange
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Critical
import OAI.NumberTheory.BSD.C04.Herm.Det
import Mathlib.Algebra.Order.Star.Real

/-!
# Capacity geometry for double faces

Capacity on splits with covariance under GL. On a transverse append,
the raw value `val` on the ray is affine with slope given by the new face.
See `C04.Face.{Basis,Append,Split}`, whose results we combine here.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.C05

variable {ι κ σ : Bool → Type}

namespace DFace

variable {f g : DFace ι}

theorem dim_eq (f : DFace ι) (i : Bool) :
    f.dim = (f i).dim + (f (!i)).dim := by
  cases i
  · rfl
  · exact add_comm ..

theorem Curve.exists_dim (hf : f.Curve) : ∃ i, (f i).dim = 1 := by
  unfold Curve dim at hf
  simp; omega

theorem Curve.dim_other (hf : f.Curve) {i} (h : (f i).dim = 1) :
    (f (!i)).dim = 0 := by
  rw [Curve, f.dim_eq i] at hf; omega

theorem support_eq_iff : f.support = g.support ↔ ∀ i, (f i).support = (g i).support := by
  rw [Finset.Subset.antisymm_iff, support_subset_iff, support_subset_iff, ← forall_and]
  exact forall_congr' fun i => Finset.Subset.antisymm_iff.symm

theorem prodThick_pos (f : DFace ι) : 0 < f.prodThick :=
  mul_pos (Face.prodThick_pos _) (Face.prodThick_pos _)

theorem prodThick_eq (f : DFace ι) :
    f.prodThick = ∏ w ∈ f.support, f.thick w := by
  simp [prodThick, support, Face.prodThick, Finset.prod_sigma, mul_comm]

variable [∀ i, Finite (ι i)] {U W : DWidth ι}

theorem b_eq (f : DFace ι) (i : Bool) :
    f.b = (f i).b * (f (!i)).b :=
  by cases i; rfl; exact mul_comm ..

theorem val_eq (f : DFace ι) (i : Bool) (W) :
    f.val W = (f i).val (W i) * (f (!i)).val (W (!i)) :=
  by cases i; rfl; exact mul_comm ..

theorem cap_eq (f : DFace ι) (i : Bool) (W) :
    f.cap W = (f i).cap (W i) * (f (!i)).cap (W (!i)) :=
  by cases i; rfl; exact mul_comm ..

theorem pd_iff (i : Bool) :
    f.PD W ↔ (f i).PD (W i) ∧ (f (!i)).PD (W (!i)) := by
  rw [PD, Bool.forall_bool]
  cases i
  · rfl
  · exact and_comm

theorem b_pos (f : DFace ι) : 0 < f.b :=
  mul_pos (Face.b_pos _) (Face.b_pos _)

@[expose] def coeff (f : DFace ι) : ℝ :=
  ((f false).b / Face.gramDet ((f false).tangent ℝ)) *
    ((f true).b / Face.gramDet ((f true).tangent ℝ))

theorem coeff_pos (f : DFace ι) : 0 < f.coeff :=
  mul_pos (Face.coeff_pos _) (Face.coeff_pos _)

theorem val_eq_det (f : DFace ι) (W) :
    f.val W = f.coeff * (f.eff W).det :=
  mul_mul_mul_comm ..

theorem cap_eq_delta (f : DFace ι) (W) :
    f.cap W = f.coeff * (f.eff W).delta :=
  mul_mul_mul_comm ..

theorem cap_nonneg (f : DFace ι) (W) : 0 ≤ f.cap W :=
  mul_nonneg (Face.cap_nonneg ..) (Face.cap_nonneg ..)

theorem PD.cap_pos (h : f.PD W) : 0 < f.cap W :=
  mul_pos (h false).cap_pos (h true).cap_pos

theorem PD.val_pos (h : f.PD W) : 0 < f.val W :=
  h.cap_eq_val ▸ h.cap_pos

theorem cap_eq_zero_iff : f.cap W = 0 ↔ ¬ f.PD W :=
  ⟨fun h hp => hp.cap_pos.ne' h, cap_of_not⟩

theorem cap_pos_iff : 0 < f.cap W ↔ f.PD W :=
  ⟨fun h => by_contra fun hn => h.ne' (cap_of_not hn), PD.cap_pos⟩

theorem PD.eff (h : f.PD W) : (f.eff W).PD := h

theorem PD.nonneg (h : f.PD W) : 0 ≤ f.eff W := h.eff.nonneg

theorem PD.of_subset (h : f.PD W) (hs : f.support ⊆ g.support) : g.PD W :=
  fun i => (h i).of_subset (support_subset_iff.mp hs i)

theorem PD.of_le (h : f.PD W) (hs : f ≤ g) : g.PD W :=
  h.of_subset (support_subset hs)

theorem pd_support_congr (hs : f.support = g.support) :
    f.PD W ↔ g.PD W :=
  ⟨fun h => h.of_subset hs.le, fun h => h.of_subset hs.ge⟩

theorem cap_eq_val_of_nonneg (h : 0 ≤ f.eff W) : f.cap W = f.val W :=
  congrArg₂ (· * ·) (Face.cap_eq_val_of_nonneg (h false)) (Face.cap_eq_val_of_nonneg (h true))

theorem cap_mono_eff (h : f.eff U ≤ f.eff W) : f.cap U ≤ f.cap W :=
  mul_le_mul (Face.cap_mono_eff (h false)) (Face.cap_mono_eff (h true))
    (Face.cap_nonneg ..) (Face.cap_nonneg ..)

theorem cap_mono (f : DFace ι) : Monotone f.cap :=
  fun _ _ h => cap_mono_eff (f.eff_mono h)

theorem pd_of_pd (f : DFace ι) (h : W.PD) : f.PD W :=
  fun i => (f i).pd_of_pd (h i)

theorem pd_one (f : DFace ι) : f.PD 1 := fun _ => Face.pd_one _

theorem PD.add (h : f.PD U) (h' : f.PD W) : f.PD (U+W) :=
  fun i => (h i).add (h' i)

theorem PD.add_nonneg (h : f.PD U) (h' : 0 ≤ W) : f.PD (U+W) :=
  fun i => (h i).add_nonneg (h' i)

theorem pd_smul_iff {r : ℝ} (hr : 0 < r) : f.PD (r • W) ↔ f.PD W :=
  forall_congr' fun _ => Face.pd_smul_iff hr

theorem PD.smul {r : ℝ} (h : f.PD W) (hr : 0 < r) : f.PD (r • W) :=
  (pd_smul_iff hr).mpr h

@[simp] theorem b_bot : (⊥ : DFace ι).b = 1 := by simp [b, Face.b_bot]

@[simp] theorem bot_pd_iff : (⊥ : DFace ι).PD W ↔ W.PD :=
  forall_congr' fun _ => Face.bot_pd_iff

@[simp] theorem val_bot (W : DWidth ι) : (⊥ : DFace ι).val W = W.det :=
  congrArg₂ (· * ·) (Face.val_bot _) (Face.val_bot _)

@[simp] theorem cap_bot (W : DWidth ι) : (⊥ : DFace ι).cap W = W.delta :=
  congrArg₂ (· * ·) (Face.cap_bot _) (Face.cap_bot _)

theorem val_one (f : DFace ι) :
    f.val 1 = f.b :=
  congrArg₂ (· * ·) (Face.val_one _) (Face.val_one _)

theorem val_smul (f : DFace ι) (t : ℝ) (W) :
    f.val (t • W) = t ^ f.dim * f.val W := by
  simp only [val, Pi.smul_apply, Face.val_smul, dim, pow_add]
  exact mul_mul_mul_comm ..

theorem cap_one (f : DFace ι) :
    f.cap 1 = f.b :=
  congrArg₂ (· * ·) (Face.cap_one _) (Face.cap_one _)

theorem cap_smul (f : DFace ι) {t : ℝ} (ht : 0 ≤ t) (W) :
    f.cap (t • W) = t ^ f.dim * f.cap W := by
  simp only [cap, Pi.smul_apply, Face.cap_smul _ ht, dim, pow_add]
  exact mul_mul_mul_comm ..

theorem val_support_congr (hs : f.support = g.support) (W) :
    f.val W / f.b = g.val W / g.b := by
  have h := support_eq_iff.mp hs
  rw [val, val, b, b, ← div_mul_div_comm, ← div_mul_div_comm,
      Face.val_support_congr (h false), Face.val_support_congr (h true)]

theorem cap_support_congr (hs : f.support = g.support) (W) :
    f.cap W / f.b = g.cap W / g.b := by
  have h := support_eq_iff.mp hs
  rw [cap, cap, b, b, ← div_mul_div_comm, ← div_mul_div_comm,
      Face.cap_support_congr (h false), Face.cap_support_congr (h true)]

theorem b_support_congr (hs : f.support = g.support) :
    f.b / f.prodThick = g.b / g.prodThick := by
  have h := support_eq_iff.mp hs
  rw [b, b, prodThick, prodThick, ← div_mul_div_comm, ← div_mul_div_comm,
      Face.b_support_congr (h false), Face.b_support_congr (h true)]

open Filter in
theorem PD.eventually_pd_cost (h : f.PD W) :
    ∀ᶠ t : ℝ in atTop, (W + t • f.cost).PD :=
  eventually_all.mpr fun i => (h i).eventually_pd_cost

theorem PD.exists_nonneg_pd_cost (h : f.PD W) :
    ∃ t : ℝ, 0 ≤ t ∧ (W + t • f.cost).PD :=
  ((Filter.eventually_ge_atTop 0).and h.eventually_pd_cost).exists

namespace Cuts

variable {w : DWall ι} {t : ℝ} (h : f.Cuts g w t)
include h

omit [∀ i, Finite (ι i)] in
theorem fst : g w.1 = (f w.1).add w.2 t := by rw [h.eq_add, add_fst]

omit [∀ i, Finite (ι i)] in
theorem other : g (!w.1) = f (!w.1) := by
  rw [h.eq_add, add_ne _ (by simp)]

theorem val_ray (U : DWidth ι) (r : ℝ) :
    f.val (U + (r*t) • w.cost) = f.val U + r * g.val U := by
  simp only [val_eq _ w.1, Pi.add_apply, Pi.smul_apply, DWall.cost_fst,
    w.cost_ne (show (!w.1) ≠ w.1 by simp), smul_zero, _root_.add_zero,
    h.fst, h.other]
  rw [Face.Free.val_ray h.free h.pos, add_mul, mul_assoc]

theorem val_add (U : DWidth ι) :
    f.val (U + t • w.cost) = f.val U + g.val U := by
  simpa only [one_mul] using h.val_ray U 1

theorem pd_iff : f.PD U ↔ g.PD U ∧ 0 < f.val U := by
  refine ⟨fun hf => ⟨hf.of_le h.le, hf.val_pos⟩, ?_⟩
  rw [DFace.pd_iff w.1 (f := g), h.fst, h.other, DFace.pd_iff w.1, f.val_eq w.1]
  rintro ⟨⟨hg, ho⟩, hp⟩
  exact ⟨(Face.Free.pd_iff h.free h.pos).mpr ⟨hg, (mul_pos_iff_of_pos_right ho.val_pos).mp hp⟩, ho⟩

theorem eff_add (U : DWidth ι) (r : ℝ) :
    g.eff (U + r • w.cost) = g.eff U := by
  rw [DFace.eff_add, eff_smul, eff_support h.mem, smul_zero, _root_.add_zero]

theorem pd_ray (r : ℝ) :
    f.PD (U + (r*t) • w.cost) ↔ g.PD U ∧ 0 < f.val U + r * g.val U := by
  rw [h.pd_iff, pd_congr (h.eff_add ..), h.val_ray]

theorem cap_eq_max (hg : g.PD U) : f.cap U = max (f.val U) 0 := by
  by_cases hf : f.PD U
  · rw [hf.cap_eq_val, max_eq_left hf.val_pos.le]
  · rw [cap_of_not hf, max_eq_right]
    exact not_lt.mp (fun hn => hf (h.pd_iff.mpr ⟨hg, hn⟩))

theorem cap_ray_of_pd (hg : g.PD U) (r : ℝ) :
    f.cap (U + (r*t) • w.cost) = max (f.val U + r * g.cap U) 0 := by
  rw [h.cap_eq_max ((pd_congr (h.eff_add ..)).mpr hg), h.val_ray, hg.cap_eq_val]

theorem cap_ray (U : DWidth ι) (r : ℝ) :
    f.cap (U + (r*t) • w.cost) =
      g.cap U * max (f.val U / g.cap U + r) 0 := by
  by_cases hg : g.PD U
  · rw [h.cap_ray_of_pd hg, mul_max_of_nonneg _ _ hg.cap_pos.le, mul_zero, mul_add,
        mul_div_cancel₀ _ hg.cap_pos.ne', mul_comm r]
  · rw [cap_of_not hg, zero_mul]
    exact cap_of_not (fun hn => hg ((h.pd_ray r).mp hn).1)

theorem cap_add_of_pd (hf : f.PD U) :
    f.cap (U + t • w.cost) = f.cap U + g.cap U := by
  have hp : f.PD (U + t • w.cost) :=
    hf.add_nonneg (fun i => smul_nonneg h.pos.le (w.cost_nonneg i))
  rw [hp.cap_eq_val, h.val_add, hf.cap_eq_val, (hf.of_le h.le).cap_eq_val]

theorem cap_sub (U : DWidth ι) :
    f.cap (U - t • w.cost) = max (f.cap U - g.cap U) 0 := by
  by_cases hf : f.PD U
  · have he := h.cap_ray_of_pd (hf.of_le h.le) (-1)
    rw [neg_one_mul, neg_smul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← hf.cap_eq_val] at he
    exact he
  · have hn : ¬ f.PD (U - t • w.cost) := fun hp =>
      hf (hp.mono (sub_le_self _ (fun i => smul_nonneg h.pos.le (w.cost_nonneg i))))
    rw [cap_of_not hn, cap_of_not hf, max_eq_right (sub_nonpos.mpr (cap_nonneg _ _))]

theorem cap_sub_of_pd (hp : f.PD (U - t • w.cost)) :
    f.cap (U - t • w.cost) = f.cap U - g.cap U := by
  have hf := hp.cap_pos
  rw [h.cap_sub] at hf ⊢
  exact max_eq_left ((lt_max_iff.mp hf).resolve_right (lt_irrefl _)).le

open Filter in
theorem eventually_pd_ray (hg : g.PD U) :
    ∀ᶠ r : ℝ in atTop, f.PD (U + (r*t) • w.cost) := by
  refine (eventually_gt_atTop (-f.val U / g.val U)).mono fun r hr => ?_
  exact (h.pd_ray r).mpr ⟨hg, neg_lt_iff_pos_add'.mp ((div_lt_iff₀ hg.val_pos).mp hr)⟩

omit [∀ i, Finite (ι i)] in
theorem prodThick : g.prodThick = t * f.prodThick := by
  classical
  rw [prodThick_eq, prodThick_eq, h.support, Finset.prod_insert h.free.notMem, h.thick,
      Finset.prod_congr rfl h.subset]

end Cuts

namespace Free

variable {w : DWall ι} {t : ℝ} (hw : f.Free w)
include hw

theorem val_ray_one (U : DWidth ι) (r : ℝ) :
    f.val (U + r • w.cost) = f.val U + r * (f.add w 1).val U := by
  simpa only [mul_one] using (hw.cuts one_pos).val_ray U r

theorem cap_ray_one (U : DWidth ι) (r : ℝ) :
    f.cap (U + r • w.cost) =
      (f.add w 1).cap U * max (f.val U / (f.add w 1).cap U + r) 0 := by
  simpa only [mul_one] using (hw.cuts one_pos).cap_ray U r

theorem val_add_scale (ht : 0 < t) (U : DWidth ι) :
    (f.add w t).val U = t * (f.add w 1).val U :=
  add_left_cancel (((hw.cuts ht).val_add U).symm.trans (hw.val_ray_one U t))

theorem pd_add_scale (ht : 0 < t) : (f.add w t).PD U ↔ (f.add w 1).PD U := by
  classical
  exact pd_support_congr ((hw.support_add ht).trans (hw.support_add one_pos).symm)

theorem cap_add_scale (ht : 0 < t) (U : DWidth ι) :
    (f.add w t).cap U = t * (f.add w 1).cap U := by
  by_cases h : (f.add w t).PD U
  · rw [h.cap_eq_val, ((hw.pd_add_scale ht).mp h).cap_eq_val, hw.val_add_scale ht]
  · rw [cap_of_not h, cap_of_not ((hw.pd_add_scale ht).not.mp h), mul_zero]

theorem b_add_scale (ht : 0 < t) : (f.add w t).b = t * (f.add w 1).b := by
  simpa only [val_one] using hw.val_add_scale ht 1

end Free

open Filter in
theorem Cuts.eventually_pd {w : DWall ι} {t : ℝ} (h : f.Cuts g w t) (hg : g.PD U) :
    ∀ᶠ r : ℝ in atTop, f.PD (U + r • w.cost) := by
  rw [h.eq_add, h.free.pd_add_scale h.pos] at hg
  simpa only [mul_one] using (h.free.cuts one_pos).eventually_pd_ray hg

theorem Point.pd (hf : f.Point) (W) : f.PD W :=
  fun i => Face.pd_dim_zero (point_iff.mp hf i) _

theorem Point.val (hf : f.Point) (W) : f.val W = f.b :=
  (val_congr (hf.eff_eq W 1)).trans f.val_one

theorem Point.cap (hf : f.Point) (W) : f.cap W = f.b :=
  (cap_congr (hf.eff_eq W 1)).trans f.cap_one

namespace Curve

variable (hf : f.Curve)
include hf

theorem val_eq {i} (h : (f i).dim = 1) (W) :
    f.val W = (f i).val (W i) * (f (!i)).b := by
  rw [DFace.val_eq _ i, Face.val_dim_zero (hf.dim_other h)]

theorem pd_iff : f.PD W ↔ 0 < f.val W := by
  obtain ⟨i, hi⟩ := hf.exists_dim
  rw [hf.val_eq hi, mul_pos_iff_of_pos_right (Face.b_pos _), ← Face.pd_iff_val_pos hi,
      DFace.pd_iff i, and_iff_left (Face.pd_dim_zero (hf.dim_other hi) _)]

theorem cap_eq (W) : f.cap W = max (f.val W) 0 := by
  by_cases h : f.PD W
  · rw [h.cap_eq_val, max_eq_left h.val_pos.le]
  · rw [cap_of_not h, max_eq_right (not_lt.mp (hf.pd_iff.not.mp h))]

theorem val_add (U W) : f.val (U + W) = f.val U + f.val W := by
  obtain ⟨i, hi⟩ := hf.exists_dim
  rw [hf.val_eq hi, hf.val_eq hi U, hf.val_eq hi W, Pi.add_apply, Face.val_add_dim_one hi,
      add_mul]

theorem val_smul (r : ℝ) (W) : f.val (r • W) = r * f.val W := by
  rw [DFace.val_smul, hf, pow_one]

@[expose] def valLin (h : f.Curve) : DWidth ι →ₗ[ℝ] ℝ where
  toFun := f.val
  map_add' := h.val_add
  map_smul' := h.val_smul

@[simp] theorem valLin_apply (W) : hf.valLin W = f.val W := rfl

theorem val_neg (W) : f.val (-W) = -f.val W := map_neg hf.valLin W
theorem val_sub (U W) : f.val (U - W) = f.val U - f.val W := map_sub hf.valLin U W
theorem val_zero : f.val 0 = 0 := map_zero hf.valLin

theorem eff_eq_iff : f.eff U = f.eff W ↔ f.val U = f.val W := by
  refine ⟨val_congr, fun he => ?_⟩
  obtain ⟨i, hi⟩ := hf.exists_dim
  let : Unique (Fin (f i).dim) := hi.symm ▸ inferInstanceAs (Unique (Fin 1))
  rw [hf.val_eq hi, hf.val_eq hi, mul_left_inj' (Face.b_pos _).ne',
    Face.val, Face.val, mul_right_inj' (Face.coeff_pos _).ne',
    Herm.det_of_unique, Herm.det_of_unique] at he
  funext j
  rw [eff_apply, eff_apply]
  by_cases e : j = i
  · subst j
    ext x y
    rw [Unique.eq_default x, Unique.eq_default y]
    exact he
  · have : j = !i := by cases i <;> cases j <;> first | rfl | contradiction
    subst j
    exact Face.eff_eq_dim_zero (hf.dim_other hi) _ _

theorem eff_nonneg_iff : 0 ≤ f.eff W ↔ 0 ≤ f.val W := by
  refine ⟨fun h => (cap_eq_val_of_nonneg h) ▸ f.cap_nonneg W, fun h => ?_⟩
  rcases h.eq_or_lt with h | h
  · rw [(hf.eff_eq_iff (W := 0)).mpr (by rw [hf.val_zero, h]), eff_zero]
  · exact (hf.pd_iff.mpr h).nonneg

theorem eff_le_iff : f.eff U ≤ f.eff W ↔ f.val U ≤ f.val W := by
  rw [← sub_nonneg, ← eff_sub, hf.eff_nonneg_iff, hf.val_sub, sub_nonneg]

theorem val_mono : Monotone f.val :=
  fun _ _ h => hf.eff_le_iff.mp (f.eff_mono h)

end Curve

theorem Cuts.val_cost {w : DWall ι} {t : ℝ} (h : f.Cuts g w t) (hf : f.Curve) :
    f.val (t • w.cost) = g.b := by
  simpa only [zero_add, hf.val_zero, (h.point hf).val] using h.val_add 0

theorem Curve.val_wall_pos (hf : f.Curve) {w} (hw : f.Free w) : 0 < f.val w.cost := by
  rw [← one_smul ℝ w.cost, (hw.cuts one_pos).val_cost hf]
  exact b_pos _

theorem Curve.critical (hf : f.Curve) (h : f.PD W) {w} (hw : f.Free w) :
    f.Critical W (f.add w (f.val W / f.val w.cost)) := by
  have hc := hw.cuts (div_pos h.val_pos (hf.val_wall_pos hw))
  refine ⟨hc.subset, hc.point hf, ?_⟩
  rw [hc.cost, eff_add, eff_cost, zero_add, hf.eff_eq_iff, hf.val_smul,
      div_mul_cancel₀ _ (hf.val_wall_pos hw).ne']

theorem Curve.exists_critical (hf : f.Curve) (h : f.PD W) : ∃ p, f.Critical W p := by
  obtain ⟨w, hw⟩ := hf.exists_free
  exact ⟨_, hf.critical h hw⟩

theorem Tiny.exists_critical (hf : f.Tiny) (h : f.PD W) : ∃ p, f.Critical W p := by
  rcases tiny_iff.mp hf with hf | hf
  · exact ⟨_, Critical.refl hf W⟩
  · exact hf.exists_critical h

end DFace

section Split
variable [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (σ i)]

namespace DFace

variable (f : DFace ι) (g : DFace κ) (U : DWidth ι) (V : DWidth κ) (e : DIso ι κ)

theorem pd_lift : (f.lift e.toEmb).PD (U.lift e.toEmb) ↔ f.PD U :=
  forall_congr' fun i => Face.pd_lift (f i) (U i) (e i)

theorem pd_block : (f.block g).PD (U.block V) ↔ f.PD U ∧ g.PD V :=
  (forall_congr' fun i => Face.pd_block (f i) (g i) (U i) (V i)).trans forall_and

theorem val_lift :
    (f.lift e.toEmb).val (U.lift e.toEmb) = e.scale * f.val U := by
  simp only [val, lift_apply, DWidth.lift_apply, DIso.toEmb_apply, Face.val_lift]
  exact mul_mul_mul_comm ..

theorem cap_lift :
    (f.lift e.toEmb).cap (U.lift e.toEmb) = e.scale * f.cap U := by
  simp only [cap, lift_apply, DWidth.lift_apply, DIso.toEmb_apply, Face.cap_lift]
  exact mul_mul_mul_comm ..

theorem val_block :
    (f.block g).val (U.block V) = f.val U * g.val V := by
  simp only [val, block_apply, DWidth.block_apply, Face.val_block]
  exact mul_mul_mul_comm ..

theorem cap_block :
    (f.block g).cap (U.block V) = f.cap U * g.cap V := by
  simp only [cap, block_apply, DWidth.block_apply, Face.cap_block]
  exact mul_mul_mul_comm ..

theorem b_block :
    (f.block g).b = f.b * g.b := by
  simp only [b, block_apply, Face.b_block]
  exact mul_mul_mul_comm ..

theorem Point.lift_iso {f : DFace ι} (hf : f.Point) : (f.lift e.toEmb).Point := by
  simpa [Point] using hf

theorem Point.b_lift {f : DFace ι} (hf : f.Point) :
    (f.lift e.toEmb).b = e.scale * f.b := by
  simpa only [(hf.lift_iso e).cap, hf.cap] using f.cap_lift 0 e

end DFace
namespace DIso

open DFace
variable (s : DIso (DSum ι κ) σ) (f : DFace ι) (g : DFace κ)
    (U : DWidth ι) (V : DWidth κ)

theorem pd_joinFace :
    (s.joinFace f g).PD (s.joinWidth U V) ↔ f.PD U ∧ g.PD V := by
  rw [joinFace_eq, joinWidth_eq, DFace.pd_lift, DFace.pd_block]

theorem val_joinFace :
    (s.joinFace f g).val (s.joinWidth U V) = s.scale * (f.val U * g.val V) := by
  rw [joinFace_eq, joinWidth_eq, val_lift, val_block]

theorem cap_joinFace :
    (s.joinFace f g).cap (s.joinWidth U V) = s.scale * (f.cap U * g.cap V) := by
  rw [joinFace_eq, joinWidth_eq, cap_lift, cap_block]

variable {f g}

theorem b_joinFace (hf : f.Point) (hg : g.Point) :
    (s.joinFace f g).b = s.scale * (f.b * g.b) := by
  simpa only [(s.point_joinFace.mpr ⟨hf, hg⟩).cap, hf.cap, hg.cap]
    using s.cap_joinFace f g 0 0

end DIso
end Split
end OAI.NumberTheory.BSD.C05
