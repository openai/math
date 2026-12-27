module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Room
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Exterior differential
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}
variable {i : ℤ} {u v : X → ℂ} {a b : M.Form} {da db : Blade (M.Tx x)}

variable (M) in
/-- Exterior derivative, extended linearly to bad forms. Only specified
where the input is Good, except for degree, conjugation and locality. -/
def d : M.Form →ₗ[ℂ] M.Form := M.exists_d.choose

lemma DJet.eq (h : M.DJet x a da) : M.d a x = da := M.exists_d.choose_spec.1 _ _ _ h

lemma Good.jet (h : M.Good a x) : M.DJet x a (M.d a x) := by
  obtain ⟨_,k⟩ := h; rw [k.eq]; exact k

section
variable (M)

lemma d_part (i a) : M.d (M.part i a) = M.part (i+1) (M.d a) :=
  M.exists_d.choose_spec.2.1 ..

lemma d_bar (a) : M.d (M.bar a) = M.bar (M.d a) := M.exists_d.choose_spec.2.2 ..

lemma part_d (i a) : M.part i (M.d a) = M.d (M.part (i-1) a) := by
  rw [d_part,sub_add_cancel]

lemma d_one : M.d 1 = 0 := funext fun _ => DJet.one.eq

lemma d_congr {a b} (h : M.Agree x a b) : M.d a x = M.d b x := by
  rw [← sub_eq_zero,← Pi.sub_apply,← map_sub]
  exact (DJet.zero.congr (Agree.sub_zero_iff.mpr h).symm).eq

end

lemma Agree.d (h : M.Agree x a b) : M.Agree x (M.d a) (M.d b) :=
  h.eventually.mono fun _ => M.d_congr

lemma Deg.d (h : M.Deg i a) : M.Deg (i+1) (M.d a) := by
  rw [deg_iff,← d_part,h.eq]

section
variable (M)

lemma d_odd (a) : M.d (M.odd a) = -M.odd (M.d a) := by
  induction a using M.total.induction with
  | deg i a h =>
    rw [M.odd_of_deg h,M.odd_of_deg (Deg.d h),map_smul,zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    simp
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add,neg_add]

lemma scalar_d (a) : M.scalar (M.d a) = 0 := by
  apply M.fn_injective
  rw [← part_zero,part_d,M.total.nonneg (by decide),map_zero,map_zero]

lemma d_tail (p a) : M.d (M.total.tail p a) = M.total.tail (p+1) (M.d a) :=
  M.total.map_tail_shift _ M.d 1 M.d_part p a

lemma high_d {a} (h : M.total.High i a) : M.total.High (i+1) (M.d a) := by
  rw [← Tint.tail_eq_self,← d_tail,M.total.tail_eq_self.mpr h]

lemma d_deg_local {a} (h : ∀ᶠ y in 𝓝 x, Blade.Deg i (a y)) :
    Blade.Deg (i+1) (M.d a x) := by
  rw [Blade.deg_iff,← part_apply,← d_part]
  exact M.d_congr h

lemma d_high_local {a} (h : ∀ᶠ y in 𝓝 x, Blade.total.High i (a y)) :
    Blade.total.High (i+1) (M.d a x) := by
  rw [← Tint.tail_eq_self,← tail_apply,← d_tail]
  apply M.d_congr
  filter_upwards [h] with y k; rw [tail_apply,Tint.tail_eq_self]; exact k
end

namespace Good
private lemma d_jet (h : M.Good a x) : M.DJet x (M.d a) 0 := by
  obtain ⟨b,_,e,k⟩ := h.jet.extend
  exact k.congr (e.mono fun _ h' => h'.eq.symm)

lemma d (h : M.Good a x) : M.Good (M.d a) x := h.d_jet.good

lemma d_d (h : M.Good a x) : M.d (M.d a) x = 0 := h.d_jet.eq

lemma d_mul (ha : M.Good a x) (hb : M.Good b x) :
    M.d (a*b) x = M.d a x * b x + M.odd a x * M.d b x :=
  (ha.jet.mul hb.jet).eq

lemma d_pull {c} (h : N.Good c (f x)) (hf : M.SmoothAt N f x) :
    M.d (M.pull N f c) x = M.pull N f (N.d c) x :=
  (h.jet.pull hf).eq

lemma agree_d_d (h : M.Good a x) : M.Agree x (M.d (M.d a)) 0 :=
  h.eventually.mono fun _ k => k.d_d

lemma agree_d_mul (ha : M.Good a x) (hb : M.Good b x) :
    M.Agree x (M.d (a*b)) (M.d a * b + M.odd a * M.d b) :=
  (ha.eventually.and hb.eventually).mono fun _ k => k.1.d_mul k.2

lemma agree_d_pull {c} (h : N.Good c (f x)) (hf : M.SmoothAt N f x) :
    M.Agree x (M.d (M.pull N f c)) (M.pull N f (N.d c)) := by
  filter_upwards [hf.eventually,hf.continuousAt.eventually h.eventually] with _ hf h
    using h.d_pull hf

lemma d_lift [T2Space X] [SecondCountableTopology X] {c} (h : N.Good c (f x))
    (hf : IsLocalHomeomorph f) :
    (N.lift hf).d (fun x => c (f x)) x = N.d c (f x) := by
  rw [← N.pull_lift hf,h.d_pull ((N.smooth_lift hf) x),pull_lift]

lemma d_cut {U : Opens X} {x : U} (h : M.Good a x) :
    (M.cut U).d (fun x => a x) x = M.d a x := by
  rw [← M.pull_cut,h.d_pull ((M.smooth_cut U) x),pull_cut]
end Good

section
variable (M)

lemma d_d {a} (h : ∀ x, M.Good a x) : M.d (M.d a) = 0 :=
  funext fun x => (h x).d_d

lemma d_mul {a b} (ha : ∀ x, M.Good a x) (hb : ∀ x, M.Good b x) :
    M.d (a*b) = M.d a * b + M.odd a * M.d b :=
  funext fun x => (ha x).d_mul (hb x)

lemma d_pull {c} (hf : M.Smooth N f) (h : ∀ x, N.Good c (f x)) :
    M.d (M.pull N f c) = M.pull N f (N.d c) :=
  funext fun x => (h x).d_pull (hf x)

/-! ## Differential of a function -/

/-- Differential of a function. -/
@[expose] def df : (X → ℂ) →ₗ[ℂ] M.Form := M.d ∘ₗ M.fn.toLinearMap

lemma d_fn (u) : M.d (M.fn u) = M.df u := rfl

lemma deg_df (u) : M.Deg 1 (M.df u) := (M.deg_fn u).d

lemma df_const (c) : M.df (fun _ => c) = 0 := by
  rw [← d_fn,fn_const,map_smul,d_one,smul_zero]

lemma odd_df (u) : M.odd (M.df u) = -M.df u := by
  rw [M.odd_of_deg (M.deg_df u)]; simp

lemma df_congr (h : u =ᶠ[𝓝 x] v) : M.df u x = M.df v x :=
  M.d_congr (M.agree_fn.mpr h)

lemma agree_df_congr (h : u =ᶠ[𝓝 x] v) : M.Agree x (M.df u) (M.df v) :=
  (M.agree_fn.mpr h).d

lemma bar_df (u) : M.bar (M.df u) = M.df (fun x => conj (u x)) := by
  rw [← d_fn,← d_bar,bar_fn,d_fn]

lemma part_one_d (a) : M.part 1 (M.d a) = M.df (M.scalar a) := by
  rw [part_d,sub_self,part_zero,d_fn]

end

namespace SmoothAt

lemma good_df (hu : M.SmoothAt (Room ℂ) u x) : M.Good (M.df u) x := hu.good_fn.d

lemma df_apply (hu : M.SmoothAt (Room ℂ) u x) :
    M.df u x = Blade.of (M.dv u x) := (DJet.basic hu).eq

lemma agree_df (hu : M.SmoothAt (Room ℂ) u x) : M.Agree x (M.df u) (M.rawDf u) :=
  hu.eventually.mono fun _ k => k.df_apply

lemma d_df (hu : M.SmoothAt (Room ℂ) u x) : M.d (M.df u) x = 0 :=
  hu.good_fn.d_d

lemma agree_d_df (hu : M.SmoothAt (Room ℂ) u x) : M.Agree x (M.d (M.df u)) 0 :=
  hu.good_fn.agree_d_d

lemma read_df (hu : M.SmoothAt (Room ℂ) u x) : Blade.read (M.df u x) = M.dv u x := by
  rw [hu.df_apply,Blade.read_of]

lemma df_eq_zero (hu : M.SmoothAt (Room ℂ) u x) : M.df u x = 0 ↔ M.dv u x = 0 := by
  rw [hu.df_apply,← Blade.of_injective.eq_iff (a := M.dv u x),map_zero]

lemma pull_df (hf : M.SmoothAt N f x) {w} (hw : N.SmoothAt (Room ℂ) w (f x)) :
    M.pull N f (N.df w) x = M.df (fun x => w (f x)) x := by
  rw [← d_fn,← hw.good_fn.d_pull hf,pull_fn,d_fn]

lemma agree_pull_df (hf : M.SmoothAt N f x) {w} (hw : N.SmoothAt (Room ℂ) w (f x)) :
    M.Agree x (M.pull N f (N.df w)) (M.df (fun x => w (f x))) := by
  have h := (hw.good_fn.agree_d_pull hf).symm
  rwa [pull_fn,d_fn,d_fn] at h

lemma df_mul (hu : M.SmoothAt (Room ℂ) u x) (hv : M.SmoothAt (Room ℂ) v x) :
    M.df (fun x => u x * v x) x = v x • M.df u x + u x • M.df v x := by
  rw [(hu.mul hv).df_apply,hu.df_apply,hv.df_apply]
  exact hu.rawDf_mul hv

lemma df_chain (hu : M.SmoothAt (Room ℂ) u x) {p c}
    (hp : (Room ℂ).SmoothAt (Room ℂ) p (u x)) (hd : HasDerivAt p c (u x)) :
    M.df (fun x => p (u x)) x = c • M.df u x := by
  rw [(hu.trans hp).df_apply,hu.dv_chain hp, hu.df_apply,
      (hd.hasFDerivAt.restrictScalars ℝ).fderiv,← map_smul]
  congr 1; ext w
  exact mul_comm _ _

lemma df_pow (hu : M.SmoothAt (Room ℂ) u x) (n : ℕ) :
    M.df (fun x => u x ^ n) x = ((n : ℂ) * u x ^ (n-1)) • M.df u x :=
  hu.df_chain ((Room ℂ).smoothAt_id.pow n) (hasDerivAt_pow ..)

lemma df_inv (hu : M.SmoothAt (Room ℂ) u x) (h : u x ≠ 0) :
    M.df (fun x => (u x)⁻¹) x = (-(u x ^ 2)⁻¹) • M.df u x :=
  hu.df_chain ((Room ℂ).smoothAt_id.inv h) (hasDerivAt_inv h)

lemma df_zpow (hu : M.SmoothAt (Room ℂ) u x) (n : ℤ) (h : u x ≠ 0 ∨ 0 ≤ n) :
    M.df (fun x => u x ^ n) x = ((n : ℂ) * u x ^ (n-1)) • M.df u x := by
  refine hu.df_chain ?_ (hasDerivAt_zpow n _ h)
  cases n with
  | ofNat n => exact (Room ℂ).smoothAt_id.pow n
  | negSucc n =>
    exact ((Room ℂ).smoothAt_id.pow (n+1)).inv (pow_ne_zero _ (h.resolve_right (by omega)))

lemma df_div (hu : M.SmoothAt (Room ℂ) u x) (hv : M.SmoothAt (Room ℂ) v x) (h : v x ≠ 0) :
    M.df (fun x => u x / v x) x =
      (v x ^ 2)⁻¹ • (v x • M.df u x - u x • M.df v x) := by
  rw [(hu.div hv h).df_apply, hu.df_apply,hv.df_apply,
      ← map_smul,← map_smul,← map_sub,← map_smul]
  congr 1; ext w
  rw [hu.dv_div hv h w,div_eq_mul_inv,mul_comm _ (_⁻¹),mul_comm _ (v x)]
  rfl

end SmoothAt

lemma Smooth.d_df (hu : M.Smooth (Room ℂ) u) : M.d (M.df u) = 0 :=
  funext fun x => (hu x).d_df

lemma Smooth.pull_df (hf : M.Smooth N f) {w} (hw : N.Smooth (Room ℂ) w) :
    M.pull N f (N.df w) = M.df (fun x => w (f x)) :=
  funext fun x => (hf x).pull_df (hw _)

lemma Smooth.df_mul (hu : M.Smooth (Room ℂ) u) (hv : M.Smooth (Room ℂ) v) :
    M.df (u*v) = v • M.df u + u • M.df v :=
  funext fun x => (hu x).df_mul (hv x)

lemma Good.d_smul_fn (ha : M.Good a x) (hu : M.SmoothAt (Room ℂ) u x) :
    M.d (u • a) x = M.df u x * a x + u x • M.d a x := by
  rw [hu.df_apply]; exact (ha.jet.smul_fn hu).eq

lemma Good.d_mul_df (ha : M.Good a x) (hu : M.SmoothAt (Room ℂ) u x) :
    M.d (a * M.df u) x = M.d a x * M.df u x := by
  rw [ha.d_mul hu.good_df,hu.d_df,mul_zero,add_zero]

lemma Good.read_d (ha : M.Good a x) :
    Blade.read (M.d a x) = M.dv (M.scalar a) x := by
  rw [← ha.scalar.read_df,← part_one_d,part_apply,Blade.part_one_read,Blade.read_of]

/-! ## Induction -/

/-- To prove a statement germ-local in a smooth form, one can assume
the form built from smooth functions by addition and multiplication
on the right by differentials. -/
@[elab_as_elim]
lemma good_induction {motive : ∀ a, M.Good a x → Prop}
    (fn : ∀ u (hu : M.SmoothAt (Room ℂ) u x), motive (M.fn u) hu.good_fn)
    (add : ∀ a b (ha : M.Good a x) (hb : M.Good b x),
      motive a ha → motive b hb → motive (a+b) (ha.add hb))
    (more : ∀ a u (ha : M.Good a x) (hu : M.SmoothAt (Room ℂ) u x),
      motive a ha → motive (a * M.df u) (ha.mul hu.good_df))
    (congr : ∀ a b (ha : M.Good a x) (e : M.Agree x a b),
      motive a ha → motive b (ha.congr e))
    (h : M.Good a x) : motive a h := by
  suffices ∀ a da (k : M.DJet x a da), motive a k.good from this _ _ h.jet
  intro a da k
  induction k with
  | basic hu => exact fn _ hu
  | add h k i j => exact add _ _ h.good k.good i j
  | more h hu i =>
    exact congr _ _ (h.good.mul hu.good_df) ((Agree.refl _).mul hu.agree_df)
      (more _ _ h.good hu i)
  | congr h e i => exact congr _ _ h.good e i

lemma good_deg_induction (P : ℤ → M.Form → Prop)
    (zero : ∀ i, P i 0)
    (fn : ∀ u, M.SmoothAt (Room ℂ) u x → P 0 (M.fn u))
    (add : ∀ i a b, M.Good a x → M.Deg i a → M.Good b x → M.Deg i b →
      P i a → P i b → P i (a+b))
    (more : ∀ i a u, M.Good a x → M.Deg i a → M.SmoothAt (Room ℂ) u x →
      P i a → P (i+1) (a * M.df u))
    (congr : ∀ i a b, M.Good a x → M.Deg i a → M.Deg i b → M.Agree x a b →
      P i a → P i b)
    (ha : M.Good a x) (hd : M.Deg i a) : P i a := by
  rw [← hd.eq]; clear hd
  induction ha using good_induction generalizing i with
  | fn u hu =>
    rw [(M.deg_fn u).part]
    split
    · subst i; exact fn _ hu
    · exact zero _
  | add _ _ h k ih ik =>
    rw [map_add]
    exact add _ _ _ (h.part _) (M.deg_part ..) (k.part _) (M.deg_part ..) ih ik
  | more a u h hu ih =>
    rw [(M.deg_df u).part_mul_right]
    simpa using more (i-1) _ _ (h.part _) (M.deg_part ..) hu ih
  | congr _ _ h e ih =>
    exact congr _ _ _ (h.part _) (M.deg_part ..) (M.deg_part ..) (e.part _) ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
