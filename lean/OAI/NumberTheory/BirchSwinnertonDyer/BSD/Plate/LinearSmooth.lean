module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Norm

/-!
# Smooth dependence on the metric

The only non-obvious point is the lowering operator Λ. But it's characterized
by two of the sl₂ commutators, i.e., as the unique solution of an
overdetermined linear system with smooth coefficients.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module (End)
open Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n : WithTop ℕ∞} {x : X}

namespace VK

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

/-- Smoothness by a linear system with uniqueness at the point. -/
lemma contDiffAt_of_unique (M : X → A →L[ℝ] B) {f : X → A}
    (hs : ContDiffAt ℝ n M x)
    (hf : ContDiffAt ℝ n (fun y ↦ M y (f y)) x)
    (hu : ∀ a, M x a = M x (f x) → a = f x) :
    ContDiffAt ℝ n f x := by
  have hin : Function.Injective (M x) := by
    intro a b h
    have hab := hu (a - b + f x) (by rw [map_add, map_sub, h, sub_self, zero_add])
    exact sub_eq_zero.mp (add_eq_right.mp hab)
  obtain ⟨p, hp⟩ := (M x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hin)
  let P := p.toContinuousLinearMap
  let d y := P.comp (M y)
  have dx : d x = 1 := ContinuousLinearMap.ext fun _ ↦ DFunLike.congr_fun hp _
  have hd : ContDiffAt ℝ n d x := contDiffAt_const.clm_comp hs
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hi : ContDiffAt ℝ n Ring.inverse (d x) := by
    rw [dx]; exact contDiffAt_ringInverse ℝ 1
  have hf' : ContDiffAt ℝ n (fun y ↦ d y (f y)) x := P.contDiff.contDiffAt.comp x hf
  apply ((hi.comp x hd).clm_apply hf').congr_of_eventuallyEq
  have hx : IsUnit (d x) := dx ▸ isUnit_one
  filter_upwards [hd.continuousAt (Units.isOpen.mem_nhds hx)] with y hy
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel (d y) hy) (f y)).symm


variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℝ R]

private lemma contDiffAt_comm {e f : X → R} {h : R} (c : ℂ)
    (he : ContDiffAt ℝ n e x)
    (eqn : ∀ y b, (e y * b - b * e y = h ∧ h*b - b*h = c • b) ↔ b = f y) :
    ContDiffAt ℝ n f x := by
  let ad : R →L[ℝ] R →L[ℝ] R :=
    ContinuousLinearMap.mul ℝ R - (ContinuousLinearMap.mul ℝ R).flip
  let S := ad h - c • ContinuousLinearMap.id ℝ R
  let M y := (ad (e y)).prod S
  let p := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := R) (F := R) (G := R) ℝ
  have ha : ContDiffAt ℝ n (fun y ↦ (ad (e y), S)) x :=
    (ad.contDiff.contDiffAt.comp x he).prodMk contDiffAt_const
  have hp : ContDiff ℝ n p :=
    p.contDiff (𝕜 := ℝ) (E := (R →L[ℝ] R) × (R →L[ℝ] R)) (F := R →L[ℝ] R × R)
  have hs : ContDiffAt ℝ n M x := hp.contDiffAt.comp x ha
  have hm (y b) : M y b = (h,0) ↔ b = f y := by
    change ((e y * b - b * e y, h*b - b*h - c • b) = _) ↔ _
    rw [Prod.mk.injEq, sub_eq_zero, eqn]
  have hf (y) := (hm y _).mpr rfl
  refine contDiffAt_of_unique M hs ?_ (fun a ha ↦ (hm x a).mp (ha.trans (hf x)))
  simp_rw [hf]
  exact contDiffAt_const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

lemma contDiffAt_lower (e f : X → End ℂ V) (h : End ℂ V)
    (t : ∀ y, Triple (e y) (f y) h)
    (he : ContDiffAt ℝ n (fun y ↦ LinearMap.toContinuousLinearMap (e y)) x) :
    ContDiffAt ℝ n (fun y ↦ LinearMap.toContinuousLinearMap (f y)) x := by
  let : FiniteDimensional ℝ (V →L[ℂ] V) := .trans ℝ ℂ _
  apply contDiffAt_comm (h := LinearMap.toContinuousLinearMap h) (-2) he
  intro y b
  constructor
  · rintro ⟨hb, hb'⟩
    have eq := (t y).unique b.toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap hb)
      (congrArg ContinuousLinearMap.toLinearMap hb')
    exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun eq v
  · rintro rfl
    exact ⟨ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun (t y).ef v,
      ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun (t y).hf v⟩

omit [FiniteDimensional ℂ V]

variable {k : ℕ} (e f : X → End ℂ V)

private lemma contDiffAt_exp (hnil : ∀ y, (e y)^k = 0)
    (he : ∀ a : X → V, ContDiffAt ℝ n a x → ContDiffAt ℝ n (fun y ↦ e y (a y)) x)
    {a} (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ opExp (e y) (a y)) x := by
  simp_rw [fun y ↦ opExp_sum (hnil y) (a y)]
  have hp (i : ℕ) : ContDiffAt ℝ n (fun y ↦ ((e y)^i) (a y)) x := by
    induction i with
    | zero => simpa
    | succ i ih =>
      simp_rw [pow_succ', End.mul_apply]
      exact he _ ih
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.smul (hp i)

lemma contDiffAt_weyl (hne : ∀ y, (e y)^k = 0) (hnf : ∀ y, (f y)^k = 0)
    (he : ∀ a, ContDiffAt ℝ n a x → ContDiffAt ℝ n (fun y ↦ e y (a y)) x)
    (hf : ∀ a, ContDiffAt ℝ n a x → ContDiffAt ℝ n (fun y ↦ f y (a y)) x)
    {a} (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ weyl (e y) (f y) (a y)) x := by
  have hn y : (-f y)^k = 0 := by rw [neg_pow, hnf, mul_zero]
  exact contDiffAt_exp e hne he (contDiffAt_exp _ hn
    (fun a h ↦ (hf a h).neg) (contDiffAt_exp e hne he ha))

end VK

namespace Herm

open Blade VK
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {J : Turn E} (g : X → Herm J) (hg : ContDiffAt ℝ n (fun y ↦ (g y).ω) x)
  {a b : X → Blade E}

include hg

omit [FiniteDimensional ℝ E] in
lemma contDiffAt_L (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ (g y).L (a y)) x := by
  simp_rw [L_apply]
  exact hg.mul ha

lemma contDiffAt_lam (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ (g y).lam (a y)) x := by
  have hL : ContDiffAt ℝ n (fun y ↦ LinearMap.toContinuousLinearMap (g y).L) x := by
    have e (y) : LinearMap.toContinuousLinearMap (g y).L =
        ContinuousLinearMap.mul ℂ (Blade E) (g y).ω :=
      ContinuousLinearMap.ext (g y).L_apply
    simp_rw [e]
    exact ((ContinuousLinearMap.mul ℂ (Blade E)).restrictScalars ℝ).contDiff.contDiffAt.comp x hg
  have hf := contDiffAt_lower _ _ _ (fun y ↦ (g y).triple) hL
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Blade E) (Blade E) ℝ ℝ
  exact (R.contDiff.contDiffAt.comp x hf).clm_apply ha

lemma contDiffAt_W (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ (g y).W (a y)) x :=
  contDiffAt_weyl _ _ (fun y ↦ (g y).L_nil) (fun y ↦ (g y).lam_nil)
    (fun _ h ↦ contDiffAt_L g hg h) (fun _ h ↦ contDiffAt_lam g hg h) ha

lemma contDiffAt_Wi (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y ↦ (g y).Wi (a y)) x := by
  exact contDiffAt_weyl (fun y ↦ -(g y).L) (fun y ↦ -(g y).lam)
    (k := half E + 1)
    (fun y ↦ by rw [neg_pow, L_nil, mul_zero]) (fun y ↦ by rw [neg_pow, lam_nil, mul_zero])
    (fun _ h ↦ (contDiffAt_L g hg h).neg) (fun _ h ↦ (contDiffAt_lam g hg h).neg) ha

lemma contDiffAt_vol : ContDiffAt ℝ n (fun y ↦ (g y).vol) x :=
  contDiffAt_W g hg contDiffAt_const

lemma contDiffAt_h (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y ↦ (g y).h (a y) (b y)) x := by
  have hr : ContDiffAt ℝ n (fun y ↦ rev (a y)) x :=
    ((rev (E := E)).restrictScalars ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp x ha
  have hs : ContDiffAt ℝ n (fun y ↦ J.tau (b y)) x :=
    J.tau.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp x hb
  exact ((scalar (E := E)).toLinearMap.restrictScalars ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (contDiffAt_Wi g hg (hr.mul (contDiffAt_W g hg hs)))

lemma contDiffAt_pair (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y ↦ (g y).pair (a y) (b y)) x := by
  simp_rw [pair_vol]
  exact (contDiffAt_h g hg ha hb).smul (contDiffAt_vol g hg)

lemma continuousAt_length (ha : ContDiffAt ℝ n a x) :
    ContinuousAt (fun y ↦ (g y).length (a y)) x :=
  (Complex.continuous_re.continuousAt.comp (contDiffAt_h g hg ha ha).continuousAt).sqrt

omit hg

/-- Equivalence of metric length with the fixed norm, uniform over compact sets. -/
lemma length_bound {K : Set X} (hK : IsCompact K)
    (hs : ∀ y ∈ K, ContDiffAt ℝ n (fun p ↦ (g p).ω) y) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ a,
      (g y).length a ≤ C * ‖a‖ ∧ ‖a‖ ≤ C * (g y).length a := by
  let := FiniteDimensional.proper_real (Blade E)
  let S := K ×ˢ Metric.sphere (0 : Blade E) 1
  have hc : IsCompact S := hK.prod (isCompact_sphere _ _)
  let l (p : X × Blade E) := (g p.1).length p.2
  have hl : ContinuousOn l S := by
    intro p hp
    exact (continuousAt_length _ ((hs _ hp.1).comp p contDiffAt_fst) contDiffAt_snd).continuousWithinAt
  have hpos (p) (hp : p ∈ S) : 0 < l p :=
    (g p.1).length_pos (by intro h; simpa [h] using hp.2)
  obtain ⟨c, hc⟩ := hc.bddAbove_image (hl.sup (hl.inv₀ fun p hp ↦ (hpos p hp).ne'))
  let C := max c 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro y hy a
  by_cases ha : a = 0
  · simp [ha]
  have hna := norm_pos_iff.mpr ha
  let b := ((‖a‖:ℂ)⁻¹) • a
  have hp : (y,b) ∈ S := ⟨hy, by simp [b, norm_smul, hna.ne']⟩
  have h : max (l (y,b)) (l (y,b))⁻¹ ≤ C :=
    (hc ⟨_,hp,rfl⟩).trans (le_max_left _ _)
  have e : l (y,b) = ‖a‖⁻¹ * (g y).length a := by simp [l, b, length_smul]
  rw [max_le_iff, inv_le_iff_one_le_mul₀ (hpos _ hp), e, inv_mul_le_iff₀ hna,
    mul_left_comm C, le_inv_mul_iff₀ hna, mul_one, mul_comm ‖a‖ C] at h
  exact h

end Herm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
