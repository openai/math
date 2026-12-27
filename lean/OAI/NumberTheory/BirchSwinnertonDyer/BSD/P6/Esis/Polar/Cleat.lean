module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules

/-!
# Stokes for the cutoff

Exchange the high pairing for a complex form
with the **same periods**, and test with the cutoff of dK.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate



open Plate
open scoped Real
open Complex (I)

variable {D t : ℕ} {K : Label D → ℂ → ℂ}
  {X : Type} [TopologicalSpace X] {B : Scene X}
  {α α' β φ : B.Form} {b : Book D t B} {N : ℕ}

-- The chart forms used at high and critical weights.
def Clear (b : Book D t B) (α : B.Form) : Prop :=
  ∀ M, ∃ f : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z) ∧
    ∀ x : Plane t, 0 < x.1.im → b.pull M α x = f x.1 • dzw t x.1

lemma Fits.clear [NeZero D] {c} (h : Fits b α c) : Clear b α :=
  fun M => ⟨_,fun _ hz => ruche_analytic _ h.zero M hz, h.chart M⟩

lemma Cold.clear [NeZero D] {b : Book D 0 B} {c d w} (h : Cold b α c d w)
    (hc : c 0 = 0) (hd : d 0 = 0) : Clear b α := by
  intro M
  have k (c) (hc : c 0 = 0) {z : ℂ} (hz : 0 < z.im) :
      AnalyticAt ℂ (ice 1 (mount M (polarize 1 c))) z :=
    ice_analytic (by decide) (by rw [mount_sum,(leaf_polarize_one hc).sum,Rat.cast_zero]) hz
  exact ⟨(fun _ => w M) * ice 1 (mount M (polarize 1 c)) *
      ice 1 (mount M (polarize 1 d)) * (fun _ => (2*π*I)⁻¹),fun _ hz =>
    ((analyticAt_const.mul (k c hc hz)).mul (k d hd hz)).mul analyticAt_const,
    fun x hx => by rw [h _ x hx,dzw_zero,div_eq_mul_inv]; rfl⟩

namespace Clear

private lemma d_local (h : Clear b α) (M) (x : Plane t) (hx : 0 < x.1.im) :
    (flat t).Good (b.pull M α) x ∧ (flat t).d (b.pull M α) x = 0 := by
  obtain ⟨f,hf,eq⟩ := h M
  let g (z) := f z • mast t (z,1)
  have cg {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℂ ∞ g z :=
    (hf z hz).contDiffAt.smul
      ((mast_smooth t).comp_contDiffAt z (contDiffAt_id.prodMk contDiffAt_const))
  let dz' := Blade.of (dz t)
  have eg {x : Plane t} (hx : 0 < x.1.im) :
      b.pull M α =ᶠ[𝓝 x] fun y => dz' * g y.1 :=
    (near_high hx).mono fun y hy => by rw [eq y hy,dzw,← mul_smul_comm]

  have s : (flat t).Good (b.pull M α) x :=
    Stage.good_room_iff.mpr <| Stage.smoothAt_room_iff.mpr ((near_high hx).mono fun y hy =>
      (contDiffAt_const.mul (((cg hy).restrict_scalars ℝ).comp y contDiffAt_fst)).congr_of_eventuallyEq (eg hy))
  let k := dz' * deriv g x.1
  have d (v) : fderiv ℝ (b.pull M α) x v = dz t v • k := by
    rw [(((((cg hx).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp x
      (ContinuousLinearMap.fst ℝ ℂ (Fiber t)).hasFDerivAt).const_mul dz').congr_of_eventuallyEq (eg hx) |>.fderiv]
    simp [k]
  refine ⟨s, ?_⟩
  let bs := Module.finBasis ℝ (Plane t)
  rw [s.d_room bs]
  simp_rw [d,mul_smul_comm, ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum]
  rw [Blade.realDual_sum]
  simp [k,dz',← mul_assoc]

lemma good (h : Clear b α) : ∀ x, B.Good α x :=
  b.good_iff.mpr fun M x hx => (h.d_local M x hx).1

lemma closed (h : Clear b α) : B.d α = 0 :=
  b.pull_ext fun M x hx => by
    rw [b.pull_d M hx (h.good _),(h.d_local M x hx).2,map_zero]; rfl


lemma deg (h : Clear b α) : B.Deg (t+1 : ℕ) α := by
  refine b.deg_iff.mpr fun M x hx => ?_
  obtain ⟨f,-,e⟩ := h M
  rw [e x hx,dzw_wedge]
  exact (Blade.deg_wedge _).smul _

lemma mul (h : Clear b α) (h' : Clear b α') : α * α' = 0 := by
  refine b.pull_ext fun M x hx => ?_
  obtain ⟨f,-,e⟩ := h M
  obtain ⟨g,-,e'⟩ := h' M
  rw [map_mul,map_zero,Pi.zero_apply,Pi.mul_apply,e x hx,e' x hx]
  rw [smul_mul_assoc,mul_smul_comm,dzw,mul_assoc,← mul_assoc (mast _ _),Blade.mul_of]
  simp [← mul_assoc]

end Clear

lemma Matches.cutover [NeZero D] (h : Matches b K β) (q : h.toPeaks.Pass N b φ)
    (sm : ∀ x, B.Good α x) (d : B.d α = 0) :
    B.integral (α * β) = B.integral (α * rePart B.toStage φ) := by
  obtain ⟨g,sg,c,e⟩ := h.independent q
  have k := B.orientation.integral_d_mul (fun x => (sm x).odd) sg
    (c.of_isClosed_subset (B.isClosed_supp _) (B.supp_mul_right ..))
  rw [B.d_odd, B.odd_odd, d, map_zero, neg_zero, zero_mul, map_zero, eq_comm,
      neg_eq_zero, e, mul_sub, map_sub, sub_eq_zero] at k
  exact k.symm

variable [NeZero D] {Ad : Submodule ℚ B.Form} {r s : Rime b Ad}

def tilt (r s : Rime b Ad) : B.Form :=
  r.g * s.α + ((-1:ℂ)^(t+1)) • (B.bar r.α * s.g)

lemma good_tilt (h : Clear b r.α) (h' : Clear b s.α) (x) : B.Good (tilt r s) x :=
  ((r.smooth x).mul (h'.good x)).add (((h.good x).bar.mul (s.smooth x)).smul _)

lemma re_tilt (r s : Rime b Ad) :
    rePart B.toStage (tilt r s) = pair r s := by
  simp [tilt,pair,rePart_def,Stage.bar_smul,r.real,s.real,Stage.bar_bar,
    mul_add,add_mul]
  module

private lemma d_tilt (h : Clear b r.α) (h' : Clear b s.α) : B.d (tilt r s) = 0 := by
  rw [tilt,map_add,map_smul,B.d_mul r.smooth h'.good,
    B.d_mul (fun x => (h.good x).bar) s.smooth,B.d_bar,h.closed,h'.closed,
    B.odd_of_deg h.deg.bar,zpow_natCast,mul_zero,add_zero,map_zero,zero_mul,zero_add,
    smul_mul_assoc, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul,
    r.primitive,s.primitive,imPart_def,imPart_def,smul_mul_assoc,mul_smul_comm,← smul_add,
    sub_mul,mul_sub,← map_mul,h.mul h',map_zero]
  simp

-- Exact in complex cohomology
lemma tilt_eq (r s : Rime b Ad) :
    tilt r s = pair r s + ((-1:ℂ)^t * I) • B.d (r.g * s.g) := by
  rw [tilt,pair,B.d_mul r.smooth s.smooth,B.odd_of_deg r.degree,zpow_natCast,
    r.primitive,s.primitive,pow_succ,smul_mul_assoc, smul_add,smul_smul]
  have er := rePart_add_imPart B.toStage s.α
  have et : rePart B.toStage r.α - I • imPart B.toStage r.α = B.bar r.α := by
    rw [imPart_def,smul_smul,mul_inv,mul_left_comm I,mul_inv_cancel₀ Complex.I_ne_zero,rePart_def]
    module
  nth_rw 1 [← er]
  rw [← et, mul_add,mul_smul_comm,sub_mul,smul_mul_assoc,
    mul_right_comm ((-1:ℂ)^t) I, ← mul_pow, neg_mul_neg, mul_one, one_pow]
  module

lemma tilt_test {ψ : B.Form} (r s : Rime b Ad)
    (h : ∀ x, B.Good ψ x) (d : B.d ψ = 0) (c : IsCompact (B.supp ψ)) :
    B.integral (tilt r s * ψ) = B.integral (pair r s * ψ) := by
  have k := B.orientation.integral_d_mul (fun x => (r.smooth x).mul (s.smooth x)) h
    (c.of_isClosed_subset (B.isClosed_supp _) (B.supp_mul_right ..))
  rw [d,mul_zero,map_zero,neg_zero] at k
  rw [tilt_eq,add_mul,smul_mul_assoc,map_add,map_smul,
    show B.integral _ = 0 from k, smul_zero,add_zero]

lemma tilt_cut (h : Matches b K β) (q : h.toPeaks.Pass N b φ)
    (hr : Clear b r.α) (hs : Clear b s.α) :
    B.integral (pair r s * β) = (B.integral (tilt r s * φ)).re := by
  have rb : B.bar (pair r s) = pair r s := by
    rw [← re_tilt,rePart_def,Stage.bar_smul,map_add,B.bar_bar]
    simp [map_ofNat,add_comm]
  have sm : ∀ x, B.Good (pair r s) x := by
    rw [← re_tilt]
    exact fun x => good_rePart (good_tilt hr hs x)
  rw [h.cutover q sm (by rw [← re_tilt,d_rePart,d_tilt hr hs,map_zero]),
    tilt_test r s q.smooth q.closed q.compact, Complex.re_eq_add_conj,
    ← show B.integral _ = _ from B.orientation.integral_bar (pair r s * φ),map_mul B.bar,rb,
    rePart_def,mul_smul_comm,mul_add,map_smul,map_add]
  rw [smul_eq_mul, div_eq_inv_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
