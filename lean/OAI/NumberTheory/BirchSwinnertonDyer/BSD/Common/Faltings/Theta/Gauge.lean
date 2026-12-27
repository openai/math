module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormContinuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
import Mathlib.Analysis.Complex.Liouville

/-!
# Archimedean gauge and period form

For a holomorphic splitting S, the function −log ‖S(x,y)‖ is real
bilinear. To construct a gauge, `exists_gauge` multiplies S by the
exponential of a complex bilinear form. For the resulting splitting S′
we have −log ‖S′(x,y)‖ = Re H(x,y) with H sesquilinear. For a symmetric
biextension, `Gauge.herm` uses the Weil pairing on torsion points to
show that H is Hermitian.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Filter Topology
open scoped Analytic

variable {A : AV ℚ} {P : Biext A.toGS A.toGS}

local notation "Q" => P.obj (algebraMap ℚ ℂ)
local notation "D" => A.LieOver ℂ
local notation "e" => A.expOver ℂ

open ComplexConjugate CategoryTheory
open Complex (I)

local notation "N" => P.logNorm (algebraMap ℚ ℂ)

def eu (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero _)

@[simp] lemma val_eu (z) : (eu z : ℂ) = Complex.exp z := rfl
@[simp] lemma eu_zero : eu 0 = 1 := Units.ext Complex.exp_zero
lemma eu_add (x y) : eu (x+y) = eu x * eu y := Units.ext (Complex.exp_add ..)

variable (P)

/-- Splitting S and its normalized sesquilinear form. -/
structure Gauge extends Split P where
  H : D →ₗ[ℝ] D →ₗ[ℝ] ℂ
  left : ∀ (c : ℂ) x y, H (c • x) y = c * H x y
  right : ∀ (c : ℂ) x y, conj (H x (c • y)) = c * conj (H x y)
  norm : ∀ x y, N (f x y) = -(H x y).re

lemma exists_gauge : Nonempty (Gauge P) := by
  obtain ⟨S⟩ := exists_split P
  let n x y := -N (S.f x y)
  have h₁ x y z : n (x+y) z = n x z + n y z := by simp [n,S.hadd,add_comm]
  have h₂ x y z : n x (y+z) = n x y + n x z := by simp [n,S.vadd,add_comm]
  have hc : Continuous (fun p : D × D ↦ n p.1 p.2) :=
    ((P.continuous_logNorm _).comp
      (continuous_iff_continuousAt.mpr fun p ↦ (S.global p).continuousAt)).neg
  let b := LinearMap.mk₂ ℝ n h₁
    (fun c x y ↦ map_real_smul
      (AddMonoidHom.mk' (fun u ↦ n u y) (fun _ _ ↦ h₁ ..))
      (hc.comp (continuous_id.prodMk continuous_const)) c x) h₂
    (fun c x y ↦ map_real_smul (AddMonoidHom.mk' (n x) (h₂ x))
      (hc.comp (continuous_const.prodMk continuous_id)) c y)
  obtain ⟨l,h,hb,left,right⟩ := decompose b
  let F x y := eu (l x y) • S.f x y
  have hol (p : D × D) : Plot P (fun q ↦ F q.1 q.2) p :=
    (S.global p).smul
      (((LinearMap.toContinuousLinearMap.toLinearMap.comp l).toContinuousLinearMap.analyticAt_bilinear
        p).cexp)
  let F₀ : Seed P := ⟨F,by simp [F], by simp [F], by simp [F], by simp [F], hol 0⟩
  refine ⟨⟨⟨F₀,hol,?_,?_⟩,h,left,right,?_⟩⟩
  · intro x y z
    change F (x+y) z = (Q).h.add (F _ _) (F _ _)
    simp [F,S.hadd,eu_add,(Q).h_add_smul]
  · intro x y z
    change F x (y+z) = (Q).v.add (F _ _) (F _ _)
    simp [F,S.vadd,eu_add,(Q).v_add_smul]
  · intro x y
    change N (F x y) = _
    have : (l x y).re + (h x y).re = -N (S.f x y) := hb x y
    simp [F,Complex.norm_exp]; linarith

namespace Gauge

variable {P} (G : Gauge P)

def h (x y) := eu (G.H x y) • G.f x y

def c (x y) := eu (G.H x y - conj (G.H x y))

@[simp] lemma norm_c (x y) : ‖(G.c x y : ℂ)‖ = 1 := by simp [c,Complex.norm_exp]

@[simp] lemma fst_h (x y) : (Q).fst (G.h x y) = e x := by simp [h]
@[simp] lemma snd_h (x y) : (Q).snd (G.h x y) = e y := by simp [h]
@[simp] lemma norm_h (x y) : N (G.h x y) = 0 := by simp [h,G.norm,Complex.norm_exp]

@[simp] lemma h_zero (y) : G.h 0 y = (Q).h.zero (e y) := by simp [h]
@[simp] lemma zero_h (x) : G.h x 0 = (Q).v.zero (e x) := by simp [h]

lemma h_add (x y z) : G.h (x+y) z = (Q).h.add (G.h x z) (G.h y z) := by
  simp [h,G.hadd,eu_add,(Q).h_add_smul]

lemma add_h (x y z) : G.h x (y+z) = (Q).v.add (G.h x y) (G.h x z) := by
  simp [h,G.vadd,eu_add,(Q).v_add_smul]

lemma h_smul (n : ℕ) (x y) : G.h (n • x) y = (Q).h.mul n (G.h x y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,h_add,ih,Nat.cast_succ,FrameGrid.Side.add_mul,FrameGrid.Side.one_mul]

lemma smul_h (n : ℕ) (x y) : G.h x (n • y) = (Q).v.mul n (G.h x y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,add_h,ih,Nat.cast_succ,FrameGrid.Side.add_mul,FrameGrid.Side.one_mul]

private lemma eq_of_norm {u v : D → (Q).E} (hu : ∀ x, Plot P u x) (hv : ∀ x, Plot P v x)
    (h₁ : ∀ x, (Q).fst (u x) = (Q).fst (v x))
    (h₂ : ∀ x, (Q).snd (u x) = (Q).snd (v x))
    (hn : ∀ x, N (u x) = N (v x)) (h0 : u 0 = v 0) (x) : u x = v x := by
  let r (y) : ℂ := (Q).ratio (u y) (v y)
  have d : Differentiable ℂ r := fun y ↦ ((hu y).ratio (hv y) h₁ h₂).differentiableAt
  have b : Bornology.IsBounded (Set.range r) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨y,rfl⟩
    have : Real.log ‖r y‖ = 0 := by
      unfold r; rw [P.logNorm_ratio _ (h₁ y) (h₂ y), hn, sub_self]
    rcases Real.log_eq_zero.mp this with eq|eq|eq <;> rw [eq] <;> norm_num
  have eq : (Q).ratio (u x) (v x) = 1 :=
    Units.ext ((d.apply_eq_apply_of_bounded b x 0).trans (by simp [r,h0]))
  simpa [eq] using ((Q).ratio_smul (h₁ x) (h₂ x)).symm

lemma right_period (x y) (hy : e y = 0) :
    G.h x y = (Q).v.zero (e x) := by
  let L : D →ₗ[ℂ] ℂ := ⟨⟨fun x ↦ G.H x y, by simp⟩, fun c x ↦ G.left c x y⟩
  refine eq_of_norm (u := fun x ↦ G.h x y) ?_ Plot.vzero
    (by simp) (by simp [hy]) (by simp) (by simp [hy,(Q).zero_eq]) x
  intro x
  exact ((G.global (x,y)).sub (analyticAt_id.prod analyticAt_const)).smul
    (L.toContinuousLinearMap.analyticAt x).cexp

lemma left_period (x y) (hx : e x = 0) :
    G.h x y = G.c x y • (Q).h.zero (e y) := by
  let L : D →ₗ[ℂ] ℂ := ⟨⟨fun y ↦ conj (G.H x y), by simp⟩, fun c y ↦ G.right c x y⟩
  have aux : eu (conj (G.H x y)) • G.f x y = (Q).h.zero (e y) := by
    refine eq_of_norm (u := fun y ↦ eu (conj (G.H x y)) • G.f x y) ?_ Plot.hzero
      (by simp [hx]) (by simp) (by simp [G.norm,Complex.norm_exp]) (by simp [hx,(Q).zero_eq]) y
    intro z
    exact ((G.global (x,z)).sub (analyticAt_const.prod analyticAt_id)).smul
      (L.toContinuousLinearMap.analyticAt z).cexp
  rw [← aux,h,c,← mul_smul,← eu_add,sub_add_cancel]

lemma integral (x y) (hx : e x = 0) (hy : e y = 0) : G.c x y = 1 := by
  apply (Q).smul_injective ((Q).h.zero (e y))
  dsimp only
  rw [← G.left_period _ _ hx,G.right_period _ _ hy,hx,hy,(Q).zero_eq,one_smul]

lemma weil (n : ℕ) (x y) (hx : n • e x = 0) (hy : n • e y = 0) :
    P.weil (algebraMap ℚ ℂ) n (e x) (e y) = G.c (n • x) y := by
  rw [P.weil_eq (G.fst_h x y) (G.snd_h ..) hx hy, ← div_one (G.c _ y)]
  apply (Q).weil_eq
  · rw [← G.h_smul, G.left_period _ _ (by rw [map_nsmul, hx]), snd_h]
  · rw [← G.smul_h, G.right_period _ _ (by rw [map_nsmul, hy]), fst_h, one_smul]

variable (sym : P.IsAdjoint P.flip (𝟙 _) (𝟙 _))

include sym

lemma c_skew_div (x y) (hx : e x = 0) (hy : e y = 0) (n : ℕ) (hn : n ≠ 0) :
    G.c x ((n:ℝ)⁻¹ • y) * G.c y ((n:ℝ)⁻¹ • x) = 1 := by
  have eq (u : D) : n • ((n:ℝ)⁻¹ • u) = u := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by exact_mod_cast hn)]
  have hh u (hu : e u = 0) : n • e ((n:ℝ)⁻¹ • u) = 0 := by rw [← map_nsmul, eq, hu]
  have h := sym.weil (hh _ hx) (hh _ hy)
  simp only [GS.id_app] at h
  rw [P.weil_flip (hh _ hy) (hh _ hx), G.weil n _ _ (hh _ hy) (hh _ hx),
    G.weil n _ _ (hh _ hx) (hh _ hy), eq, eq] at h
  rw [← h, inv_mul_cancel]

lemma im_skew_period (x y) (hx : e x = 0) (hy : e y = 0) :
    (G.H x y).im + (G.H y x).im = 0 := by
  let f (r : ℝ) := G.H x (r • y) - conj (G.H x (r • y)) +
    (G.H y (r • x) - conj (G.H y (r • x)))
  have hc : Continuous f := by simp only [f,map_smul]; fun_prop
  have ht : Tendsto (fun n : ℕ ↦ (f (n:ℝ)⁻¹).im) atTop (𝓝 0) := by
    simpa [f,Function.comp_def] using ((Complex.continuous_im.comp hc).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos))).exists
  have hz : f (n:ℝ)⁻¹ = 0 := by
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi h₁ h₂.le
      (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos.le
    rw [Complex.exp_zero]
    unfold f
    rw [Complex.exp_add]
    exact congrArg Units.val (G.c_skew_div sym x y hx hy n hn.ne')
  replace hz := congrArg Complex.im hz
  simp [f] at hz
  apply (mul_eq_zero.mp (show (n:ℝ)⁻¹ * _ = 0 from ?_)).resolve_left (by positivity)
  linarith

lemma im_skew (x y) : (G.H x y).im + (G.H y x).im = 0 := by
  have h (x : D) : x ∈ Submodule.span ℝ (A.betti : Set D) := by
    rw [IsZLattice.span_top]
    trivial
  induction h x,h y using Submodule.span_induction₂ with
  | mem_mem x y hx hy => exact G.im_skew_period sym x y hx hy
  | zero_left | zero_right => simp
  | add_left | add_right => simp; linarith
  | smul_left r x y _ _ ih | smul_right r x y _ _ ih => simp [← mul_add,ih]

lemma herm (x y) : conj (G.H x y) = G.H y x := by
  have h := G.im_skew sym (I • x) y
  rw [← neg_neg (G.H y _).im, ← Complex.conj_im, G.left,G.right] at h
  simp at h
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith [G.im_skew sym x y]

lemma c_swap (x y) : G.c x y = (G.c y x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, c,c,← eu_add,G.herm sym,G.herm sym,sub_add_sub_cancel,sub_self,eu_zero]

lemma c_self (x) : G.c x x = 1 := by simp [c,G.herm sym]

lemma H_self (x) : ((G.H x x).re : ℂ) = G.H x x := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; linarith [G.im_skew sym x x]

omit sym

lemma right' (z : ℂ) (x y) : G.H x (z • y) = conj z * G.H x y := by
  rw [← starRingEnd_self_apply (G.H _ _), G.right, map_mul,starRingEnd_self_apply]

lemma c_smul (n : ℕ) (x y) :
    G.c (n • x) y = G.c x (n • y) := by simp [c]

lemma c_smul_right (n : ℕ) (x y) :
    G.c x (n • y) = G.c x y ^ n := by
  apply Units.ext
  simp [c, ← Complex.exp_nat_mul,mul_sub]

lemma h_diag (x y) (hy : e y = 0) :
    G.h (x+y) (x+y) = G.c y x • G.h x x := by
  rw [G.add_h,G.right_period _ _ hy,(Q).v.add_zero_of (by simp),
    G.h_add,G.left_period _ _ hy,← (Q).smul_h_right _ (by simp)]
  rw [(Q).h.add_zero_of (by simp)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Gauge
