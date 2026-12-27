module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Curtains.Curtains
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Tick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine.Dimming
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Quantized reading slack

Choose integer approximations to the moving tests and the reading functionals.
Their read/kill equations now have **integral** slacks, with a whole mesh
of savings at the two normalizations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape

open Hol Y P5.Lie Curtains Spine Swatch

def co (l : letter.obj.ι) : ℂ →ₗ[ℝ] ℝ :=
  (LinearMap.proj l).comp period.symm.toLinearMap

variable {V M T : Log.Shape} {σ : Bool} {K : ℕ}

section
variable {L : Bridge} {n : ℕ} {c : L.Cloud (t n) σ}
  (q : Sec (View V M T c))

def clickA (f : T) (u : M) (l : letter.obj.ι) : Cards (L.I σ) ℤ :=
  fun i => q.map (fun x => tick n l (x.fA i f u))

def clickB (f : T) (u : M) (l : letter.obj.ι) : Cards L.J ℤ :=
  fun j => q.map (fun x => tick n l (x.fB j f u))

def probe (f : T) : Cards L.J ℤ :=
  fun j => q.map (fun x => round ((mesh n : ℝ) * x.read j f))

def slackA (f : T) (l : letter.obj.ι) : Cards (L.E σ) ℤ :=
  ∑ u, (clickA q f u l ∘ fun i => i.val) * start q u

def slackB (r : V → ℂ) (u : M) (l : letter.obj.ι) : Cards L.J ℤ :=
  (∑ v, quant n (co l (r v)) • stop q v u) -
    ∑ f, probe q f * clickB q f u l

def Size : Prop :=
  ∀ f u l j γ, |(clickB q f u l j γ : ℝ)| ≤ mesh n

private lemma ci (l) (z : ℂ) (a : ℤ) :
    co l (z * (a : ℂ)) = co l z * (a : ℝ) := by
  simpa [zsmul_eq_mul,mul_comm] using map_zsmul (co l) a z

private lemma cr (l) (z : ℂ) (a : ℝ) :
    co l ((a : ℂ) * z) = a * co l z :=
  (co l).map_smul a z

open Real

private lemma perturb {α : Type} [Fintype α] {a b : α → ℝ} {C : ℝ}
    (h : ∀ i, |a i - b i| ≤ C) :
    |(∑ i, a i) - (∑ i, b i)| ≤ Fintype.card α * C := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans (by simp))

private lemma perturb_snd {C : ℝ} {a b c d : ℝ}
    (h : |a-b| ≤ 1/2) (h' : |c-d| ≤ 1/2) (ha : |a| ≤ C) (hd : |d| ≤ C) :
    |a*c - b*d| ≤ C := by
  refine (abs_sub_le _ (a*d) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  exact (add_le_add
    (mul_le_mul ha h' (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul h hd (abs_nonneg _) (by norm_num))).trans (by linarith)

private lemma perturb_fst {C : ℝ} {a b c : ℝ}
    (h : |a-b| ≤ 1/2) (hc : |c| ≤ C) :
    |b*c - a*c| ≤ C := by
  rw [abs_sub_comm, ← sub_mul, abs_mul]
  exact (mul_le_mul (h.trans (show (1:ℝ)/2 ≤ 1 by norm_num)) hc
    (abs_nonneg _) zero_le_one).trans (one_mul _).le

variable {r : V → ℂ} (h : Fine q K r)
include h

private lemma slackA_bound (f l i γ) :
    |(slackA q f l i γ : ℝ)| ≤ Fintype.card M * exp (shortScale (t n)) := by
  obtain ⟨_,_,h⟩ := h γ
  have kill : ∑ u, ((mesh n : ℝ) * co l ((q γ).fA i.val f u)) * (start q u i γ : ℝ) = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum]
    refine (mul_eq_zero_of_right _ ?_)
    simpa only [Matrix.mulVec,dotProduct,map_sum,ci,Pi.zero_apply,map_zero] using!
      congrArg (co l) (congrFun (h.kill i) f)
  simp only [slackA,Finset.sum_apply,LC.sum_apply,Pi.mul_apply,Function.comp_apply,
    LocallyConstant.mul_apply,Int.cast_sum,Int.cast_mul]
  rw [← sub_zero (∑ _, _), ← kill]
  exact perturb (fun u => perturb_fst (tick_error ..) (h.short_init i u))

private lemma file_bound (j γ f) :
    |(mesh n : ℝ) * (q γ).read j f| ≤ exp (shortScale (t n)) * mesh n := by
  obtain ⟨_,_,h⟩ := h γ
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.short_read j f) (Nat.cast_nonneg _)

private lemma probe_bound (f j γ) :
    |(probe q f j γ : ℝ)| ≤ 2 * (exp (shortScale (t n)) * mesh n) := by
  have e : |(mesh n : ℝ) * (q γ).read j f - (probe q f j γ : ℝ)| ≤ 1/2 :=
    abs_sub_round _
  have e' := file_bound q h j γ f
  have one : 1 ≤ exp (shortScale (t n)) * mesh n :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (shortScale_nonneg _)) (one_le_mesh _)
  rw [abs_le] at e e' ⊢; constructor <;> linarith

private lemma slackB_bound (hs : Size q) (u l j γ) :
    |(slackB q r u l j γ : ℝ)| ≤
      ((Fintype.card V : ℝ) + Fintype.card T) * (exp (shortScale (t n)) * mesh n) := by
  obtain ⟨_,_,good⟩ := h γ
  have read : ∑ v, co l (r v) * (stop q v u j γ : ℝ) =
      ∑ f, (q γ).read j f * co l ((q γ).fB j f u) := by
    simpa only [Matrix.vecMul,dotProduct,Matrix.map_apply,map_sum,ci,cr] using!
      congrArg (co l) (congrFun (good.read j) u)
  simp only [slackB,Pi.sub_apply,Finset.sum_apply,LocallyConstant.sub_apply,LC.sum_apply,
    Pi.mul_apply,Pi.smul_apply,LocallyConstant.mul_apply,LocallyConstant.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_sub,Int.cast_sum,Int.cast_mul]
  rw [add_mul]
  refine (abs_sub_le _ (scale n * ∑ v, co l (r v) * (stop q v u j γ : ℝ)) _).trans
    (add_le_add ?_ ?_)
  · simp only [Finset.mul_sum,← mul_assoc (scale n)]
    exact perturb (fun v => perturb_fst (abs_sub_round _)
      ((good.short_final j v u).trans (le_mul_of_one_le_right (exp_pos _).le (one_le_mesh _))))
  · rw [read,Finset.mul_sum]
    refine perturb (fun f => ?_)
    rw [scale,pow_two,mul_mul_mul_comm]
    exact perturb_snd (abs_sub_round _) (tick_error ..)
      (file_bound q h j γ f) ((hs f u l j γ).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (shortScale_nonneg _))))

end

variable {I : Type*} {n : I → ℕ} {L : I → Bridge} {c : ∀ i, (L i).Cloud (t (n i)) σ}
  {q : ∀ i, Sec (View V M T (c i))} {r : V → ℂ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

private lemma cap {A : I → Type*} {a : ℕ} {x : ∀ i, Cards (A i) ℤ} (C : ℝ)
    (h : ∀ i j γ, |(x i j γ : ℝ)| ≤
      C * (exp (shortScale (t (n i))) * (mesh (n i) : ℝ)^a)) :
    Capped n a x := by
  refine ⟨_, ((Poly.const _ C).add
    (moderate_t.ell.trans ((poly_log.pow 5).comp t))).comp n, fun i j γ => ?_⟩
  rw [exp_add,mul_assoc]
  exact (h i j γ).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (by positivity))

variable (h : ∀ i, Fine (q i) K r)
include h

lemma cap_probe (f) : Capped n 1 (fun i => probe (q i) f) :=
  cap 2 fun i _ _ => by rw [pow_one]; exact probe_bound _ (h i) ..

lemma cap_A (f l) : Capped n 0 (fun i => slackA (q i) f l) :=
  cap (Fintype.card M) fun i _ _ => by rw [pow_zero,mul_one]; exact slackA_bound _ (h i) ..

lemma cap_B (hs : ∀ i, Size (q i)) (u l) :
    Capped n 1 (fun i => slackB (q i) r u l) :=
  cap (Fintype.card V + Fintype.card T) fun i _ _ => by
    rw [pow_one]; exact slackB_bound _ (h i) (hs i) ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape
