module

public import OAI.AlgebraicGeometry.Langlands.Betti.Pull
public import OAI.AlgebraicGeometry.Langlands.Betti.Smooth

/-!
Smooth functions as zero-forms.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {f g : X → ℂ} {n : ℕ}

namespace Raw

def c {X : Type} (f : X → ℂ) : Raw X :=
  fun _ p z => f (p z) • 1

lemma regular_c {x} (hf : PSmoothAt f x) : Regular (c f) x where
  cd n _ _ e hp := (hf e hp).smul (contDiffAt_const (c := (1 : Blade n)))
  rule _ _ _ _ _ _ _ _ _ hq := by
    rw [c, c, hq.self_of_nhds, map_smul, map_one]
    rfl

end Raw

namespace Form

/-- A smooth function as a degree zero form. -/
def c (hf : PSmooth f) : Form X :=
  ⟨Raw.c f, fun x => Raw.regular_c (hf x), fun _ _ _ _ => rfl⟩

@[simp] lemma ev_c (hf : PSmooth f) (p : V n → X) (z) :
    (c hf).ev p z = f (p z) • 1 := rfl

lemma c_const (r : ℂ) :
    c (psmooth_const (X := X) r) = algebraMap ℂ (Form X) r := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

lemma c_congr (hf : PSmooth f) (hg : PSmooth g) (e : f = g) :
    c hf = c hg := by subst g; rfl

lemma pull_c (hf : PSmooth f) {φ : Y → X} (hφ : Holo φ) :
    pull hφ (c hf) = c (hf.comp hφ) :=
  ext fun _ _ _ hp => ev_pull hφ (c hf) hp

lemma c_add (hf : PSmooth f) (hg : PSmooth g) :
    c (hf.add hg) = c hf + c hg :=
  ext fun _ _ _ _ => by simp [add_smul]

lemma c_sub (hf : PSmooth f) (hg : PSmooth g) :
    c (hf.sub hg) = c hf - c hg :=
  ext fun _ _ _ _ => by simp [sub_smul]

lemma c_mul (hf : PSmooth f) (hg : PSmooth g) :
    c (hf.mul hg) = c hf * c hg :=
  ext fun _ _ _ _ => by
    rw [ev_c, ev_mul, ev_c, ev_c, smul_mul_assoc, one_mul, smul_smul]

lemma cc_c (hf : PSmooth f) (hg : PSmooth g) (h : ∀ x, conj (f x) = g x) :
    cc (c hf) = c hg :=
  ext fun _ _ _ _ => by simp [Blade.cc_smul, h]

lemma ev_c_mul (hf : PSmooth f) (a : Form X) (p : V n → X) (z) :
    (c hf * a).ev p z = f (p z) • a.ev p z := by simp

lemma c_comm (hf : PSmooth f) (a : Form X) :
    c hf * a = a * c hf :=
  ext fun _ _ _ _ => by simp

lemma c_mem_grade (hf : PSmooth f) : c hf ∈ grade X 0 := by
  change c hf ∈ band X _
  rw [mem_band']
  intro w hw
  exact ext fun _ _ _ _ => by
    rw [ev_paint, ev_c, map_smul, Blade.paint_one, hw rfl, zero_smul, smul_zero, ev_zero]

lemma one_mem_grade : (1 : Form X) ∈ grade X 0 := by
  have h := c_mem_grade (psmooth_const (X := X) (1 : ℂ))
  rwa [c_const, map_one] at h

variable {p : V n → X} {z : V n}

private lemma δ_ev_c (t : Cot n →ₗ[ℂ] Cot n) (hf : PSmooth f) (hp : Plot p z) :
    Blade.δ t ((c hf).ev p) z = Blade.cov (t (fderiv ℝ (f ∘ p) z)) :=
  (Blade.δ_smul_const _ (hf.plot hp) 1).trans (mul_one _)

lemma ev_d_c (hf : PSmooth f) (hp : Plot p z) :
    (d (c hf)).ev p z = Blade.cov (fderiv ℝ (f ∘ p) z) :=
  (ev_d _ hp).trans (δ_ev_c _ hf hp)

lemma ev_dp_c (hf : PSmooth f) (hp : Plot p z) :
    (dp (c hf)).ev p z = Blade.cov (Cot.hol (fderiv ℝ (f ∘ p) z)) :=
  (ev_dp _ hp).trans (δ_ev_c _ hf hp)

lemma ev_dq_c (hf : PSmooth f) (hp : Plot p z) :
    (dq (c hf)).ev p z = Blade.cov (Cot.anti (fderiv ℝ (f ∘ p) z)) :=
  (ev_dq _ hp).trans (δ_ev_c _ hf hp)

lemma holo_dq (hf : Holo f) :
    dq (c hf.psmooth) = 0 :=
  ext fun _ _ _ hp => by
    rw [ev_dq_c _ hp,
      (hf.plot hp).analyticAtC.differentiableAt.fderiv_restrictScalars ℝ,
      Cot.anti_complex, map_zero, ev_zero]

lemma holo_d (hf : Holo f) :
    d (c hf.psmooth) = dp (c hf.psmooth) := by
  rw [d_split, holo_dq hf, add_zero]

lemma holo_fil (hf : Holo f) :
    d (c hf.psmooth) ∈ fil X 1 := by
  rw [holo_d hf]
  exact dp_mem_band (mem_fil_zero _) (by intros; omega)

lemma d_c_mul (hf : PSmooth f) (a : Form X) :
    d (c hf * a) = d (c hf) * a + c hf * d a := by
  rw [d_mul_grade (c_mem_grade hf), pow_zero, one_smul]

/-- An algebra of scalar functions maps into forms. -/
def scalarMap {R : Type*} [Ring R] [Algebra ℂ R] (φ : X → R →ₐ[ℂ] ℂ)
    (h : ∀ r, PSmooth (fun x => φ x r)) : R →ₐ[ℂ] Form X where
  toFun r := c (h r)
  map_one' := ext fun _ _ _ _ => by simp
  map_zero' := ext fun _ _ _ _ => by simp
  map_mul' r s := (c_congr _ _ (funext fun x => map_mul (φ x) r s)).trans
    (c_mul (h r) (h s))
  map_add' r s := (c_congr _ _ (funext fun x => map_add (φ x) r s)).trans
    (c_add (h r) (h s))
  commutes' r := ext fun _ _ _ _ => by simp [Algebra.algebraMap_eq_smul_one]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
