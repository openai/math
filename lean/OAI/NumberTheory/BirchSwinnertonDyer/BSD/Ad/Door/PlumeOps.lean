module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Plume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VaneODE.ODE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeProof.Ops

/-!
# Arithmetic Gevrey toolkit (API)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open PowerSeries Filter Topology
local notation "Ω" => AlgebraicClosure ℚ

/-- D-finite algebraic-coefficient series are vaned. -/
lemma Vaned.of_ode (P : Ω⟦X⟧) {n : ℕ} (c : Fin n → Fin n → Ω)
    (hc : c ≠ 0)
    (eqn : (∑ j, ∑ k, c j k • X ^ j.val * (derivative (R := Ω))^[k] P) = 0) :
    Vaned P := by
  exact VaneODE.of_ode P c hc eqn

namespace Plume

variable {f g : ℂ → ℂ}

lemma id : Plume (fun z => z) := by
  exact PlumeProof.id
lemma const (a : Ω) : Plume (fun _ => qbarComplex a) := by
  exact PlumeProof.const a

lemma add (hf : Plume f) (hg : Plume g) : Plume (f+g) := by
  exact PlumeProof.add hf hg
lemma mul (hf : Plume f) (hg : Plume g) : Plume (f*g) := by
  exact PlumeProof.mul hf hg
lemma inv (hf : Plume f) (h0 : f 0 ≠ 0) : Plume f⁻¹ := by
  exact PlumeProof.inv hf h0
lemma dslope (hf : Plume f) : Plume (_root_.dslope f 0) := by
  exact PlumeProof.slope hf
lemma deriv (hf : Plume f) : Plume (_root_.deriv f) := by
  exact PlumeProof.diff hf
lemma comp (hf : Plume f) (hg : Plume g) (h0 : g 0 = 0) : Plume (f ∘ g) := by
  exact PlumeProof.comp hf hg h0

lemma implicit {ι : Type*} [Fintype ι] {u v : ι → ℂ → ℂ}
    (hu : ∀ i, Plume (u i)) (hv : ∀ i, Plume (v i))
    (h0 : (∑ i, u i 0 * v i 0) = 0)
    (hd : (∑ i, _root_.deriv (u i) 0 * v i 0) ≠ 0) :
    ∃ f, Plume f ∧ f 0 = 0 ∧
      (∑ i, _root_.deriv (u i) 0 * v i 0) * _root_.deriv f 0 +
        (∑ i, u i 0 * _root_.deriv (v i) 0) = 0 ∧
      ∀ᶠ z in 𝓝 0, (∑ i, u i (f z) * v i z) = 0 := by
  exact PlumeProof.implicit hu hv h0 hd

lemma zero : Plume 0 := by
  simpa using! const 0

lemma one : Plume 1 := by
  simpa using! const 1

lemma neg (hf : Plume f) : Plume (-f) := by
  have : Plume (-1) := by simpa using! const (-1)
  simpa using this.mul hf

lemma sub (hf : Plume f) (hg : Plume g) : Plume (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma div (hf : Plume f) (hg : Plume g) (h0 : g 0 ≠ 0) : Plume (f/g) := by
  rw [div_eq_mul_inv]; exact hf.mul (hg.inv h0)

lemma pow (hf : Plume f) (n : ℕ) : Plume (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma of_mul_id (hf : AnalyticAt ℂ f 0) (h : Plume (fun z => z * f z)) : Plume f := by
  refine h.dslope.congr ?_
  refine .of_forall fun z => ?_
  by_cases hz : z = 0
  · rw [hz, dslope_same, deriv_fun_mul (show DifferentiableAt ℂ (fun z => z) (0:ℂ) by fun_prop) hf.differentiableAt]
    simp
  · have h' := sub_smul_dslope (fun z => z * f z) 0 z
    exact mul_left_cancel₀ hz (by simpa using h')

lemma fun_const_mul (hf : Plume f) (a : Ω) : Plume (fun z => qbarComplex a * f z) :=
  (const a).mul hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, Plume (f i)) :
    Plume (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero hf

lemma fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, Plume (f i)) :
    Plume (fun z => ∑ i ∈ s, f i z) := by
  simpa only [← Finset.sum_apply] using! sum hf

end Plume

def Quill.id : Quill := ⟨fun z => z, Plume.id, rfl, by simp⟩
lemma Quill.plume_unit (w : Quill) : Plume w.unit := w.plume.dslope

@[simp] lemma Quill.id_f (z : ℂ) : id.f z = z := rfl

@[simp] lemma Quill.id_loc (z : ℂ) : id.loc z = z := by
  have h := id.mul_unit (qexp z)
  rw [id_f, mul_eq_left₀ (qexp_ne z)] at h
  simp [loc, bend, h, qlog, Function.Periodic.invQParam]

lemma Quill.implicit {ι : Type*} [Fintype ι] {u v : ι → ℂ → ℂ}
    (hu : ∀ i, Plume (u i)) (hv : ∀ i, Plume (v i))
    (h0 : (∑ i, u i 0 * v i 0) = 0)
    (hd : (∑ i, _root_.deriv (u i) 0 * v i 0) ≠ 0)
    (hd' : (∑ i, _root_.deriv (u i) 0 * v i 0) +
      (∑ i, u i 0 * _root_.deriv (v i) 0) = 0) :
    ∃ w : Quill, ∀ᶠ z in 𝓝 0, (∑ i, u i (w.f z) * v i z) = 0 := by
  obtain ⟨f,hf,f0,fd,he⟩ := Plume.implicit hu hv h0 hd
  have h1 : _root_.deriv f 0 = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one]; exact add_right_cancel (fd.trans hd'.symm)
  exact ⟨⟨f,hf,f0,h1⟩, he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
