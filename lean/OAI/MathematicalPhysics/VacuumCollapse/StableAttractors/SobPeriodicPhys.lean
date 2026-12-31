module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Fourier transform of real fields

The bridge between **physical** and **Fourier** pictures:
real continuous periodic fields in Sobolev spaces (`Torus.Fld`) vs complex
sequences in weighted ℓ² (the `tor` scale). `Torus.fcrCLM`, `Torus.synrCLM`
package analysis and synthesis as bounded operators. Above the embedding
threshold `d/2 < s`, get back

* on fields, the field itself (`Torus.Has.synr_fcr`);
* on sequences, projection to real data (`Torus.fcr_synr`; here absolute
  summability suffices). “Real” means invariant under `bar` — conjugate
  and flip frequency.

Also for real tuples (`fcrPiCLM`, `synrPiCLM`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive
namespace HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E} {s : ℝ}

/-- Real part (projection to the `bar`-fixed vectors of the ambient scale). -/
@[expose] def re (S : HScale E) (x : E) : E := (2⁻¹ : ℂ) • (x + S.bar x)

theorem re_of_bar {x : E} (h : S.bar x = x) : S.re x = x := by
  rw [re, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem bar_re (S : HScale E) (x : E) : S.bar (S.re x) = S.re x := by
  rw [re, bar_smul, bar_add, bar_bar, map_inv₀, map_ofNat, add_comm]

theorem Bd.re {r : ℝ} {x : E} (h : S.Bd s x r) : S.Bd s (S.re x) r := by
  simpa [HScale.re, ← two_mul, ← mul_assoc] using (h.add h.bar).smul 2⁻¹

theorem Has.re {x : E} (h : S.Has s x) : S.Has s (S.re x) := h.bd.re.has

/-- Bundled `re` on a level space. Same projection as `Reality.reEnd` for
`S.reality s`, but the half here is a complex scalar, matching `S.re` definitionally. -/
@[expose] def reCLM (S : HScale E) (s : ℝ) : S.Space s →L[ℝ] S.Space s :=
  let c := (S.reality s).conj
  (2⁻¹ : ℂ) • (1 + c.toAddMonoidHom.toRealLinearMap c.continuous)

@[simp] theorem val_reCLM (x : S.Space s) : (S.reCLM s x).val = S.re x.val := rfl

variable {ι : Type} [Fintype ι]

/-- Evaluate a tuple in a scale. -/
@[expose] def piEval (S : HScale E) (s : ℝ) (i : ι) :
    (S.pi ι).Space s →L[ℂ] S.Space s :=
  LinearMap.mkContinuous {
    toFun x := ⟨_, x.property.eval i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun x => by rw [one_mul]; exact (x.property.bd.eval i).norm_le)

@[simp] theorem val_piEval (x : (S.pi ι).Space s) (i : ι) :
    (S.piEval s i x).val = x.val i := rfl

/-- Pack a tuple of elements into an element of the tuple scale. -/
@[expose] def piMk (S : HScale E) (s : ℝ) :
    (ι → S.Space s) →L[ℂ] (S.pi ι).Space s :=
  LinearMap.mkContinuous {
    toFun x := ⟨_, pi_has_finite.mpr fun i => (x i).property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } (Real.sqrt (Fintype.card ι)) (fun x => by
    have h (i : ι) : S.Bd s (x i).val ‖x‖ := (x i).property.bd.mono (norm_le_pi_norm x i)
    refine (bd_pi_finite h).norm_le.trans ?_
    simp [Real.sqrt_mul, Real.sqrt_sq])

@[simp] theorem val_piMk (x : ι → S.Space s) :
    (S.piMk s x).val = fun i => (x i).val := rfl

end HScale

namespace Torus

variable {d : ℕ} {s : ℝ}

theorem Has.synr_fcr {u : X d → ℝ} (hu : Has s u) (hs : d/2 < s) :
    synr (Torus.fcr u) = u := by
  have hc := Complex.continuous_ofReal.comp hu.cont
  have hf := syn_fc (fun x k => congrArg Complex.ofReal (hu.per x k)) hc
    (hu.fcr.tor_summable hs)
  exact funext fun x => congrArg Complex.re (congrFun hf x)

open scoped ComplexConjugate

theorem fcr_synr {u : D d} (hu : Summable u) : fcr (synr u) = (tor d).re u := by
  have he (x) : (synr u x : ℂ) = 2⁻¹ * (syn u x + conj (syn u x)) := by
    rw [synr, Complex.re_eq_add_conj, div_eq_inv_mul]
  have h := continuous_syn hu
  have hc : Continuous (fun x => conj (syn u x)) := h.star
  simp_rw [fcr, he]
  rw [fc_const_mul, fc_add (integrable_μ h) (integrable_μ hc), fc_conj, fc_syn hu]
  rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.synr {u : D d} {r : ℝ} (hu : (tor d).Bd s u r) (hs : d/2 < s) :
    Bd s (synr u) r := by
  have h := hu.has.tor_summable hs
  apply HScale.Bd.torus_real _ (fun x k => congrArg Complex.re (per_syn u x k))
    (Complex.continuous_re.comp (continuous_syn h))
  change (tor d).Bd s (fcr (Torus.synr u)) _
  rw [fcr_synr h]
  exact hu.re

/-- Fourier analysis. -/
@[expose] def fcrCLM : Fld d s ℝ →L[ℝ] (tor d).Space s :=
  LinearMap.mkContinuous {
    toFun u := ⟨_, u.has.fcr⟩
    map_add' u v := HScale.Space.ext (fcr_add_cont u.has.cont v.has.cont)
    map_smul' r u := HScale.Space.ext (fcr_smul_real r _)
  } 1 (fun u => by rw [one_mul]; exact u.bd.fcr.norm_le)

@[simp] theorem val_fcrCLM (u : Fld d s ℝ) : (fcrCLM u).val = fcr u := rfl

theorem synr_add_high {u v : D d} (hu : (tor d).Has s u) (hv : (tor d).Has s v)
    (hs : d/2 < s) : synr (u + v) = synr u + synr v :=
  funext fun x => congrArg Complex.re (congrFun (syn_add (hu.tor_summable hs)
    (hv.tor_summable hs)) x)

theorem synr_smul_real (r : ℝ) (u : D d) : synr (r • u) = r • synr u := by
  ext x; simp [synr, syn_smul, Complex.real_smul]

/-- Fourier synthesis (real part). -/
@[expose] def synrCLM (hs : d/2 < s) : (tor d).Space s →L[ℝ] Fld d s ℝ :=
  LinearMap.mkContinuous {
    toFun u := ⟨_, (u.property.bd.synr hs).has⟩
    map_add' u v := Fld.val_injective (synr_add_high u.property v.property hs)
    map_smul' r u := Fld.val_injective (synr_smul_real r _)
  } 1 (fun u => by rw [one_mul]; exact (u.property.bd.synr hs).le)

@[simp] theorem val_synrCLM (hs : d/2 < s) (u : (tor d).Space s) :
    (synrCLM hs u).val = synr u.val := rfl

variable {ι : Type}

/-- Componentwise `fcr`. -/
@[expose] def fcrPi (u : X d → ι → ℝ) (i : ι) : D d :=
  fcr fun x => u x i

/-- Componentwise `synr`. -/
@[expose] def synrPi (u : ι → D d) (x : X d) (i : ι) : ℝ :=
  synr (u i) x

variable [Fintype ι]

@[expose] def fcrPiCLM : Fld d s (ι → ℝ) →L[ℝ] ((tor d).pi ι).Space s :=
  ((tor d).piMk s).restrictScalars ℝ ∘L
    .pi (fun i => fcrCLM ∘L Fld.map (.proj i))

@[simp] theorem val_fcrPiCLM (u : Fld d s (ι → ℝ)) : (fcrPiCLM u).val = fcrPi u := rfl

@[expose] def synrPiCLM (hs : d/2 < s) : ((tor d).pi ι).Space s →L[ℝ] Fld d s (ι → ℝ) :=
  Fld.pi ∘L .pi (fun i => synrCLM hs ∘L ((tor d).piEval s i).restrictScalars ℝ)

@[simp] theorem val_synrPiCLM (hs : d/2 < s) (u : ((tor d).pi ι).Space s) :
    (synrPiCLM hs u).val = synrPi u.val := rfl

theorem bar_fcrPi (u : X d → ι → ℝ) : ((tor d).pi ι).bar (fcrPi u) = fcrPi u :=
  funext fun _ => conjD_fcr _

theorem Has.synrPi_fcrPi {u : X d → ι → ℝ} (hu : Has s u) (hs : d/2 < s) :
    synrPi (fcrPi u) = u :=
  funext fun x => funext fun i => congrFun ((hu.clm (.proj i)).synr_fcr hs) x

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Has.fcrPi_synrPi {u : ι → D d}
    (hu : ((tor d).pi ι).Has s u) (hs : d/2 < s) :
    fcrPi (synrPi u) = ((tor d).pi ι).re u :=
  funext fun i => fcr_synr ((hu.eval i).tor_summable hs)

theorem Has.fcrPi {u : X d → ι → ℝ} (hu : Has s u) :
    ((tor d).pi ι).Has s (Torus.fcrPi u) :=
  (fcrPiCLM ⟨u, hu⟩).property

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Has.synrPi {u : ι → D d} (hu : ((tor d).pi ι).Has s u)
    (hs : d/2 < s) : Has s (synrPi u) :=
  (synrPiCLM hs ⟨u, hu⟩).has

end Torus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
