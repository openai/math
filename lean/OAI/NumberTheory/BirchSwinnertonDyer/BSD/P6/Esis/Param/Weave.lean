module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Swan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.SkeinMap

/-!
# Marked parametrizations

For a square style: compose usual degeneracy with deck pre-action.
For plus: quotient-type degeneracy (denominator `R`) after a shear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Spray
open scoped Common.Analytic
open UpperHalfPlane

def shear (k : ℤ) : Mob :=
  ⟨!![1, k;0, 1], by simp [det_fin_two]⟩

def Style.move : Style → Mob
  | square γ => γ
  | @plus _ _ a => shear a.val

namespace Pin

variable {E : EC ℚ} {D : ℕ} [NeZero D]
variable (c : Pin E) (t : Style) (b : Band E.conductor t.level D)

private theorem annual :
    Garden.Covariant E.space here (c.map b here) := by
  exact c.covariant b here

def swan : SwanD D E where
  run M := c.run b (tagger D t.move * M)
  smooth _ _ hz := by
    have := FiniteDimensional.complete ℂ (E.LieOver ℂ)
    exact (c.analytic_run b _ hz).contDiffAt.restrict_scalars ℝ
  cov := by
    have h := annual c t b
    let m := GF.red D t.move
    obtain ⟨a, mer⟩ := h.mer
    refine ⟨fun M _ => h.cont _, a, fun x => ?_⟩
    obtain ⟨f, w, hf⟩ := mer x
    exact ⟨fun M => f (tagger D t.move * M), w.left m, fun M => hf _⟩
  cusp M := by
    generalize tagger D t.move * M = M'
    change Tendsto (c.map b here M') _ _
    have high : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
      tendsto_comap.eventually (eventually_gt_atTop _)
    have eq : ∀ᶠ z in comap Complex.im atTop, (ofComplex z : ℂ) = z :=
      high.mono fun z hz => by rw [ofComplex_apply_of_im_pos hz]
    have t : Tendsto ofComplex (comap Complex.im atTop) (cuspFilter ∞) := by
      rw [cuspFilter_infty, atImInfty, tendsto_comap_iff]
      exact tendsto_comap.congr' (eq.mono fun z hz => congrArg Complex.im hz.symm)
    exact ((c.map_cusp b here M' ∞).comp t).congr'
      (eq.mono fun z hz => congrArg (c.map b here M') hz)

def image (M : Label D) (z : ℂ) : E.pt here :=
  E.expB here ((c.swan t b).run M z)

theorem image_red {D'} [NeZero D'] (p : D ∣ D') (M : Label D') (z : ℂ) (hz : 0 < z.im) :
    c.image t (b.up p) M z = c.image t b (redLabel p M) z := by
  obtain ⟨γ, h⟩ := b.exists_aligned (tagger D t.move * redLabel p M)
  have h' : (b.up p).Align (tagger D' t.move * M) γ :=
    b.up_align p _ (by rw [map_mul, tagger, MonoidHom.comp_apply, redLabel_incl_red]; exact h)
  exact (c.map_align _ _ h' ⟨z, hz⟩).trans (c.map_align _ _ h ⟨z, hz⟩).symm

theorem image_scale (M M' : Label D) (u : ZMod D) (eq : M'.val = u • M.val)
    (z : ℂ) (hz : 0 < z.im) :
    c.image t b M' z = c.image t b M z := by
  obtain ⟨γ, h⟩ := b.exists_aligned (tagger D t.move * M)
  have h' : b.Align (tagger D t.move * M') γ := by
    have eq' : (tagger D t.move * M' * tagger D γ⁻¹).val =
        u • (tagger D t.move * M * tagger D γ⁻¹).val := by simp [eq]
    constructor
    · rw [eq', Matrix.smul_apply, smul_eq_mul, map_mul, h.top, mul_zero]
    · rw [eq', Matrix.smul_apply, smul_eq_mul, map_mul, h.bottom, mul_zero]
  exact (c.map_align _ _ h' ⟨z, hz⟩).trans (c.map_align _ _ h ⟨z, hz⟩).symm

end Pin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
