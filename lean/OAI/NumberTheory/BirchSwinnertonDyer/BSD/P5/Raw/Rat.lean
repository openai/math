module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Clock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Journey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Small

/-!
# The central minor, Frobenius limit and travel to zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
open Common P6.Higher Module Filter TensorProduct
open Weight (Fr)
open scoped Topology _root_.Matrix

open BSDSpec.Raw

/-- Travel along powers of a fixed element, evaluating at the
limit. This respects vanishing on germs, since multiples of some
positive integer already put us in the range of any local test. -/
def drift (g : GalAbs ℚ) : Journey where
  gate f z := Tendsto (fun n : ℕ => f (g ^ n)) atTop (𝓝 z)
  constant _ := tendsto_const_nhds
  add := Tendsto.add
  mul := Tendsto.mul
  vanish {f z} h hf := by
    obtain ⟨d, hd, e⟩ := small_powers hf g
    have a : Tendsto (d * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)) tendsto_id
    apply tendsto_nhds_unique (h.comp a)
    exact tendsto_const_nhds.congr (fun n => (e n).symm)

/-- Moves to zero, for all sufficiently good Frobenius elements. -/
def Drowns (z : ℂ) : Prop := ∀ᶠ fr in Fr.filter, (drift fr.g).Travel z 0

theorem Drowns.transcendental {z : ℂ} (h : Drowns z) (hne : z ≠ 0) :
    Transcendental ℚ z := by
  obtain ⟨fr, hz⟩ := h.exists
  exact fun ha => hne (hz.unique (.alg (Plate.mem_alg.mpr ha))).symm

open MvPolynomial in
theorem drowns_relation {I : Type} (z : I → ℂ) (h : ∀ i, Drowns (z i))
    (p : MvPolynomial I (algebraicClosure ℚ ℂ)) (hp : aeval z p = 0) :
    aeval (0 : I → ℂ) p = 0 := by
  have : ∀ᶠ fr in Fr.filter,
      (drift fr.g).Travel (aeval z p) (aeval (0 : I → ℂ) p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
        rw [aeval_C, aeval_C]
        exact .of_forall fun _ => .alg c.2
    | add p q hp hq =>
        rw [map_add, map_add]
        filter_upwards [hp, hq] with _ a b using a.add b
    | mul_X p i ih =>
        rw [map_mul, map_mul, aeval_X, aeval_X]
        filter_upwards [ih, h i] with _ a b using a.mul b
  rw [hp] at this
  obtain ⟨fr, hf⟩ := this.exists
  exact hf.vanish

variable (A : AV ℚ) [A.BlochSetup]

theorem minor (hd : 0 < A.dim) : Drowns A.perG.det := by
  filter_upwards [eventually_good A] with fr h
  obtain ⟨s, _, hs⟩ := h.motion
  let f := (LinearMap.pi (row A)).comp s
  let x := (slot A) ∘ (column A)
  let M : Matrix A.MarkIdx A.MarkIdx ℂ := Matrix.of fun i j => f (x j) i
  have hdet : M.det = 0 := by
    apply Matrix.det_eq_zero_of_not_linearIndependent_cols
    intro hi
    have hx : LinearIndependent ℂ x := .of_comp f hi
    have hr : Fintype.card A.MarkIdx ≤ A.rank := by
      simpa [Slot] using hx.fintype_card_le_finrank
    simp only [AV.MarkIdx, Fintype.card_sum, Fintype.card_fin] at hr
    omega
  rw [←hdet, show (A.perG.det : ℂ) = _ from Complex.ofRealHom.map_det A.perG]
  refine Journey.Travel.det (fun i j => ?_)
  exact Journey.travel (see_perG A i j) (hs (column A j) (row A i))

theorem arithmetic : (A.B : ℂ) ∈ low ∧ (0 < A.dim → Drowns A.B) := by
  obtain ⟨q, h⟩ := rational_multiple A
  rw [h, Complex.ofReal_mul, Complex.ofReal_ratCast]
  constructor
  · apply low.mul_mem (by simp)
    rw [show (A.perG.det : ℂ) = _ from Complex.ofRealHom.map_det A.perG, Matrix.det_apply']
    exact low.sum_mem fun _ _ => low.mul_mem (by simp) (low.prod_mem fun _ _ => perG_mem A _ _)
  · intro hd
    filter_upwards [minor A hd] with fr hm
    simpa using (Journey.Travel.rat q).mul hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
