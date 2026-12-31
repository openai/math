module

public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Magnetic translation on the division tower

For a theta section evaluated at Gaussian-rational points we can
translate by a Gaussian-rational point, with a simple phase correction,
without leaving the section space. Proof: for translation along a
non-isotropic vector, split off that direction first. Remove
non-isotropy by adding a dummy coordinate. Uses only the unary theta
code theory, linear algebra and Künneth.

Used for TP generic correction: lets us evaluate shifted sections at
the level of pencil arrows themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion Matrix

variable [Phases] {d e : Type} [Fintype d] [Fintype e]

/-- Phase for a Hermitian width. -/
def hol (W : Width d) (a x : d → P) : K0 :=
  phase 1 (star a ⬝ᵥ W.val *ᵥ x)

/-- Magnetic shift of functions on Gaussian-rational points. -/
def shift (W : Width d) (a : d → P) : ((d → P) → K0) →ₗ[K0] ((d → P) → K0) where
  toFun f x := f (x + a) / hol W a x
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

def ushift (q : ℚ) (a : P) : (P → K0) →ₗ[K0] (P → K0) where
  toFun f x := f (x + a) / phase (q * a) x
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

lemma shift_apply (W : Width d) (a : d → P) (f) (x) :
    shift W a f x = f (x + a) / hol W a x := rfl

lemma ushift_apply (q : ℚ) (a : P) (f) (x) :
    ushift q a f x = f (x + a) / phase (q * a) x := rfl

lemma hol_pull (W : Width d) (T : Matrix d e P) (a x) :
    hol (W.pull T) a x = hol W (T *ᵥ a) (T *ᵥ x) := by
  rw [hol, hol, Width.pull_val, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, star_mulVec]

lemma shift_pull (W : Width d) (T : Matrix d e P) (a f x) :
    shift (W.pull T) a (fun y => f (T *ᵥ y)) x = shift W (T *ᵥ a) f (T *ᵥ x) := by
  rw [shift_apply, shift_apply, hol_pull, mulVec_add]

variable [PhaseLaws]

lemma hol_ne (W : Width d) (a x) : hol W a x ≠ 0 :=
  phase_ne _ _

lemma hol_unit (q : ℚ) (a x) :
    hol (q • (1 : Width Unit)) a x = phase (q * a ()) (x ()) := by
  rw [hol, phase_rat_mul_left, phase_normal (a _)]
  simp [smul_mulVec, dotProduct, Rat.smul_def]

lemma shift_unit (q : ℚ) (a f x) :
    shift (q • (1 : Width Unit)) a (fun y => f (y ())) x =
      ushift q (a ()) f (x ()) := by
  rw [shift_apply, ushift_apply, hol_unit, Pi.add_apply]

lemma hol_add (W V : Width d) (a x) :
    hol (W + V) a x = hol W a x * hol V a x := by
  simp [hol, add_mulVec, dotProduct_add, phase_add_right]

lemma hol_add_left (W : Width d) (a b x) :
    hol W (a + b) x = hol W a x * hol W b x := by
  simp [hol, add_dotProduct, phase_add_right]

lemma hol_add_right (W : Width d) (a x y) :
    hol W a (x + y) = hol W a x * hol W a y := by
  simp [hol, mulVec_add, dotProduct_add, phase_add_right]

lemma hol_sum (W : Width d) (V : Width e) (a x) :
    hol (W.sum V) a x =
      hol W (a ∘ Sum.inl) (x ∘ Sum.inl) * hol V (a ∘ Sum.inr) (x ∘ Sum.inr) := by
  rw [hol, hol, hol, Width.sum_val, ← phase_add_right]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

lemma shift_mul (W V : Width d) (a f g) :
    shift (W + V) a (f * g) = shift W a f * shift V a g := by
  funext
  simp only [shift_apply, Pi.mul_apply, hol_add, div_mul_div_comm]

lemma shift_sum (W : Width d) (V : Width e) (a f g) :
    shift (W.sum V) a (fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
      fun x => shift W (a ∘ Sum.inl) f (x ∘ Sum.inl) *
        shift V (a ∘ Sum.inr) g (x ∘ Sum.inr) := by
  funext
  rw [shift_apply, shift_apply, shift_apply, hol_sum, div_mul_div_comm]
  rfl

lemma shift_id (W : Width d) (f) : shift W 0 f = f := by
  funext
  simp [shift_apply, hol]

lemma shift_shift (W : Width d) (a b f) :
    shift W a (shift W b f) = (hol W b a)⁻¹ • shift W (a+b) f := by
  funext
  simp only [shift_apply, hol_add_left, hol_add_right, Pi.smul_apply, smul_eq_mul, add_assoc,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

variable [Division] [TorsionData] [TorsionLaws] [UnaryLaws]

lemma unary_shift {q : ℚ} {f} (hf : f ∈ unary q) (a : P) :
    ushift q a f ∈ unary q := by
  obtain ⟨m, hm, k, hq, hk⟩ := unary_iff.mp hf
  rw [← code_no_twist] at hk
  have hm' : (m : P) ≠ 0 := by exact_mod_cast hm.ne'
  refine (unary_scale_iff (m := m) (by positivity)).mp ?_
  rw [hq]
  convert (mem_code.mp (code_shift hk (a/m))).2 using 1
  funext x
  rw [ushift_apply, untwist_apply, ← phase_rat_mul_left]
  push_cast
  have eq : (m : P)^2 * q = k := by
    have h := congrArg (fun t : ℚ => (t : P)) hq
    push_cast at h; exact h
  congr 2
  · field_simp
  · rw [zero_add, ← eq]
    field_simp


private lemma gamma_shift_unit {q : ℚ} {g} (hg : g ∈ gamma (q • (1 : Width Unit))) (a) :
    shift (q • (1 : Width Unit)) a g ∈ gamma (q • (1 : Width Unit)) := by
  obtain ⟨f, rfl⟩ : ∃ f, g = fun x => f (x ()) :=
    ⟨fun t => g (fun _ => t), funext fun x => congrArg g (funext fun ⟨⟩ => rfl)⟩
  rw [funext (shift_unit q a f)]
  exact (mem_unary ..).mp (unary_shift ((mem_unary ..).mpr hg) _)

variable [Division.Laws]

private lemma gamma_shift_split {V : Width d} {q : ℚ} {g}
    (hg : g ∈ gamma (V.sum (q • (1 : Width Unit)))) (a : Unit → P) :
    shift (V.sum (q • (1 : Width Unit))) (Sum.elim 0 a) g ∈ gamma (V.sum (q • (1 : Width Unit))) := by
  let W := V.sum (q • (1 : Width Unit))
  refine gamma_box_induction hg (motive := fun g => shift W (Sum.elim 0 a) g ∈ gamma W) ?_ ?_
  · intro f hf g hg
    unfold W
    rw [shift_sum, show Sum.elim (0 : d → P) a ∘ Sum.inl = 0 from rfl, shift_id]
    exact gamma_box hf (gamma_shift_unit hg _)
  · intro _ _ i j
    rw [map_add]; exact add_mem i j

private lemma gamma_shift_nonnull {W : Width d} {f} (hf : f ∈ gamma W) (c : d → P)
    (hne : star c ⬝ᵥ W.val *ᵥ c ≠ 0) :
    shift W c f ∈ gamma W := by
  classical
  let C : Matrix d Unit P := of (fun i _ => c i)
  have hCe : (W.pull C).val () () ≠ 0 := by
    rw [Width.pull_val, Matrix.mul_assoc, mul_apply]
    exact hne
  obtain ⟨q, hq, hC⟩ : ∃ q : ℚ, q ≠ 0 ∧ (W.pull C).val = q • 1 := by
    generalize W.pull C = D at *
    have e : D.val () () = (D.val () ()).re := by
      have h := congrArg QuadraticAlgebra.im (D.hermitian.apply () ())
      ext <;> simp at h ⊢
      linarith
    refine ⟨(D.val () ()).re, fun h => hCe (e.trans (by rw [h, Rat.cast_zero])), ?_⟩
    ext i j : 1
    cases i; cases j; simpa [Rat.smul_def] using e

  let L := q⁻¹ • (Cᴴ * W.val)
  let J := 1 - C * L
  have hi : fromCols J C * fromRows (1 : Matrix d d P) L = 1 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, sub_add_cancel]

  have e : W.pull (fromCols J C) = (W.pull J).sum (q • (1 : Width Unit)) := by
    rw [Width.pull_val] at hC
    have hz : Cᴴ * W.val * J = 0 := by
      rw [show J = 1 - C * L from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hC,
        Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hq, one_smul, sub_self]
    have hz' : Jᴴ * W.val * C = 0 := by
      simpa [W.hermitian.eq, Matrix.mul_assoc] using congrArg conjTranspose hz
    refine Subtype.ext ?_
    rw [Width.pull_val, Width.sum_val, show (fromCols J C)ᴴ = fromRows Jᴴ Cᴴ from
      Matrix.ext (fun i _ => by cases i <;> rfl), fromRows_mul, fromRows_mul_fromCols, hz, hz', hC]
    rfl
  have h := gamma_pull hf (fromCols J C)
  rw [e] at h
  have h' := gamma_pull (gamma_shift_split h 1) (fromRows (1 : Matrix d d P) L)
  have hc : fromCols J C *ᵥ Sum.elim 0 1 = c := by
    rw [fromCols_mulVec]
    change J *ᵥ 0 + C *ᵥ 1 = _
    rw [mulVec_zero, zero_add]
    ext i : 1
    simp [mulVec, dotProduct, C]
  simpa only [← e, shift_pull, ← Width.pull_mul, mulVec_mulVec, hi, hc, Width.pull_one,
    one_mulVec] using h'

lemma gamma_shift {W : Width d} {f} (hf : f ∈ gamma W) (a) :
    shift W a f ∈ gamma W := by
  classical
  by_cases h : star a ⬝ᵥ W.val *ᵥ a = 0
  swap
  · exact gamma_shift_nonnull hf a h
  let c := Sum.elim a (1 : Unit → P)
  let D := (2 : ℚ) • (1 : Width Unit)
  have hne : star c ⬝ᵥ (W.sum D).val *ᵥ c ≠ 0 := by
    simp [D, c, Rat.smul_def, mulVec, dotProduct, Fintype.sum_sum_type] at h ⊢
    simp [h]
  have hn : thetaX 1 ≠ 0 :=
    (TorsionLaws.nonvanishing 1).resolve_left
      (not_not.mpr ((TorsionLaws.zero_iff _).mpr period_one))
  have hg := gamma_shift_nonnull (gamma_box hf ((mem_unary ..).mp unary_thetaX)) c hne
  rw [shift_sum W D c f (fun x => thetaX (x ()))] at hg
  have hg' := gamma_pull hg (fromRows (1 : Matrix d d P) 0)
  replace hg' : (fun x => shift W a f x * thetaX 1) ∈ gamma W := by
    have h0 : (1 : Width Unit).pull (0 : Matrix Unit d P) = 0 :=
      Subtype.ext (by simp [Width.pull_val])
    simpa [Width.sum_pull_fromRows, fromRows_mulVec, c, shift_apply, hol, h0] using hg'
  convert Submodule.smul_mem _ (thetaX 1)⁻¹ hg' using 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm _ (thetaX 1), inv_mul_cancel_left₀ hn]

end OAI.NumberTheory.Langlands.ED.Code
