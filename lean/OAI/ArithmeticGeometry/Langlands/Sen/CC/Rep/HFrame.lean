module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Teich
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Cocycle

/-!
# Cyclotomic kernel invariant frame

For an integral representation we first find an invariant frame mod p
(in the sense of coefficients in the tilt), nearly integral on both sides.
Teichmüller lifts give approximate invariant basis vectors. Correct
by acyclicity with estimates.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open Filter Topology FF
open scoped Analysis.Langlands.MNA

variable {p : ℕ} [hp : Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

variable (p d) in
/-- Integral representation. -/
structure Rep where
  ρ : Gp p →* Matrix d d ℚ_[p]
  cont : Continuous ρ
  norm (g) : ‖ρ g‖ ≤ 1

namespace Rep

open Analysis.Langlands

variable (v : Rep p d)

/-- Integral model. -/
def integral : Gp p →* Matrix d d ℤ_[p] :=
  let f (g : Gp p) := Matrix.of fun i j ↦
    (⟨v.ρ g i j, (MNA.entry_le _ i j).trans (v.norm g)⟩ : ℤ_[p])
  let m : Matrix d d ℤ_[p] →+* Matrix d d ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
  have hm : Function.Injective m := fun _ _ e ↦ Matrix.ext fun i j ↦
    Subtype.ext (Matrix.ext_iff.mpr e i j)
  { toFun := f
    map_one' := hm (by rw [map_one]; exact map_one v.ρ)
    map_mul' := fun g h ↦ hm (by erw [map_mul]; exact map_mul v.ρ g h) }

def bar : Cocy (H p) d (Flat p) :=
  .extend (v.integral.comp (incl p)) (reduce p) (fun g x ↦ by
    obtain ⟨n, h, -⟩ := reduce_nat x
    rw [h]
    exact map_natCast (MulSemiringAction.toRingHom _ (Flat p) g) n)

lemma bar_frame [TiltDense] :
    ∃ P : (Matrix d d (Flat p))ˣ, ∀ g, v.bar.act g P = P := by
  have hc := ((v.cont.comp (continuous_incl p)).sub
    (continuous_const (y := v.ρ (incl p 1)))).norm
  obtain ⟨U, ho, h, hU⟩ := small_detected (hc.continuousAt (x := 1)
    (gt_mem_nhds (a := 1) (by simp)))
  have := U.quotient_finite_of_isOpen ho
  refine v.bar.h90 hU (fun g hg ↦ ?_)
  rw [← v.bar.one]
  refine Matrix.ext fun i j ↦ ?_
  change reduce p (v.integral (incl p g) i j) = reduce p (v.integral (incl p 1) i j)
  rw [← sub_eq_zero, ← map_sub]
  exact reduce_zero ((MNA.entry_le (v.ρ (incl p g) - v.ρ (incl p 1)) i j).trans_lt (h hg))

variable [Theory] (I : Region) [Good I]

lemma bar_small_frame [TiltDense] {r : ℝ} (hr : 1 < r) :
    ∃ P : (Matrix d d (Flat p))ˣ,
      (∀ g, v.bar.act g P = P) ∧
      ‖P.val.map (te p I)‖ ≤ r ∧ ‖(P⁻¹).val.map (te p I)‖ ≤ r := by
  obtain ⟨Q, hQ⟩ := v.bar_frame
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (max ‖Q.val.map (te p I)‖ ‖(Q⁻¹).val.map (te p I)‖) hr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt m hp.out.one_lt
  let f := iterateFrobeniusEquiv (Flat p) p n
  let F : Matrix d d (Flat p) ≃+* Matrix d d (Flat p) := f.mapMatrix
  obtain ⟨P, rfl⟩ := (Units.mapEquiv F.toMulEquiv).surjective Q
  have hbound (x : Matrix d d (Flat p))
      (hx : ‖(F x).map (te p I)‖ < r ^ m) : ‖x.map (te p I)‖ ≤ r := by
    rw [Matrix.norm_le_iff (by linarith)]
    intro i j
    have he := (MNA.entry_le _ i j).trans hx.le
    change ‖te p I (iterateFrobeniusEquiv _ p n (x i j))‖ ≤ _ at he
    rw [iterateFrobeniusEquiv_def, map_pow, norm_pow_eq] at he
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (NeZero.ne (p^n))).mp
      (he.trans (pow_le_pow_right₀ hr.le hn.le))
  refine ⟨P, fun g ↦ F.injective ?_, hbound _ (max_lt_iff.mp hm).1,
    hbound _ (max_lt_iff.mp hm).2⟩
  have em : F (v.bar.mat g) = v.bar.mat g := by
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨k, h, -⟩ := reduce_nat (v.integral (incl p g) i j)
    change f (reduce p (v.integral (incl p g) i j)) = reduce p (v.integral (incl p g) i j)
    rw [h, map_natCast]
  have es : F (g • P.val) = g • F P := by
    refine Matrix.ext fun i j ↦ ?_
    change f (g • P.val i j) = g • f _
    simp only [f, iterateFrobeniusEquiv_def, smul_pow']
  rw [Cocy.act_apply, map_mul, em, es]
  exact hQ g

/-- Extension to annulus ring. -/
def cyc : Cocy (Gp p) d (A p I) :=
  .extend v.ρ (algebraMap _ _) (fun g ↦ (B.galois I g).commutes)

omit [Good I] in
lemma mat_cyc (g) :
    (v.cyc I).mat g = (v.ρ g).map (algebraMap _ _) := rfl

lemma cont_cyc : Continuous (v.cyc I).mat := by
  refine continuous_matrix fun i j ↦ (continuous_algebraMap ..).comp (v.cont.matrix_elem i j)

lemma norm_cyc (g) : ‖(v.cyc I).mat g‖ ≤ 1 :=
  (MNA.norm_map_le _ (fun _ ↦ (norm_algebraMap' _ _).le)).trans (v.norm g)

variable [Estimates]

open IsUltrametricDist

lemma act_te (g : H p) (x : Matrix d d (Flat p)) :
    ‖(v.bar.act g x).map (te p I) - (v.cyc I).act (incl p g) (x.map (te p I))‖ ≤
      (p : ℝ)⁻¹ * ‖x.map (te p I)‖ := by
  have hn : ‖(v.bar.mat g).map (te p I)‖ ≤ 1 := by
    rw [Matrix.norm_le_iff zero_le_one]
    exact fun i j ↦ te_reduce I (v.integral (incl p g) i j)
  have hc : ‖(v.bar.mat g).map (te p I) - (v.cyc I).mat (incl p g)‖ ≤ (p : ℝ)⁻¹ := by
    rw [Matrix.norm_le_iff (by positivity)]
    exact fun i j ↦ te_reduce_sub I (v.integral (incl p g) i j)
  have he : (g • x).map (te p I) = incl p g • x.map (te p I) :=
    Matrix.ext fun _ _ ↦ te_h I g _
  have h := te_mul I (v.bar.mat g) (g • x)
  rw [he, norm_mat_smul] at h
  rw [Cocy.act_apply, Cocy.act_apply,
    ← sub_add_sub_cancel _ ((v.bar.mat g).map (te p I) * _)]
  refine (norm_add_le_max ..).trans (max_le (h.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hn) (by positivity)
  · rw [← sub_mul]
    refine (norm_mul_le ..).trans ?_
    rw [norm_mat_smul]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-- Invariant frame over the annulus on the cyclotomic kernel. -/
theorem h_frame [TiltDense] :
    ∃ P : (Matrix d d (A p I))ˣ, ∀ g, (v.cyc I).act (incl p g) P = P := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have : ∀ᶠ B : ℝ in 𝓝[>] 1, B ^ 3 < p :=
    ((continuous_id.pow 3).continuousWithinAt).eventually (gt_mem_nhds (by simpa using hp'))
  obtain ⟨b, hb3, hb⟩ :=
    (this.and (show ∀ᶠ B : ℝ in 𝓝[>] 1, 1 < B from self_mem_nhdsWithin)).exists
  have bpos : 0 < b := by linarith
  have hbk (k : ℕ) (hk : k ≤ 3) : b ^ k < p := (pow_le_pow_right₀ hb.le hk).trans_lt hb3
  obtain ⟨Q, hQ, hn, hn'⟩ := v.bar_small_frame I hb
  let c : Cocy (H p) d (A p I) := {
    mat g := (v.cyc I).mat (incl p g)
    one := by rw [map_one, Cocy.one]
    mul _ _ := by rw [map_mul, Cocy.mul]; rfl
  }
  have : IsIsometricSMul (H p) (A p I) :=
    ⟨fun g ↦ isometry_smul _ (incl p g)⟩
  refine c.upgrade ((v.cont_cyc I).comp (continuous_incl p)) (fun g ↦ v.norm_cyc I _)
    bpos (trace I hb (by simpa using hbk 1 (by decide)))
    (Q.val.map (te p I)) ((Q⁻¹).val.map (te p I)) ?_
    (r := (p : ℝ)⁻¹ * b) ?_ ?_
  · have hone : (1 : Matrix d d (Flat p)).map (te p I) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [norm_sub_rev, ← hone]
    have h := te_mul I Q.val (Q⁻¹).val
    rw [Units.mul_inv] at h
    refine h.trans_lt ?_
    rw [inv_mul_lt_iff₀ (by linarith), mul_one]
    exact (mul_le_mul hn hn' (norm_nonneg _) bpos.le).trans_lt
      (by simpa [sq] using hbk 2 (by decide))
  · intro g
    have h := v.act_te I g Q.val
    rw [hQ, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  · refine (mul_le_mul_of_nonneg_left hn' (by positivity)).trans_lt ?_
    rw [show b * ((p : ℝ)⁻¹ * b) * b = (p : ℝ)⁻¹ * b^3 by ring,
      inv_mul_lt_iff₀ (by linarith), mul_one]
    exact hb3

end Rep

end OAI.ArithmeticGeometry.Langlands.Sen.CC
