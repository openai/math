module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Peel
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.PSD
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Saturation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Matrix volume on the positive cone

The top coefficient of the determinant germ equals volume. By
induction: at positive definites, width saturation identifies the volume
recursion in terms of maximum loss, which equals a one-sided derivative.
This gives exactly the recursion of the previous file, computing a
squarefree coefficient by the same one-sided derivative.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open Matrix MatrixVolume Filter Topology
open scoped ComplexOrder ContDiff Analysis.Langlands.Frobenius BlockNorm

variable {n : ℕ} {J : Type} [Fintype J] {A : StarSubalgebra ℝ (Mat n)}
  {a : ℝ} {V : Volume n} {φ : Mat n → Matrix J J ℝ} {I : Type} [Fintype I]

private lemma recurse (L : Laws A a V) {D : Sq n (I ⊕ Unit)}
    (hD : Herm A D) (pp : PSD D) :
    let B := D.submatrix Sum.inl Sum.inl
    let x := fun i => D (.inl i) (.inr ())
    V.v D = width a D (.inr ()) * V.v B - V.R a B x := by
  intro B x
  let t := width a D (.inr ())
  have hB := hD.submatrix Sum.inl
  have hx : Column A x := fun i => hD.2 _ _
  let F := augment a B x t
  have hF : Herm A F := hB.augment hx ..
  have hS : Same D F := by
    constructor
    · rintro (i|_)
      · rfl
      · apply mul_left_cancel₀ L.pos.ne'
        exact (width_diag L.n_pos L.pos.ne' t).symm
    · rintro (i|_) (j|_) h
      · rfl
      · rfl
      · exact (hD.1.apply _ _).symm
      · exact (h rfl).elim
  have h := L.congr hD hF hS
  have he : V.loss a B x t = V.R a B x := L.loss_eq_R_of_saturated hB hx (by
    intro s hs
    have hb := L.congr (hD.bump a (.inr ()) s) (hF.bump ..)
      (hS.add (Same.refl _))
    change V.delta a F _ _ = _
    rw [Volume.delta, ← hb, ← h, ← Volume.delta, L.saturation hD pp _ hs,
      ← L.delete_probe hB hx t]
    congr 2
    ext i j : 1
    rcases i with ⟨i|_, hi⟩
    · rcases j with ⟨j|_, hj⟩
      · rfl
      · exact (hj rfl).elim
    · exact (hi rfl).elim)
  rw [h, ← he]
  exact (sub_sub_cancel ..).symm

omit [Fintype I] in
private lemma pos_submatrix {K : Type} {D : Sq n I} (h : Pos D)
    {f : K → I} (hf : Function.Injective f) : Pos (D.submatrix f f) :=
  h.flat.submatrix (hf.prodMap Function.injective_id)

private lemma recurse_det (L : Laws A a V) (m : Model A φ) {k : ℕ}
    (ih : ∀ B : Sq n (Fin k), Herm A B → Pos B →
      squarefree k (form a φ B) = V.v B)
    {D : Sq n (Fin k ⊕ Unit)} (hD : Herm A D) (pp : Pos D) :
    deriv (fun v => squarefree k (fun u =>
      form a φ D (Sum.elim u fun _ => v))) 0 = V.v D := by
  let B := D.submatrix Sum.inl Sum.inl
  let x := fun i => D (.inl i) (.inr ())
  have hB := hD.submatrix Sum.inl
  have hx : Column A x := fun i => hD.2 _ _
  let d (v : ℝ) := B - v • sqr x
  have pd : Pos B := pos_submatrix pp Sum.inl_injective
  have hd (v) : Herm A (d v) := hB.sub (hx.sqr.smul v)
  have hd' : Continuous d := continuous_const.sub (continuous_id.smul continuous_const)
  have he : (fun v => squarefree k (form a φ (d v))) =ᶠ[𝓝 0]
      (fun v => V.v (d v)) := by
    filter_upwards [hd'.continuousAt.eventually (pos_near
      (by simpa [d] : Pos (d 0)))] with v hv
    exact ih _ (hd _) (hv (hd _).1)
  have h := peel (d := -V.R a B x) (D.map φ) (a / Fintype.card J)
  dsimp only [Matrix.map_apply] at h
  have map (v : ℝ) :
      (of fun i j => φ (D (.inl i) (.inl j)) -
        v • (φ (D (.inl i) (.inr ())) * φ (D (.inr ()) (.inl j)))) = (d v).map φ := by
    ext i j : 1
    simp only [d, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, sqr, of_apply, x,
      sub_eq_add_neg, ← neg_smul]
    rw [hD.1.apply, ← m.mul (hD.2 ..) (hD.2 ..),
      ← m.smul _ (mul_mem (hD.2 ..) (hD.2 ..)),
      ← m.add (hD.2 ..) (A.smul_mem (mul_mem (hD.2 ..) (hD.2 ..)) _)]
    rfl
  have tr := m.trace (hD.2 (.inr ()) (.inr ()))
  simp only [map] at h
  unfold form at *
  have dh : HasDerivWithinAt (fun v => V.v (d v)) (-V.R a B x) (Set.Ici 0) 0 := by
    simpa using L.deriv_backward hB hx 0
  rw [h (dh.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds),
    show d 0 = B by simp [d], ih B hB pd, recurse L hD pp.psd]
  change _ = width a D (.inr ()) * V.v B - V.R a B x
  rw [width, ← tr]
  ring

private lemma top_pos (L : Laws A a V) (m : Model A φ) {D : Sq n I}
    (hD : Herm A D) (pp : Pos D) {k : ℕ} (e : I ≃ Fin k) :
    top e (form a φ D) = V.v D := by
  induction k generalizing I with
  | zero =>
    have : IsEmpty I := e.isEmpty
    rw [top, squarefree, form, L.empty, show (0 : Fin 0 → ℝ) ∘ e = 0 from rfl, raw_zero]
  | succ k ih =>
    let f : Fin k ⊕ Unit ≃ I :=
      (Equiv.optionEquivSumPUnit _).symm.trans
        ((finSuccEquiv _).symm.trans e.symm)
    let C := D.submatrix f f
    have hd : Herm A C := hD.submatrix f
    have hz := recurse_det L m (fun B hb pb => ih hb pb (Equiv.refl _)) hd
      (pos_submatrix pp f.injective)
    rw [top, squarefree, ← L.perm f hD]
    change _ = V.v C
    rw [← hz]
    congr 1
    funext v
    congr 1
    funext u
    unfold form
    rw [← raw_perm f]
    have : ((Fin.cons v u : Fin (k + 1) → ℝ) ∘ e) ∘ f = Sum.elim u (fun _ => v) := by
      funext i
      cases i <;> simp [f]
    rw [this]
    rfl

/-- At a block PSD matrix the volume is given by the determinant formula
of P2 (see also `form_analytic` and `analytic_peel`). -/
theorem determinant (L : Laws A a V) (m : Model A φ) {D : Sq n I}
    (hD : Herm A D) (pp : PSD D) {k : ℕ} (e : I ≃ Fin k) :
    V.v D = top e (form a φ D) := by
  classical
  let d (v : ℝ) := D + v • (1 : Sq n I)
  have hd (v) : Herm A (d v) := hD.add (Herm.one.smul v)
  have pd (v) (hv : 0 < v) : Pos (d v) := by
    rw [show d v = v • (1 : Sq n I) + D from add_comm ..]
    exact (Pos.one.smul hv).add pp
  have hv : Continuous (fun v => V.v (d v)) := L.continuous_v
    (continuous_const.add (continuous_id.smul continuous_const)) hd
  have hg : ContDiffAt ℝ ω (fun v => top e (form a φ (d v))) 0 := by
    apply analytic_squarefree
    exact analytic_raw _ (by
      intro i j p q
      simp only [Matrix.map_apply, d, Matrix.add_apply, Matrix.smul_apply,
        fun (r : ℝ) => m.add (hD.2 i j) (A.smul_mem (Over.one (A := A) i j) r),
        fun (r : ℝ) => m.smul r (Over.one (A := A) i j)]
      fun_prop)
      (fun i => by simp only [Function.comp_apply]; fun_prop) rfl
  rw [← show d 0 = D by simp [d]]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hv.continuousWithinAt (s := Set.Ioi 0)) hg.continuousAt.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun v h => (top_pos L m (hd v) (pd v h) e).symm)

lemma form_analytic (a : ℝ) (φ : Mat n → Matrix J J ℝ) (D : Sq n I) :
    AnalyticAt ℝ (form a φ D) 0 :=
  ContDiffAt.analyticAt (analytic_raw _ (fun _ _ _ _ => contDiffAt_const)
    (fun _ => by fun_prop) rfl)

lemma form_ordered (a : ℝ) (φ : Mat n → Matrix J J ℝ) (D : Sq n I) {k : ℕ}
    (e : I ≃ Fin k) : ContDiffAt ℝ ω (fun u => form a φ D (u ∘ e)) 0 :=
  analytic_raw _ (fun _ _ _ _ => contDiffAt_const)
    (fun i => by simp only [Function.comp_apply]; fun_prop) rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
