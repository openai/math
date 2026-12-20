module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Spec
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Scores
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Estimate
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Integral
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Mask

/-!
# Surface bound

Combine the finite lower bound on surface net rank with the integrated
asymptotic upper bound. Rewrite the core determinant using Euler and
full-cut scalar degrees.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet OAI.NumberTheory.HeckeWeil.AR Energy Rand Grid Filter MeasureTheory

variable {I J Λ : Type} [Fintype I] [Fintype J]
  {C : Sheet} [C.Linear KB] {V : C.Ob}
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)

namespace SitePlane

section

variable [DecidableEq I]

private lemma det_expansion (x y) (k : ℤ) (i) :
    ((core A x y k i).det : ℝ) =
      (A.cost i).Q (A.cost i) (zSq x) (zSq y) +
        k * (A.width i x : ℝ) + k * A.width i y + (k : ℝ)^2 := by
  rw [core, Matrix.det_fin_two, zSq, zSq, Beta.Q_sq_self, Atlas.cost_quad, Atlas.cost_quad]
  have e : (A.cost i).bilin (fun j ↦ x j) (fun j ↦ y j) = inner A x y i 0 1 := by
    rw [inner_app]
    change (A.l i).ev (fun j ↦ x j) (fun j ↦ y j) = _
    simp [SymMat.ev_eq, Atlas.l_mat, Matrix.mulVec, dotProduct]
  simp [diag, inner_x, inner_y, (symm_inner A x y i).apply 0 1, e]
  ring

variable [Fintype Λ] [C.Length] [C.Complete] [C.Reg] [CodeFacts]

omit [Fintype J] in
private lemma baseline :
    (∑ i, (core A p.x p.y p.k i).det * len (g.lane.cut {i})) =
      g.euler A (zSq p.x) (zSq p.y) +
        p.k * (g.delta A p.x).deg V.full +
        p.k * (g.delta A p.y).deg V.full +
        (p.k : ℝ)^2 * V.rk := by
  rw [euler, (delta_full ..).2, (delta_full ..).2, ← g.lane.sum_len_cut]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [det_expansion]
  ring

private lemma accounting (F : J → C.Cut) (hF : ∀ j, F j ≤ V.full)
    (a : J → ℝ) (T : Trial A p.y) :
    g.payment A p.x p.y F a p.r +
      p.k * p.cap g A F a T V.full +
      p.k * ((g.delta A p.x).addCuts F a).deg V.full =
    p.bill g A F a (fun j ↦ (g.delta A (p.slope j)).deg (F j)) := by
  have eq (j : J) (z : ℝ) :
      a j * (z + p.k * ((p.r j : ℝ)^2 + 1) * len (F j)) =
        a j * z + p.k * (a j * (p.r j : ℝ)^2 * len (F j)) +
        p.k * (a j * len (F j)) := by ring
  rw [bill, p.baseline, payment, cap, T.endpoint, Deg.addCuts_deg]
  simp only [slope, eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    inf_eq_right.mpr (hF _), cross, Int.cast_pow, Int.cast_sub,
    Ob.rk]
  ring

private lemma bound [Clamp] (F : J → C.Cut) (hF : ∀ j, (g.d A).Reg (F j))
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (T : Trial A p.y) (hk : T.H.deg + 4 ≤ p.k)
    (hp : p.Positive A) (ht : p.Tall A a) :
    let D := (g.delta A p.x).addCuts F a
    g.payment A p.x p.y F a p.r + p.k * p.cap g A F a T V.full + p.k * D.deg V.full ≤
      ∫ t in Set.Ico (-(p.k : ℝ)) p.k, p.cap g A F a T (D.hi t) := by
  intro D
  have hd : D.FullOn V.full := Clamp.addCuts (g.delta_fullOn A _) _ ha
  have anti : Antitone (fun t ↦ p.cap g A F a T (D.hi t)) :=
    (p.cap_mono g A F a ha T (by omega)).comp_antitone hd.antitone_hi
  let K := p.k.toNat
  have hK : p.k = K := (Int.toNat_of_nonneg (by have := T.nonneg; omega)).symm
  let c (j) := (g.delta A (p.slope j)).deg (F j)
  rw [p.accounting g A F (fun j ↦ d_le (hF j))]
  refine le_integral_mesh _ vol_pos _ ?_ ?_
    (((p.continuous_bill g A F c).tendsto a).comp (tendsto_rounded ha))
    (p.bill_le g A F a ha hp ht c (fun j ↦ deg_lower (hF j _)) hK) ?_
  · intro n
    rw [hK]
    push_cast
    change - (K : ℝ) + 2 * K * vol n / vol n = K
    rw [mul_div_cancel_right₀ _ (vol_pos n).ne']
    ring
  · rw [← intervalIntegrable_iff_integrableOn_Ico_of_le (by rw [hK]; push_cast; exact neg_le_self (by positivity))]
    exact anti.intervalIntegrable
  · intro t ε hε
    rw [sub_neg_eq_add]
    exact p.eventually_strip g A F ha T hk t hε

end

variable [Fintype Λ]

private lemma exists_k (x y) (r : J → ℤ) (a : J → ℝ) (B : ℝ) (d : ℤ) :
    ∃ k : ℤ, B ≤ k ∧ d ≤ k ∧
      Positive ⟨x,y,k,r⟩ A ∧ Tall ⟨x,y,k,r⟩ A a := by
  have h₁ : ∀ᶠ k in atTop, ∀ i, BinPos (core A x y k i) := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨N,h⟩ := BinPos.high_diagonal _ (symm_inner A x y i)
    exact (eventually_ge_atTop N).mono fun _ hk ↦ h _ (fun _ ↦ hk)
  have h₂ : ∀ᶠ k : ℤ in atTop, ∀ i, mass a + A.width i x < (k : ℝ) :=
    eventually_all.mpr fun _ ↦ tendsto_intCast_atTop_atTop.eventually (eventually_gt_atTop _)
  exact ((tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop B)).and
    ((eventually_ge_atTop d).and (h₁.and h₂))).exists

end SitePlane

public theorem surfaceTheorem [CodeFacts] [Clamp] : SurfaceTheorem where
  surface g A := by
    choose T hT using fun x ↦ Trial.exists_seq g A x
    refine ⟨fun x ↦ g.delta_fullOn A x, fun x _ hY m ↦ g.deg_zsmul A x m (hY x),
      _, trial_scores g T hT, ?_⟩
    intro x y n J _ F hF a ha r B
    obtain ⟨k,hB,hk,hp,ht⟩ := SitePlane.exists_k A x y r a B ((T y n).H.deg + 4)
    exact ⟨k,k,hB, SitePlane.bound ⟨x,y,k,r⟩ g A F hF a ha (T y n) hk hp ht⟩

end OAI.NumberTheory.BSD.RADCOM.C11
