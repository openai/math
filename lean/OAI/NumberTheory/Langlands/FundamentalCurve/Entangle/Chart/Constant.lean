module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GapAPI

/-!
# Semistable sector bounds
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Entangle.Chart
open scoped Matrix.Norms.Elementwise

variable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C} {ι : Type} [Fintype ι]
    {c : Chart (Sb (bipro X)) ι} {slope : S → Test ι →ₗ[ℝ] ℝ}
    (hs : c.Sectors slope)
    {t : Test ι}

omit [LengthComplete C] in
theorem rank_face (A : Set S) :
    rk (Sb.face X A) = ∑ s, (Set.indicator A fun j => len C (X j)) s := by
  classical
  change (len C).sb _ = _
  rw [Sb.face, Length.sb_prodPi]
  apply Finset.sum_congr rfl
  intro s _
  split
  · simp [*]
  · simp [*]

include hs

theorem face_cost (r : ℝ) (A : Finset S) :
    c.deg (Sb.face X (A : Set S)) t - r * rk (Sb.face X (A : Set S)) =
      ∑ s ∈ A, (slope s t - r) * len C (X s) := by
  rw [hs.value, rank_face, Finset.sum_indicator_subset _ (Finset.subset_univ _),
    Finset.sum_indicator_subset _ (Finset.subset_univ _), Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [sub_mul]

variable (hm : c.Semi slope) (ht : t ∈ tests ι)

include hm ht

theorem cost_le (r : ℝ) (A : Finset S) {x} (hx : c.reg x) (hle : x ≤ Sb.face X A) :
    c.deg x t - r * rk x ≤ ∑ s ∈ A, max (slope s t - r) 0 * len C (X s) := by
  classical
  let d y := c.deg y t - r * rk y
  have mod {y z} (hy : c.reg y) (hz : c.reg z) :
      d y + d z ≤ d (y ⊔ z) + d (y ⊓ z) := by
    unfold d
    linarith [c.supermod t ht hy hz,
      congrArg (r * ·) (rk_sup_add_rk_inf y z)]
  induction A using Finset.induction_on generalizing x with
  | empty =>
    simp at hle
    subst x
    simp [c.deg_bot]
  | @insert s A hsa ih =>
    let a := Sb.face X (A : Set S)
    let b := Sb.face X ({s} : Set S)
    have da : d a = _ := face_cost (t := t) hs r A
    have db : d b = (slope s t - r) * len C (X s) := by
      simpa using face_cost (t := t) hs r {s}
    have hab : Sb.face X (insert s (↑A : Set S)) = a ⊔ b := by
      rw [Set.insert_eq, Sb.face_union, sup_comm]
    have dab : d (a ⊔ b) = d b + d a := by
      rw [da, db, ← hab]
      simpa [Finset.sum_insert hsa] using face_cost (t := t) hs r (insert s A)
    have ha : c.reg a := hs.reg _
    have hb : c.reg b := hs.reg _
    let y := (x ⊔ a) ⊓ b
    have hy := c.reg_sup hx ha
    have hy' : c.reg y := c.reg_inf hy hb
    have hyb : y ≤ b := inf_le_right
    have d_le : d x ≤ d y + d (x ⊓ a) := by
      have e1 := mod hx ha
      have e2 := mod hy hb
      rw [Finset.coe_insert, hab] at hle
      rw [sup_assoc, sup_eq_right.mpr hle, dab] at e2
      dsimp only [y]
      linarith
    have hrb : rk b = len C (X s) := by
      simp [b, rank_face, Set.indicator]
    rw [Finset.sum_insert hsa]
    apply d_le.trans
    refine add_le_add ?_ (ih (c.reg_inf hx ha) inf_le_right)
    calc
      d y ≤ (slope s t - r) * rk y := by
        rw [sub_mul]
        exact sub_le_sub (hm s y hyb hy' t ht) le_rfl
      _ ≤ _ := mul_le_mul (le_max_left ..)
          ((rk_mono hyb).trans_eq hrb) (rk_nonneg _) (le_max_right ..)

theorem rawProfit_sectors (r : ℝ) :
    rawProfit c.reg (c.d t) r =
      ∑ s, max (slope s t - r) 0 * len C (X s) := by
  have ub (x : Subtype c.reg) := cost_le hs hm ht r Finset.univ x.2 (by simp)
  let : Nonempty (Subtype c.reg) := ⟨⟨⊥,c.reg_bot⟩⟩
  apply le_antisymm (ciSup_le ub)
  let A := Finset.univ.filter (fun s => 0 ≤ slope s t - r)
  apply le_trans _ (le_ciSup (f := fun x : Subtype c.reg => c.deg x t - r * rk x.val)
    (by exact ⟨_, by rintro _ ⟨x,rfl⟩; exact ub x⟩) ⟨_,hs.reg (A : Set S)⟩)
  rw [face_cost hs, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro s _
  split
  next h => rw [max_eq_left h]
  next h => rw [max_eq_right (not_le.mp h).le, zero_mul]

variable {p : ℝ} (hp : ∀ s, slope s t = p)
include hp

omit hm ht in
theorem Sectors.top_constant : c.d t ⊤ = p * rk (⊤ : Sb (bipro X)) := by
  apply sub_eq_zero.mp
  simpa [hp, Chart.d] using face_cost (t := t) hs p Finset.univ

theorem Sectors.le_constant {x} (hx : c.reg x) :
    c.d t x ≤ p * rk x := by
  apply sub_nonpos.mp
  simpa [hp, Chart.d] using cost_le hs hm ht p Finset.univ hx (by simp)

theorem Sectors.readout_constant {n : ℕ} (D : FlagChain (Sb (bipro X)) n)
    (hr : ∀ i, c.reg (D.cut i)) {s : Fin n → ℝ} (hn : Antitone s) :
    D.readout (c.d t) s ≤ p * D.readout rk s := by
  let v i := c.d t (D.cut i) - p * rk (D.cut i)
  have hz : v 0 = 0 := by simp [v, Chart.d, c.deg_bot]
  have he : v (Fin.last n) = 0 := by
    unfold v
    rw [D.cut_last, hs.top_constant hp, sub_self]
  have hv i : v i ≤ 0 := sub_nonpos.mpr (hs.le_constant hm ht hp (hr _))
  let u : Fin (n+1) → ℝ := Fin.snoc s 0
  have hw := FlagChain.sum_sub_succ (fun i => u i * v i)
  simp only [he, hz, mul_zero, sub_self] at hw
  rw [← sub_nonpos, FlagChain.readout, FlagChain.readout, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← hw]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = s i * v i.succ - u i.castSucc * v i.castSucc := by
      simp only [v, u, Fin.snoc_castSucc, FlagChain.lo, FlagChain.hi]; ring
    _ ≤ _ := by
      apply sub_le_sub _ le_rfl
      by_cases h : i.succ = Fin.last n
      · rw [h, he]; simp
      apply mul_le_mul_of_nonpos_right _ (hv _)
      obtain ⟨j,hj⟩ : ∃ j : Fin n, j.castSucc = i.succ := by
        refine ⟨⟨i.succ.val, ?_⟩, Fin.ext rfl⟩
        have : i.succ.val ≠ n := fun he => h (Fin.ext he)
        omega
      rw [← hj, show u j.castSucc = s j by simp [u]]
      apply hn
      have : j.val = i.val + 1 := congrArg Fin.val hj
      omega

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
