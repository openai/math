module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateArith

/-! # q-expansions of the marked coordinates -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate

open Topology Filter UpperHalfPlane HahnSeries
open scoped LaurentSeries

variable {N : ℕ} [NeZero N]
variable {f g : Mark N → ℍ → ℂ}

private def Expands (f : Mark N → ℍ → ℂ) :=
  ∃ s : Mark N → ℂ⸨X⸩, ∀ t, t ≠ 0 →
    (∀ᶠ τ : ℍ in atImInfty, Reads (s t) (qp N τ) (f t τ)) ∧
    (∀ σ, coeffMap σ (s t) = s (t.act (dmat N σ))) ∧
    0 ≤ (s t).orderTop ∧ Bound (s t)

private lemma Expands.congr (h : Expands f)
    (e : ∀ t, t ≠ 0 → ∀ τ, f t τ = g t τ) : Expands g := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun t n ↦ by simpa only [e t n] using h t n⟩

private lemma Expands.add (hf : Expands f) (hg : Expands g) :
    Expands (fun t τ ↦ f t τ + g t τ) := by
  obtain ⟨s,h⟩ := hf; obtain ⟨u,k⟩ := hg
  refine ⟨fun t ↦ s t + u t,fun t n ↦ ?_⟩
  obtain ⟨a,b,c,d⟩ := h t n; obtain ⟨a',b',c',d'⟩ := k t n
  refine ⟨?_,fun σ ↦ by rw [map_add,b,b'],?_,d.add d'⟩
  · filter_upwards [a,a'] with τ h k using h.add k
  · exact (le_min c c').trans min_orderTop_le_orderTop_add

private lemma Expands.mul (hf : Expands f) (hg : Expands g) :
    Expands (fun t τ ↦ f t τ * g t τ) := by
  obtain ⟨s,h⟩ := hf; obtain ⟨u,k⟩ := hg
  refine ⟨fun t ↦ s t * u t,fun t n ↦ ?_⟩
  obtain ⟨a,b,c,d⟩ := h t n; obtain ⟨a',b',c',d'⟩ := k t n
  refine ⟨?_,fun σ ↦ by rw [map_mul,b,b'],?_,d.mul d'⟩
  · filter_upwards [a,a'] with τ h k using h.mul k (qp_ne _)
  · rw [orderTop_mul]; exact add_nonneg c c'

private lemma scalar (r : ℚ) : Expands (fun _ : Mark N ↦ fun _ ↦ (r : ℂ)) := by
  refine ⟨fun _ ↦ C (r:ℂ),fun _ _ ↦
    ⟨.of_forall (fun _ ↦ .C _),fun σ ↦ by rw [coeffMap_C,map_ratCast],?_,bc ?_⟩⟩
  · by_cases h : (r:ℂ) = 0
    · simp [h]
    · exact (orderTop_single (a := (0:ℤ)) h).ge
  · rw [Rat.cast_def,div_eq_mul_inv]
    exact (isIntegral_intCast (R := ℤ) _).isAlgebraic.mul (isIntegral_natCast (R := ℤ) _).isAlgebraic.inv


private lemma qpn (τ : ℍ) : qp N τ ^ N = q τ := by
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [qp,Function.Periodic.qParam,← Complex.exp_nat_mul,q,v,rho]
  push_cast
  congr 1
  field_simp

private lemma piece (i : Bool) (a : Mark N → ℕ) (b : Mark N → ℂ)
    (hs : ∀ t, t ≠ 0 → Safe (a t) (b t))
    (hb : ∀ t, IsIntegral ℤ (b t))
    (cov : ∀ t (σ : ℂ ≃+* ℂ), a (t.act (dmat N σ)) = a t ∧ b (t.act (dmat N σ)) = σ (b t)) :
    Expands (fun t τ ↦ phi i (q τ) (b t * qp N τ ^ a t)) := by
  refine ⟨fun t ↦ series i N (a t) (b t),fun t n ↦
    ⟨?_,fun σ ↦ ?_,reg_series _ _ (hs t n),bound_series _ _ (hs t n) (hb t)⟩⟩
  · have l := local_series i N (hs t n)
    unfold LocalSeries at l
    filter_upwards [(qp_lim (NeZero.pos N)).eventually l] with τ h
    simpa only [sub_zero,qpn] using h
  · dsimp only
    rw [cov_series i N σ (hs t n),(cov t σ).1,(cov t σ).2]


open Polynomial in
private lemma rootint (b : ZMod N) : IsIntegral ℤ (root N b) :=
  IsIntegral.pow (x := qp N 1) ⟨X^N - Polynomial.C 1,monic_X_pow_sub_C _ (NeZero.ne N),
    by simp [(qp_primitive N).pow_eq_one]⟩ b.val

omit [NeZero N] in
private lemma vloc (t : Mark N) (τ) :
    v (loc t τ) = root N (t 1) * qp N τ ^ (t 0).val := by
  simp only [v,loc,rho,root,qp,Function.Periodic.qParam,
    ← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1; ring

private lemma left (i) :
    Expands (fun t : Mark N ↦ fun τ ↦ phi i (q τ) (v (loc t τ))) := by
  simp_rw [vloc]
  refine piece i _ _ ?_ (fun _ ↦ rootint _) (fun t σ ↦ by simp [map_root])
  intro t n
  by_cases h : (t 0).val = 0
  · have : root N (t 1) ≠ 1 := by
      intro e
      apply n
      funext j; fin_cases j
      · exact ZMod.val_injective N (h.trans (ZMod.val_zero).symm)
      · exact root_injective N (e.trans (root_zero N).symm)
    simpa [Safe,h] using sub_ne_zero.mpr this.symm
  · exact safe h _

private lemma right (i) :
    Expands (fun t : Mark N ↦ fun τ ↦ phi i (q τ) (q τ * v (-loc t τ))) := by
  refine (piece i (fun t ↦ N - (t 0).val) (fun t ↦ root N (-(t 1)))
    (fun t _ ↦ safe (by have := (t 0).val_lt; omega) _)
    (fun _ ↦ rootint _) (fun t σ ↦ by simp [map_root])).congr ?_
  intro t _ τ
  rw [root_neg,pow_sub₀ _ (qp_ne _) (t 0).val_lt.le,qpn,v_neg,vloc]
  congr 1
  simp; ring


private lemma calib :
    Expands (fun _ : Mark N ↦ corr) := by
  have p := piece false (N := N) (fun _ ↦ N) (fun _ ↦ 1)
    (fun _ _ ↦ safe (NeZero.ne _) _) (fun _ ↦ isIntegral_one) (fun _ _ ↦ by simp)
  simp only [one_mul,qpn] at p
  refine ((scalar (1/12)).add ((scalar (-2)).mul p)).congr ?_
  intro t _ τ
  push_cast
  rw [corr]; ring

private lemma all_marks (h : Expands f) (e : ∀ τ, f 0 τ = 0) :
    ∃ s : Mark N → ℂ⸨X⸩,
      (∀ t, ∀ᶠ τ : ℍ in atImInfty, Reads (s t) (qp N τ) (f t τ)) ∧
      (∀ t σ, coeffMap σ (s t) = s (t.act (dmat N σ))) ∧
      ∀ t, 0 ≤ (s t).orderTop ∧
        ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * (s t).coeff i) := by
  classical
  obtain ⟨s,h⟩ := h
  refine ⟨fun t ↦ if t = 0 then 0 else s t,fun t ↦ ?_,fun t σ ↦ ?_,fun t ↦ ?_⟩
  · dsimp only; split
    · subst t; simp_rw [e]; exact .of_forall fun _ ↦ .zero
    · exact (h _ ‹_›).1
  · by_cases n : t = 0
    · simp [n]
    · simpa [n] using (h t n).2.1 σ
  · dsimp only; split
    · exact ⟨by simp,(bounded .zero).spec⟩
    · exact ⟨(h _ ‹_›).2.2.1,(h _ ‹_›).2.2.2.spec⟩

theorem series_x (N : ℕ) [NeZero N] :
    ∃ s : Mark N → ℂ⸨X⸩,
      (∀ t, ∀ᶠ τ : ℍ in atImInfty, Reads (s t) (qp N τ) (x τ (loc t τ))) ∧
      (∀ t σ, coeffMap σ (s t) = s (t.act (dmat N σ))) ∧
      ∀ t, 0 ≤ (s t).orderTop ∧
        ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * (s t).coeff i) := by
  refine all_marks (f := fun t τ ↦ x τ (loc t τ)) ?_
    (fun _ ↦ x_zero (loc_mem.mpr rfl))
  exact (((left false).add (right false)).add calib).congr
    (fun _ h _ ↦ (x_formula (mt loc_mem.mp h)).symm)

theorem series_y (N : ℕ) [NeZero N] :
    ∃ s : Mark N → ℂ⸨X⸩,
      (∀ t, ∀ᶠ τ : ℍ in atImInfty, Reads (s t) (qp N τ) (y τ (loc t τ))) ∧
      (∀ t σ, coeffMap σ (s t) = s (t.act (dmat N σ))) ∧
      ∀ t, 0 ≤ (s t).orderTop ∧
        ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * (s t).coeff i) := by
  refine all_marks (f := fun t τ ↦ y τ (loc t τ)) ?_
    (fun _ ↦ y_zero (loc_mem.mpr rfl))
  refine (((scalar (1/2)).mul (left true)).add ((scalar (-1/2)).mul (right true))).congr ?_
  intro t h τ
  rw [y_formula (mt loc_mem.mp h)]
  push_cast; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate
