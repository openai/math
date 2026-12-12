module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ScalarCost
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Mass of multivariate polynomials

Complex version of MvSize with algebraicity.
Uses the `Arith` API.
Evaluation height calculation adapted from
`OAI.NumberTheory.Transcendence.Exponential.Transfer.Continuation` like in `Arith.AlgHeight.RootBounds`.
Polynomial lift as in ReturnBounds.Heights.GapsProof.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith MvPolynomial

variable {ι κ : Type}

/-- Joint coefficient costs. -/
structure Mass (d h : ℝ) (p : MvPolynomial ι ℂ) : Prop where
  deg : p.totalDegree ≤ d
  load : Load p.coeff d h

namespace Mass

variable {d e h g : ℝ} {p q : MvPolynomial ι ℂ}

lemma one_le (hp : Mass d h p) : 1 ≤ d := hp.load.one_le

lemma nonneg (hp : Mass d h p) : 0 ≤ d := hp.load.nonneg

lemma height_nonneg (hp : Mass d h p) : 0 ≤ h := hp.load.height_nonneg

lemma mono (hp : Mass d h p) (de : d ≤ e) (hg : h ≤ g) : Mass e g p :=
  ⟨hp.deg.trans de, hp.load.mono de hg⟩

lemma map_iff (p : MvPolynomial ι qbar) :
    Mass d h (map (algebraMap qbar ℂ) p) ↔ MvSize d d h p := by
  have e := totalDegree_map_of_injective (algebraMap qbar ℂ).injective p
  have eq : (map (algebraMap qbar ℂ) p).coeff = fun i => ((p.coeff i : qbar) : ℂ) :=
    funext fun i => coeff_map ..
  constructor
  · rintro ⟨deg,load⟩
    rw [e] at deg
    rw [eq] at load
    refine ⟨deg,?_,?_⟩
    · rw [← Load.jointDegree_coe]; exact load.degree
    · rw [← Load.affineHeight_coe]; exact load.height
  · rintro ⟨deg,field,height⟩
    refine ⟨by rwa [e], ?_⟩
    rw [eq]
    exact Load.of_coe (finiteRange_mvCoeff p) ⟨field,height⟩

lemma lift (hp : Mass d h p) :
    ∃ r : MvPolynomial ι qbar, map (algebraMap qbar ℂ) r = p ∧ MvSize d d h r := by
  obtain ⟨r,rfl⟩ : p ∈ Set.range (map (algebraMap qbar ℂ)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨i,-,rfl⟩ := mem_coeffs_iff.mp hz
    exact ⟨⟨_,(hp.load.alg i).isIntegral⟩,rfl⟩
  exact ⟨r,rfl,(map_iff r).mp hp⟩

lemma of_int (hd : 1 ≤ d) (hh : 0 ≤ h) {p : MvPolynomial ι ℤ} (hp : IntMvSize d h p) :
    Mass d h (map (algebraMap ℤ ℂ) p) := by
  rw [IsScalarTower.algebraMap_eq ℤ qbar ℂ, ← map_map, map_iff]
  exact (hp.mvSize qbar hh).mono le_rfl hd le_rfl

lemma of_individual (hp : p.totalDegree ≤ d)
    (hc : ∀ m, Cost d h (coeff m p)) :
    Mass (max d (d^p.support.card)) (p.support.card*h) p := by
  have l := Load.of_entries (x := fun m : p.support => coeff m p) (fun _ => hc _)
  rw [Fintype.card_coe] at l
  refine ⟨hp.trans (le_max_left ..), (l.mono (le_max_right ..) le_rfl).select ?_⟩
  intro m
  by_cases hm : coeff m p = 0
  · exact .inl hm
  · exact .inr ⟨⟨m,mem_support_iff.mpr hm⟩,rfl⟩

lemma var (j : ι) : Mass 1 0 (X j) := by
  simpa using (map_iff _).mpr (MvSize.var j)

lemma const {z : ℂ} (hz : Cost d h z) : Mass d h (C z : MvPolynomial ι ℂ) := by
  classical
  refine ⟨by simpa using hz.deg_nonneg, hz.load.select fun i => ?_⟩
  rw [MvPolynomial.coeff, coeff_C]
  split
  · exact .inr ⟨(),rfl⟩
  · exact .inl rfl

lemma neg (hp : Mass d h p) : Mass d h (-p) := by
  refine ⟨by simpa using hp.deg, ?_⟩
  simp_rw [coeff_neg]
  exact hp.load.neg

lemma add (hp : Mass d h p) (hq : Mass e g q) :
    Mass (d*e) (1+(h+g)) (p+q) := by
  refine ⟨(Nat.cast_le.mpr (totalDegree_add ..)).trans ?_, ?_⟩
  · rw [Nat.cast_max]
    exact max_le (hp.deg.trans (le_mul_of_one_le_right hp.nonneg hq.one_le))
      (hq.deg.trans (le_mul_of_one_le_left hq.nonneg hp.one_le))
  · simp_rw [MvPolynomial.coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact hp.load.add hq.load

lemma rename (hp : Mass d h p) {f : ι → κ} (hi : Function.Injective f) :
    Mass d h (MvPolynomial.rename f p) := by
  obtain ⟨_,rfl,h⟩ := hp.lift
  rw [← map_rename, map_iff]
  exact h.rename hi

private lemma joint_combine {α β γ : Type} {x : α → qbar} {y : β → qbar} {z : γ → qbar}
    (hx : (Set.range x).Finite) (hy : (Set.range y).Finite)
    (hd : jointDegree x ≤ d) (he : jointDegree y ≤ e)
    (h : ∀ K : IntermediateField ℚ qbar,
      (∀ i, x i ∈ K) → (∀ i, y i ∈ K) → ∀ i, z i ∈ K) :
    jointDegree z ≤ d*e := by
  refine le_trans ?_ (mul_le_mul hd he (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd))
  rw [← Nat.cast_mul, Nat.cast_le]
  refine le_trans ?_ (jointDegree_sumElim_le x y)
  exact jointDegree_mono (finiteRange_sumElim hx hy)
    (h _ (fun i => mem_jointField (Sum.elim x y) (.inl i))
      (fun i => mem_jointField (Sum.elim x y) (.inr i)))

variable [Finite ι]

lemma mul (hp0 : Mass d h p) (hq0 : Mass e g q) :
    Mass (max (d+e) (d*e)) (2*(Nat.card ι*(max d e)+max h g)) (p*q) := by
  classical
  obtain ⟨p,rfl,hp⟩ := hp0.lift
  obtain ⟨q,rfl,hq⟩ := hq0.lift
  rw [← map_mul, map_iff]
  constructor
  · refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add hp.deg hq.deg).trans (le_max_left ..)
  · refine le_trans ?_ (le_max_right ..)
    refine joint_combine (finiteRange_mvCoeff p) (finiteRange_mvCoeff q)
      hp.extDeg hq.extDeg ?_
    intro K a b m
    rw [MvPolynomial.coeff, coeff_mul]
    exact sum_mem fun _ _ => mul_mem (a _) (b _)
  · have each (b : Bool) :
        MvSize (max d e) (max d e) (max h g) (bif b then p else q) := by
      cases b
      · exact hq.mono (le_max_right ..) (le_max_right ..) (le_max_right ..)
      · exact hp.mono (le_max_left ..) (le_max_left ..) (le_max_left ..)
    simpa [Fintype.prod_bool] using affineHeight_mvCoeff_prod_le' (s := Finset.univ)
      (fun b _ => (each b).deg) (fun b _ => (each b).height)

open Emb in
private lemma eval_height {p : MvPolynomial ι qbar} (hd : p.totalDegree ≤ d) (x : ι → qbar) :
    Arith.height (eval x p) ≤ Nat.card ι*d + (affineHeight p.coeff + d*affineHeight x) := by
  have d0 := (Nat.cast_nonneg _).trans hd
  have hx := Set.finite_range x
  have hc := finiteRange_mvCoeff p
  change affineHeight (fun _ : Unit => eval x p) ≤ _
  apply ((budget_arch (by positivity)).add
    ((budget_logsAff hc).add ((budget_logsAff hx).mul d0))).aff
  intro v j
  rw [eval_eq]
  refine v.abv_sum_le_of_card (card_support_exp hd) fun m hm => ?_
  apply v.abv_mul_le (v.abv_le_exp_logsAff hc m)
  refine (v.abv_prod_le fun i _ => v.abv_pow_le (v.abv_le_exp_logsAff hx i) (m i)).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (le_totalDegree hm)).trans hd) (v.logsAff_nonneg hx))

lemma eval_cost (hp0 : Mass d h p) {x : ι → ℂ} (hx0 : Load x e g) :
    Cost (d*e) (Nat.card ι*d + (h+d*g)) (eval x p) := by
  have d0 := hp0.nonneg
  obtain ⟨p,rfl,hp⟩ := hp0.lift
  obtain ⟨x,rfl,hx,he,hg⟩ := hx0.qbarLift
  have e : eval (fun i => (x i : ℂ)) (map (algebraMap qbar ℂ) p) =
      ((eval x p : qbar) : ℂ) := by
    rw [eval_map, ← aeval_eq_eval]
    let f := IsScalarTower.toAlgHom qbar qbar ℂ
    change aeval (fun i => f (x i)) p = f (aeval x p)
    rw [← comp_aeval, AlgHom.comp_apply]
  rw [e]
  apply Load.single.mp
  apply Load.of_coe Set.finite_range_const
  constructor
  · refine joint_combine (finiteRange_mvCoeff p) hx hp.extDeg he ?_
    intro K a b _
    rw [eval_eq]
    exact sum_mem fun _ _ => mul_mem (a _) (prod_mem fun _ _ => pow_mem (b _) _)
  · exact (eval_height hp.deg x).trans (add_le_add le_rfl
      (add_le_add hp.height (mul_le_mul_of_nonneg_left hg d0)))

end Mass
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
