module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Lower
import OAI.NumberTheory.Langlands.FiniteRS.EqualPivot

/-! # From pivot to endpoint integrals -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} {m d : ℕ}
  {μ : Measure (MGL m K)} {x y : Irr K}

section
variable [CrossingInput] [Theory] [PairTheory]
  {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}

private lemma far_left (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) {W V Φ} (t : Tests ψ π τ W V Φ) :
    ∀ᶠ s in leftHalf, Value (dualMeasure ψ μ d) (dual W V (ψ.fourierVec Φ))
      ((signedGamma ψ x y).val * primalZ μ W V Φ) s := by
  rw [← (upper hm hx hy hψ hμ t).1]
  exact dual_far hx hy hψ hμ (t.hat hψ)


theorem equal_rank {σ : SmRep (MGL m K)} (hm : 0 < m) (hx : Standard σ x)
    (hy : Standard τ y) (hψ : ψ ≠ 1) (hμ : IsMeasure μ) :
    EqualRank ψ μ σ τ x y where
  right w v p := by
    rw [eqZ,← primal_equal]
    exact primal_far (d:=0) hx hy hψ hμ ⟨w,v,p⟩
  left {W V Φ} w v p := by
    have t : Tests (d:=0) ψ σ τ W V Φ := ⟨w,v,p⟩
    filter_upwards [far_left hm hx hy hψ hμ t] with s h
    have g := (t.hat hψ).dual_equal hψ hμ (s:=1-s) (by rwa [sub_sub_cancel])
      (z:=(signedGamma ψ x y).val * primalZ (d:=0) μ W V Φ)
    rw [primal_equal] at g
    rw [eqZ,← primal_equal (W:=W)]
    exact ⟨g.integrable,h.reg,by simpa only [Mer.reflect_apply,sub_sub_cancel] using! g.eq⟩
  gcd := by
    apply Generate.of_nonvanishing (one_lt_resCard K)
    · rintro _ ⟨W,w,V,v,Φ,p,rfl⟩
      rw [eqZ,← primal_equal]
      exact (upper (d:=0) hm hx hy hψ hμ ⟨w,v,p⟩).2
    · intro s
      obtain ⟨W,V,Φ,t,h⟩ := lower (d:=0) hm hx hy hψ hμ s
      refine ⟨_,⟨W,t.hw,V,t.hw',Φ,t.sb,?_⟩,h⟩
      rw [eqZ,← primal_equal]
      rfl
end


variable {π : SmRep (MGL (m+(d+1)) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+(d+1)) K → ℂ} {V : MGL m K → ℂ}

private lemma j_zero_of (ψ : AddCharacter K) (hμ : IsMeasure μ) {I : Mer}
    (h : ∀ᶠ s in rightHalf, Value μ (front W V) I s) :
    jZ ψ μ W V 0 = I ∧
    ∀ᶠ s in rightHalf, Value (backMeasure ψ μ 0) (integrand W V 0) I s := by
  refine (fun h => ⟨cont_eq right_neBot h,h⟩) ?_
  filter_upwards [h] with s hs
  have := hμ.sigmaFinite
  have : IsProbabilityMeasure (matMeasure (Fin 0) (Fin m) ψ.haar) := prob_empty _
  have e : integrand W V 0 = fun z p => front W V z p.1 := by
    funext z p
    have a : addRow (padRows d p.2) 0 = 0 := by
      ext i j
      induction i using cat_cases (rfl (a:=d+1)) <;> simp [addRow,padRows]
    simp [integrand,stage,a,rad₂_zero,front,MGL.transpose_one]
  rw [e]
  exact hs.equiv (IntegralEquiv.measurePreserving measurePreserving_fst
    hs.integrable.aestronglyMeasurable)


variable [CrossingInput] [Theory] [PairTheory]

theorem unequal_zero (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) : UnequalRank ψ μ π τ x y 0 := by
  have joint {W V} (w : W ∈ Whittaker ψ π) (v : V ∈ Whittaker ψ⁻¹ τ) :
      (∀ᶠ s in rightHalf, Value (backMeasure ψ μ 0) (integrand W V 0) (jZ ψ μ W V 0) s) ∧
      (∀ᶠ s in leftHalf, Value (backMeasure ψ μ d)
        (fun z => integrand (turned W) (RS.tilde V) d (1-z))
        ((signedGamma ψ x y).val * jZ ψ μ W V 0) s) ∧
      jZ ψ μ W V 0 / (pairL x y).val ∈ Laurent (resCard K) := by
    obtain ⟨Φ,p,e,f⟩ := classic_as_pivot hψ hμ w v
    have t : Tests ψ π τ W V Φ := ⟨w,v,p⟩
    have r := primal_far hx hy hψ hμ t
    rw [← e] at r
    obtain ⟨q,u⟩ := j_zero_of ψ hμ r
    rw [q]
    refine ⟨u, ?_, (upper hm hx hy hψ hμ t).2⟩
    have pad (X : Matrix (Fin d) (Fin m) K) : padRows d X = X := by ext; simp [padRows]
    rw [show (fun z => integrand (turned W) (RS.tilde V) d (1-z)) = back W V by
      funext z g; rw [integrand,pad]; rfl]
    exact (far_left hm hx hy hψ hμ t).mono (f _)

  refine ⟨fun w v => (joint w v).1,fun w v => (joint w v).2.1,
    Generate.of_nonvanishing (one_lt_resCard K) ?_ ?_⟩
  · rintro _ ⟨W,w,V,v,rfl⟩
    exact (joint w v).2.2
  · intro s
    obtain ⟨W,V,Φ,t,h⟩ := lower hm hx hy hψ hμ s
    obtain ⟨U,u,e⟩ := primal_as_front (W':=V) hψ t.hw t.sb
    have r := primal_far hx hy hψ hμ t
    rw [e] at r
    exact ⟨_,⟨U,u,V,t.hw',by rw [(j_zero_of ψ hμ r).1]⟩,h⟩

end OAI.NumberTheory.Langlands.FiniteRS.GCD
