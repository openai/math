module

public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.Ratio
public import OAI.NumberTheory.Langlands.FiniteRS.Classic
import OAI.NumberTheory.Langlands.FiniteRS.ClassicBridge
import OAI.NumberTheory.Langlands.FiniteRS.EqualPivot
import OAI.NumberTheory.Langlands.BZCuspidality
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth

/-! # Balanced and classic results -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open BZ _root_.MeasureTheory Filter MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K]
  {ψ : AddCharacter K} {x y : Irr K} {m : ℕ} {μ : Measure (MGL m K)}

variable (K) in
/-- Compatibility needed to close the integral theory. -/
def RatioGamma : Prop :=
  ∀ ⦃ψ : AddCharacter K⦄, ψ ≠ 1 → ∀ ⦃x y : Irr K⦄, x.Generic → y.Generic →
    ∀ ⦃m d : ℕ⦄, 0 < m → ∀ (hx : x.rank = m+d) (hy : y.rank = m),
      ratio ψ (x.repAt hx) (y.repAt hy) = (signedGamma ψ x y).val

section

variable {d : ℕ} (hψ : ψ ≠ 1) (gx : x.Generic) (gy : y.Generic)
  (hm : 0 < m) (hx : x.rank = m+d) (hy : y.rank = m) (hμ : IsMeasure μ)

include hψ gx gy hm hμ

omit [BorelSpace K] in
lemma good_rep : Good ψ (x.repAt hx) (y.repAt hy) μ :=
  ⟨hm,generic_rep gx hψ _,generic_rep gy (inv_ne_one.mpr hψ) _,hμ⟩

lemma pivot_of_ratio [Analysis] (e : RatioGamma K) : PivotFE ψ x y hx hy μ := by
  have g := good_rep hψ gx gy hm hx hy hμ
  constructor
  · intro W W' Φ hw hw' hΦ
    have t : Tests _ _ _ _ _ _ := ⟨hw,hw',hΦ⟩
    exact
      { primal_right := g.primal_right.mono fun _ h => h t
        dual_left := g.dual_left.mono fun _ h => h t
        primal_rational := g.primal_rat t
        dual_rational := g.dual_rat t
        primal_cusp := fun hd hc => g.primal_cusp t (by simpa) (.inl hd)
        dual_cusp := fun hd hc => g.dual_cusp t (by simpa) hd
        fe := by rw [g.fe t, e hψ gx gy hm hx hy] }
  · obtain ⟨W,W',Φ,t,h⟩ := g.test
    exact ⟨W,t.hw,W',t.hw',Φ,t.sb,h⟩

end

section Classic
variable {l : ℕ} {hx : x.rank = m+(l+1)} {hy : y.rank = m}

theorem PivotFE.classic [Fourier K] [Jacobian K] (p : PivotFE ψ x y hx hy μ)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) {W W'}
    (hw : W ∈ Whittaker ψ (x.repAt hx)) (hw' : W' ∈ Whittaker ψ⁻¹ (y.repAt hy)) :
    ClassicFE ψ μ W W' (signedGamma ψ x y).val := by
  apply classicFE_of_pivot hψ hμ hw hw'
  intro Φ t
  have h := p.results hw hw' t.sb
  rw [← h.fe]
  exact ⟨h.primal_right, (p.results hw hw' (sb_hat hψ t.sb)).dual_left, h.primal_rational⟩

theorem PivotFE.classic_test [Fourier K] (p : PivotFE ψ x y hx hy μ) (hψ : ψ ≠ 1) :
    ∃ W ∈ Whittaker ψ (x.repAt hx),
      ∃ W' ∈ Whittaker ψ⁻¹ (y.repAt hy), frontZ μ W W' = 1 := by
  obtain ⟨W,hw,W',hw',Φ,hΦ,e⟩ := p.test
  obtain ⟨V,hv,h⟩ := primal_as_front (W':=W') hψ hw hΦ
  exact ⟨V,hv,W',hw', by rw [frontZ, ← h]; exact e⟩

end Classic

section Value
omit [IsUltrametricDist K] [BorelSpace K]

open RS
variable {b : Balanced} {W : MGL (b.rank m) K → ℂ} {W' : MGL m K → ℂ}
  {Φ : (Fin m → K) → ℂ} {I : Mer}

private lemma integral_of {f} (e : bFn b W W' Φ = f)
    (h : ∀ᶠ s in rightHalf, Value μ f I s) : IsIntegral b μ W W' Φ I := by
  subst f
  exact h.mono fun _ v => ⟨v.integrable,v.reg,v.eq⟩

private lemma integral_eq {f} (h : IsIntegral b μ W W' Φ I) (e : bFn b W W' Φ = f)
    {s : ℂ} (v : Value μ f (cont rightHalf μ f) s) :
    Integrable (bFn b W W' Φ s) μ ∧ I ∈ Mer.Reg s ∧ I s = bIntegral b μ W W' Φ s := by
  subst f
  have e : cont rightHalf μ (bFn b W W' Φ) = I :=
    cont_eq right_neBot (h.mono fun _ v => ⟨v.1,v.2.1,v.2.2⟩)
  rw [← e]
  exact ⟨v.integrable,v.reg,v.eq⟩

end Value

lemma balanced_of_ratio [Analysis] (r : RatioGamma K) (b : RS.Balanced)
    (hψ : ψ ≠ 1) (gx : x.Generic) (gy : y.Generic)
    (hm : 0 < m) (hx : x.rank = b.rank m) (hy : y.rank = m) (hμ : IsMeasure μ) :
    BalancedFE b ψ x y hx hy μ := by
  cases b with
  | equal =>
    have g := good_rep (d:=0) hψ gx gy hm hx hy hμ
    have p := pivot_of_ratio (d:=0) hψ gx gy hm hx hy hμ r
    constructor
    · intro W W' Φ hw hw' hΦ
      have h := p.results hw hw' hΦ
      refine ⟨_, integral_of primal_equal.symm h.primal_right, integral_of primal_equal.symm ?_⟩
      rw [← h.fe]
      have t : Tests (d:=0) _ _ _ _ _ (ψ.fourierVec Φ) := ⟨hw,hw',sb_hat hψ hΦ⟩
      filter_upwards [(right_reflect 1).eventually g.dual_left] with s hs
      exact t.dual_equal hψ hμ (hs t)
    · obtain ⟨W,hw,W',hw',Φ,hΦ,e⟩ := p.test
      rw [← e]
      exact ⟨W,hw,W',hw',Φ,hΦ,
        integral_of primal_equal.symm (p.results hw hw' hΦ).primal_right⟩
    · intro W W' Φ I hw hw' hΦ h B C hB hC s hs
      exact integral_eq h primal_equal.symm (g.primal_value ⟨hw,hw',hΦ⟩
        (growth_rep _ _ hB _) (growth_rep _ _ hC _) hs)
    · intro hh; cases hh
    · intro hc W W' Φ I hw hw' hΦ hz h s
      exact integral_eq h primal_equal.symm (g.primal_cusp ⟨hw,hw',hΦ⟩ (by simpa) (.inr hz) s)
  | adj =>
    have g := good_rep (d:=1) hψ gx gy hm hx hy hμ
    have p := pivot_of_ratio (d:=0+1) hψ gx gy hm hx hy hμ r
    constructor
    · intro W W' Φ hw hw' hΦ
      have h := p.classic hψ hμ hw hw'
      refine ⟨_, integral_of front_adj.symm h.right, integral_of rfl ?_⟩
      exact ((right_reflect 1).eventually h.left).mono fun _ => back_adj hμ
    · obtain ⟨W,hw,W',hw',e⟩ := p.classic_test hψ
      obtain ⟨Φ,hΦ,_⟩ := sb_one m K 0
      rw [← e]
      exact ⟨W,hw,W',hw',Φ,hΦ,integral_of front_adj.symm (p.classic hψ hμ hw hw').right⟩
    · intro W W' Φ I hw hw' hΦ h B C hB hC s hs
      obtain ⟨φ,hφ,e,_⟩ := classic_as_pivot (l:=0) hψ hμ hw hw'
      exact integral_eq h (front_adj.symm.trans e) (g.primal_value ⟨hw,hw',hφ⟩
        (growth_rep _ _ hB _) (growth_rep _ _ hC _) hs)
    · intro _ hc W W' Φ I hw hw' h s
      obtain ⟨φ,hφ,e,_⟩ := classic_as_pivot (l:=0) hψ hμ hw hw'
      exact integral_eq h (front_adj.symm.trans e)
        (g.primal_cusp ⟨hw,hw',hφ⟩ (by simpa) (.inl zero_lt_one) s)
    · intro hc W W' Φ I hw hw' _ _ h s
      obtain ⟨φ,hφ,e,_⟩ := classic_as_pivot (l:=0) hψ hμ hw hw'
      exact integral_eq h (front_adj.symm.trans e)
        (g.primal_cusp ⟨hw,hw',hφ⟩ (by simpa) (.inl zero_lt_one) s)
end OAI.NumberTheory.Langlands.FiniteRS
