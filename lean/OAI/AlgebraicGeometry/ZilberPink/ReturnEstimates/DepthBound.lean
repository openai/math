module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProbeRay
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnPoints
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProbeBound

/-! Algebraic flare. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

-- Singletons are free unless paid.
private lemma single :
    ∀ᵂ M, ∀ {l : Tier}, Strong l → ∀ {a : Space rayIx}, ¬ Pays l a → FreeAt l a := by
  eventually M =>
  intro l g a ha
  have hi : StdArity rayIx := standard_one.of_le (by transfer; exact Fintype.card_fin 1 |>.le)
  obtain ⟨r,c⟩ := ‡captures hi g a
  have no : ¬ Pays l (r.params a) := fun h => ha (‡pays_solution hi g c.pay c.mem h)
  obtain ⟨j,-⟩ := not_forall.mp no
  apply (‡free_iff).mpr
  intro d h hd hh
  have unit := (‡free_iff).mp c.free d h hd hh
  have n : ☆(Nonempty r.σ) := by
    have h : j = j := rfl
    transfer [h]; exact ⟨j⟩
  transfer [unit,n]
  let f : Fin 1 → r.σ := fun _ => Classical.choice n
  have fi : Function.Injective f := Function.injective_of_subsingleton _
  have e : (a ∘ r.idx) ∘ f = a := funext (fun i =>
    congrArg a (Subsingleton.elim (α:=Fin 1) _ i))
  intro p hp hz
  apply MvPolynomial.rename_injective _ fi
  rw [map_zero]
  exact unit _ (intSize_rename hp fi) (by rwa [MvPolynomial.aeval_rename,e])

theorem beacon :
    ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {w : ★ ℂ}, ¬ PolyCost u w → w ≠ 0 →
      isAlg w → FlagInterpolation u w := by
  eventually M =>
  have := ‡book
  intro u hu w hw ne alg
  let v := max (deg w) (height w)
  have fits : FitsCost v v w := fits_iff.mpr ⟨alg,le_max_left ..,le_max_right ..⟩
  have no : ¬ Poly u v := fun p => hw (Paid.of_fits fits p p (soundPoly hu))
  have hv : Huge v := hu.of_le (le_of_not_ge (fun e => no (Poly.self.of_le e)))
  have sub : Subpower v u := not_not.mp ((poly_iff_not_subpower hu hv).not.mp no)
  have g := soundPoly hv
  have pw : PolyCost v w := Paid.of_fits fits Poly.self Poly.self g
  refine ⟨v,v*v,hv,sub,?_,Poly.self.mul Poly.self hv.nonneg hv,
    one_le_mul_of_one_le_of_one_le hv.one_le hv.one_le,fits_lower fits ne⟩
  have hi : StdArity rayIx := standard_one.of_le (by transfer; exact Fintype.card_fin 1 |>.le)
  have e (i) : atIdx (rayPt w) i = w*w + ☆blue := by
    transfer; exact pow_two (a:=w) ▸ rfl
  have b : SmallCost ☆blue := smallCost_of_fits (by transfer; exact cost_blue)
      (Limited.ofNat 2) (Limited.ofNat 2)
  have pay : Pays (.poly v) (rayPt w) := by
    intro i
    rw [e]
    exact (pw.mul pw g).add (b.poly hv) g
  refine fun _ h => ‡lamp hv hi (‡single (strongLow hv) ?_) pay h
  intro p
  have g := soundLow hv
  obtain ⟨i,_⟩ : ∃ i : rayIx.E, i = i := by transfer; exact ⟨(0:Fin 1),rfl⟩
  have sq : w^2 ∈ g.field := by
    simpa only [g.mem_field,e,add_sub_cancel_right,←sq] using (p i).sub (b.low hv) g
  have cw : LowCost v w :=
    ‡paid_algebraic g g.field (fun _ => id) (.of_pow (n:=2) (by decide)
      (isAlgebraic_algebraMap (A:=★ ℂ) (⟨_,sq⟩ : g.field)))
  exact ((Subpower.max cw.deg cw.height).lt hv).false

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
