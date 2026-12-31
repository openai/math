module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Rational realization and base change

Deductions from the étale inputs of continuity and invariance for
extensions of algebraically closed fields.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open NumberTheory.Langlands

open CategoryTheory Function Cohomology

set_option autoImplicit false

variable [Cohomology] [FiniteDimensionality]

variable {F : Type} [Field F] [CharZero F]
  (X : Var F) (l : ℕ) [Fact l.Prime] (i : ℕ)

/-- Realization prior to coefficient extension. -/
abbrev raw : FRep ℚ_[l] (AbsGal F) := X.realization l i (AlgClosure F)

/-- Pullback prior to coefficient extension. -/
abbrev rawMap (g : End X.obj) : Module.End ℚ_[l] (X.raw l i) :=
  (Var.pull l i (AlgClosure F) g).toLinearMap

class GeometricBC : Prop where
  continuous {F : Type} [Field F] [CharZero F] (X : Var F)
    (l : ℕ) [Fact l.Prime] (i : ℕ) : (X.raw l i).IsContinuous
  bijective {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {K : Type} [Field K] [IsAlgClosed K] {X : Var F} {Y : Var K}
    {f : F →+* K} (b : X.BaseOver f Y)
    (l : ℕ) [Fact l.Prime] (i : ℕ) :
    Bijective (act l i b.top)

variable [GeometricBC]

lemma rep_continuous : (X.rep l i).IsContinuous :=
  (GeometricBC.continuous X l i).baseChange (by
    change Continuous (fun x => algebraMap ℚ_[l] (QpBar l) x)
    simp_rw [Algebra.algebraMap_eq_smul_one]; exact continuous_id'.smul continuous_const)

variable {X}

namespace BaseOver

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {f : F →+* Ω}
  {Y : Var Ω} (b : X.BaseOver f Y)

/-- At a model for a geometric fibre, whenever equipped with a map
from the chosen closure, realize the representation and the action
of any endomorphism. -/
lemma identify (r : AlgClosure F →+* Ω) (hr : r.comp (algebraMap F _) = f) :
    ∃ e : X.raw l i ≃ₗ[ℚ_[l]] space l i Y.obj.left,
      (∀ g : End X.obj,
        Matches e (X.rawMap l i g) (act l i (b.lift g).left)) ∧
      ∀ (σ : AbsGal F) (τ : Ω →+* Ω), (∀ x, r (σ x) = τ (r x)) →
      ∀ h : Y.obj.left ⟶ Y.obj.left, h ≫ b.top = b.top →
        h ≫ Y.obj.hom = Y.obj.hom ≫ sp τ →
        Matches e ((X.raw l i).ρ σ) (act l i h) := by
  let a := X.changeOver (algebraMap F (AlgClosure F))
  obtain ⟨c,hc⟩ := a.factor b hr
  let e := LinearEquiv.ofBijective _ (GeometricBC.bijective c l i)
  have intertwine (h : X.fiber (AlgClosure F) ⟶ X.fiber (AlgClosure F))
      (k : Y.obj.left ⟶ Y.obj.left) (he : c.top ≫ h = k ≫ c.top) :
      Matches e (act l i h) (act l i k) := by
    have := congrArg (act l i) he
    erw [act_comp,act_comp] at this
    exact LinearMap.congr_fun this
  refine ⟨(X.actual l i _).trans e, ?_, ?_⟩
  · intro g
    refine (X.actual_pull l i _ g).trans (intertwine _ _ (a.sq.hom_ext ?_ ?_))
    · change (c.top ≫ a.top) ≫ g.left = (b.lift g).left ≫ c.top ≫ a.top
      rw [hc,b.lift_top]
    · change c.top ≫ (X.change _).obj.hom = (b.lift g).left ≫ c.top ≫ (X.change _).obj.hom
      rw [c.sq.w, ← Category.assoc, Over.w]
  · intro σ τ hσ h ht hb
    refine (X.actual_gal l i _ σ).trans (intertwine _ _ (a.sq.hom_ext ?_ ?_))
    · change c.top ≫ a.top = h ≫ c.top ≫ a.top
      rw [hc, ht]
    · change (c.top ≫ (X.change _).obj.hom) ≫ sp σ = h ≫ c.top ≫ (X.change _).obj.hom
      rw [c.sq.w, ← Category.assoc h, hb, Category.assoc, Category.assoc,
        ← sp_comp, ← sp_comp, show r.comp σ = τ.comp r from RingHom.ext hσ]

end BaseOver

/-- Galois restriction along field extension. -/
lemma BaseOver.res {K : Type} [Field K] [CharZero K] {f : ClosureHom F K}
    {Y : Var K} (b : X.BaseOver f.base Y) :
    ((X.rep l i).galRes f).Iso (Y.rep l i) := by
  let c := Y.changeOver (algebraMap K (AlgClosure K))
  obtain ⟨e,_,he⟩ := (b.trans c).identify l i f.bar (RingHom.ext f.commutes)
  let t : X.raw l i ≃ₗ[ℚ_[l]] Y.raw l i := e.trans (Y.actual l i _).symm
  refine ⟨FRep.Equiv.mkOf _ _ (t.baseChange _ _ _ _) ?_⟩
  intro σ
  have h : Matches t ((X.raw l i).ρ (f.galMap σ)) ((Y.raw l i).ρ σ) :=
    (he _ σ (f.bar_galMap σ) (Y.galMap σ) rfl rfl).trans (Y.actual_gal l i _ σ).symm
  exact h.base _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
