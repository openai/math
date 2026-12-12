module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Analyticity
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar

/-!
# Series families with regular coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter _root_.Topology

variable {X : Type} [Var X] [QForm X]
variable {D : Type} [TopologicalSpace D] [Plots D]

open PowerSeries

def tip (d : D) : Filter (D × ℂ) := 𝓝 d ×ˢ 𝓝[≠] 0
omit [Plots D] in

instance (d : D) : NeBot (tip d) := by unfold tip; infer_instance

def rim (u : D → X) (x : X) : Filter (D × ℂ) :=
  (comap u (qnhds x)).bind tip

omit [Plots D] in
lemma rim_iff {u : D → X} {x} {p : D × ℂ → Prop} :
    (∀ᶠ z in rim u x, p z) ↔
    (∀ᶠ d in comap u (qnhds x), ∀ᶠ z in tip d, p z) := Iff.rfl

/-- RegularSeries: extends above the boundary with qbar-regular coefficients. -/
structure RegularSeries (u : D → X) (f : D × ℂ → ℂ) : Prop where
  hol (d) : HolAt f (d,0)
  reg (n) : ∃ a : X → ℂ, QMorph a ∧ ∀ d,
    coeff n (taylorSeries 0 (Function.curry f d)) = a (u d)

namespace RegularSeries
variable {u : D → X} {f g : D × ℂ → ℂ}

open Function

lemma slice (hf : RegularSeries u f) (d) : AnalyticAt ℂ (curry f d) 0 :=
  holAt_iff.mp ((hf.hol d).comp (regAt_const.prodMk regAt_id))

lemma add (hf : RegularSeries u f) (hg : RegularSeries u g) : RegularSeries u (f+g) where
  hol d := (hf.hol d).add (hg.hol d)
  reg n := by
    obtain ⟨a,qa,ea⟩ := hf.reg n
    obtain ⟨b,qb,eb⟩ := hg.reg n
    refine ⟨a+b,qa.add qb,fun d => ?_⟩
    change coeff n (taylorSeries 0 (curry f d + curry g d)) = _
    rw [taylorSeries_add (hf.slice d) (hg.slice d),map_add,ea,eb]
    rfl

lemma mul (hf : RegularSeries u f) (hg : RegularSeries u g) : RegularSeries u (f*g) where
  hol d := (hf.hol d).mul (hg.hol d)
  reg n := by
    choose a qa ea using hf.reg
    choose b qb eb using hg.reg
    refine ⟨fun x => ∑ p ∈ Finset.antidiagonal n, a p.1 x * b p.2 x,
      .finset_sum _ (fun _ _ => (qa _).mul (qb _)),fun d => ?_⟩
    change coeff n (taylorSeries 0 (curry f d * curry g d)) = _
    rw [taylorSeries_mul (hf.slice d) (hg.slice d),coeff_mul]
    simp only [ea,eb]

lemma const (a : qbar) : RegularSeries u (fun _ => (a : ℂ)) where
  hol _ := regAt_const
  reg n := by
    unfold Function.curry
    simp only [taylorSeries_const,coeff_C]
    split
    · exact ⟨_,.const_qbar a,fun _ => rfl⟩
    · exact ⟨_,.zero,fun _ => rfl⟩

lemma eval {ι : Type} {f : D × ℂ → ι → ℂ}
    (h : ∀ i, RegularSeries u (fun p => f p i)) (g : MvPolynomial ι qbar) :
    RegularSeries u (fun p => MvPolynomial.aeval (f p) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.mul (h i)

end RegularSeries
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
