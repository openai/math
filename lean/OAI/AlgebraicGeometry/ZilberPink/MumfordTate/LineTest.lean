module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TensorPower
public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations
public import OAI.NumberTheory.Transcendence.MumfordTate.A.DegreeBound
import all OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.UniformGenerators
import OAI.NumberTheory.Transcendence.MumfordTate.A.HodgeAssembly

/-!
# Bounding line tester syntax

Close adaptation of PeriodRelations Reconstruction `Test.line_cut`, `Test.wedge`,
GeometricPeriods Yard, and `exists_coeff_polys`. As in Yard, we reuse the IteratedPeriods
word-length and cut strategy directly; here we track stock explicitly.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups

open GeometricPeriods TPower OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

variable {n : Type} [DecidableEq n] [Fintype n]

lemma seed_stock (l : List n) : stock (Moment.seed l).e = 5*l.length+1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change 4 + stock (Moment.seed l).e + 1 = _
    rw [List.length_cons, ih]
    omega

lemma moment_stock (l : List n) (d) :
    stock (Moment.full l d).e = (5*l.length+2)*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change stock (Moment.full l d).e + stock (Moment.seed l).e + 1 = _
    rw [ih, seed_stock, mul_add]
    omega

lemma combo {k : ℕ} (l : List TensorExpr) (h : ∀ e ∈ l, stock e ≤ k) :
    stock (Test.combine l) ≤ (k+1)*l.length + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    change stock e + stock (Test.combine l) + 1 ≤ _
    rw [List.length_cons, mul_add]
    have := h.1
    omega

lemma wedge (n : Type) [DecidableEq n] [Fintype n] (e : TensorExpr) (p : ℕ) (hp : Fintype.card (e.idx n) ≤ p) :
    ∃ f, stock f ≤ ((stock e + 1)*p+1+1)*(p+1)+1 ∧ ∀ (G : Subgroup (GL n ℂ)) (S : Submodule ℂ (e.idx n → ℂ)),
      DefinedOver ℚ (SetLike.coe S) →
      (∀ g, g ∈ G ↔ MatStable (e.eval g).val S) → Test.Line G f := by
  refine ⟨Test.combine ((List.range (p + 1)).map (tensorPowerExpr e)), ?_, fun G S hS hG => ?_⟩
  · simpa only [List.length_map, List.length_range] using combo (k := (stock e + 1)*p+1)
      ((List.range (p + 1)).map (tensorPowerExpr e)) (by
        simp only [List.mem_map,List.mem_range]
        rintro _ ⟨r,h,rfl⟩
        rw [stock_tensorPowerExpr]
        gcongr
        omega)
  let i := route n e
  let r := Module.finrank ℂ S
  have hr : r ≤ Fintype.card (e.idx n) := by simpa using S.finrank_le
  apply Test.combine_spec (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨v, hv, hn, hw⟩ := hS.plucker_tensor r rfl
  refine Test.line_iff.mpr ⟨v ∘ i r, fun σ hσ => congrArg (· ∘ i r) (hv σ hσ),
    fun h => hn ((i r).surjective.injective_comp_right h), fun g => ?_⟩
  rw [hG, hw, eval_tensorPowerExpr, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr (fun _ => (i r).surjective.injective_comp_right.eq_iff.symm)

@[expose] public def yardstick (r b : ℕ) : ℕ :=
  let w := (5*r+2)*A3.connectedBound r b + 1
  let p := (r+2)^w
  ((w+1)*p+1+1)*(p+1)+1

public lemma line (n : Type) [DecidableEq n] [Fintype n] (b : ℕ) :
    ∃ e, stock e ≤ yardstick (Fintype.card n) b ∧
      ∀ M : MHS n, Reach M b → LineTest M.mt e := by
  let l : List n := Finset.univ.toList
  let d := A3.connectedBound (Fintype.card n) b
  let μ := Moment.full l d
  let e := μ.e
  let u := μ.input
  obtain ⟨f,bd,hf⟩ := wedge n e _ (dimensionBound n e)
  refine ⟨f,?_,fun M reach => Yard.line_of ?_⟩
  · simpa only [yardstick, e, μ, moment_stock, l, Finset.length_toList, Finset.card_univ] using bd
  let G := M.mt
  have := assemblyStepRatGenMHS
  have hc := Yard.cut reach
  have hG := M.definedOver_mt
  let H := G.map e.eval
  let x : e.idx n → ℂ := fun i => u i
  have hH : DefinedOver ℚ (SetLike.coe H) :=
    hG.image (fun σ _ => e.twist_eval σ)
  have hx : DefinedOver ℚ {x} :=
    definedOver_singleton_iff.mpr fun σ _ => funext fun _ => map_intCast σ _
  apply hf G (glOrbitSpan H {x}) (hH.glOrbitSpan hx)
  refine fun g => ⟨fun hg => matStable_glOrbitSpan H _ ⟨_, hg, rfl⟩, fun stable =>
    hc _ (fun p hp hd => ?_)⟩
  obtain ⟨v,rfl⟩ := (Moment.exists_expand_full_iff (l := l) (by simp [l]) d p).mpr hd
  have hv z : MvPolynomial.aeval (glEntries z) (μ.expand v) =
      (algebraMap ℚ ℂ ∘ v) ⬝ᵥ ((e.eval z).val *ᵥ x) :=
    (μ.aeval_expand z v).trans (by rw [← (Moment.works_full z l d).input_eq])
  rw [hv]
  refine eq_of_mem_glOrbitSpan H _ (stable (mem_glOrbitSpan _ _ rfl))
    (f := dotProductEquiv ℂ _ _) (g := 0) ?_
  rintro _ ⟨y, hy, rfl⟩ _ rfl
  exact (hv y).symm.trans (mem_GLRelations.mp hp y hy)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
