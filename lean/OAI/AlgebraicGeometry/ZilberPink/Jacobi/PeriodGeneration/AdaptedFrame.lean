module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart

/-!
# Soundness from fits, adapted Hodge frame, and sparsity

Adapts (with modifications) `OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Glow` horizontal/transverse
(in turn cf. `OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Drapery`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open scoped Matrix.Norms.Operator KaehlerDifferential

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
  {V : Panel 2 H n}
  {ω : Matrix n n Ω[H.A⁄ℚ]}
  {d : n → ℤ}

open FlagInterpolation

private lemma horizontal (fit : V.Fits ω) (sparse : ∀ i j, d i < d j - 1 → ω i j = 0)
    (g : Plot H) :
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (fun z => push (V.P (g.pt z)).val (std d)) 0 where
  rank p := Eventually.of_forall fun _ =>
    le_of_eq ((OAI.NumberTheory.Transcendence.MumfordTate.Spec.finrank_push (Units.isUnit _) _ _).trans
      (OAI.NumberTheory.Transcendence.MumfordTate.Spec.finrank_push (Units.isUnit _) _ _).symm)
  lift p _ hx := by
    obtain ⟨u,hu,rfl⟩ := hx
    let L : Matrix n n ℂ →L[ℂ] n → ℂ :=
      (Matrix.toLin'.toLinearMap.flip u).toContinuousLinearMap
    refine ⟨L ∘ fun z => (V.P (g.pt z)).val,
      ⟨(L.analyticAt _).comp (fit.analyticAt g.glass),
        Eventually.of_forall fun _ => ⟨u,hu,rfl⟩⟩, rfl, fun a => ?_⟩
    rw [fderiv_eq_smul_deriv, (L.hasFDerivAt.comp_hasDerivAt _ (fit.hasDerivAt g)).deriv]
    apply Submodule.smul_mem
    change _ *ᵥ u ∈ _
    rw [← mulVec_mulVec]
    refine ⟨_, mem_std.mpr (fun i hi => ?_), rfl⟩
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : d j < p
    · rw [mem_std.mp hu j hj,mul_zero]
    · change g.hit (ω i j) * _ = 0
      rw [sparse i j (by omega),map_zero,zero_mul]

lemma sound_of_adapted (fit : V.Fits ω)
    (sparse : ∀ i j, d i < d j - 1 → ω i j = 0)
    (flag : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) : V.Sound where
  cont := fit.cont
  fits := ⟨_,fit⟩
  alg p := by
    refine ⟨Matrix.diagonal (fun i => if d i < p then 0 else 1),?_,fun s => ?_⟩
    · rw [IsIdempotentElem, diagonal_mul_diagonal]
      congr 1
      funext i
      split <;> simp
    rw [flag,diagonal_map (map_zero _),mulVecLin_mul,LinearMap.range_comp]
    change (std d p).map (V.P s).val.mulVecLin = _
    congr 1
    ext x
    rw [mem_std]
    constructor
    · intro hx
      refine ⟨x,?_⟩
      funext i
      rw [mulVecLin_apply,mulVec_diagonal]
      split
      · rename_i h
        rw [hx i h,mul_zero]
      · rw [map_one,one_mul]
    · rintro ⟨y,rfl⟩ i h
      rw [mulVecLin_apply,mulVec_diagonal,ite_eq_left h,map_zero,zero_mul]
  griff := by
    intro g p v w der m
    have a : OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (fun z => (V.fiber (g.pt z)).F) 0 :=
      (funext (fun z => flag (g.pt z))).symm ▸ horizontal fit sparse g
    rw [← der.deriv, ← fderiv_apply_one_eq_deriv]
    exact OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal.fderiv_mem a (V.fiber _).opposed.antiF p v der.differentiableAt m 1

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
