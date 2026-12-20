module
public import OAI.NumberTheory.HeckeWeil.T.Cool.Slope
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale

/-!
# Price degeneration with prescribed scalar degeneration

Based on OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent; treats near and far limits uniformly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (IsBlock soft scaleBot)
open Filter Topology
open scoped Classical OAI.NumberTheory.ExtendedRiemannHypothesis

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

namespace Cool

variable {R F : Type} [CommRing R] [Field F] {s : Side}

/-- A cold degeneration at specified end of scale ray. -/
structure Quench (R : Type) [CommRing R] {K : Type} [Field K] (C : Tariff K)
    (F : Type) [Field F] (s : Side) where
  nonarch : ¬ C.arch
  i : R →+* K
  j : R →+* F
  surj : Function.Surjective j
  scalar (r : R) : Tendsto (fun t => scaleBot t⁻¹ (C.scalar (i r)))
    s.filter (𝓝 ((Tariff.cold F).scalar (j r)))

namespace Quench

variable (D : Quench R C F s) (P : Price E C)

lemma mass (T : X → R) :
    Tendsto (fun t => scaleBot t⁻¹ (C.mass (D.i ∘ T))) s.filter
      (𝓝 ((Tariff.cold F).mass (D.j ∘ T))) := by
  let := Fintype.ofFinite X
  rw [(Tariff.cold F).mass_eq, (Tariff.cold F).c_nonarch not_false]
  have h := ((OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft (I := X) (le_refl 0)).tendsto _).comp
    (tendsto_pi_nhds.mpr (fun x => D.scalar (T x)))
  refine h.congr' ?_
  filter_upwards [s.pos] with t ht
  rw [Tariff.mass_eq, C.c_nonarch D.nonarch, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_soft (inv_pos.mpr ht), mul_zero]
  rfl

/-- Price with placement zoomed and quote divided by zoom. -/
def rate (L : Layout E X) (T : X → R) (a : ℝ) :=
  scaleBot a⁻¹ (P.val (L.map (a • ·)) (D.i ∘ T))

/-- Quenched limit. -/
def quoteLim (L : Layout E X) (T : X → R) :=
  (Tariff.cold F).mass (D.j ∘ T) + ↑(s.bound (diff P L (D.i ∘ T)))

lemma limit (L : Layout E X) (T : X → R) :
    Tendsto (D.rate P L T) s.filter (𝓝 (D.quoteLim P L T)) :=
  ((D.mass T).add ((WithBot.continuous_coe.tendsto _).comp
    (diff_limit P L _ D.nonarch s))).congr (fun r => (decompose P L _ D.nonarch r).symm)

lemma eq_bot (L : Layout E X) (T : X → R) :
    D.quoteLim P L T = ⊥ ↔ D.j ∘ T = 0 := by simp [quoteLim]

variable (L : Layout E X) {I : Type} [Fintype I]

lemma sum {z : Finset E} (hs : z.Nonempty) (hL : L.supp ⊆ z)
    (T : I → X → R) :
    let rhs := soft (width z) (fun i => D.quoteLim P L (T i))
    D.quoteLim P L (∑ i, T i) ≤ rhs ∧
    (IsBlock z L (fun i => D.i ∘ T i) → D.quoteLim P L (∑ i, T i) = rhs) := by
  have step : ∀ a : ℝ, 0 < a →
      let rhs := soft (width z) (fun i => D.rate P L (T i) a)
      D.rate P L (∑ i, T i) a ≤ rhs ∧
      (IsBlock z L (fun i => D.i ∘ T i) → D.rate P L (∑ i, T i) a = rhs) := by
    intro a ha
    have haL : (L.map (a • ·)).supp ⊆ (z.image (a • ·) : Finset E) := by
      simpa using Set.image_mono (f := (a • ·)) hL
    have hi : (D.i ∘ ∑ i, T i) = ∑ i, D.i ∘ T i := by ext; simp
    dsimp only [rate]
    have haW : width z = a⁻¹ * width (z.image (a • ·)) := by
      rw [width_smul, abs_of_pos ha, inv_mul_cancel_left₀ ha.ne']
    rw [haW, ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_soft (inv_pos.mpr ha), hi]
    constructor
    · apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono (inv_pos.mpr ha).le
      simpa [Tariff.pad, C.c_nonarch D.nonarch] using
        (P.fold (hs.image _)).bound haL (fun i => D.i ∘ T i)
    · intro h
      apply congrArg
      rw [show width (z.image (a • ·)) = width (z.image (a • ·)) + C.c by
        simp [C.c_nonarch D.nonarch]]
      refine P.direct (hs.image _) haL ?_
      intro z hz i j x y he
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.mp hz
      exact h z hz' i j x y (he z rfl)
  intro rhs
  have hr : Tendsto (fun a => soft (width z) (fun i => D.rate P L (T i) a))
      s.filter (𝓝 rhs) :=
    ((OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft (width_nonneg z)).tendsto _).comp
      (tendsto_pi_nhds.mpr (fun i => D.limit P L (T i)))
  constructor
  · refine le_of_tendsto_of_tendsto (D.limit P L _) hr ?_
    filter_upwards [s.pos] with a ha
    exact (step a ha).1
  · intro h
    refine tendsto_nhds_unique_of_eventuallyEq (D.limit P L _) hr ?_
    filter_upwards [s.pos] with a ha
    exact (step a ha).2 h

variable (T : X → R)

variable {T} in
lemma descend {T' : X → R} (h : D.j ∘ T = D.j ∘ T') :
    D.quoteLim P L T = D.quoteLim P L T' := by
  have step {T T' : X → R} (h : D.j ∘ T = D.j ∘ T') : D.quoteLim P L T ≤ D.quoteLim P L T' := by
    have hs := Finset.insert_nonempty 0 L.finite_supp.toFinset
    have hbot : D.quoteLim P L (T - T') = ⊥ := (D.eq_bot ..).mpr (by
      funext x
      rw [Function.comp_apply, Pi.sub_apply, map_sub]
      exact sub_eq_zero.mpr (congrFun h x))
    have hl := (D.sum P L hs (by simp) ![T', T - T']).1
    rw [Fin.sum_univ_two, soft_single _ 0] at hl
    · simpa using hl
    · intro i hi; fin_cases i
      · contradiction
      · exact hbot
  exact le_antisymm (step h) (step h.symm)

lemma scale {a : ℝ} (ha : 0 < a) :
    D.quoteLim P (L.map (a • ·)) T = scaleBot a (D.quoteLim P L T) := by
  apply tendsto_nhds_unique_of_eventuallyEq (D.limit P _ _)
    (((OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot ha).tendsto _).comp ((D.limit P L T).comp (s.mul ha)))
  refine Eventually.of_forall fun b => ?_
  simp only [Function.comp_apply, rate, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_rev,
    mul_inv_cancel_left₀ ha.ne', ← Layout.map_comp, Function.comp_def, smul_smul]

end Quench
end Cool

end OAI.NumberTheory.HeckeWeil.T
