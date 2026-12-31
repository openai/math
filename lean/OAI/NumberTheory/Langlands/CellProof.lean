module

public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.ArchIndRegular

import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.IndSpec.Regular.Normalization
import OAI.LieTheory.Langlands.Prod
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.Continuity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Cell properties from geometric hypotheses

This file takes an open embedding describing a conull cell. We prove the
smooth chart property and the construction of sections supported compactly
in the cell (modulo P).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open Filter Topology
open scoped ContDiff

section Plot

open LieAlg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : WithTop ℕ∞} {x : E}

private lemma detect
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {g : E → V} (hc : ContinuousAt g x)
    {f : V → W} {L : V →L[ℝ] W} (hf : ContDiffAt ℝ ω f (g x))
    (hd : HasFDerivAt f L (g x)) (hi : Function.Injective L)
    (h : ContDiffAt ℝ n (f ∘ g) x) : ContDiffAt ℝ n g x := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨i, hi⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let I := i.toContinuousLinearMap
  have cf := I.contDiff.contDiffAt.comp _ hf
  have e : I.comp L = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) :=
    ContinuousLinearMap.ext (LinearMap.congr_fun hi)
  have d := I.hasFDerivAt.comp (g x) hd
  rw [e] at d
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hg : ContDiffAt ℝ n ((I ∘ f) ∘ g) x := I.contDiff.contDiffAt.comp x h
  have hi := (cf.to_localInverse d hn).of_le (show n ≤ ω from le_top)
  refine (hi.comp x hg).congr_of_eventuallyEq ?_
  exact (hc.eventually (cf.hasStrictFDerivAt' d hn).eventually_left_inverse).mono
    fun _ h0 => h0.symm

variable {G H : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [Group H] [TopologicalSpace H] [IsMatrixLie H]
  {p : E → H}

private lemma detect_one (a b : H →ₜ* G) (hi : Function.Injective (fun t => a t * b t))
    (hc : ContinuousAt p x) (hx : p x = 1)
    (h : PlotAt n (fun y => a (p y) * b (p y)) x) : PlotAt n p x := by
  let A := (LieAlg.map a).toLinearMap.toContinuousLinearMap
  let B := (LieAlg.map b).toLinearMap.toContinuousLinearMap
  have inj : Function.Injective ⇑(A+B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hX
    have ha : A X = -B X := eq_neg_of_add_eq_zero_left hX
    refine eq_of_exp_smul fun t => hi ?_
    dsimp only
    rw [← exp_map, ← exp_map]
    change exp (A (t • X)) * exp (B (t • X)) = _
    rw [map_smul, map_smul, ha, smul_neg, exp_neg]
    simp
  let f (X : LieAlg H) := log (exp (A X) * exp (B X))
  let Z := A.prod B
  have cf : ContDiffAt ℝ ω f 0 := by
    have c := contDiffAt_bch (G := G)
    rw [← map_zero Z] at c
    exact c.comp 0 Z.contDiff.contDiffAt
  have df : HasFDerivAt f (A+B) 0 := by
    have d := hasFDerivAt_bch (G := G)
    rw [← map_zero Z] at d
    exact d.comp 0 Z.hasFDerivAt
  have t : Tendsto p (𝓝 x) (𝓝 1) := hx ▸ hc
  have he : ContDiffAt ℝ n (fun y => f (log (p y))) x := by
    obtain ⟨-, h⟩ := h
    simp only [hx, map_one, mul_one, inv_one, one_mul] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [t.eventually eventually_exp_log] with y hy
    change log (exp (LieAlg.map a _) * exp (LieAlg.map b _)) = _
    rw [exp_map, exp_map, hy]
  refine ⟨hc, ?_⟩
  simp only [hx, inv_one, one_mul]
  have c : ContinuousAt (fun y => log (p y)) x := by
    simpa only [ContinuousAt, hx, log_one] using! tendsto_log.comp t
  rw [← show log (p x) = 0 by rw [hx, log_one]] at cf df
  exact detect c cf df inj he

variable {U : Type} [Group U] [TopologicalSpace U] [IsMatrixLie U]

private lemma plot_pair (a : H →ₜ* G) (b : U →ₜ* G)
    (he : IsEmbedding (fun t : H × U => a t.1 * b t.2))
    {p : E → H × U} (h : PlotAt n (fun y => a (p y).1 * b (p y).2) x) :
    PlotAt n p x := by
  have hc : ContinuousAt p x := he.isInducing.continuousAt_iff.mpr h.1
  let q y := ((p x).1⁻¹ * (p y).1, (p y).2 * (p x).2⁻¹)
  have hq : PlotAt n q x := by
    refine detect_one (a.comp (ContinuousMonoidHom.fst ..)) (b.comp (ContinuousMonoidHom.snd ..))
      he.injective ((continuousAt_const.mul hc.fst).prodMk (hc.snd.mul continuousAt_const))
      (Prod.ext (inv_mul_cancel _) (mul_inv_cancel _)) ?_
    change PlotAt n (fun y => a ((p x).1⁻¹ * (p y).1) * b ((p y).2 * (p x).2⁻¹)) x
    simp_rw [map_mul, mul_assoc]
    exact (plotAt_const _).mul (by simpa only [mul_assoc] using h.mul (plotAt_const _))
  simpa [q] using ((plotAt_const (p x).1).mul hq.fst).prodMk (hq.snd.mul (plotAt_const (p x).2))

end Plot

namespace IndSpec

open scoped Pointwise

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie P] [IsMatrixLie M]
  {s : IndSpec G P M} (d : s.Geometry) {U : Subgroup G} [IsMatrixLie U]
  (he : IsOpenEmbedding (s.mulMap U))

include d he

omit [IsMatrixLie M] in
private lemma plot_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x : E} {p : E → P × U}
    (h : PlotAt n (s.mulMap U ∘ p) x) : PlotAt n p x :=
  plot_pair ⟨s.emb, d.emb.continuous⟩ ⟨U.subtype, continuous_subtype_val⟩
    he.isEmbedding h

open LieAlg in
private lemma construct (τ : HilbRep M) {n : WithTop ℕ∞} (hn : n ≤ ∞) (f : U → τ)
    (hc : IsC n (fun x : M × U => τ.ρ x.1 (f x.2))) (hs : HasCompactSupport f) :
    ∃ F : G → τ, IsC n F ∧ s.Transforms τ F ∧
      (∀ u : U, F u = f u) ∧ ∀ g ∉ s.cell U, F g = 0 := by
  let F := Function.extend (s.mulMap U) (fun x : P × U =>
    (s.half x.1 : ℂ) • τ.ρ (s.proj x.1) (f x.2)) (fun _ => 0)
  have eq p (u : U) : F (s.emb p * u) = (s.half p : ℂ) • τ.ρ (s.proj p) (f u) :=
    he.injective.extend_apply _ _ (p,u)
  have nz g (hg : g ∉ s.cell U) : F g = 0 := Function.extend_apply' _ _ _ hg
  have tr : s.Transforms τ F := by
    intro p x
    by_cases hx : x ∈ s.cell U
    · obtain ⟨⟨q,u⟩, rfl⟩ := hx
      dsimp only [mulMap]
      rw [← mul_assoc, ← map_mul, eq, eq, map_mul, map_mul, map_mul, Complex.ofReal_mul,
        mul_smul, map_smul]
      rfl
    · have hx' : s.emb p * x ∉ s.cell U := by
        rintro ⟨⟨q,u⟩, e⟩
        apply hx
        refine ⟨(p⁻¹ * q, u), ?_⟩
        dsimp only [mulMap] at *
        rw [map_mul, map_inv, mul_assoc, e, inv_mul_cancel_left]
      rw [nz _ hx, nz _ hx', map_zero, smul_zero]
  refine ⟨F, isC_of_tsupport ?_, tr, fun u => by simpa using eq 1 u, nz⟩
  have supp : tsupport F ⊆ Set.range s.emb * ((↑) '' tsupport f) := by
    refine closure_minimal ?_ (d.emb.isClosed_range.mul_right_of_isCompact
      (hs.image continuous_subtype_val))
    intro x hx
    have hx' : x ∈ s.cell U := by_contra fun h => hx (nz _ h)
    obtain ⟨⟨p,u⟩, rfl⟩ := hx'
    refine ⟨_, ⟨p,rfl⟩, _, ⟨u, subset_closure ?_, rfl⟩, rfl⟩
    exact fun h => hx (by dsimp only [mulMap]; rw [eq, h, map_zero, smul_zero])
  intro g hg
  have hmem : g ∈ s.cell U := by
    obtain ⟨_, ⟨p,rfl⟩, _, ⟨u, -, rfl⟩, rfl⟩ := supp hg
    exact ⟨(p,u), rfl⟩
  let j (X : LieAlg G) := Function.invFun (s.mulMap U) (g * exp X)
  have ej : s.mulMap U ∘ j =ᶠ[𝓝 0] (fun X => g * exp X) := by
    filter_upwards [(tendsto_coord g).eventually_mem (he.isOpen_range.mem_nhds hmem)] with X hX
    exact Function.invFun_eq hX
  have pj : PlotAt n j 0 :=
    plot_cell d he ((plotAt_coord _ _).congr_of_eventuallyEq ej)
  let proj : P →ₜ* M := ⟨s.proj, d.proj⟩
  refine (((d.smooth_half.of_le hn).comp_plotAt pj.fst).smul
    (hc.comp_plotAt ((pj.fst.map proj).prodMk pj.snd))).congr_of_eventuallyEq ?_
  filter_upwards [ej] with X hX
  exact (congrArg F hX.symm).trans (eq _ _)

private lemma mkSection (τ : HilbRep M) (f : U → τ)
    (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ F : s.sections τ, (∀ u : U, F.val u = f u) ∧ ∀ g ∉ s.cell U, F.val g = 0 := by
  obtain ⟨F, h, t, e⟩ := construct d he τ (n := 0) (by simp) f
    (isC_zero.mpr (τ.continuous_ρ_apply continuous_fst (hc.comp continuous_snd))) hs
  exact ⟨⟨F, h.continuous, t⟩, e⟩

variable [s.Sound]

private lemma mkSmooth (τ : HilbRep M) (f : U → τ)
    (hc : Smooth (fun x : M × U => τ.ρ x.1 (f x.2))) (hs : HasCompactSupport f) :
    ∃ v, (∀ u : U, s.sect τ v u = f u) ∧ ∀ g ∉ s.cell U, s.sect τ v g = 0 := by
  obtain ⟨F, h, t, e⟩ := construct d he τ le_rfl f hc hs
  obtain ⟨v, rfl⟩ := s.exists_sect τ F h t
  exact ⟨v, e⟩

open _root_.MeasureTheory

omit d he

/-- Cell properties for regular specifications, given a conull open cell. -/
public theorem Regular.cellProps [Unimodular U] (d : s.Regular)
    (he : IsOpenEmbedding (s.mulMap U))
    (hc : ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
      ∀ᵐ g ∂μ, g ∈ s.cell U) :
    s.CellProps U := by
  obtain ⟨ψ, hψ, hψc, -, -, hψe⟩ := exists_smooth_tsupport_local (x := (1:U)) univ_mem
  have ψ1 : ψ 1 = 1 := hψe.self_of_nhds
  refine {
    isOpenEmbedding := he
    plot := fun _ _ _ h => plot_cell d.toGeometry he h
    dense := ?_
    conull := hc
    measure := d.exists_cell_measure he.injective hc
    mkSection := mkSection d.toGeometry he
    mkSmooth := mkSmooth d.toGeometry he
    eval_surjective := ?_
    nontrivial := ?_
  }
  · let := borel G
    have : BorelSpace G := ⟨rfl⟩
    exact Measure.dense_of_ae (hc Measure.haar)
  · intro τ v
    obtain ⟨w, hw, -⟩ := mkSmooth d.toGeometry he τ (fun u => ψ u • v.val) (by
      have e m u : τ.ρ m (ψ u • v.val) = ψ u • τ.ρ m v.val :=
        map_smul ((τ.ρ m).restrictScalars ℝ) _ _
      simp_rw [e]
      exact (hψ.comp_hom (ContinuousMonoidHom.snd M U)).smul
        (v.property.comp_hom (ContinuousMonoidHom.fst M U)))
      (hψc.smul_right (f' := fun _ => v.val))
    refine ⟨w, HilbRep.Smooth.ext ?_⟩
    simpa [ψ1, sect_one] using hw 1
  · intro τ h
    obtain ⟨v, hv⟩ := exists_ne (0 : τ)
    obtain ⟨F, hF, -⟩ := mkSection d.toGeometry he τ (fun u => ψ u • v)
      (hψ.continuous.smul continuous_const) (hψc.smul_right (f' := fun _ => v))
    refine ⟨s.encode τ F, s.encode τ 0, fun e => hv ?_⟩
    have hh := hF 1
    rw [ψ1, one_smul, s.encode_injective τ e] at hh
    exact hh.symm

end IndSpec
end OAI.NumberTheory.Langlands
