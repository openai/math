module

public import OAI.NumberTheory.HeckeWeil.Prism.Bell.Extra
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)

variable {u : Finset Site} {K I : Type} [Field K]
variable {T : Tariff K} [Quiet T] [Price.ScoreRules] [SaleAPI]

/-- Single index shared across sites. -/
@[reducible] def ghz (K : Type) [One K] (hu : u.Nonempty) (s : I → ℝ) : Feat K where
  X := I
  v := View.copies u id
  sep := fun _ _ h => h _ hu.choose_spec
  s := s
  hs := .site hu.choose (fun _ _ h => congrArg s (h hu.choose_spec))
  val _ := 1

variable (P : Price Site T) (hu : u.Nonempty)

lemma ghz_Fin [Fintype I] (s : I → ℝ) :
    sale P (ghz K hu s) = costEmb (soft (width u) (fun i => (s i : WithBot ℝ))) := by
  rw [sale_finite, Feature.score]
  have := Quiet.full T
  have e := P.score_ghz hu s (fun _ => 1)
  rw [show Fintype.ofFinite I = (inferInstance : Fintype I) from Subsingleton.elim ..] at e
  apply congrArg costEmb
  simpa [Tariff.c, Quiet.ultra] using e

lemma ghz_hasSum [Nonempty I] (hw : 0 < width u) {s : I → ℝ} {v : ℝ}
    (h : HasSum (fun i => Real.exp (s i / width u)) v) :
    sale P (ghz K hu s) = ((width u * Real.log v : ℝ) : EReal) := by
  let F (t : Finset I) := ghz K hu (fun i : t => s i)
  let f (t : Finset I) := ∑ i ∈ t, Real.exp (s i / width u)
  let i : I := Classical.ofNonempty
  have hv : 0 < v := (Real.exp_pos _).trans_le
    ((h.summable.le_tsum i (by intros; positivity)).trans_eq h.tsum_eq)
  have lim : Tendsto (fun t => sale P (F t)) atTop (𝓝 ((width u * Real.log v : ℝ) : EReal)) := by
    have g : Tendsto f atTop (𝓝 v) := h
    refine (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul (g.log hv.ne'))).congr' ?_
    filter_upwards [eventually_finset_mem_atTop i] with t hi
    have hf : 0 < f t := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, hi⟩
    rw [ghz_Fin, soft, ite_eq_right hw.ne']
    simp_rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, mul_comm (width u)⁻¹, ← div_eq_mul_inv]
    rw [show (∑ x : t, Real.exp (s x / width u)) = f t from
      Finset.sum_coe_sort t (fun x => Real.exp (s x / width u)),
      OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero hf.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]
    rfl
  apply le_antisymm
  · refine iSup_le fun b => ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop (b.val : Finset I)] with t ht
    change costEmb _ ≤ _
    rw [← sale_finite, ← Bell.scalar_le]
    refine Bell.select (fun x => ⟨x.1, ht x.2⟩)
      (fun _ _ _ h ha => Subtype.mk.inj (h ha)) ?_ (fun _ => rfl) (fun _ _ => le_rfl)
    exact fun _ _ h => let ⟨x, e⟩ := h hu.choose; ⟨x, (e hu.choose_spec).symm⟩
  · refine le_of_tendsto lim (Eventually.of_forall fun t => Bell.scalar_le.mp ?_)
    refine Bell.select Subtype.val
      (fun _ _ _ h ha => Subtype.ext (h ha)) ?_ (fun _ => rfl) (fun _ _ => le_rfl)
    exact fun _ _ h => let ⟨x, e⟩ := h hu.choose; ⟨x, (e hu.choose_spec).symm⟩

end OAI.NumberTheory.HeckeWeil.Prism
