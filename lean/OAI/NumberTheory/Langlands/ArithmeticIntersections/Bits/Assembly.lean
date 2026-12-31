module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Extension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Fair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.RealizationConstruction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.StockBridge
import OAI.NumberTheory.Langlands.BundleSize

/-!
# Fair bits on the evaluation space
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped _root_.Topology ENNReal

open Arith Cardinal

private lemma dense_size {X Y : Type} [MetricSpace Y] {f : X → Y} (h : DenseRange f) :
    #Y ≤ #X ^ ℵ₀ := by
  have hex (y : Y) : ∃ x : ℕ → X, Tendsto (f ∘ x) atTop (𝓝 y) := by
    obtain ⟨s,r,t⟩ := mem_closure_iff_seq_limit.mp (h y)
    choose x hx using r
    exact ⟨x, (show f ∘ x = s from funext hx).symm ▸ t⟩
  choose x hx using hex
  have hi : Function.Injective x := fun y z e => tendsto_nhds_unique (hx y) (e.symm ▸ hx z)
  simpa using mk_le_of_injective hi

variable {R : Arith} {Λ : Cardinal} [LMS.CompletionTheory.{0}]

lemma local_size (hc : R.EC Λ) (v : R.Place) (A : Row R.B) :
    #(v.system A) ≤ Λ := by
  have him : ℵ₀ ≤ Λ := (aleph0_lt_continuum.trans hc.large.continuum_lt).le
  have hi : Function.Injective (fun x : v.Lat A.bdl => x.form.rep) := by
    intro x y h
    apply Place.Lat.ext
    rw [← x.form.form_rep, ← y.form.form_rep]
    have aux {a b : R.Bundle} (h : a = b) : HEq a.form b.form := by cases h; rfl
    exact eq_of_heq (aux h)
  have hb := (mk_le_of_injective hi).trans (hc.size.bdl him).obj
  exact (dense_size (v.denseRange_pt A)).trans
    ((power_le_power_right hb).trans hc.large.power_aleph0.le)

theorem law_fair [HullAPI] [QExtendAPI] [QevalAPI] [LMS.RevalueAPI.{0}]
    [LMS.HaveSections.{0,0}] [LMS.HaveAggregation.{0,0}]
    (hc : R.EC Λ) (hr : R.Abounds) (v : R.Place) :
    ∃ b : Λ.ord.ToType → Set v.Eval, Fair v.law b := by
  have hu : ∀ e : v.Eval, e.system.UnitScalar := QevalAPI.unit
  have hp := QevalAPI.paste hc hr v
  have hs := (v.sections.scalars_iff_surjective_unitVar hu).mp (hp.scalars hu)
  have hv := vault_ec hc hr v (show #Λ.ord.ToType ≤ Λ by simp)
  obtain ⟨s,h⟩ := exists_stock v.sections.toDisintegration hu hv
  refine generation h ?_ (fun i => mk_Iio_lt i (by simp)) ?_
  · simpa using aleph0_lt_continuum.trans hc.large.continuum_lt
  · simpa using (mk_le_of_surjective hs).trans (local_size hc v 1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
