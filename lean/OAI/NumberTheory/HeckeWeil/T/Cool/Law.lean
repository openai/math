module
public import OAI.NumberTheory.HeckeWeil.T.Cool.Price
public import OAI.NumberTheory.HeckeWeil.T.Basic.Law

/-!
# Pushing laws through end limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

namespace Cool

variable {R F : Type} [CommRing R] [Field F] {s : Side}

namespace Quench

variable (D : Quench R C F s)

lemma cyl_coord (L : Layout E X) (U : X → F) :
    Price.Cyl (fun P => (D.cold P).real L U) := by
  let : MeasurableSpace (Price E C) := MeasurableSpace.comap Price.coords inferInstance
  let T := D.lift ∘ U
  change Measurable (fun P =>
    ((Tariff.cold F).mass (D.j ∘ T) + ↑(s.bound (diff P L (D.i ∘ T)))).unbotD 0)
  cases (Tariff.cold F).mass (D.j ∘ T) with
  | bot => simp only [WithBot.bot_add]; exact measurable_const
  | coe a =>
    simp only [← WithBot.coe_add]
    change Measurable (fun P => a + s.bound (diff P L (D.i ∘ T)))
    apply measurable_const.add
    obtain ⟨x, hx⟩ := s.filter.exists_seq_tendsto
    refine measurable_of_tendsto_metrizable
      (f := fun n P => diff P L (D.i ∘ T) (x n)) (fun n => ?_)
      (tendsto_pi_nhds.mpr fun P => (diff_limit P L _ D.nonarch s).comp hx)
    have h : Measurable (Price.coords (E := E) (C := C)) := measurable_iff_comap_le.mpr le_rfl
    have m (r) : Measurable (fun P => ray P L (D.i ∘ T) r) :=
      measurable_pi_iff.mp h ⟨X, L.map (r • ·), _⟩
    simp only [diff, slope_def_field]
    exact ((m _).sub (m _)).div_const _

lemma cyl_comp {f : Price E (Tariff.cold F) → ℝ} (hf : Price.Cyl f) :
    Price.Cyl (f ∘ D.cold) := by
  let : MeasurableSpace (Price E C) := MeasurableSpace.comap Price.coords inferInstance
  exact Measurable.comp hf (measurable_comap_iff.mpr
    (measurable_pi_iff.mpr fun x => D.cyl_coord x.L x.T))

/-- Quenched law. -/
def law (L : Law E C) : Law E (Tariff.cold F) where
  support := D.cold '' L.support
  nonempty := L.nonempty.image _
  avg := L.avg.comp (LinearMap.funLeft ℝ ℝ D.cold)
  const := L.const
  mono hf hg h := L.mono (hf.comp _) (hg.comp _) fun _ hp => h _ (Set.mem_image_of_mem _ hp)
  dct hc hb hl := L.dct (fun n => D.cyl_comp (hc n))
    (hb.imp fun _ h n P => h n (D.cold P)) (fun P => hl (D.cold P))

lemma law_exact (L : Law E C) : (D.law L).Exact := by
  rintro _ ⟨P, _, rfl⟩
  exact ⟨D.ice P, rfl⟩

end Quench
end Cool

end OAI.NumberTheory.HeckeWeil.T
