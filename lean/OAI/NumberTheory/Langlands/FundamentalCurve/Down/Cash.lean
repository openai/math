module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Prism

/-! Transport of signed moments to Ward readings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Gram MeasureTheory Var Set

variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {μ : Measure Ω} {ν : Measure Ψ} {i : Ω → Ψ}

section
variable (m : MeasurePreserving i μ ν)
include m

private theorem avg {f : Ψ → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂ν = ∫ x, f (i x) ∂μ := by
  rw [← m.map_eq]
  exact integral_map m.measurable.aemeasurable hf.aestronglyMeasurable

private theorem lp {f : Ψ → ℝ} (hf : Measurable f) :
    MemLp f 2 ν ↔ MemLp (f ∘ i) 2 μ := by
  rw [← m.map_eq]
  exact memLp_map_measure_iff hf.aestronglyMeasurable m.measurable.aemeasurable

variable {a β : ℝ} {g T : Ψ → Triple} (hg : Measurable g) (hT : Measurable T)
include hg hT

private theorem cal (fin : (range T).Finite)
    (h : Calibrated a μ (g ∘ i) (T ∘ i)) :
    Calibrated a ν g T where
  meas_g := hg
  meas_T := hT
  finite_T := fin
  second_g j := by rw [lp m]; exact h.second_g j; fun_prop
  mean_g j := by rw [avg m]; exact h.mean_g j; fun_prop
  mean_T j := by rw [avg m]; exact h.mean_T j; fun_prop
  det := by rw [avg m]; exact h.det; unfold form; fun_prop
  covar j k := by rw [avg m]; exact h.covar j k; fun_prop

private theorem shift {v : Ψ → ℝ} (hv : Measurable v)
    (h : Signed a β μ (g ∘ i) (T ∘ i) (v ∘ i)) :
    Signed a β ν g T v where
  second := (lp m hv).mpr h.second
  mean := (avg m hv).trans h.mean
  le := by
    rw [avg m, avg m]
    · exact h.le
    · unfold bracket form
      fun_prop
    · fun_prop

end

variable {M : ModeAlg} {Λ I J : Type} [MeasurableSpace Λ] [Fintype I] [Fintype J]

def Ward.Flush (τ : Λ → Triple) (law : Measure (Ward M Λ I)) : Prop :=
  Cash M τ law Prod.fst (Ward.read 1)

variable {τ : Λ → Triple} {law : Measure (Ward M Λ I)}

theorem Ward.flush_of [Finite Λ] (hτ : Measurable τ)
    {read : Ω → Ward M Λ I} (mp : MeasurePreserving read μ law)
    (cash : Cash M τ μ (Prod.fst ∘ read) (fun x => Ward.read 1 x ∘ read)) :
    Ward.Flush τ law := by
  let g := fun w : Ward M Λ I => Record.g w.1
  let T := fun w : Ward M Λ I => Record.t τ w.1
  have hg : Measurable g := Record.meas_g.comp measurable_fst
  have hT : Measurable T := (Record.meas_t hτ).comp measurable_fst
  have fin : (range T).Finite :=
    (finite_range (fun f : I → Λ => ∑ i, τ (f i))).subset
      (by rintro _ ⟨w,rfl⟩; exact ⟨w.1.1,rfl⟩)
  exact ⟨cal mp hg hT fin cash.cal, fun x hx =>
    shift mp hg hT (Ward.meas ..) (cash.signed x hx)⟩

omit [Fintype I] [Fintype J] in
theorem pad_one (e : I ≃ J) {A : Type} [Zero A] [One A] :
    pad e.toEmbedding (1 : I → A) = 1 := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact pad_apply e.toEmbedding 1 i

theorem Ward.Flush.perm [Finite Λ] (hτ : Measurable τ) (e : I ≃ J)
    {law' : Measure (Ward M Λ J)}
    (mp : MeasurePreserving (Ward.pull e.toEmbedding) law' law)
    (h : Ward.Flush τ law') :
    Ward.Flush τ law := by
  change Cash .. at h
  refine Ward.flush_of hτ mp ?_
  have g : Record.g ∘ Prod.fst ∘ (Ward.pull e.toEmbedding : Ward M Λ J → _) =
      Record.g ∘ Prod.fst :=
    funext fun _ => e.sum_comp _
  have t : Record.t τ ∘ Prod.fst ∘ (Ward.pull e.toEmbedding : Ward M Λ J → _) =
      Record.t τ ∘ Prod.fst :=
    funext fun w => e.sum_comp (fun i => τ (w.1.1 i))
  constructor
  · rw [g,t,Fintype.card_congr e]
    exact h.cal
  · intro x hx
    rw [g,t,Fintype.card_congr e,
      show Ward.read 1 x ∘ Ward.pull e.toEmbedding =
          (Ward.read 1 (pad e.toEmbedding x) : Ward M Λ J → _) by
        funext w; rw [Function.comp_apply,Ward.read_pull,pad_one]]
    apply h.signed
    intro j
    obtain ⟨i,rfl⟩ := (show Function.Surjective e.toEmbedding from e.surjective) j
    rw [pad_apply]
    exact hx i

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
