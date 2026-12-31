module

public import OAI.NumberTheory.Langlands.Bose.Single
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limits and profile excess -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology

variable {E : Type}

def delta (f g : E → ℝ) (z : E) : ℝ := max (f z) (g z) - g z

theorem delta_nonneg (f g : E → ℝ) (z) : 0 ≤ delta f g z :=
  sub_nonneg.mpr (le_max_right ..)

theorem delta_le {f g f' g' : E → ℝ} (h : f ≤ f') (k : g' ≤ g) : delta f g ≤ delta f' g' := by
  intro z
  specialize h z; specialize k z
  unfold delta; grind

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {p : Price E K} {s : Back E K A} {x y : Sheet E A}

theorem Pays.limit {ι : Type} {l : Filter ι} [l.NeBot] {c : ι → ℝ} {d : ℝ}
    (t : Tendsto c l (𝓝 d)) (h : ∀ᶠ i in l, Pays p s x y (c i)) :
    Pays p s x y d := by
  intro z
  have cont (a : EReal) : Tendsto (fun i => a + c i) l (𝓝 (a+d)) := by
    induction a with
    | top => simp
    | bot => simp
    | coe a => simpa using EReal.tendsto_coe.mpr (t.const_add a)
  exact ge_of_tendsto (cont _) (h.mono fun _ hi => hi z)

theorem Pays.delta_limit [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (approx : ∀ᶠ ε in 𝓝[>] 0, Integrable (delta f (fun z => g z - ε)) μ ∧
      Pays p s x y (∫ z, delta f (fun z => g z - ε) z ∂μ)) :
    Pays p s x y (∫ z, delta f g z ∂μ) := by
  refine Pays.limit ?_ (approx.mono (fun _ a => a.2))
  obtain ⟨d, hd, i, _⟩ := (eventually_mem_nhdsWithin.and approx).exists
  refine tendsto_integral_filter_of_dominated_convergence _
    (approx.mono (fun _ a => a.1.1)) ?_ i ?_
  · filter_upwards [Ioo_mem_nhdsGT hd] with ε he
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (delta_nonneg ..)]
    exact delta_le le_rfl (fun _ => sub_le_sub le_rfl he.2.le) z
  · refine ae_of_all _ fun z => ?_
    have H : Continuous (fun ε => delta f (fun z => g z - ε) z) := by
      unfold delta; fun_prop
    simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Stage.Euclidean (σ : Stage E K) : Prop := σ.dist = fun v => ‖v‖

namespace Fan.Peak

variable {F G : Fan E} {o : AffineEnd E}

theorem delta_eq (h : G.Peak o) : delta G.prof (aff o) = G.prof - aff o := by
  ext z; rw [delta, max_eq_left (Fan.le_prof h.mem z)]; rfl

theorem delta_max [MeasurableSpace E] {μ : Measure E} (h : G.Peak o)
    (i : Integrable (delta G.prof (aff o)) μ) (j : Integrable (delta F.prof G.prof) μ) :
    (∫ z, delta (G ⊔ F).prof (aff o) z ∂μ) =
      (∫ z, delta G.prof (aff o) z ∂μ) + ∫ z, delta F.prof G.prof z ∂μ := by
  rw [← integral_add i j]
  congr 1; ext z
  simp only [delta, Fan.prof_max]
  have := Fan.le_prof h.mem z
  grind

end Fan.Peak
end OAI.NumberTheory.Langlands.Bose
