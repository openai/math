module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Shifting and restricting convergent jets

Helpers used for flows on windows with varying time centers.

`CvJet k f x f₀ x₀` does *not* require `x` converging to `x₀`. So jets
can be translated in the input along with their basepoint, and in a
composition the inside function only needs to match some limit after
an output translation (corresponding to the outside function's basepoint
translation). See `comp_shift`. This also lets us restrict inputs on
either side of a product without assuming any basepoint convergence.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet

set_option autoImplicit false

open Filter Topology

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ : Type} [Axes E ι]
  {k : ℕ∞} {x : ℋ E} {x₀ : E}

section
variable {f : ℋ (E → F)} {f₀ : E → F} {y a : ℋ E}

lemma tape_lim {n : ℕ} (h : CvJet n f x f₀ x₀) : Cv (tape n f x) (tape n f₀ x₀) := /-impl-/
  tendsto_pi_nhds.mpr fun v => h.cv v (by exact_mod_cast v.property)

lemma translate (hf : CvJet k f x f₀ x₀) (he : Ev (y+a = x)) :
    CvJet k (fun z => f (z+a)) y f₀ x₀ := /-impl-/ by
  refine ⟨fun n hn => ?_, hf.reg, fun w hw => (hf.cv w hw).congr_ev ?_⟩
  · evt [hf.uc n hn, he] with h e
    rw [← e] at h
    exact h.comp y (contDiffAt_id.add contDiffAt_const)
  · evt [he]; rw [← he, pds_comp_add_right]

lemma translate_iff (he : Ev (y+a = x)) :
    CvJet k (fun z => f (z+a)) y f₀ x₀ ↔ CvJet k f x f₀ x₀ := /-impl-/ by
  refine ⟨fun h => ?_, fun h => h.translate he⟩
  have he' : Ev (x + -a = y) := by evt [he]; rw [← he, add_neg_cancel_right]
  simpa only [neg_add_cancel_right] using h.translate he'

lemma periodic_iff {d : ℋ E} (hp : Ev (Function.Periodic f d)) (e : Ev (x+d = y)) :
    CvJet k f x f₀ x₀ ↔ CvJet k f y f₀ x₀ := /-impl-/ by
  have eq : Ev ((fun z => f (z+d)) =ᶠ[𝓝 x] f) := hp.mono fun h => Eventually.of_forall h
  rw [← translate_iff e]
  exact ⟨fun h => h.congr eq .rfl, fun h => h.congr (eq.mono fun h => h.symm) .rfl⟩

/-- Undo subtraction of a period in the argument point. -/
lemma roll_period (h : CvJet k f (x-a) f₀ x₀) (he : Ev (Function.Periodic f a)) :
    CvJet k f x f₀ x₀ := /-impl-/
  (periodic_iff he (Ev.all (sub_add_cancel x a))).mp h

lemma sub_id (hx : Cv (x-a) x₀) :
    CvJet k (fun z => z-a) x (fun z => z) x₀ := /-impl-/ by
  simp only [sub_eq_add_neg] at hx ⊢
  exact (CvJet.id hx).translate (by evt []; rfl)

lemma comp_shift [Axes F κ] [Fintype κ]
    {g : ℋ (F → G)} {g₀ : F → G} {b : ℋ F}
    (hg : CvJet k g (f x) g₀ (f₀ x₀))
    (hf : CvJet k (fun z => f z - b) x f₀ x₀) :
    CvJet k (g ∘ f) x (g₀ ∘ f₀) x₀ := /-impl-/ by
  have he : Ev (f x - b + b = f x) := by evt []; rw [sub_add_cancel]
  simpa only [Function.comp_def, sub_add_cancel] using (hg.translate he).comp hf

end

/-- Precompose with a linear map, still not assuming the input point converges. -/
lemma preClm [Axes F κ] [Fintype κ] (L : E →L[ℝ] F) {f : ℋ (F → G)} {g : F → G}
    (h : CvJet k f (L x) g (L x₀)) :
    CvJet k (fun y => f (L y)) x (fun y => g (L y)) x₀ := /-impl-/ by
  have hx : Cv (x - (x-x₀)) x₀ := by simp only [sub_sub_cancel]; exact cv_const
  refine CvJet.comp_shift (f := fun y => L y) (f₀ := fun y => L y) h
    (b := L (x-x₀)) ?_
  simpa only [map_sub] using (sub_id (k := k) hx).clm L

variable [Axes F κ] [Fintype ι] [Fintype κ]
  {y : ℋ F} {y₀ : F}
  {f : ℋ (E × F → G)} {f₀ : E × F → G}

lemma left (hf : CvJet k f (x, y) f₀ (x₀, y₀)) :
    CvJet k (fun z => f (z, y)) x (fun z => f₀ (z, y₀)) x₀ := /-impl-/ by
  have hx : Cv (x - (x-x₀)) x₀ := by simp only [sub_sub_cancel]; exact cv_const
  have hy : Cv (y - (y-y₀)) y₀ := by simp only [sub_sub_cancel]; exact cv_const
  exact CvJet.comp_shift (f := fun z => (z, y)) (f₀ := fun z => (z, y₀)) hf
    (b := (x-x₀, y-y₀)) ((sub_id hx).prodMk (CvJet.const hy))

lemma right (hf : CvJet k f (x, y) f₀ (x₀, y₀)) :
    CvJet k (fun z => f (x, z)) y (fun z => f₀ (x₀, z)) y₀ := /-impl-/ by
  have hx : Cv (x - (x-x₀)) x₀ := by simp only [sub_sub_cancel]; exact cv_const
  have hy : Cv (y - (y-y₀)) y₀ := by simp only [sub_sub_cancel]; exact cv_const
  exact CvJet.comp_shift (f := fun z => (x, z)) (f₀ := fun z => (x₀, z)) hf
    (b := (x-x₀, y-y₀)) ((CvJet.const hx).prodMk (sub_id hy))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
