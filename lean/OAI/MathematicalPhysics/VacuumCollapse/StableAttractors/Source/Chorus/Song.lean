module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.Para
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.ParaBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize

-- internal

/-!
# High spatial estimates for the cusp

Under the hypotheses for the para residual, we also have good
spatial estimates for the cusp itself (a little below critical).
Here we use rolled-up spatially periodic representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus

set_option autoImplicit false

public section
noncomputable section

open ER Torus

/-- Periodization on the slice. -/
@[expose] def rolled {c : Config} (b : Chorus c) (lab : Bool) (L t : ℝ) : X 3 → Ten ℝ :=
  roll (Wave.slice (b.field lab L) t)

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P ι] [Fintype ι]
  {c : Config} {lab : Bool} {s : ℝ}

-- begin internal

section
open scoped Price
open scoped Accelerate FastAdditive
open Filter Topology

namespace Facet

omit [Fintype ι] in
/-- For supported fields a facet gives estimates on exactly the periodization. -/
private lemma rolled {G : Gauge} {k : ℕ∞} {M : Mask ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (P → X 3 → E)} {p : ℋ P} {cap : ℋ (ι → ℝ)} {a : ℋ ℝ}
    (hf : Facet G k s f p cap a M)
    (hp : Ev (∀ᶠ q in 𝓝 p, ∀ x, 2 < ‖x‖ → f q x = 0)) :
    Ev (Has s (roll (f p))) ∧ G.Sym k (fun q => Fld.bundle s (roll (f q))) p cap a M := by
  obtain ⟨u, hu, e⟩ := hf
  have he : Ev (∀ᶠ q in 𝓝 p, roll (f q) = (u q).val) := by
    evt [e, hp] with e h
    filter_upwards [e, h] with q e h
    funext x
    obtain ⟨j, hj⟩ := (existsUnique_cube x).exists
    have h' := le_add_of_le_of_nonneg (norm_le_of_mem_cube hj) zero_le_one
    rw [← per_roll _ x j, ← (u q).has.per x j, e _ h', roll_eq h h']
  constructor
  · evt [he] with e; rw [e.self_of_nhds]; exact (u p).has
  refine hu.congr ?_
  evt [he] with e
  filter_upwards [e] with q e
  rw [e, Fld.bundle_val]

end Facet

private lemma Bounds.roll {G : Gauge} {L : ℋ ℝ} {b : ℋ (P → Chorus c)} {p : ℋ P} {t : ℋ ℝ}
    {B : ℋ (Set (X 3))} {cost : ℋ (ι → ℝ)} {M : Mask ι} {a S : ℋ ℝ}
    (h : Bounds G lab L b p t B cost M a S)
    (hs : s ≤ 0.999 * c.r) :
    Ev (Has s ((b p).rolled lab L t)) ∧
      G.Sym (5 * c.D) (fun q => Fld.bundle s ((b q.1).rolled lab L q.2))
        (p, t) (Sum.elim cost (fun _ => 1)) (a * S) M.left := by
  refine (h.field_facet (l := c.r - 6 * c.D) ?_ ?_ le_rfl ?_).rolled ?_
  · price only [h.room]
  · price only [h.room, hs]
  · norm_cast
    exact h.heard (by price only [h.room])
  evt [h.score] with e
  filter_upwards [e.exactness] with q g x hx
  exact field_support g.1.usable.valid hx

end

-- end internal

/-- Agreement on a neighborhood of the Fourier cell. -/
theorem rolled_eq {b : Chorus c} {L t : ℝ} (hv : (b.toConductor.pose t).Valid)
    {x : X 3} (hx : ‖x‖ ≤ Real.pi + 1) :
    b.rolled lab L t x = b.field lab L (X.cons t x) := /-impl-/ by
  exact Facet.roll_eq (f := Wave.slice (b.field lab L) t) (fun _ h => field_support hv h) hx

include ι

/-- Spatial Sobolev membership of the field. -/
theorem Score.has_rolled {L : ℝ} {b : P → Chorus c} {p : P} {t : ℝ}
    (h : Score lab L b p t) (hs : s ≤ 0.999 * c.r) :
    Has s ((b p).rolled lab L t) := /-impl-/ by
  obtain ⟨_, hh⟩ := h.bounded (p' := p) (t' := t) cv_const
  exact Ev.const_iff.mp (hh.roll hs).1

/-- Sensitivity through order `5 * c.D` to time and parameters. -/
theorem Score.cAt_rolled {L : ℝ} {b : P → Chorus c} {p : P} {t : ℝ}
    (h : Score lab L b p t) (hs : s ≤ 0.999 * c.r) :
    CAt (5 * c.D) (fun q => Fld.bundle s ((b q.1).rolled lab L q.2)) (p, t) := /-impl-/ by
  obtain ⟨_, hh⟩ := h.bounded (p' := p) (t' := t) cv_const
  have hf := (hh.roll hs).2
  norm_cast at hf ⊢
  exact Ev.const_iff.mp hf.uc.ev_nat

/-- Symbol bounds through those orders. -/
theorem Bounds.sym_rolled {G : Gauge} {L : ℋ ℝ} {b : ℋ (P → Chorus c)} {p : ℋ P} {t : ℋ ℝ}
    {B : ℋ (Set (X 3))} {cost : ℋ (ι → ℝ)} {M : Mask ι} {a S : ℋ ℝ}
    (h : Bounds G lab L b p t B cost M a S)
    (hs : s ≤ 0.999 * c.r) :
    G.Sym (5 * c.D) (fun q => Fld.bundle s ((b q.1).rolled lab L q.2))
      (p, t) (Sum.elim cost (fun _ => 1)) (a * S) M.left := /-impl-/
  (h.roll hs).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus
