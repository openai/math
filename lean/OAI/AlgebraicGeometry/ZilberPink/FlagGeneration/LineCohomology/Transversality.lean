module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PoleCorrection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FilteredSections
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PartialDerivatives

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The wake of a motion

For a filament (x,f), i.e. family of filtered cycles, the
derivative wind x represents a class of filtration step just
one lower.

Infinity: μ=weightedSectionDerivative(f)+kx has step j-1. By mixed derivatives,
g*wind x - MD μ = Δ(x-Df), of controlled weight.
Thus μ/g would provide the cycle lift at infinity;
we approximate 1/g (SectorMonodromy).
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
variable {y : ℂ → B.U.Mark} {t z : ℂ}

lemma wt_weightedFormDerivative {x k} (m : Wt L.laurentComplex.δ x k) (i) :
    Wt L.laurentComplex.δ (L.weightedFormDerivative i x) (k+(G.d+1)) := by
  have a : Wt L.laurentComplex.δ (driftCol B i x) k := fun j => drift_bound i (m j)
  rw [weightedFormDerivative,weightedSectionDerivative_eq]
  refine ((a.wt_scale h.reg_laurentComplex.g_up).add (m.mulVec (fun j l => ?_))).sub
    (m.wt_scale (drift_bound i h.reg_laurentComplex.g_up))
  rw [logDirection,Matrix.smul_apply,smul_eq_mul,← LaurentPolynomial.smul_eq_C_mul]
  have q : Up ((L.K.num (some i)).map toLaurent j l)
      (G.d + 1 + L.laurentComplex.δ j - L.laurentComplex.δ l) :=
    up_toLaurent (h.deg.base i j l)
  exact (q.smul _).mono (by omega)

variable {i : Option ι} (g : FourierGates B y t i)
include g
local notation "p" => (place B (y t))

lemma wake (x) :
    wet p (L.laurentComplex.MD (L.weightedSectionDerivative i x)) = wet p (L.weightedFormDerivative i (L.laurentComplex.D x)) := by
  apply L.note_ext (h.lens (y t))
  intro u
  obtain ⟨σ,s,e⟩ := h.sheet g.toGlass u
  suffices a : h.sea u (L.laurentComplex.MD (L.weightedSectionDerivative i x)) =
      h.sea u (L.weightedFormDerivative i (L.laurentComplex.D x)) from
    smul_right_injective _ (inv_ne_zero (h.dry u)) a
  rw [← e]
  refine (h.vert_surf s.vertical (L.weightedSectionDerivative i x)).unique
    (mixed (s.hol_air x) ?_ ?_ (s.δ_surf g (L.laurentComplex.D x)))
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually s.eventually]
      with _ q
    exact q.δ_air g x
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s.eventually]
      with _ q
    exact h.vert_air q.vertical x

lemma wake_pair (x f) :
    (L.page p).g • wet p (L.wind i x) -
      (L.page p).MD (wet p (L.weightedSectionDerivative i f + puff G i • x)) =
      wet p (L.weightedFormDerivative i (x - L.laurentComplex.D f)) := by
  have m (a) : (L.page p).MD (wet p a) = wet p (L.laurentComplex.MD a) := by
    rw [wet,LaurentComplex.map_MD,map_laurentComplex]
  rw [← wet_g,h.wind_eq,m,map_add L.laurentComplex.MD,map_add,map_add,add_sub_add_right_eq_sub,
    h.wake g, ← map_sub]
  unfold weightedFormDerivative
  rw [map_sub (L.weightedSectionDerivative i),smul_sub,sub_sub_sub_comm]

lemma filteredFamily_wind {j x f} (F : L.FilteredFamily j x f) :
    (L.page p).cl (wet p (L.wind i x)) ∈ (L.page p).F (j-1) := by
  obtain ⟨s,w⟩ := (h.reg p).vortex (A := wet p (L.wind i x))
    (μ := wet p (L.weightedSectionDerivative i f + puff G i • x))
    ((L.wind_plus i F.plus).carry (p).toRingHom)
    (by
      rw [h.wake_pair g]
      exact (h.wt_weightedFormDerivative F.tail i).carry (p).toRingHom)
  refine (h.reg p).cl_mem ⟨w,h.wind_ribbon g (fun _ => (F _).ha), Submodule.smul_mem _ _ ?_⟩
  rw [map_add]
  exact Submodule.add_mem _ (h.weightedSectionDerivative_ribbon g (fun _ => (F _).hf))
    (h.ribbon_mul (b := y t) (F _).ha _)
