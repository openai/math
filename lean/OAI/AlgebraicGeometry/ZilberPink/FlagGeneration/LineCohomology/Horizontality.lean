module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.GaussManin
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FlagCharts

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Horizon

Coverage and horizontality.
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

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma sound_laurentComplex (p : B.H.Pt) : (L.laurentComplex.map p.toRingHom).Sound := by
  rw [map_laurentComplex]; exact h.sound p

lemma horizon (p : B.H.Pt) :
    ∃ e, ∃ k : L.laurentComplex.Pick L.laurentComplex.size e,
      FlagInterpolation.InScale L.laurentComplex.limit e ∧ IsUnit ((L.laurentComplex.chart e k).map p) ∧
      ∀ q : B.H.Pt, IsUnit ((L.laurentComplex.chart e k).map q) →
        (L.page q).F = FlagInterpolation.push ((L.laurentComplex.chart e k).map q) (FlagInterpolation.std e) := by
  obtain ⟨e,k,j,m,a⟩ := L.laurentComplex.cover p.toRingHom (h.sound_laurentComplex p)
  refine ⟨e,k,j,m,fun q i => ?_⟩
  rw [← map_laurentComplex]
  exact (a q.toRingHom (h.sound_laurentComplex q) i).eq.symm

lemma beam_filteredFamily {j} (k : L.laurentComplex.Key L.laurentComplex.size j) :
    L.FilteredFamily j (L.laurentComplex.beam k) (L.laurentComplex.line k) := by
  intro p
  rw [wet,LaurentComplex.carry_beam,LaurentComplex.carry_line,← map_laurentComplex]
  exact (h.sound_laurentComplex p).beam_at (L.laurentComplex.room_size _) _

def flag (b) := push (h.light b).val (L.page (place B b)).F

lemma flag_span (b) {j v} (m : v ∈ h.flag b j) :
    ∃ (k : LaurentComplex.Src n G.d L.laurentComplex.size → L.laurentComplex.Key L.laurentComplex.size j)
      (c : LaurentComplex.Src n G.d L.laurentComplex.size → ℂ),
      v = ∑ i, c i • h.sectionPeriod (L.laurentComplex.beam (k i)) b := by
  obtain ⟨w,m,rfl⟩ := m
  rw [← map_laurentComplex] at m
  obtain ⟨k,c,rfl⟩ := (h.sound_laurentComplex _).beam_span (L.laurentComplex.room_size _) m
  refine ⟨k,c, ?_⟩
  change (h.light b).val *ᵥ (∑ _, _) = _
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [mulVec_smul,h.sun_light b (h.beam_filteredFamily (k i)).plus,← map_laurentComplex,specializeColumn,wash,LaurentComplex.carry_beam]

lemma sun_mem {j x f} (F : L.FilteredFamily j x f) (b) : h.sectionPeriod x b ∈ h.flag b j := by
  rw [h.sun_light b F.plus]
  exact ⟨_,(h.reg _).cl_mem (F _),rfl⟩

lemma sun_griff {j x f} (F : L.FilteredFamily j x f) (g : Plot B.U) :
    deriv (h.sectionPeriod x ∘ g.pt) 0 ∈ h.flag (g.pt 0) (j-1) := by
  obtain ⟨d,a⟩ := h.sun_der x g
  rw [d.deriv]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨y,w,e⟩ := a i
  rw [← e,h.sun_light _ (L.wind_plus i F.plus)]
  exact ⟨_,h.filteredFamily_wind w F,rfl⟩

omit h in
lemma map_plotHolomorphic {n : Type} [Fintype n] (A : Matrix n n B.A) :
    PlotHolomorphic (fun b => A.map (place B b)) := by
  intro g; exact analyticAt_op_iff.mpr fun i j => g.hol (B.loc.ψ (A i j))

lemma flag_horiz (g : Plot B.U) :
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (h.flag ∘ g.pt) 0 where
  rank j := by
    obtain ⟨e,k,-,m,a⟩ := h.horizon (place B (g.pt 0))
    have r (b) (i : IsUnit ((L.laurentComplex.chart e k).map (place B b))) :
        Module.finrank ℂ (h.flag b j) = Module.finrank ℂ ((FlagInterpolation.std (R := ℂ) e) j) := by
      rw [flag,finrank_push (Units.isUnit _),a _ i]
      exact finrank_push i _ j
    filter_upwards [(map_plotHolomorphic _ g).continuousAt.eventually (Units.isOpen.mem_nhds m)]
      with z i
    exact le_of_eq ((r _ i).trans (r _ m).symm)
  lift j _ m := by
    obtain ⟨k,c,rfl⟩ := h.flag_span _ m
    let f i := h.sectionPeriod (L.laurentComplex.beam (k i)) ∘ g.pt
    have a i : AnalyticAt ℂ (f i) 0 := h.sun_plotHolomorphic _ g
    refine ⟨fun z => ∑ i, c i • f i z,
      ⟨Finset.analyticAt_fun_sum _ (fun i _ => (analyticAt_const (v := c i)).smul (a i)),
      .of_forall fun _ => Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (h.sun_mem (h.beam_filteredFamily _) _))⟩, rfl, fun u => ?_⟩
    have d : HasDerivAt (fun z => ∑ i, c i • f i z) (∑ i, c i • deriv (f i) 0) 0 :=
      HasDerivAt.fun_sum fun i _ => (a i).differentiableAt.hasDerivAt.const_smul (c i)
    rw [fderiv_eq_smul_deriv,d.deriv]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (h.sun_griff (h.beam_filteredFamily _) g))
