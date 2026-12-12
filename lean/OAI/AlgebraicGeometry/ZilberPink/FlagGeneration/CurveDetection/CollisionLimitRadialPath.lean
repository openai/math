module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMarkedSector

/-!
# The radial ray

As Transport.Arc for the bed parameter, with additional
coordinate correction.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
open scoped unitInterval

variable {y : B.D.Mark}
namespace MarkedSector
variable (S : MarkedSector D y) {s : ℂ}

open Tangent Filter _root_.Topology
variable {p : B.D.Pt}

lemma ray_mem (h : s ∈ S.sector) (i : I) (hi : 0 < i) :
    rayLog s i ∈ S.sector := by
  change ‖Puiseux.q _‖ < _
  rw [q_rayLog _ _ hi,norm_mul,Complex.norm_of_nonneg i.prop.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) i.prop.2).trans_lt h

def beam (s : ℂ) (i : I) := S.μ (rayLog s i)

lemma beam_one (s) : S.beam s 1 = S.μ s := by simp [beam,rayLog]

lemma beam_base (h : s ∈ S.sector) (i) (hi : 0 < i) :
    heading D (S.beam s i) = y := S.base (S.ray_mem h i hi)

lemma profile_base (h : s ∈ S.sector) (e : B.D.loc y = p) (i) :
    D.cove.full.base.pt (D.cove.coast.profile p (S.beam s) i) = p := by
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl | hi
  · rw [Coast.profile_zero]
    exact congrArg (fun g => g.pt p) D.cove.origin_base
  rw [Coast.profile_pos _ _ _ _ hi]
  exact (D.cove.base_pt _).trans ((S.base_loc (S.ray_mem h i hi)).trans e)

lemma profile_z (h : s ∈ S.sector) (p) (i) :
    D.cove.coast.profile p (S.beam s) i D.cove.full.z = (i:ℝ) * Puiseux.q s := by
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl | hi
  · rw [Coast.profile_zero]
    change p (D.cove.origin.ψ _) = _
    simp [D.cove.origin_z]
  rw [Coast.profile_pos _ _ _ _ hi]
  exact (D.cove.z_pt _).trans ((S.z (S.ray_mem h i hi)).trans (q_rayLog _ _ hi))

def ray (p : B.D.Pt) (s : ℂ) : Ray D.cove.edge.A where
  point := (forget _) ∘ D.cove.coast.profile p (S.beam s)
  z i := rayLog s i + D.cove.offset ((i:ℝ)*Puiseux.q s)

section
variable {X : Type} [TopologicalSpace X] {s : X → ℂ} {i : X → I}

lemma continuous_profile (cs : Continuous s) (ci : Continuous i)
    (h : ∀ x, s x ∈ S.sector) (e : B.D.loc y = p) :
    Continuous (fun x => D.cove.coast.profile p (S.beam (s x)) (i x)) := by
  refine D.cove.full.isOpenEmbedding_pair.isInducing.continuous_iff.mpr ?_
  simp only [Function.comp_def,S.profile_base (h _) e,S.profile_z (h _)]
  exact continuous_const.prodMk
    ((Complex.continuous_ofReal.comp ci.subtype_val).mul (Puiseux.continuous_q.comp cs))

lemma continuous_rayLog (cs : Continuous s) (ci : Continuous i) :
    ContinuousOn (fun x => rayLog (s x) (i x)) {x | 0 < i x} :=
  cs.continuousOn.add ((Complex.continuous_ofReal.comp_continuousOn
    (ci.subtype_val.continuousOn.log (fun x hx => (show 0 < (i x:ℝ) from hx).ne'))).div_const _)

lemma continuous_arg (cs : Continuous s) (ci : Continuous i)
    (h : ∀ x, s x ∈ S.sector) (p) :
    ContinuousOn (fun x => (S.ray p (s x)).z (i x)) {x | 0 < i x} := by
  refine (continuous_rayLog cs ci).add fun x hx => ContinuousAt.continuousWithinAt ?_
  refine (S.gloss ?_).comp
    (((Complex.continuous_ofReal.comp ci.subtype_val).mul (Puiseux.continuous_q.comp cs)).continuousAt)
  rw [← q_rayLog _ _ hx]
  exact S.ray_mem (h x) _ hx

lemma family (cs : Continuous s) (h : ∀ x, s x ∈ S.sector) (e : B.D.loc y = p) :
    D.cove.edge.Family (S.ray p ∘ s) :=
  ⟨(forget _).continuous.comp (S.continuous_profile (cs.comp continuous_fst)
    continuous_snd (fun _ => h _) e),
   (S.continuous_arg (cs.comp continuous_fst) continuous_snd (fun _ => h _) p).mono
      (fun _ => (D.cove.coast.profile_gate ..).mp)⟩

end

def wave (h : s ∈ S.sector) (e : B.D.loc y = p) : D.cove.coast.Wave p :=
  D.cove.coast.wave p (S.beam s) (S.ray p s).z
    (S.cont.comp (continuous_rayLog continuous_const continuous_id)
      (fun _ => S.ray_mem h _))
    (S.continuous_arg continuous_const continuous_id (fun _ => h) p)
    (by
      rw [← D.cove.coast.profile_zero p (S.beam s)]
      refine (((S.continuous_profile continuous_const continuous_id
        (fun _ => h) e).tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
      exact eventually_mem_nhdsWithin.mono (fun _ => D.cove.coast.profile_pos p _ _))
    (fun i hi => by
      change Puiseux.q (rayLog s i + D.cove.offset _) = _
      rw [← q_rayLog _ _ hi,← S.z (S.ray_mem h i hi)]
      exact D.cove.normal _ _ (S.z (S.ray_mem h i hi)).symm)

lemma ray_turn (h : s ∈ S.sector) (e : B.D.loc y = p) :
    S.ray p (s+1) = (S.ray p s).turn 1 := by
  apply Ray.ext
  · funext i
    refine congrArg (forget _) (D.cove.full.ext_pt ?_ ?_)
    · rw [S.profile_base (S.turn h) e,S.profile_base h e]
    · rw [S.profile_z (S.turn h),S.profile_z h,Puiseux.q_add_one]
  · funext i
    simp only [ray,rayLog,Puiseux.q_add_one,Ray.turn,Int.cast_one]
    abel
