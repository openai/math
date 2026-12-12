module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-!
# A smooth boundary with normal coordinate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Tangent Filter _root_.Topology
open scoped unitInterval

variable {D U D' U' : Hall}

structure Coast (D U : Hall) where
  F : Hall
  base : Hom D F
  loc : Hom U F
  t : F.A
  smooth : (Polynomial.eval₂RingHom (algebraMap ℚ F.A) t).Smooth
  zero : base.ψ t = 0
  away : letI := loc.ψ.toAlgebra; IsLocalization.Away t U.A

namespace Coast

abbrev edge (C : Coast D U) : Edge D.A U.A where
  A := C.F.A
  t := C.t
  base := C.base.ψ
  loc := C.loc.ψ
  smooth := C.smooth
  zero := C.zero
  away := C.away
  conn := inferInstance

abbrev Wave (C : Coast D U) (x : D.Pt) := MarkedRay U C.edge x.toRingHom

variable (C : Coast D U) {x y : D.Pt}

def wet (u : U.Mark) : C.F.Pt := C.loc.pt (U.loc u)

lemma continuous_wet : Continuous C.wet := C.loc.pt.continuous.comp U.loc.continuous

lemma wet_ne (u : U.Mark) : C.wet u C.t ≠ 0 := by
  let := C.loc.ψ.toAlgebra
  have := C.away
  exact ((IsLocalization.Away.algebraMap_isUnit (S := U.A) C.t).map (U.eval u)).ne_zero

def profile (x : D.Pt) (l : I → U.Mark) (i : I) : C.F.Pt :=
  if i = 0 then C.base.pt x else C.wet (l i)

lemma profile_zero (x l) : C.profile x l 0 = C.base.pt x := ite_eq_left rfl

lemma profile_pos (x l i) (h : 0 < i) : C.profile x l i = C.wet (l i) := ite_eq_right h.ne'

lemma profile_gate (x l i) : C.profile x l i C.t ≠ 0 ↔ 0 < i := by
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl | h
  · rw [profile_zero, iff_false_right (lt_irrefl _),not_ne_iff]
    change x (C.base.ψ _) = _
    rw [C.zero,map_zero]
  · rw [C.profile_pos _ _ _ h]
    exact iff_of_true (C.wet_ne _) h

lemma continuous_of_fill {X : Type} [TopologicalSpace X] (f g : I → X)
    (h : ContinuousOn g (Set.Ioi 0)) (e : ∀ i, 0 < i → f i = g i)
    (k : Tendsto g (𝓝[>] 0) (𝓝 (f 0))) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro i
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl | hi
  · rw [← continuousWithinAt_univ, show (Set.univ : Set I) = Set.Ici 0 from
      Set.ext (fun i => iff_of_true trivial i.prop.1),
      ← continuousWithinAt_Ioi_iff_Ici]
    exact k.congr' (eventually_mem_nhdsWithin.mono fun i hi => (e i hi).symm)
  · exact (h.congr (fun i => e i)).continuousAt (lt_mem_nhds hi)

lemma continuous_profile (x l)
    (h : ContinuousOn l (Set.Ioi 0))
    (k : Tendsto (fun i => C.wet (l i)) (𝓝[>] 0) (𝓝 (C.base.pt x))) :
    Continuous (C.profile x l) :=
  continuous_of_fill _ _ (C.continuous_wet.comp_continuousOn h)
    (C.profile_pos x l) (by rw [C.profile_zero]; exact k)

def wave (x l) (z : I → ℂ)
    (hl : ContinuousOn l (Set.Ioi 0)) (hz : ContinuousOn z (Set.Ioi 0))
    (k : Tendsto (fun i => C.wet (l i)) (𝓝[>] 0) (𝓝 (C.base.pt x)))
    (e : ∀ i, 0 < i → Puiseux.q (z i) = C.wet (l i) C.t) :
    C.Wave x where
  ray := ⟨(forget C.F) ∘ C.profile x l, z⟩
  lift := l
  cont := hl
  loc i hi := congrArg (forget C.F) (C.profile_pos x l i hi)
  runs := {
    start := congrArg (forget C.F) (C.profile_zero x l)
    finish := congrArg (forget C.F) (C.profile_pos x l _ zero_lt_one)
    cont := (forget C.F).continuous.comp (C.continuous_profile x l hl k)
    arg := hz.mono (fun _ => (C.profile_gate ..).mp)
    exp := fun i h => by
      have hi := (C.profile_gate x l i).mp h
      change Puiseux.q (z i) = C.profile x l i C.t
      rw [C.profile_pos _ _ _ hi]
      exact e _ hi
  }

lemma profile_ray (a : C.Wave x) (i : I) :
    forget C.F (C.profile x a.lift i) = a.ray.point i := by
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl | hi
  · rw [profile_zero,a.runs.start]; rfl
  rw [C.profile_pos _ _ _ hi,a.loc _ hi]; rfl

lemma profile_cont (a : C.Wave x) : Continuous (C.profile x a.lift) := by
  refine continuous_induced_rng.mpr (continuous_pi fun t => ?_)
  exact (continuous_points.mp a.runs.cont t).congr (fun i =>
    DFunLike.congr_fun (C.profile_ray a i).symm t)

lemma wave_limit (a : C.Wave x) :
    Tendsto (fun i => C.wet (a.lift i)) (𝓝[>] 0) (𝓝 (C.base.pt x)) := by
  rw [← C.profile_zero x a.lift]
  exact ((C.profile_cont a).tendsto 0 |>.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun i => C.profile_pos _ _ i)

def path (a : C.Wave x) : Path (C.base.pt x) (C.wet (a.lift 1)) :=
  ⟨⟨_,C.profile_cont a⟩,C.profile_zero x _,C.profile_pos _ _ _ zero_lt_one⟩

lemma path_sail (a : C.Wave x) :
    sail a.runs.path = C.F.sail (.mk (C.path a)) := by
  have e : a.runs.path = (C.path a).map (forget C.F).continuous :=
    Path.ext (funext fun i => (C.profile_ray a i).symm)
  rw [e]
  exact sail_forget _ _

variable [Current]

lemma loc_up (a : C.Wave x) (b : C.Wave y) (r : D.Route x y) :
    C.loc.send rfl rfl (a.up b r) =
      (C.F.sail (.mk (C.path a))).symm.trans
        ((C.base.send rfl rfl r).trans (C.F.sail (.mk (C.path b)))) := by
  refine (C.edge.loc_up a.runs b.runs r).trans ?_
  rw [C.path_sail a, C.path_sail b]
  rfl

lemma loc_inertia (a : C.Wave x) :
    C.loc.send rfl rfl a.inertia = .refl _ := by
  refine (C.edge.loc_up a.runs (a.runs.turn 1) (.refl _)).trans ?_
  rw [send_refl,Site.FPath.refl_trans]
  exact Site.FPath.symm_trans _
