module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative.Squares
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# Square compatibility and prolongations
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open GlobalLanglandsGroup

open WeilDegree _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {F : Type} [Field F] [NumberField F]
    {v : FinPlace ℚ} (l : ClosureHom ℚ v.Comp) (e : ClosureHom ℚ F)

lemma localization_base : l.base = algebraMap ℚ v.Comp :=
  Subsingleton.elim _ _

@[expose] def Extension.self : Extension l (.id ℚ) where
  u := v
  loc := l
  loc_base := localization_base l
  g := .id _
  continuous := continuous_id
  square := rfl

lemma Extension.self_map (x : Source v) : (Extension.self l).map x = x :=
  Prod.ext (LocalWeil.map_id_apply _) rfl

variable (K)

theorem exists_prolong :
    ∃ P : Prolong K (.id ℚ) v, P.loc = l :=
  Prolong.exists_loc K _ _ _ (localization_base l)

theorem exists_curve_frob (P : Prolong K (.id ℚ) v) :
    ∃ z ∈ P.D, z.1.toAdd = Real.log v.q :=
  (P.times _).mp (Place.period_mem_times v.toPlace)

include K in
theorem exists_extension : Nonempty (Extension l e) := by
  obtain ⟨P, rfl⟩ := exists_prolong K l
  obtain ⟨w, Q, b, hb, -⟩ :=
    LocalArc.exists_above_fin P (MotionArc.incl K e (ι' := e) rfl)
  refine ⟨⟨w, Q.loc, Q.loc_base, b.g, b.continuous, ?_⟩⟩
  rw [b.square, hb]
  rfl

variable {K l e}

theorem Extension.abv (s : Extension l e)
    (x : F) (r : AlgClosure ℚ) (h : e.bar r = algebraMap F (AlgClosure F) x) :
    s.u.toPlace.abv x = ‖l.bar r‖ := by
  rw [← (s.g.isometry_bar s.continuous).norm_map_of_map_zero (map_zero _)]
  change _ = ‖(s.g.comp l).bar r‖
  rw [s.square]
  change _ = ‖s.loc.bar (e.bar r)‖
  rw [h, s.loc.commutes, s.loc_base, norm_algebraMap', Place.norm_algebraMap]

theorem Extension.curve_place {P : Prolong K (.id ℚ) v}
    (s : Extension P.loc e) :
    P.pt.place e = s.u := by
  apply Place.ext
  intro x
  obtain ⟨r, hr⟩ := (e.bijective_bar e.finite).surjective
    (algebraMap F (AlgClosure F) x)
  rw [s.abv x r hr, P.pt.place_abv e x r hr, P.abv]
  rfl

theorem Extension.unique_place (s t : Extension l e) : s.u = t.u := by
  apply Place.finite.inj
  apply Place.ext
  intro x
  obtain ⟨r, hr⟩ := (e.bijective_bar e.finite).surjective
    (algebraMap F (AlgClosure F) x)
  rw [s.abv x r hr, t.abv x r hr]

theorem Extension.range_iff (s : Extension l e) (y) :
    y ∈ Set.range s.map ↔ projection l y ∈ Set.range e.galMap := by
  let sq : Relative.Square e v l :=
    ⟨s.u, s.loc, s.loc_base, s.g, s.continuous, s.square⟩
  unfold projection
  rw [← sq.range (localization_base l)]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨(z, y.2), Prod.ext hz rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
