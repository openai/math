module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Over

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace BFlag

variable {X X' S S' : Scheme.{0}} {π : X ⟶ S} {π' : X' ⟶ S'}
    {u : X' ⟶ X} {v : S' ⟶ S} {F : BFlag X} {F' : BFlag X'}

theorem isPullback_mapD (hu : F.pull u = F') (m : ℕ) :
    IsPullback (mapD hu m) (F'.ι m) (F.ι m) u := by
  have h : (F'.ι m).IsHypersurface (u.rawMap (F.x ^ m)) := by
    subst F'; rw [map_pow]; exact (F.pull u).reg_x.thick m
  obtain ⟨f,hf⟩ := (F.reg_x.thick m).exists_pullback h
  rwa [show mapD hu m = f by rw [← cancel_mono (F.ι m), hf.w, mapD_ι]]


theorem mapD_axisD (hu : F.pull u = F') (m : ℕ) (b : Side) :
    (mapD hu m).rawMap (F.axisD b m) = F'.axisD b m := by
  rw [axisD, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, mapD_ι,
    Scheme.Hom.comp_rawMap, RingHom.comp_apply, ← pull_axis, hu]

@[reassoc]
theorem mapD_onLine (hu : F.pull u = F') (w : u ≫ π = π' ≫ v) (m : ℕ) :
    mapD hu m ≫ F.onLine π m = F'.onLine π' m ≫ prod.map v (𝟙 _) := by
  apply prod.hom_ext
  · simp [w]
  · simp only [Category.assoc, prod.map_snd, Category.comp_id]
    refine PSpace.HasCoords.unique ?_ (F'.onLine_hasCoords _ _)
    simpa only [mapD_axisD] using (F.onLine_hasCoords π m).comp (mapD hu m)

theorem isPullback_onLine (hu : F.pull u = F') (sq : IsPullback u π' π v) (m : ℕ) :
    IsPullback (mapD hu m) (F'.onLine π' m) (F.onLine π m) (prod.map v (𝟙 _)) := by
  refine IsPullback.of_bot ?_ (mapD_onLine hu sq.w m) (IsPullback.of_prod_fst_with_id ..).flip
  rw [onLine_fst, onLine_fst]
  exact (isPullback_mapD hu m).paste_vert sq


variable {d : ℕ}

theorem Over.pull_of_regular (h : F.Over π d) (sq : IsPullback u π' π v)
    (reg : ∀ p, IsRegular (u.rawMap F.x p)) : (F.pull u).Over π' d where
  two_le := h.two_le
  flat := MorphismProperty.of_isPullback (P := @Flat) sq h.flat
  qc := MorphismProperty.of_isPullback (P := @QuasiCompact) sq h.qc
  lft := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq h.lft
  sep := MorphismProperty.of_isPullback (P := @IsSeparated) sq h.sep
  x_regular := reg
  finite_onLine :=
    MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_onLine rfl sq 1) h.finite_onLine
  flat_onLine :=
    MorphismProperty.of_isPullback (P := @Flat) (isPullback_onLine rfl sq 1) h.flat_onLine
  rank_onLine p := by
    have := h.finite_onLine
    have := h.flat_onLine
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_onLine rfl sq 1)]
    exact h.rank_onLine _


theorem Split.pull_of_regular (h : F.Split π d) (sq : IsPullback u π' π v)
    (reg : ∀ p, IsRegular (u.rawMap F.x p)) : (F.pull u).Split π' d where
  toOver := h.toOver.pull_of_regular sq reg
  hx_eq := by rw [pull_Hx, pull_H, h.hx_eq]
  split b i := by
    obtain ⟨σ,hs,hx,ha,hm⟩ := h.split b i
    obtain ⟨τ,ht,ht'⟩ := sq.exists_lift (v ≫ σ) (𝟙 _) (by simp [hs])
    refine ⟨τ, ht', ?_⟩
    have e (s : X.Raw) : τ.rawMap (u.rawMap s) = v.rawMap (σ.rawMap s) := by
      rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, ht, Scheme.Hom.comp_rawMap]; rfl
    rw [pull_x, pull_axis, e, e, hx, ha, map_zero]
    refine ⟨rfl, rfl, fun j => ?_⟩
    rw [pull_mark, e, hm]; split <;> simp

end BFlag
end OAI.AlgebraicGeometry.FunctionFieldBSD
