module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Spec

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD



private theorem split_algebra {R A : Type} [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A]
    {d : ℕ} (f : Fin d → A →ₐ[R] R) (e : Fin d → A)
    (he : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (n : Module.finrank R A = d) (g : A →ₐ[R] R) :
    ∃ i, g = f i := by
  let l := LinearMap.pi (fun i => (f i).toLinearMap)
  have surj : Function.Surjective l := by
    intro v
    refine ⟨∑ i, v i • e i, funext fun j => ?_⟩
    change f j _ = _
    simp [he]
  have inj : ∀ {x y}, (∀ i, f i x = f i y) → x = y :=
    fun h => (OrzechProperty.bijective_of_surjective_of_finrank_le l surj (by simp [n])).1 (funext h)
  have sum : ∑ i, g (e i) = 1 := by
    rw [← map_sum, show ∑ i, e i = 1 from inj fun i => by simp [he], map_one]
  obtain ⟨i, _, hi⟩ := IsLocalRing.exists_of_isUnit_sum (sum.symm ▸ isUnit_one)
  refine ⟨i, AlgHom.ext fun x => ?_⟩
  have : x * e i = f i x • e i := by
    apply inj
    intro j
    by_cases h : j = i <;> simp [he, h]
  exact hi.mul_right_cancel (by simpa using congrArg g this)

variable {R : Type} [CommRing R] {X S : Scheme.{0}}

theorem affine_square (π : X ⟶ S) [IsAffineHom π] (s : Sp R ⟶ S) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (a : Sp A ⟶ X),
      IsPullback a (Sp.map (algebraMap R A)) π s := by
  have := isAffine_of_isAffineHom (pullback.snd π s)
  let e : Sp Γ(pullback π s, ⊤) ≅ pullback π s := (pullback π s).isoSpec.symm
  let g := Sp.pre (e.hom ≫ pullback.snd π s)
  refine ⟨_, inferInstance, g.toAlgebra, e.hom ≫ pullback.fst π s, ?_⟩
  change IsPullback _ (Sp.map g) _ _
  rw [show Sp.map g = _ from Sp.map_pre _]
  exact .of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl

variable {π : X ⟶ S} {s : Sp R ⟶ S} {A : Type} [CommRing A] [Algebra R A] {a : Sp A ⟶ X}

theorem rank_square [IsLocalRing R] [IsFinite π] [Flat π]
    (h : IsPullback a (Sp.map (algebraMap R A)) π s) :
    Module.Finite R A ∧ Module.Free R A ∧
      Module.finrank R A = π.finrank (s (IsLocalRing.closedPoint R)) := by
  have : (algebraMap R A).Finite :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R A))).mp
      (MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance)
  have : (algebraMap R A).Flat :=
    (Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap R A))).mp
      (MorphismProperty.of_isPullback (P := @Flat) h inferInstance)
  rw [RingHom.flat_algebraMap_iff] at this
  have : Module.Finite R A := by rwa [← RingHom.finite_algebraMap]
  have : Module.Free R A := Module.free_of_flat_of_isLocalRing
  refine ⟨inferInstance, inferInstance, ?_⟩
  let point : Sp R := IsLocalRing.closedPoint R
  calc
    Module.finrank R A = (Sp.map (algebraMap R A)).finrank point := by
      rw [Sp.map, Scheme.Hom.finrank_SpecMap_algebraMap R A point,
        Module.rankAtStalk_eq_finrank_of_free]
      rfl
    _ = π.finrank (s point) := Scheme.Hom.finrank_of_isPullback _ _ _ _ h point

theorem lift_square (h : IsPullback a (Sp.map (algebraMap R A)) π s)
    {u : Sp R ⟶ X} (hu : u ≫ π = s) :
    ∃ g : A →ₐ[R] R, Sp.map g.toRingHom ≫ a = u := by
  obtain ⟨l, h1, h2⟩ := h.exists_lift u (𝟙 _) (by simp [hu])
  refine ⟨⟨Sp.pre l, ?_⟩, by change Sp.map (Sp.pre l) ≫ _ = _; rwa [Sp.map_pre]⟩
  have eq : (Sp.pre l).comp (algebraMap R A) = RingHom.id R := by
    rw [← Sp.pre_map ((Sp.pre l).comp _), Sp.map_comp, Sp.map_pre, h2,
      ← Sp.map_id, Sp.pre_map]
  exact DFunLike.congr_fun eq

open Scheme.Hom

/-- If d sections of a degree d finite flat morphism admit indicator functions,
these sections exhaust all local points. -/
theorem split_local [IsLocalRing R] [IsFinite π] [Flat π]
    {d : ℕ} (n : ∀ x, π.finrank x = d)
    (f : Fin d → (S ⟶ X)) (hf : ∀ i, f i ≫ π = 𝟙 S)
    (e : Fin d → X.Raw) (he : ∀ i, (1 : X.Line).Reg (e i))
    (delta : ∀ i j, (f i).rawMap (e j) = if i = j then 1 else 0)
    {u : Sp R ⟶ X} (hu : u ≫ π = s) :
    ∃ i, u = s ≫ f i := by
  obtain ⟨A, _, _, a, h⟩ := affine_square π s
  obtain ⟨_, _, hr⟩ := rank_square h
  obtain ⟨g, hg⟩ := lift_square h hu
  have := fun i => lift_square h (u := s ≫ f i) (by simp [hf])
  choose b hb using this
  have this (j) : ∃ x, Sp.raw x = a.rawMap (e j) := by
    have := (he j).pull a
    rw [map_one] at this
    exact Sp.exists_raw _ fun z _ => (Sp A).regAt_𝒪.mp (LineBundle.one_regAt.mp (this z))
  choose x hx using this
  have δ (i j) : b i (x j) = if i = j then 1 else 0 := by
    have eq := spCoord_comp_map (𝟙 (Sp R)) (b i).toRingHom (x j)
    rw [Category.id_comp, spCoord_def, spCoord_def, hx, ← RingHom.comp_apply,
      ← comp_rawMap, hb, comp_rawMap, RingHom.comp_apply, delta] at eq
    apply Sp.raw_injective
    simpa using eq.symm
  obtain ⟨i, hi⟩ := split_algebra b x δ (hr.trans (n _)) g
  exact ⟨i, by rw [← hg, hi, hb]⟩

theorem split_stalk [IsFinite π] [Flat π]
    {d : ℕ} (n : ∀ x, π.finrank x = d)
    (f : Fin d → (S ⟶ X)) (hf : ∀ i, f i ≫ π = 𝟙 S)
    (e : Fin d → X.Raw) (he : ∀ i, (1 : X.Line).Reg (e i))
    (delta : ∀ i j, (f i).rawMap (e j) = if i = j then 1 else 0)
    (x : X) :
    Function.Bijective (π.mapOs x) ∧
      ∃ i, f i (π x) = x ∧ ∀ j, e j x = if i = j then 1 else 0 := by
  classical
  obtain ⟨i, hi⟩ := split_local n f hf e he delta (u := (X.ptOs x).hom) rfl
  have eq : (f i).pt (π.pt (X.ptOs x)) = X.ptOs x := Scheme.pt.ext hi.symm
  have eqx : f i (π x) = x := by simpa using congrArg Scheme.pt.support eq
  have eqr (r : X.Raw) : π.rawMap ((f i).rawMap r) x = r x := by
    simpa [Scheme.pt.eval_pt] using congrArg (fun p => p.eval r) eq
  refine ⟨⟨?_, ?_⟩, i, eqx, fun j => ?_⟩
  · let := (π.mapOs x).toAlgebra
    have : Module.Flat (S.Os (π x)) (X.Os x) := Flat.stalkMap π x
    have : IsLocalHom (algebraMap (S.Os (π x)) (X.Os x)) :=
      inferInstanceAs (IsLocalHom (π.mapOs x))
    apply RingHom.FaithfullyFlat.injective
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  · intro a
    obtain ⟨r, hr⟩ : ∃ r : X.Raw, r x = a := ⟨Pi.single x a, by simp⟩
    exact ⟨(f i).rawMap r (π x), (eqr r).trans hr⟩
  · rw [← eqr (e j), delta]
    split <;> simp

end OAI.AlgebraicGeometry.FunctionFieldBSD
