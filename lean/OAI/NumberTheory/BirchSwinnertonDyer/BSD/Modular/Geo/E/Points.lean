module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Corr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects

/-!
# Tuple algebra as a cover of the j-line
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E

open Auto

open GF

variable {U V : Level}

/-- Lift a rational function of j. -/
private def rat (U : Level) (z : RatFunc ℂ) : E U :=
  extend U (fun _ => algebraMap _ _ z)
    ⟨fun γ _ => by rw [← map_inv, F.slash_baseC], fun _ _ _ => rfl⟩

private lemma rat_eval (k : Khat) (z : RatFunc ℂ) :
    eval (includeG k) (rat U z) = algebraMap _ _ z := eval_extend ..

private def ratHom (U : Level) : RatFunc ℂ →+* E U where
  toFun := rat U
  map_zero' := ext (by simp [rat_eval])
  map_one' := ext (by simp [rat_eval])
  map_add' _ _ := ext (by simp [rat_eval])
  map_mul' _ _ := ext (by simp [rat_eval])

@[no_expose] instance : Algebra (RatFunc ℂ) (E U) := (ratHom U).toAlgebra

lemma eval_base (k : Khat) (z : RatFunc ℂ) :
    eval (includeG k) (algebraMap (RatFunc ℂ) (E U) z) = algebraMap _ _ z := rat_eval ..

instance : IsScalarTower ℂ (RatFunc ℂ) (E U) :=
  IsScalarTower.of_algebraMap_eq fun x => ext fun k => by
    rw [eval_base, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) F x

lemma base_X :
    algebraMap (RatFunc ℂ) (E U) RatFunc.X = j U :=
  ext (by intro k; rw [eval_base, eval_j,F.baseC_X])

lemma tags (U : Level) :
    ∃ (n : ℕ) (k : Fin n → Khat), Reps U.sub (⊤ : Level).sub (fun i => includeG (k i)) := by
  obtain ⟨n,r,hr⟩ := U.reps ⊤
  choose k hk using fun i => (⊤ : Level).le_range (hr.mem i)
  exact ⟨n,k,by simpa [hk]⟩

lemma tag_match {ι : Type} {k : ι → Khat} (hk : Reps U.sub (⊤ : Level).sub (fun i => includeG (k i)))
    (a : Khat) :
    ∃ i, eval (U := U) (includeG (k i)) = eval (includeG a) := by
  obtain ⟨i,hi⟩ := hk.cover (includeG a) (by simp)
  exact ⟨i, AlgHom.ext fun f => eval_same f hi⟩

private theorem finiteDim : FiniteDimensional (RatFunc ℂ) (E U) := by
  obtain ⟨n,k,hk⟩ := tags U
  obtain ⟨N,hN,le⟩ := U.exists_principal_le
  have : NeZero N := ⟨hN⟩
  let e (i : Fin n) : E U →ₐ[RatFunc ℂ] F :=
    { (eval (includeG (k i))) with commutes' := eval_base (k i) }
  let t (i : Fin n) : E U →ₐ[RatFunc ℂ] F.over N :=
    (e i).codRestrict _ fun f => eval_level le f (k i)
  refine FiniteDimensional.of_injective (AlgHom.pi t).toLinearMap ?_
  intro f g h
  refine ext fun a => ?_
  obtain ⟨i,hi⟩ := tag_match hk a
  rw [← hi]
  exact congrArg Subtype.val (congrFun h i)

instance : FiniteDimensional (RatFunc ℂ) (E U) := finiteDim

lemma projects_j (U : Level) : Projects (j U) := by rw [← base_X]; exact Projects.of

instance : IsArtinianRing (E U) := (projects_j U).artin

lemma eval_top (f : E ⊤) (k : Khat) : eval (includeG k) f = eval (includeG 1) f :=
  eval_same_int f (by simp)

lemma top_surjective :
    Function.Surjective (algebraMap (RatFunc ℂ) (E ⊤)) := by
  intro f
  obtain ⟨r,hr⟩ := F.level_baseC.mp (eval_level le_top f 1)
  refine ⟨r, ext fun k => ?_⟩
  rw [eval_base,hr,eval_top f k]

variable {A : Type*} [CommRing A] [Algebra ℂ A]

lemma rat_ext (f g : RatFunc ℂ →ₐ[ℂ] A) (h : f RatFunc.X = g RatFunc.X) :
    f = g := by
  apply IsLocalization.algHom_ext (nonZeroDivisors (Polynomial ℂ))
  ext
  exact h

lemma top_ext (f g : E ⊤ →ₐ[ℂ] A) (h : f (j ⊤) = g (j ⊤)) :
    f = g := by
  let i := IsScalarTower.toAlgHom ℂ (RatFunc ℂ) (E ⊤)
  have he : f.comp i = g.comp i := rat_ext _ _ (by
    rw [← base_X] at h
    exact h)
  refine AlgHom.ext fun x => ?_
  obtain ⟨r,rfl⟩ := top_surjective x
  exact DFunLike.congr_fun he r

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- All tuple points above a given `j` are obtained by evaluating at
integral tags and specializing by a fixed embedding of the modular
function field, when such an embedding exists. -/
lemma tag_conjugate (ω : E U →ₐ[ℂ] K) (σ : F →ₐ[ℂ] K)
    (h : ω (j U) = σ F.j) :
    ∃ k : Khat, ∀ f, ω f = σ (eval (includeG k) f) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨n,k,hk⟩ := tags U
  let t₀ := includeG 1
  have he : ω.comp (pull le_top) = σ.comp (eval t₀) :=
    top_ext _ _ (by rw [AlgHom.comp_apply, pull_j, h, AlgHom.comp_apply, eval_j])
  obtain ⟨i,hi⟩ := Corr.match_split le_top hk
    (σ.toRingHom.comp (eval t₀).toRingHom)
    (fun i => σ.toRingHom.comp (eval (includeG (k i))).toRingHom)
    (by intro x p hp; rw [← Polynomial.map_map,hp.splits]; simp [t₀, Polynomial.map_prod]) ω.toRingHom (DFunLike.congr_fun he)
  exact ⟨k i,hi⟩

variable [IsAlgClosed K]

lemma exists_modular (ω : E U →ₐ[ℂ] K) : ∃ σ : F →ₐ[ℂ] K, ω (j U) = σ F.j := by
  let b := ω.comp (IsScalarTower.toAlgHom ℂ (RatFunc ℂ) (E U))
  let := b.toRingHom.toAlgebra
  have : IsScalarTower ℂ (RatFunc ℂ) K :=
    IsScalarTower.of_algebraMap_eq fun c => (b.commutes c).symm
  let σ : F →ₐ[RatFunc ℂ] K := IsAlgClosed.lift
  refine ⟨σ.restrictScalars ℂ, ?_⟩
  rw [← base_X, ← F.baseC_X]
  exact (σ.commutes _).symm

lemma exists_tag (ω : E U →ₐ[ℂ] K) :
    ∃ σ : F →ₐ[ℂ] K, ∃ k : Khat, ∀ f, ω f = σ (eval (includeG k) f) := by
  obtain ⟨σ,h⟩ := exists_modular ω
  exact ⟨σ, tag_conjugate ω σ h⟩

lemma exists_lift (le : U ≤ V) (ω : E V →ₐ[ℂ] K) :
    ∃ φ : E U →ₐ[ℂ] K, ∀ f, φ (pull le f) = ω f := by
  obtain ⟨σ,k,h⟩ := exists_tag ω
  exact ⟨σ.comp (eval (includeG k)), fun f => by rw [AlgHom.comp_apply, eval_pull, h]⟩

omit [Algebra ℂ K] in
lemma exists_lift_ring (le : U ≤ V) (ω : E V →+* K) :
    ∃ φ : E U →+* K, ∀ f, φ (pull le f) = ω f := by
  let : Algebra ℂ K := (ω.comp (algebraMap ℂ _)).toAlgebra
  obtain ⟨φ,h⟩ := exists_lift le (K := K) { ω with commutes' := fun _ => rfl }
  exact ⟨φ.toRingHom,h⟩

omit [Algebra ℂ K] [IsAlgClosed K] in
lemma conjugate_ring (le : U ≤ V) (hn : V.sub ≤ Subgroup.normalizer U.sub)
    (ω φ : E U →+* K) (he : ∀ x, ω (pull le x) = φ (pull le x)) :
    ∃ g, ∃ hg : g ∈ V.sub, ∀ x, ω x = φ (deck g (hn hg) x) := by
  let : Algebra ℂ K := (ω.comp (algebraMap ℂ _)).toAlgebra
  have he' (c : ℂ) : φ (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
    show _ = ω _
    rw [← (pull le).commutes c, he]
  exact conjugate le hn (A := K)
    { ω with commutes' := fun _ => rfl } { φ with commutes' := he' } he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E
