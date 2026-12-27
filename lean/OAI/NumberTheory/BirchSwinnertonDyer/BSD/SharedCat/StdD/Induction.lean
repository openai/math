module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Singles
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Truncation-triangle inductions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Category DerivedCategory Pretriangulated DerivedCategory.TStructure

namespace BSD.SharedCat.StdD

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasDerivedCategory C] [HasDerivedCategory D]

open HomologySequence in
/-- Strip off the top cohomology. -/
lemma peel (X : DerivedCategory C) (a b : ℤ) [X.IsGE a] [X.IsLE b] (hab : a ≤ b) :
    ∃ (L U : DerivedCategory C) (_ : L.IsGE a) (_ : L.IsLE (b-1))
      (_ : U.IsGE b) (_ : U.IsLE b)
      (u : L ⟶ X) (v : X ⟶ U) (δ : U ⟶ _),
      Triangle.mk u v δ ∈ distTriang _ ∧
      (∀ i < b, IsIso ((homologyFunctor C i).map u)) ∧
      IsIso ((homologyFunctor C b).map v) := by
  obtain ⟨L, U, l, r, u, v, δ, d⟩ := t.exists_triangle X (b-1) b (by omega)
  have : L.IsLE (b-1) := ⟨l⟩
  have : U.IsGE b := ⟨r⟩
  have wall (i : ℤ) (hi : i < b) : IsIso ((homologyFunctor C i).map u) := by
    have : Mono ((homologyFunctor C i).map u) :=
      (mono_homologyMap_mor₁_iff _ d (i-1) i (by omega)).mpr
        ((U.isZero_of_isGE b (i-1) (by omega)).eq_of_src ..)
    have : Epi ((homologyFunctor C i).map u) :=
      (epi_homologyMap_mor₁_iff _ d i).mpr ((U.isZero_of_isGE b i hi).eq_of_tgt ..)
    exact isIso_of_mono_of_epi _
  have top (i : ℤ) (hi : b ≤ i) : IsIso ((homologyFunctor C i).map v) := by
    have : Mono ((homologyFunctor C i).map v) :=
      (mono_homologyMap_mor₂_iff _ d i).mpr
        ((L.isZero_of_isLE (b-1) i (by omega)).eq_of_src ..)
    have : Epi ((homologyFunctor C i).map v) :=
      (epi_homologyMap_mor₂_iff _ d i (i+1) rfl).mpr
        ((L.isZero_of_isLE (b-1) (i+1) (by omega)).eq_of_tgt ..)
    exact isIso_of_mono_of_epi _
  refine ⟨L, U, ?_, inferInstance, inferInstance, ?_, u, v, δ, d, wall, top _ le_rfl⟩
  · refine (isGE_iff ..).mpr fun i hi => ?_
    have := wall i (by omega)
    exact (X.isZero_of_isGE a i hi).of_iso (asIso ((homologyFunctor C i).map u))
  · refine (isLE_iff ..).mpr fun i hi => ?_
    have := top i hi.le
    exact (X.isZero_of_isLE b i hi).of_iso (asIso ((homologyFunctor C i).map v)).symm

lemma devissage {P : DerivedCategory C → Prop} (iso : ∀ {X Y}, (X ≅ Y) → P Y → P X)
    (pure : ∀ i A, P ((singleFunctor C i).obj A))
    (step : Across P)
    (X : DerivedCategory C) (a b : ℤ) [X.IsGE a] [X.IsLE b] :
    P X := by
  have diag (U : DerivedCategory C) (i : ℤ) [U.IsGE i] [U.IsLE i] : P U := by
    obtain ⟨_, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE U i
    exact iso e (pure _ _)
  suffices ∀ n : ℕ, b-a ≤ n → P X from this (b-a).toNat (by omega)
  intro n
  induction n generalizing X a b with
  | zero =>
    intro h
    have := t.isLE_of_le X b a (by omega)
    exact diag X a
  | succ n ih =>
    intro h
    rcases le_total b a with h'|h'
    · have := t.isLE_of_le X b a h'
      exact diag X a
    obtain ⟨L, U, _, _, _, _, u, v, δ, d, -⟩ := peel X a b h'
    have := t.isGE_shift U b (-1) (b+1) (by omega)
    have := t.isLE_shift U b (-1) (b+1) (by omega)
    have := t.isGE_shift L a 1 (a-1) (by omega)
    have := t.isLE_shift L (b-1) 1 (b-2) (by omega)
    exact step _ d (diag (U⟦(-1 : ℤ)⟧) (b+1)) (ih L a (b-1) (by omega)) (diag U b)
      (ih (L⟦(1 : ℤ)⟧) (a-1) (b-2) (by omega))

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def GoodAll : Prop :=
  ∀ (X Y : DerivedCategory C) (a b c d : ℤ)
    [X.IsGE a] [X.IsLE b] [Y.IsGE c] [Y.IsLE d],
    Good F.mapDerivedCategory X Y

lemma goodAll (s : ∀ i j, GoodSingles F i j) : GoodAll F := by
  intro X Y a b c d _ _ _ _
  refine devissage (fun e => good_iso _ (.refl _) e) (fun j B => ?_) (across_right _ X) Y c d
  exact devissage (fun e => good_iso _ e (.refl _)) (fun i A => s i j A B)
    (across_left _ ((singleFunctor C j).obj B)) X a b

open ZeroObject

def Hit (a b : ℤ) (X : DerivedCategory D) : Prop :=
  ∃ Y : DerivedCategory C, Y.IsGE a ∧ Y.IsLE b ∧
    Nonempty (F.mapDerivedCategory.obj Y ≅ X)

lemma hit_empty (X : DerivedCategory D) (a b : ℤ) [X.IsGE a] [X.IsLE b] (h : b < a) :
    Hit F a b X :=
  ⟨0, t.isGE_of_isZero (isZero_zero _) a, t.isLE_of_isZero (isZero_zero _) b,
    ⟨(F.mapDerivedCategory.map_isZero (isZero_zero _)).iso
      ((IsZero.iff_id_eq_zero X).mpr (t.zero (𝟙 X) b a h))⟩⟩

lemma hit_pure (U : DerivedCategory D) (i : ℤ) [U.IsGE i] [U.IsLE i]
    (h : F.essImage ((homologyFunctor D i).obj U)) :
    Hit F i i U := by
  obtain ⟨B, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE U i
  obtain ⟨A, ⟨f⟩⟩ := h
  let w : F.obj A ≅ B :=
    f ≪≫ (homologyFunctor D i).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso D i).app B
  exact ⟨(singleFunctor C i).obj A, inferInstance, inferInstance,
    ⟨spot F i A ≪≫ (singleFunctor D i).mapIso w ≪≫ e.symm⟩⟩

variable {F}

lemma GoodAll.hit_step (g : GoodAll F)
    (T : Triangle (DerivedCategory D)) (d : T ∈ distTriang _) {a b : ℤ} (h : a ≤ b)
    (l : Hit F a (b-1) T.obj₁) (u : Hit F b b T.obj₃) :
    Hit F a b T.obj₂ := by
  obtain ⟨A, ha, _, ⟨e⟩⟩ := l
  obtain ⟨B, _, hb, ⟨i⟩⟩ := u
  have := t.isGE_shift A a 1 (a-1) (by omega)
  have := t.isLE_shift A (b-1) 1 (b-2) (by omega)
  obtain ⟨Y, p, q, r, tY, f⟩ := glue _ T d e i (g _ _ b b (a-1) (b-2))
  exact ⟨Y, t.isGE₂ _ tY a ha (t.isGE_of_ge B a b h),
    t.isLE₂ _ tY b (t.isLE_of_le A (b-1) b (by omega)) hb, f⟩

lemma GoodAll.hit (g : GoodAll F)
    (X : DerivedCategory D) (a b : ℤ) [X.IsGE a] [X.IsLE b]
    (h : ∀ i, a ≤ i → i ≤ b → F.essImage ((homologyFunctor D i).obj X)) :
    Hit F a b X := by
  suffices ∀ n : ℕ, b-a < n → Hit F a b X from this ((b-a).toNat+1) (by omega)
  intro n
  induction n generalizing X b with
  | zero => intro hn; exact hit_empty F X a b (by omega)
  | succ n ih =>
    intro hn
    rcases lt_or_ge b a with hb|hb
    · exact hit_empty F X a b hb
    obtain ⟨L, U, _, _, _, _, u, v, δ, d, l, _⟩ := peel X a b hb
    refine g.hit_step _ d hb (ih L (b-1) ?_ (by omega)) (hit_pure F U b ?_)
    · intro i hi hi'
      have := l i (by omega)
      exact (h i hi (by omega)).ofIso (asIso ((homologyFunctor D i).map u)).symm
    · exact (h b hb le_rfl).ofIso (asIso ((homologyFunctor D b).map v))

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
