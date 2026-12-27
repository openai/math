module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import Mathlib.Algebra.Homology.Single

/-!
# Complexes and cohomology concentrated in one degree
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C]

/-- Strict concentration. -/
def Thin [HasZeroMorphisms C] (X : CochainComplex C ℤ) (i : ℤ) : Prop :=
  ∀ j, j ≠ i → IsZero (X.X j)

/-- Concentration on cohomology. -/
def ThinH [Abelian C] (X : CochainComplex C ℤ) (i : ℤ) : Prop :=
  ∀ j, j ≠ i → IsZero (X.homology j)

namespace Thin

variable [HasZeroMorphisms C] {X Y : CochainComplex C ℤ} {i : ℤ}

lemma d (hx : Thin X i) (j k) : X.d j k = 0 := by
  by_cases hj : j = i
  · by_cases hk : k = i
    · exact X.shape _ _ (by simp [hj, hk])
    exact (hx k hk).eq_of_tgt _ _
  exact (hx j hj).eq_of_src _ _

lemma lower (hx : Thin X i) : CochainLower X :=
  ⟨⟨i,(CochainComplex.isStrictlyGE_iff X i).mpr (fun j h => hx j (by omega))⟩⟩

lemma upper (hx : Thin X i) : CochainUpper X :=
  ⟨⟨i,(CochainComplex.isStrictlyLE_iff X i).mpr (fun j h => hx j (by omega))⟩⟩

lemma projective (hx : Thin X i) (h : Projective (X.X i)) (n) : Projective (X.X n) := by
  by_cases e : n = i
  · subst n; exact h
  exact (hx n e).projective

lemma src_ext (hx : Thin X i) {f g : X ⟶ Y} (h : f.f i = g.f i) : f = g := by
  ext n
  by_cases e : n = i
  · subst n; exact h
  exact (hx n e).eq_of_src _ _

lemma tgt_ext (hy : Thin Y i) {f g : X ⟶ Y} (h : f.f i = g.f i) : f = g := by
  ext n
  by_cases e : n = i
  · subst n; exact h
  exact (hy n e).eq_of_tgt _ _

/-- Build a chain map supported in one degree. -/
def here (f : X.X i ⟶ Y.X i)
    (h : X.d (i-1) i ≫ f = 0) (h' : f ≫ Y.d i (i+1) = 0) : X ⟶ Y where
  f n := if hn : i = n then hn ▸ f else 0
  comm' := by
    rintro n _ rfl
    split
    · subst n; simpa
    split
    · subst i; rw [add_sub_cancel_right] at h; simpa using h.symm
    simp

@[simp]
lemma here_f (f : X.X i ⟶ Y.X i) (h h') : (here f h h').f i = f := by simp [here]

lemma exists_from (hx : Thin X i) (f : X.X i ⟶ Y.X i) (h : f ≫ Y.d i (i+1) = 0) :
    ∃ g : X ⟶ Y, g.f i = f :=
  ⟨here f (by rw [hx.d, zero_comp]) h, here_f ..⟩

lemma exists_to (hy : Thin Y i) (f : X.X i ⟶ Y.X i) (h : X.d (i-1) i ≫ f = 0) :
    ∃ g : X ⟶ Y, g.f i = f :=
  ⟨here f h (by rw [hy.d, comp_zero]), here_f ..⟩

lemma one [HasZeroObject C] (P : C) (i : ℤ) :
    Thin ((single C (.up ℤ) i).obj P) i := isZero_single_obj_X _ _ _

lemma exists_one [HasZeroObject C] (P : C) (i : ℤ) :
    ∃ X : CochainComplex C ℤ, Thin X i ∧ Nonempty (X.X i ≅ P) :=
  ⟨_, one P i, ⟨eqToIso (single_obj_X_self ..)⟩⟩

end Thin

variable [Abelian C] {X Y : CochainComplex C ℤ} {i : ℤ}

namespace Thin

lemma hIso_exists (hx : Thin X i) (n : ℤ) :
    ∃ e : X.X n ≅ X.homology n, IsClass (𝟙 _) e.hom := by
  obtain ⟨a, ha⟩ := IsClass.exists_class (x := 𝟙 (X.X n)) (by rw [hx.d, comp_zero])
  have := ha.isIso (by infer_instance) (hx.d ..)
  exact ⟨asIso a, ha⟩

/-- The cohomology of a thin complex. -/
def hIso (hx : Thin X i) : X.X i ≅ X.homology i :=
  (hx.hIso_exists i).choose

lemma repr (hx : Thin X i) : IsClass (𝟙 _) hx.hIso.hom :=
  (hx.hIso_exists i).choose_spec

lemma rep_map (hx : Thin X i) (f : X ⟶ Y) :
    IsClass (f.f i) (hx.hIso.hom ≫ homologyMap f i) := by
  simpa using hx.repr.map f

lemma pre (hx : Thin X i) {P} (x : P ⟶ X.X i) :
    IsClass x (x ≫ hx.hIso.hom) := by simpa using hx.repr.pre x

lemma thinH (hx : Thin X i) : ThinH X i := by
  intro n h
  obtain ⟨e, -⟩ := hx.hIso_exists n
  exact (hx n h).of_iso e.symm

end Thin

lemma ThinH.qi (hx : ThinH X i) (hy : ThinH Y i)
    {f : X ⟶ Y} (hf : IsIso (homologyMap f i)) : QuasiIso f := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap f n).mpr ?_⟩
  by_cases e : n = i
  · subst n; exact hf
  exact (hx n e).isIso (hy n e) _

lemma ThinH.transfer (hx : ThinH X i) (f : X ⟶ Y) [QuasiIso f] : ThinH Y i :=
  fun n h => (hx n h).of_iso (asIso (homologyMap f n)).symm

lemma Thin.qi (hx : Thin X i) (hy : ThinH Y i)
    (f : X ⟶ Y) {a} (ha : IsClass (f.f i) a) (ea : IsIso a) :
    QuasiIso f := by
  apply hx.thinH.qi hy
  rwa [← isIso_comp_left_iff hx.hIso.hom, (hx.rep_map f).unique ha]

lemma Thin.exists_qi (hx : Thin X i) (hy : ThinH Y i) [Projective (X.X i)]
    (e : X.X i ≅ Y.homology i) :
    ∃ f : X ⟶ Y, IsClass (f.f i) e.hom ∧ QuasiIso f := by
  obtain ⟨x,h⟩ := IsClass.exists_repr e.hom
  obtain ⟨f,rfl⟩ := hx.exists_from x (h.d _)
  exact ⟨f,h,hx.qi hy f h (Iso.isIso_hom e)⟩

lemma ThinH.exists_qi (hy : ThinH Y i) [Projective (Y.homology i)] :
    ∃ (X : CochainComplex C ℤ) (f : X ⟶ Y), Thin X i ∧ QuasiIso f := by
  obtain ⟨X,hx,⟨e⟩⟩ := Thin.exists_one (Y.homology i) i
  have := Projective.of_iso e.symm inferInstance
  obtain ⟨f,-,hf⟩ := hx.exists_qi hy e
  exact ⟨X,f,hx,hf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
