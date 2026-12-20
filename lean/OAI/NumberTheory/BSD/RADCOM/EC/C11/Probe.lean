module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Defs

/-!
Section-space bundles over the dual power, with evaluation maps. Here
we just set up the definitions. See `PathFacts` for existence and basic
properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable [Fintype I] [Fintype J] [Fintype K]
variable {T : Space KB}

/-- Family line on probe × parameter. -/
def family (t : T ⟶ mp I) (L : Line T) : Line (T.prod (mp I)) :=
  L.pull (fst _ _) + Psum (fst _ _ ≫ t) (snd _ _)

lemma pull_family (t : T ⟶ mp I) (L : Line T) (x : X ⟶ T) (y : X ⟶ mp I) :
    (family t L).pull (x.pair y) = L.pull x + Psum (x ≫ t) y := by
  rw [family, Line.pull_add, pull_Psum]; rfl

lemma family_pull (t : T ⟶ mp I) (L : Line T) (x : X ⟶ T) :
    family (x ≫ t) (L.pull x) = (family t L).pull (x.prod (𝟙 _)) := by
  rw [family, family, Line.pull_add, pull_Psum]; rfl

lemma family_add (t : T ⟶ mp I) (L H : Line T) :
    family t (L+H) = family t L + H.pull (fst _ _) := by
  rw [family, family, Line.pull_add, add_right_comm]

lemma family_tors (a : I → Γ) (L : Line T) :
    family (tors a) L = L.pull (fst _ _) + (torLine a).pull (snd _ _) := by
  simp [family, pull_torLine]

lemma family_reindex (e : I ≃ J) (t : T ⟶ mp J) (L : Line T) :
    family t L = (family (t ≫ rename e) L).pull (Hom.prod (𝟙 _) (rename e)) := by
  rw [family, family, Line.pull_add, pull_Psum, Psum_reindex e]
  rfl

lemma family_blocks (e : I ⊕ J ≃ K) (t : T ⟶ mp K) (L₁ L₂ : Line T) :
    family t (L₁+L₂) =
      (family (t ≫ rename (e ∘ Sum.inl)) L₁).pull (Hom.prod (𝟙 _) (rename (e ∘ Sum.inl))) +
      (family (t ≫ rename (e ∘ Sum.inr)) L₂).pull (Hom.prod (𝟙 _) (rename (e ∘ Sum.inr))) := by
  simp only [family, Line.pull_add, pull_Psum]
  rw [Psum_blocks e, add_add_add_comm]
  rfl

abbrev testVB (t : T ⟶ mp I) (L : Line T) (r : ℕ) : Bundle (mp I) (Fin r) :=
  relVB (family t L) r

abbrev testEval (t : T ⟶ mp I) (L : Line T) (r : ℕ) :
    Matrix Unit (Fin r) (T.prod (mp I)).Fn :=
  relRow (family t L) r

/-- Evaluating the family row at a section of the projection to the parameter. -/
lemma testEval_at {t : T ⟶ mp I} {L : Line T} {r : ℕ}
    (h : HasRel (family t L) r) (x : mp I ⟶ T) :
    (testEval t L r).map (x.pair (𝟙 _)).comap ∈
      (testVB t L r).hom ((family t L).pull (x.pair (𝟙 _))).bundle := by
  have g := Bundle.comap_mem (x.pair (𝟙 _)) h.mem
  exact g

section Path

variable (a : I → Γ) (w : I → ℤ) (L : Line M) (q : ℤ)

abbrev pathVB : Bundle (mp I) (Fin q.toNat) :=
  testVB (path a w) L q.toNat

def pathRow (x : Γ) : Matrix Unit (Fin q.toNat) (mp I).Fn :=
  (testEval (path a w) L q.toNat).map ((tor x).pair (𝟙 _)).comap

def pathRows (S : Finset Γ) : Matrix S (Fin q.toNat) (mp I).Fn :=
  Matrix.of fun x => pathRow a w L q x ()

lemma pathRows_apply (S : Finset Γ) (x : S) (i) :
    pathRows a w L q S x i = pathRow a w L q x () i := rfl

lemma pathRow_apply (x : Γ) (i) (y : mp I R) :
    pathRow a w L q x () i y =
      testEval (path a w) L q.toNat () i (tor x y, y) := rfl

lemma pathRow_testKB (x : Γ) (i) (y : mp I testKB) :
    pathRow a w L q x () i y =
      testEval (path a w) L q.toNat () i (torpt x, y) := by
  rw [pathRow_apply, tor_apply_testKB]

omit [Fintype J] in
lemma pathRows_mul_apply (S : Finset Γ) (f : Matrix (Fin q.toNat) J (mp I).Fn)
    (x : S) (j : J) :
    (pathRows a w L q S * f) x j = (pathRow a w L q x * f) () j := rfl

variable {L q}

lemma family_path_at (h : IsTwist L q) (x : Γ) :
    (family (path a w) L).pull ((tor x).pair (𝟙 _)) =
      torLine (pathT a w x) := by
  rw [pull_family, h.pull_tor, tor_path, zero_add, torLine]

lemma pathRow_mem_of_hasRel (h : IsTwist L q)
    (hr : HasRel (family (path a w) L) q.toNat) (x : Γ) :
    pathRow a w L q x ∈ (pathVB a w L q).hom (torLine (pathT a w x)).bundle := by
  rw [← family_path_at _ _ h]
  exact testEval_at hr _

end Path

abbrev Tor2 := Fin 2 → Γ

section Surf

variable (L : Line surf) (B : BMat)

abbrev surfVB : Bundle surf (Fin B.det.toNat) :=
  testVB (𝟙 surf) L B.det.toNat

def surfRow (x : Tor2) : Matrix Unit (Fin B.det.toNat) surf.Fn :=
  (testEval (𝟙 surf) L B.det.toNat).map ((tors x).pair (𝟙 _)).comap

def surfRows (S : Finset Tor2) : Matrix S (Fin B.det.toNat) surf.Fn :=
  Matrix.of fun x => surfRow L B x ()

lemma surfRows_apply (S : Finset Tor2) (x : S) (i) :
    surfRows L B S x i = surfRow L B x () i := rfl

lemma surfRow_apply (x : Tor2) (i) (y : surf R) :
    surfRow L B x () i y =
      testEval (𝟙 surf) L B.det.toNat () i (tors x y, y) := rfl

lemma surfRow_testKB (x : Tor2) (i) (y : surf testKB) :
    surfRow L B x () i y =
      testEval (𝟙 surf) L B.det.toNat () i (torspt x, y) := by
  rw [surfRow_apply, tors_apply_testKB]

omit [Fintype J] in
lemma surfRows_mul_apply (S : Finset Tor2) (f : Matrix (Fin B.det.toNat) J surf.Fn)
    (x : S) (j : J) :
    (surfRows L B S * f) x j = (surfRow L B x * f) () j := rfl

variable {L B}

lemma family_surf_at (h : IsMat L B) (x : Tor2) :
    (family (𝟙 surf) L).pull ((tors x).pair (𝟙 _)) = torLine x := by
  rw [pull_family, h.pull_tors, Category.comp_id, zero_add, torLine]

lemma surfRow_mem_of_hasRel (h : IsMat L B)
    (hr : HasRel (family (𝟙 surf) L) B.det.toNat) (x : Tor2) :
    surfRow L B x ∈ (surfVB L B).hom (torLine x).bundle := by
  rw [← family_surf_at h]
  exact testEval_at hr _

end Surf

end OAI.NumberTheory.BSD.RADCOM.C11EC
