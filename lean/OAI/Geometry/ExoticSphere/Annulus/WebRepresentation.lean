import OAI.Geometry.ExoticSphere.Annulus.FrameMatrices

/-!
Use the normalized matrices to realize the degree-zero web calculus by intertwiners.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.WebMatrices
open scoped Matrix Classical
open AnnularWords Skein.EnhancedSewing Skein.SignedDisk.WebSector
open OAI.RepresentationTheory.Algebraic
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Module

lemma catalan_diff (n : ℕ) :
    (2*n).choose n - (2*n).choose (n+1) = catalan n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n+1 by omega)
  rw [Nat.sub_mul, Nat.choose_succ_right_eq,
    show 2*n - n = n by omega, Nat.mul_add, Nat.mul_one,
    Nat.add_sub_cancel_left, Nat.mul_comm (catalan n),
    succ_mul_catalan_eq_centralBinom]
  rfl

lemma many_planarLines (x y : Word .bare) :
    finrank ℂ (intertwiner x y) ≤ Fintype.card (PlanarLines x y) := by
  by_cases h : x.weight = y.weight
  · obtain ⟨m, e⟩ := even_of_weight x y h
    rw [finrank_intertwiner_eq x y h m (by omega), catalan_diff]
    have q : (signedBoundary x).charge = (signedBoundary y).charge := by rw [signedBoundary_height,signedBoundary_height,h]
    have sur := Matching.chords_surj q
    refine le_trans ?_ (Fintype.card_le_of_surjective _ sur)
    rw [signedBoundary_n, signedBoundary_n, e, ← two_mul]
    exact Combinatorics.NoncrossingMatching.catalan_le_card_pairing m
  rw [finrank_intertwiner_ne x y h]
  exact Nat.zero_le _

def webIntertwiner (x y : Word .bare) (r : PlanarLines x y) : intertwiner x y :=
  ⟨normalizedMatrix r.web, (mem_intertwiner ..).mpr (normalizedMatrix_GL _)⟩

lemma webIntertwiner_independent (x y : Word .bare) : LinearIndependent ℂ (webIntertwiner x y) :=
  LinearIndependent.of_comp (intertwiner x y).subtype (normalizedMatrix_independent x y)

def intertwinerBasis (x y : Word .bare) : Basis (PlanarLines x y) ℂ (intertwiner x y) :=
  Basis.mk (webIntertwiner_independent x y)
    ((webIntertwiner_independent x y).span_eq_top_of_card_eq_finrank'
      (le_antisymm (webIntertwiner_independent x y).fintype_card_le_finrank (many_planarLines x y))).ge

lemma intertwinerBasis_apply (x y : Word .bare) (r : PlanarLines x y) :
    intertwinerBasis x y r = webIntertwiner x y r := Basis.mk_apply ..

variable {ι : Type} {S : Morita.BundledCategory} {cl : ι → S} {w : ι → Word .bare}

section

variable {U : Cochain}

abbrev degreeZero (U : Cochain) := U.coh.cx.component 0

def projectZero : Morita.Cohomology U →ₗ[ℂ] degreeZero U :=
  (U.coh.cx.proj 0).codRestrict _ (fun x => ⟨x, rfl⟩)

lemma projectZero_val (x : Morita.Cohomology U) (hx : Morita.Homogeneous 0 x) :
    (projectZero x).val = x :=
  U.coh.cx.mem_component.mp hx

lemma projectZero_zero {g : Degree} (x : Morita.Cohomology U) (hx : Morita.Homogeneous g x)
    (n : g ≠ 0) :
    projectZero x = 0 :=
  Subtype.ext (U.coh.cx.proj_eq_zero_of_ne (Ne.symm n) hx)

end

variable (d : WebCalculus w cl)

def webClass (i j : ι) (r : PlanarLines (w i) (w j)) : degreeZero (S.homComplex (cl i) (cl j)) :=
  ⟨d.webClass i j r.web, d.graded ..⟩

lemma webClass_independent (i j) : LinearIndependent ℂ (webClass d i j) :=
  LinearIndependent.of_comp (degreeZero _).subtype (d.independent i j)

def degreeZeroBasis (i j) :
    Basis (PlanarLines (w i) (w j)) ℂ (degreeZero (S.homComplex (cl i) (cl j))) :=
  Basis.mk (webClass_independent d i j) (by
    intro x _
    have h :
        x.val ∈ (Submodule.span ℂ (Set.range (webClass d i j))).map (degreeZero _).subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact d.span i j x.val x.property
    obtain ⟨y, hy, e⟩ := h
    have : y = x := Subtype.ext e
    exact this ▸ hy)

lemma degreeZeroBasis_apply (i j) (r) : degreeZeroBasis d i j r = webClass d i j r :=
  Basis.mk_apply ..

def basisEquiv (i j) : degreeZero (S.homComplex (cl i) (cl j)) ≃ₗ[ℂ] intertwiner (w i) (w j) :=
  (degreeZeroBasis d i j).equiv (intertwinerBasis _ _) (.refl _)

lemma basisEquiv_apply (i j) (r) :
    basisEquiv d i j (webClass d i j r) = webIntertwiner (w i) (w j) r := by
  rw [basisEquiv, ← degreeZeroBasis_apply, Basis.equiv_apply, intertwinerBasis_apply]
  rfl

def matrixOfHom {i j} : S.cohomology (cl i) (cl j) →ₗ[ℂ] RepHom (w i) (w j) :=
  (intertwiner _ _).subtype ∘ₗ (basisEquiv d i j).toLinearMap ∘ₗ projectZero

lemma read_graded {i j} (x : S.cohomology (cl i) (cl j)) {g : Degree} (n : g ≠ 0)
    (hx : Morita.Homogeneous g x) :
    matrixOfHom d x = 0 := by
  rw [matrixOfHom, LinearMap.comp_apply, LinearMap.comp_apply, projectZero_zero x hx n, map_zero,
      map_zero]

lemma read_faithful {i j} (x : S.cohomology (cl i) (cl j)) (hx : Morita.Homogeneous 0 x)
    (e : matrixOfHom d x = 0) :
    x = 0 := by
  have : projectZero x = 0 := (basisEquiv d i j).injective (by rw [map_zero]; exact Subtype.ext e)
  rw [← projectZero_val x hx, this]
  rfl

lemma read_range (i j) (M : RepHom (w i) (w j)) :
    Intertwines (w i) (w j) M ↔ ∃ x : S.cohomology (cl i) (cl j), Morita.Homogeneous 0 x ∧
      matrixOfHom d x = M := by
  rw [← mem_intertwiner]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (basisEquiv d i j).surjective ⟨M, h⟩
    refine ⟨x.val, x.property, ?_⟩
    change (basisEquiv d i j (projectZero x.val)).val = _
    rw [show projectZero x.val = x from Subtype.ext (projectZero_val _ x.property), hx]
  · rintro ⟨x, _, rfl⟩
    exact (basisEquiv d i j (projectZero x)).property

lemma read_line (i j) (r : PlanarLines (w i) (w j)) :
    matrixOfHom d (d.webClass i j r.web) = normalizedMatrix r.web := by
  have e : projectZero (d.webClass i j r.web) = webClass d i j r :=
    Subtype.ext (projectZero_val _ (d.graded ..))
  change (basisEquiv d i j _).val = _
  rw [e, basisEquiv_apply]
  rfl

lemma read_mark (i j) (x : Webs (w i) (w j)) :
    matrixOfHom d (d.webClass i j x) = normalizedMatrix x := by
  obtain ⟨_, _, ⟨p⟩, e⟩ := d.split i j x
  rw [normalizedMatrix_split x p, e, map_smul, read_line]

lemma read_one (i) : matrixOfHom d (S.one (cl i)) = 1 := by
  rw [← d.empty, read_mark, normalizedMatrix_empty]

def projectDegreeZero {U : Cochain} : Morita.Cohomology U →ₗ[ℂ] Morita.Cohomology U :=
  (degreeZero U).subtype ∘ₗ projectZero

lemma projectDegreeZero_zero {U : Cochain} {g : Degree} (x : Morita.Cohomology U)
    (hx : Morita.Homogeneous g x) (n : g ≠ 0) :
    projectDegreeZero x = 0 :=
  congrArg Subtype.val (projectZero_zero x hx n)

lemma projectDegreeZero_span {i j} (x : S.cohomology (cl i) (cl j)) :
    projectDegreeZero x ∈ Submodule.span ℂ (Set.range (fun r : PlanarLines (w i)
          (w j) => d.webClass i j r.web)) :=
  d.span i j (projectDegreeZero x) (projectZero x).property

lemma read_projectDegreeZero {i j} (x : S.cohomology (cl i) (cl j)) :
    matrixOfHom d (projectDegreeZero x) = matrixOfHom d x := by
  have : projectZero (projectDegreeZero x) = projectZero x :=
    Subtype.ext (projectZero_val _ (projectZero x).property)
  change (basisEquiv d i j _).val = _
  rw [this]
  rfl

lemma clear_both {i i' j j' k k'}
    (B : S.cohomology (cl i) (cl i') →ₗ[ℂ] S.cohomology (cl j) (cl j') →ₗ[ℂ] S.cohomology (cl k)
        (cl k'))
    (gr : ∀ g h u v, Morita.Homogeneous g u → Morita.Homogeneous h v → Morita.Homogeneous (g+h)
        (B u v))
    (u v) :
    matrixOfHom d (B (projectDegreeZero u) (projectDegreeZero v)) = matrixOfHom d (B u v) := by
  induction u using (S.homComplex _ _).coh.cx.toGrading.induction with
  | A x y p q =>
    simp only [map_add, LinearMap.add_apply, p, q]
  | H g x hx =>
    induction v using (S.homComplex _ _).coh.cx.toGrading.induction with
    | A y z p q => simp only [map_add, p, q]
    | H h y hy =>

      by_cases nx : x = 0
      · simp [nx]
      by_cases ny : y = 0
      · simp [ny]
      have hg := d.concentration i i' g x hx nx
      have hh := d.concentration j j' h y hy ny
      by_cases s : g + h = 0
      · have e := congrArg Prod.snd s
        rw [Prod.snd_add, Prod.snd_zero] at e
        have g0 : g = 0 := Prod.ext (hg.2.2 (by omega)) (by change g.2 = 0; omega)
        subst g
        rw [zero_add] at s
        subst h
        rw [show projectDegreeZero x = x from projectZero_val _ hx, show projectDegreeZero y =
            y from projectZero_val _ hy]
      rw [read_graded d _ s (gr _ _ _ _ hx hy)]
      by_cases p : g = 0
      · rw [p, zero_add] at s
        simp [projectDegreeZero_zero y hy s]
      simp [projectDegreeZero_zero x hx p]

lemma read_mul {i j k} (u : S.cohomology (cl j) (cl k)) (v : S.cohomology (cl i) (cl j)) :
    matrixOfHom d (u ⋄ v) = matrixOfHom d u * matrixOfHom d v := by
  rw [← clear_both d _ (fun _ _ _ _ h t => h.mul t), ← read_projectDegreeZero d u,
      ← read_projectDegreeZero d v]
  refine Submodule.span_induction₂
    (p := fun x y _ _ => matrixOfHom d (x ⋄ y) = matrixOfHom d x * matrixOfHom d y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (projectDegreeZero_span d u) (projectDegreeZero_span d v)
  · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    rw [← d.stack, read_mark, read_mark, read_mark, normalizedMatrix_stack]
  · simp
  · simp
  · intro _ _ _ _ _ _ h k
    rw [map_add, LinearMap.add_apply, map_add, h, k, map_add, Matrix.add_mul]
  · intro _ _ _ _ _ _ h k
    rw [map_add, map_add, h, k, map_add, Matrix.mul_add]
  · intro _ _ _ _ _ h
    rw [map_smul, LinearMap.smul_apply, map_smul, h, map_smul, Matrix.smul_mul]
  · intro _ _ _ _ _ h
    rw [map_smul, map_smul, h, map_smul, Matrix.mul_smul]

open AnnularWords.Word

lemma read_side (i i' j j' k k')
    (e : (w i).append (w j) = w k)
    (e' : (w i').append (w j') = w k')
    (B : S.cohomology (cl i) (cl i') →ₗ[ℂ] S.cohomology (cl j) (cl j') →ₗ[ℂ] S.cohomology (cl k)
        (cl k'))
    (gr : ∀ g h u v, Morita.Homogeneous g u → Morita.Homogeneous h v → Morita.Homogeneous (g+h)
        (B u v))
    (web : ∀ x y,
      B (d.webClass i i' x) (d.webClass j j' y) =
        d.webClass k k' (x.side y (signedBoundary_of_cat e) (signedBoundary_of_cat e')))
    (u v a a' b b') :
    matrixOfHom d (B u v) (castCol e' (appendCol a' b')) (castCol e (appendCol a b)) =
      matrixOfHom d u a' a * matrixOfHom d v b' b := by
  rw [← clear_both d _ gr, ← read_projectDegreeZero d u, ← read_projectDegreeZero d v]
  refine Submodule.span_induction₂ (p := fun x y _ _ =>
    matrixOfHom d (B x y) (castCol e' (appendCol a' b')) (castCol e (appendCol a b)) =
      matrixOfHom d x a' a * matrixOfHom d y b' b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (projectDegreeZero_span d u) (projectDegreeZero_span d v)
  · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    rw [web, read_mark, read_mark, read_mark, normalizedMatrix_side]
  · simp
  · simp
  · intro _ _ _ _ _ _ h r
    rw [map_add, LinearMap.add_apply, map_add, Matrix.add_apply, h, r,
      map_add, Matrix.add_apply, add_mul]

  · intro _ _ _ _ _ _ h r
    rw [map_add, map_add, Matrix.add_apply, h, r, map_add, Matrix.add_apply, mul_add]
  · intro _ _ _ _ _ h
    rw [map_smul, LinearMap.smul_apply, map_smul, Matrix.smul_apply, h,
      map_smul, Matrix.smul_apply, smul_mul_assoc]
  · intro _ _ _ _ _ h
    rw [map_smul, map_smul, Matrix.smul_apply, h, map_smul, Matrix.smul_apply, mul_smul_comm]

end Annulus.ParallelCores.WebMatrices

namespace Annulus.ParallelCores
open WebMatrices

variable {ι : Type} {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {cl : ι → S}
  {w : ι → AnnularWords.Word .bare}

def WebCalculus.representation (d : WebCalculus w cl) : d.WebRepresentation where
  degreeBound := d.concentration
  map := matrixOfHom d
  mul := read_mul d
  one := read_one d
  map_eq_zero_of_degree_ne := read_graded d
  faithful := read_faithful d
  range := read_range d
  adapter i j e x h a b := by rw [read_mark]; exact normalizedMatrix_through x h e a b
  cup i j s e f x h a b := by rw [read_mark]; exact normalizedMatrix_cup s x h e f a b
  cap i j s e f x h a b := by rw [read_mark]; exact normalizedMatrix_cap s x h e f a b
  swap i j k l adj r step signs x y h t a b := by
    rw [← normalizedMatrix_swap _ _ k l adj r step signs x y h t]
    unfold snip
    split <;> rw [map_sub, read_mark, read_mark]
  side := read_side d

end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere
