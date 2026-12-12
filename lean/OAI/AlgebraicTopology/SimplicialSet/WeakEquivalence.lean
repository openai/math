import OAI.AlgebraicTopology.SimplicialSet.KanLifting
import OAI.AlgebraicTopology.SimplicialSet.NerveHomotopy

/-!
Weak equivalences are tested by precomposition on homotopy classes of maps into Kan complexes.
-/

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed SimplicialObject Opposite
  Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
universe u

open Lifting
open CartesianMonoidalCategory
open SSet.modelCategoryQuillen
variable {A B X Y Z : SSet.{u}}
set_option quotPrecheck false
local notation "∆2" => (Δ[2] : SSet)
local notation "∆1" => (Δ[1] : SSet)
local notation "∆0" => (Δ[0] : SSet)
local notation "∂ₗ" => (stdSimplex.δ (1 : Fin 2))
local notation "∂ᵣ" => (stdSimplex.δ (0 : Fin 2))
local notation "K◅" => (stdSimplex.δ (0 : Fin 3))
local notation "K⋯" => (stdSimplex.δ (1 : Fin 3))
local notation "K▻" => (stdSimplex.δ (2 : Fin 3))
local notation "Ξ" => stdSimplex.σ (0:Fin 2)

lemma whisker_leftEndpoint : X ◁ ∂ₗ = fst X ∆0 ≫ ι₀ := by
 apply NatTrans.ext; funext i; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩; apply Prod.ext
 · rfl
 obtain ⟨n⟩ := i; obtain ⟨n⟩ := n; change ((stdSimplex.map (SimplexCategory.δ 1)).app _ t) = _
 apply DFunLike.ext'; funext j
 change (SimplexCategory.δ (1 : Fin 2)) (t j) = (0 : Fin 2)
 rw [(show ∀ i : Fin (0+1), i = 0 by decide) (t j)]; rfl

lemma whisker_rightEndpoint : X ◁ ∂ᵣ = fst X ∆0 ≫ ι₁ := by
 apply NatTrans.ext; funext i; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩; apply Prod.ext
 · rfl
 obtain ⟨n⟩ := i; obtain ⟨n⟩ := n; change ((stdSimplex.map (SimplexCategory.δ 0)).app _ t) = _
 apply DFunLike.ext'; funext j
 change (SimplexCategory.δ (0 : Fin 2)) (t j) = (1 : Fin 2)
 rw [(show ∀ i : Fin (0+1), i = 0 by decide) (t j)]; rfl

namespace KanHomotopy

@[simp] lemma face_left {f g : A⟶B} (H : SSet.Homotopy f g) : A ◁ ∂ₗ ≫ H.h = fst _ _ ≫ f := by
  rw [whisker_leftEndpoint, Category.assoc, H.h₀]

@[simp] lemma face_right {f g : A⟶B} (H : SSet.Homotopy f g) : A ◁ ∂ᵣ ≫ H.h = fst _ _ ≫ g := by
  rw [whisker_rightEndpoint, Category.assoc, H.h₁]

private theorem epi_fst (A : SSet) : Epi (fst A ∆0) := by
 let L : A ⟶ A⊗ ∆0 := CartesianMonoidalCategory.lift (𝟙 A) (stdSimplex.isTerminalObj₀.from _)
 apply epi_of_epi_fac (show L ≫ fst _ _ = 𝟙 _ from ?_); exact lift_fst ..
attribute [local instance] epi_fst

private lemma lift_horn {p : X⟶Y} [Fibration p] (m : Fin 3)
  (A : SSet.{u}) (f : ∀ i : Fin 3, i ≠ m → ( A ⊗ ∆1 ⟶ X))
  (q : A⊗ ∆2 ⟶ Y) (hc : horn.IsCompatible (fun i hi => MonoidalClosed.curry (f i hi)))
  (α : ∀ i hi, f i hi≫ p = A ◁ stdSimplex.δ i ≫ q) :
 ∃ t : A⊗∆2⟶ X, (∀ i hi, A ◁ stdSimplex.δ i≫t = f i hi) ∧ t≫p = q := by
 obtain ⟨t, l, k⟩ := hc.exists_lift ((ihom A).map p) (MonoidalClosed.curry q) (by
   intro i hi; rw [← MonoidalClosed.curry_natural_right, α i hi, MonoidalClosed.curry_natural_left])
 refine ⟨MonoidalClosed.uncurry t, fun i hi => MonoidalClosed.curry_injective ?_,
     MonoidalClosed.curry_injective ?_ ⟩
 · rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry, l _ hi]
 rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, k]

theorem lift_horn_zero {p : X⟶Y} [Fibration p]
 (A : SSet.{u}) (v w : A⊗∆1⟶X)
 (q : A⊗∆2⟶Y)
 (δeq : A ◁ ∂ₗ≫ v = A ◁ ∂ₗ ≫ w)
 (l : v ≫ p = A ◁ K⋯ ≫ q)
 (r : w ≫ p = A ◁ K▻ ≫ q) :
 ∃ t : A⊗∆2⟶ X, A ◁ K⋯ ≫ t = v ∧ A ◁ K▻ ≫ t = w ∧ t≫p = q := by
 let f : ∀ i : Fin 3, i ≠ 0→ (A⊗∆1⟶X) := fun i _ => if i = 1 then v else w
 have u : f 1 (by decide)=v:= by simp [f]
 have d : f 2 (by decide)=w:= by simp [f]
 obtain ⟨t, tt, p⟩ := lift_horn (p := p) 0 A f q (by
    refine horn.isCompatible_iff _ |>.mpr fun i k a b c => ?_

    obtain ⟨kt, vt⟩ :=
      (show ∀ i k : Fin 3, i ≠ 0 → k ≠ 0 → i < k → i = 1 ∧ k = 2 from by decide) i k a b c
    subst i; subst k
    simp only [u, d]
    apply Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
    exact (congrArg (fun f : A⊗∆0⟶X => MonoidalClosed.curry f) δeq).trans (MonoidalClosed.curry_natural_left _ _))
   (fun i k => by
    fin_cases i
    · exact False.elim (k rfl)
    · exact l
    · exact r
   )
 exact ⟨_, (tt _ (by decide)).trans u, (tt _ (by decide)).trans d, p⟩

theorem lift_horn_one {p : X⟶Y} [Fibration p]
 (A : SSet.{u}) (v w : A⊗∆1⟶X)
 (q : A⊗∆2⟶Y)
 (δeq : A ◁ ∂ₗ≫ v = A ◁ ∂ᵣ ≫ w)
 (l : v ≫ p = A ◁ K◅ ≫ q)
 (r : w ≫ p = A ◁ K▻ ≫ q) :
 ∃ t : A⊗∆2⟶ X, A ◁ K◅ ≫ t = v ∧ A ◁ K▻ ≫ t = w ∧ t≫p = q := by
 let f : ∀ i : Fin 3, i ≠ 1→ (A⊗∆1⟶X) := fun i _ => if i = 0 then v else w
 have u : f 0 (by decide)=v:= by simp [f]
 have d : f 2 (by decide)=w:= by simp [f]
 obtain ⟨t, tt, p⟩ := lift_horn (p := p) 1 A f q (by
    refine horn.isCompatible_iff _ |>.mpr fun i k a b c => ?_

    obtain ⟨kt, vt⟩ :=
      (show ∀ i k : Fin 3, i ≠ 1 → k ≠ 1 → i < k → i = 0 ∧ k = 2 from by decide) i k a b c
    subst i; subst k
    simp only [u, d]
    apply Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
    exact (congrArg (fun f : A⊗∆0⟶X => MonoidalClosed.curry f) δeq).trans (MonoidalClosed.curry_natural_left _ _))
   (fun i k => by
    fin_cases i
    · exact l
    · exact False.elim (k rfl)
    · exact r
   )
 exact ⟨_, (tt _ (by decide)).trans u, (tt _ (by decide)).trans d, p⟩

theorem lift_horn_two {p : X⟶Y} [Fibration p]
 (A : SSet.{u}) (v w : A⊗∆1⟶X)
 (q : A⊗∆2⟶Y)
 (δeq : A ◁ ∂ᵣ≫ v = A ◁ ∂ᵣ ≫ w)
 (l : v ≫ p = A ◁ K◅ ≫ q)
 (r : w ≫ p = A ◁ K⋯ ≫ q) :
 ∃ t : A⊗∆2⟶ X, A ◁ K◅ ≫ t = v ∧ A ◁ K⋯ ≫ t = w ∧ t≫p = q := by
 let f : ∀ i : Fin 3, i ≠ 2→ (A⊗∆1⟶X) := fun i _ => if i = 0 then v else w
 have u : f 0 (by decide)=v:= by simp [f]
 have d : f 1 (by decide)=w:= by simp [f]
 obtain ⟨t, tt, p⟩ := lift_horn (p := p) 2 A f q (by
    refine horn.isCompatible_iff _ |>.mpr fun i k a b c => ?_

    obtain ⟨kt, vt⟩ :=
      (show ∀ i k : Fin 3, i ≠ 2 → k ≠ 2 → i < k → i = 0 ∧ k = 1 from by decide) i k a b c
    subst i; subst k
    simp only [u, d]
    apply Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
    exact (congrArg (fun f : A⊗∆0⟶X => MonoidalClosed.curry f) δeq).trans (MonoidalClosed.curry_natural_left _ _))
   (fun i k => by
    fin_cases i
    · exact l
    · exact r
    · exact False.elim (k rfl)
   )
 exact ⟨_, (tt _ (by decide)).trans u, (tt _ (by decide)).trans d, p⟩

lemma edges_at_zero (t : A ⊗ ∆2 ⟶ B) :
 -- Common vertex 0 on the edges 02 and 01.
 A ◁ ∂ₗ ≫ A ◁ K⋯ ≫ t = A ◁ ∂ₗ ≫ A ◁ K▻ ≫ t := by
 rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
  show (∂ₗ : ∆0⟶ ∆1)≫ K⋯ = ∂ₗ ≫ K▻ from CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)]
lemma edges_at_one (t : A ⊗ ∆2 ⟶ B) :
 -- Common vertex 1 on the edges 12 and 01.
 A ◁ ∂ₗ ≫ A ◁ K◅ ≫ t = A ◁ ∂ᵣ ≫ A ◁ K▻ ≫ t := by
 have k : ∂ᵣ ≫ K▻ = (∂ₗ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ K◅ := by
   have k := CosimplicialObject.δ_comp_δ stdSimplex.{u} (n := 0) (i := 0) (j := 1) (by decide)
   norm_num [Fin.succ] at k; exact k

 rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    k]
lemma edges_at_two (t : A ⊗ ∆2 ⟶ B) :
 -- Common vertex 2 on the edges 12 and 02.
 A ◁ ∂ᵣ ≫ A ◁ K◅ ≫ t = A ◁ ∂ᵣ ≫ A ◁ K⋯ ≫ t := by
 rw [← Category.assoc, ← Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
  show (∂ᵣ : ∆0⟶ ∆1)≫ K◅ = ∂ᵣ ≫ K⋯ from CosimplicialObject.δ_comp_δ_self stdSimplex (i := 0)]

abbrev ofFaces {f g : A⟶X} (m : A ⊗ ∆1⟶ X)
   (u : A ◁ ∂ₗ ≫ m = fst A ∆0 ≫ f) (v : A ◁ ∂ᵣ ≫ m = fst A ∆0 ≫ g) : SSet.Homotopy f g where
 h := m
 h₀ := by
   rw [whisker_leftEndpoint, Category.assoc] at u; exact (cancel_epi _).1 u
 h₁ := by
   rw [whisker_rightEndpoint, Category.assoc] at v; exact (cancel_epi _).1 v
 rel := by
   apply NatTrans.ext; funext i; apply ConcreteCategory.ext_apply; rintro ⟨⟨x, hx⟩, c⟩; cases hx

universe v
lemma nonempty_trans [KanComplex X] {f g h : A⟶ X} (u : SSet.Homotopy f g) (v : SSet.Homotopy g h) :
 Nonempty (SSet.Homotopy f h) := by
 obtain ⟨t, p, r, i⟩ :=
   lift_horn_one (p := terminal.from X) A v.h u.h (terminal.from _) (by rw [face_left, face_right])
   (Subsingleton.elim ..) (Subsingleton.elim ..)
 refine ⟨ofFaces (A ◁ K⋯ ≫ t) ?_ ?_⟩
 · rw [edges_at_zero, r, face_left]
 rw [← edges_at_two, p, face_right]

lemma nonempty_symm [KanComplex X] {f g : A ⟶ X} (u : SSet.Homotopy f g) :
    Nonempty (SSet.Homotopy g f) := by
 obtain ⟨t, p, r, i⟩ :=
   lift_horn_zero (p := terminal.from X) A (fst _ _ ≫ f) u.h (terminal.from _) (by simp [face_left])
   (Subsingleton.elim ..) (Subsingleton.elim ..)
 refine ⟨ofFaces (A ◁ K◅ ≫ t) ?_ ?_⟩
 · rw [edges_at_one, r, face_right]
 rw [edges_at_two, p]; simp

private lemma degeneracy_face_zero (t : B⊗∆1⟶Y) : B ◁ K◅ ≫ B ◁ Ξ ≫ t = t := by
 have e : K◅ ≫ Ξ = 𝟙 (Δ[1] : SSet.{u}) := CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)
 rw [←Category.assoc, ←whiskerLeft_comp, e]; simp

private lemma degeneracy_face_one (t : B⊗∆1⟶Y) : B ◁ K⋯ ≫ B ◁ Ξ ≫ t = t := by
 have e : K⋯ ≫ Ξ = 𝟙 (Δ[1] : SSet.{u}) := CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)
 rw [←Category.assoc, ←whiskerLeft_comp, e]; simp

private lemma degeneracy_face_two : K▻ ≫ Ξ = (stdSimplex.σ (0 : Fin 1)) ≫ ∂ₗ := by
 exact CosimplicialObject.δ_comp_σ_of_gt stdSimplex (n := 0) (i := 1) (j := 0) (by decide)

lemma exists_vertical_homotopy {p : X⟶Y} [Fibration p] (s : Y⟶X) (v : s ≫ p = 𝟙 _)
    (m : SSet.Homotopy (𝟙 X) (p ≫ s)) :
    ∃ k : SSet.Homotopy (𝟙 X) (p≫s), k.h ≫ p = fst _ _ ≫ p := by
 let φ := m.h
 obtain ⟨t, u, w, j⟩ := lift_horn_two (p := p) X (φ ≫ p ≫ s) φ (X ◁ Ξ ≫ φ ≫ p)
    (by
      dsimp only [φ]
      have r : (p ≫ s) ≫ p=p:= by simp [v]
      rw [← Category.assoc, face_right, Category.assoc, Category.assoc, ← Category.assoc s p s, v, Category.id_comp])
    (by rw [degeneracy_face_zero]; simp [v]) (by rw [degeneracy_face_one])
 let L := X ◁ K▻ ≫ t
 have q : L≫p = fst _ _≫p := by
   unfold L; rw [Category.assoc, j, ← Category.assoc (X ◁ K▻), ← whiskerLeft_comp, degeneracy_face_two]
   rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (X ◁ ∂ₗ)]
   unfold φ; rw [face_left]; simp
 refine ⟨ofFaces L ?_ ?_, q⟩
 · rw [show L = X ◁ K▻ ≫ t from rfl, ←edges_at_zero, w]; exact face_left m
 rw [show L = X ◁ K▻ ≫ t from rfl, ←edges_at_one, u]; dsimp only [φ]; rw [←Category.assoc, face_left]; simp

lemma whisker_vertexOne (B : SSet.{u}) : B ◁ targetVertex.ι = fst B (targetVertex : SSet) ≫ ι₁ := by
 apply NatTrans.ext; funext i; apply ConcreteCategory.ext_apply; rintro ⟨b, t⟩; apply Prod.ext
 · rfl
 obtain ⟨n⟩ := i; obtain ⟨n⟩ := n; change t.val = (ι₁.app _ b |>.2)
 apply DFunLike.ext'; funext j
 obtain ⟨v, p, w⟩ := (mem_horn_iff_notMem_range t.val _).mp t.prop
 change t.val j = 1
 fin_cases v
 · apply Classical.byContradiction; intro e; exact w ⟨j, (show ∀ a : Fin 2, a ≠ 1→a = 0 by decide) (t.val j) e⟩
 contradiction

lemma endpoint_zero (B : SSet.{u}) : ι₀ = endpoint B 0 := by
 simp [endpoint_factors, whisker_vertexZero B]

lemma endpoint_one (B : SSet.{u}) : ι₁ = endpoint B 1 := by
 rw [endpoint_factors, whisker_vertexOne]; simp

lemma monoRLP_of_section_homotopy {p : X⟶Y} [Fibration p]
 (s : Y⟶ X) (l : s≫p=𝟙 Y)
 (H : SSet.Homotopy (𝟙 X) (p≫s)) : MonoRLP p := by
 unfold MonoRLP
 rw [rlp_monomorphisms]
 rintro A' B' i ⟨n⟩
 constructor
 intro f c sq
 obtain ⟨V, v⟩ := exists_vertical_homotopy s l H
 let u := c ≫ s
 -- Lift along relative horns.
 let D := (whiskerHomotopyLeft V f).h

 have z : D≫p = fst ((boundary n) : SSet) Δ[1] ≫ f ≫ p := by
   change (f ▷ _ ≫ V.h) ≫ p = _
   rw [Category.assoc, v]; simp
 have y : ι₁ ≫ D = f ≫ p ≫ s := (whiskerHomotopyLeft V f).h₁
 obtain ⟨L, L₁, L₂, L₃⟩ := lift_relative_endpoint (p := p) (S := boundary n) 1 D (fst _ _ ≫ u)
    (by rw [whisker_vertexOne, Category.assoc (fst _ _), y]; simp only [u, whiskerRight_fst_assoc]; rw [← Category.assoc (boundary n).ι, ← sq.w]; simp)
    (fst _ _ ≫ c) (by dsimp only [u]; simp [l])
    (by rw [z]; simp [sq.w])
 refine CommSq.HasLift.mk' ⟨ι₀ ≫ L, ?_, ?_⟩
 · rw [← Category.assoc, ← ι₀_comp, Category.assoc, L₂]; exact (whiskerHomotopyLeft V f).h₀
 rw [Category.assoc, L₃]; simp

theorem exists_section (p : X⟶Y) [Fibration p] (s : Y⟶X) (w : SSet.Homotopy (s≫p) (𝟙 Y)) :
 ∃ t : Y⟶X, t≫p=𝟙 Y := by
 let a := Y ◁ vertexZeroInclusion.{u}
 have α : CommSq (fst Y (vertexZero : SSet) ≫ s) a p w.h := by
   constructor; rw [show a = Y ◁ vertexZeroInclusion from rfl, whisker_vertexZero Y]; simp
 have u := (anodyneExtensions.horn_ι (i := (0 : Fin 2))).whiskerLeft Y
 have := (show anodyneExtensions a from u) p ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
 exact ⟨ι₁ ≫ α.lift, by rw [Category.assoc, α.fac_right, w.h₁]⟩

theorem nonempty_homotopy_of_eq [KanComplex Y] {f g : X⟶Y}
    (eq : (Quot.mk _ f : HomotopyClasses X Y) = Quot.mk _ g) :
    Nonempty (SSet.Homotopy f g) := by
 let κ (f g : X⟶Y) := Nonempty (SSet.Homotopy f g)
 have p : Equivalence κ :=
   ⟨fun f => ⟨RelativeMorphism.Homotopy.refl _⟩, fun {_ _} ⟨s⟩ => nonempty_symm s,
       fun {_ _ _} ⟨s⟩ ⟨u⟩ => nonempty_trans s u⟩
 exact p.eqvGen_iff.1 (Quot.eqvGen_exact eq)

theorem monoRLP_of_bijective_postcompose (p : X⟶Y) [Fibration p] [KanComplex X] [KanComplex Y]
 (s : Function.Surjective (postcompose (X := Y) p))
 (h : Function.Injective (postcompose (X := X) p)) : MonoRLP p := by
 obtain ⟨a, e⟩ := s (Quot.mk _ (𝟙 Y))
 obtain ⟨x, rfl⟩ := Quot.exists_rep a
 obtain ⟨v⟩ := nonempty_homotopy_of_eq (show ((Quot.mk _ (x≫p)) : HomotopyClasses Y Y) = _ from e)
 obtain ⟨r, y⟩ := exists_section p x v
 have f : (Quot.mk _ (𝟙 X) : HomotopyClasses X X) = Quot.mk _ (p ≫ r) := by
   apply h
   change Quot.mk _ ((𝟙 X)≫p) = Quot.mk _ ((p≫r)≫p)
   rw [Category.assoc, y, Category.id_comp, Category.comp_id]
 obtain ⟨k⟩ := nonempty_homotopy_of_eq f; exact monoRLP_of_section_homotopy r y k

end KanHomotopy

end

end OAI.AlgebraicTopology.SimplicialSet

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed SimplicialObject Opposite
  Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
universe u

open Lifting
open CartesianMonoidalCategory
open SSet.modelCategoryQuillen
open Function
open Classical
variable {A B X Y Z : SSet.{u}}

section

variable {f g : A⟶ B}

private def precompCylinder (H : SSet.Homotopy f g) (Z : SSet.{u}) :
   A ⊗ ((ihom B).obj Z ⊗ Δ[1])⟶ B ⊗ (ihom B).obj Z := by

 exact CartesianMonoidalCategory.lift ((A ◁ snd _ _ ) ≫ H.h) (snd _ _ ≫ fst _ _)

private def precompHomotopyMap {f g : A⟶B} (H : SSet.Homotopy f g) (Z : SSet.{u}) :
 ((ihom B).obj Z) ⊗ Δ[1]⟶ (ihom A).obj Z := curry (precompCylinder H Z ≫ (ihom.ev B).app Z)

private lemma precompCylinder_zero (H : SSet.Homotopy f g) (Z : SSet.{u}) :
 A ◁ ι₀ ≫ precompCylinder H Z = f ▷ ((ihom B).obj Z) := by
 unfold precompCylinder; apply CartesianMonoidalCategory.hom_ext
 · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
   let C := (ihom B).obj Z
   calc
    _= fst A C ≫ ι₀ ≫ H.h:= by rw [show (A ◁ (ι₀ (X:=C))) ≫ A ◁ snd C Δ[1] = _ from show (A ◁ (ι₀ (X:=C))) ≫ A ◁ snd C Δ[1] = fst A C ≫ ι₀ from rfl,Category.assoc]
    _= _:= by rw [H.h₀,whiskerRight_fst]
 · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]; simp

private lemma precompCylinder_one (H : SSet.Homotopy f g) (Z : SSet.{u}) :
 A ◁ ι₁ ≫ precompCylinder H Z = g ▷ ((ihom B).obj Z) := by
 unfold precompCylinder; apply CartesianMonoidalCategory.hom_ext
 · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
   let C := (ihom B).obj Z
   calc
    _= fst A C ≫ ι₁ ≫ H.h:= by rw [show (A ◁ (ι₁ (X:=C))) ≫ A ◁ snd C Δ[1] = _ from show (A ◁ (ι₁ (X:=C))) ≫ A ◁ snd C Δ[1] = fst A C ≫ ι₁ from rfl,Category.assoc]
    _= _:= by rw [H.h₁,whiskerRight_fst]
 · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]; simp

/-- Exponentiation in the source variable sends homotopies to homotopies. -/
def precompHomotopy (Z) (H : SSet.Homotopy f g) :
    SSet.Homotopy ((MonoidalClosed.pre f).app Z) ((MonoidalClosed.pre g).app Z) := by
 refine ⟨precompHomotopyMap H Z, ?_, ?_, ?_⟩
 · unfold precompHomotopyMap; rw [← curry_natural_left, ← Category.assoc, precompCylinder_zero]
   exact (congrArg (MonoidalClosed.curry) (MonoidalClosed.uncurry_pre f Z).symm).trans
     (MonoidalClosed.curry_uncurry _)
 · unfold precompHomotopyMap; rw [← curry_natural_left, ← Category.assoc, precompCylinder_one]
   exact (congrArg (MonoidalClosed.curry) (MonoidalClosed.uncurry_pre g Z).symm).trans
     (MonoidalClosed.curry_uncurry _)
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩; rcases x with ⟨x, q⟩; cases q

abbrev SameClass (f g : X⟶Y) := (Quot.mk _ f : HomotopyClasses X Y) = Quot.mk _ g

abbrev IsHomotopyEquiv (i : X⟶Y) := ∃ j : Y⟶X, SameClass (i≫j) (𝟙 X) ∧ SameClass (j≫i) (𝟙 Y)

def precompClass (Z) : HomotopyClasses X Y→ HomotopyClasses ((ihom Y).obj Z) ((ihom X).obj Z) :=
 Quot.map (fun f => (MonoidalClosed.pre f).app Z) (fun _ _ ⟨h⟩ => ⟨precompHomotopy Z h⟩)

lemma precompClass_inv {j : B⟶A} (u : SameClass (f ≫ j) (𝟙 A)) :
   SameClass ( ((MonoidalClosed.pre j).app Z) ≫ ((MonoidalClosed.pre f).app Z)) (𝟙 _) := by
 calc
   _ = Quot.mk _ ((MonoidalClosed.pre (f ≫ j)).app Z) := by rw [MonoidalClosed.pre_map]; rfl
   _ = precompClass Z (Quot.mk _ (𝟙 A)) := congrArg (precompClass Z) u
   _ = _ := by change Quot.mk _ ((MonoidalClosed.pre (𝟙 A)).app Z)=_; rw [MonoidalClosed.pre_id]; rfl

lemma IsHomotopyEquiv.internalHom_pre {i : X⟶Y} (h : IsHomotopyEquiv i) (Z) :
    IsHomotopyEquiv ((MonoidalClosed.pre i).app Z) := by
 obtain ⟨a, u, v⟩ := h
 exact ⟨(MonoidalClosed.pre a).app Z, precompClass_inv v, precompClass_inv u⟩

lemma IsHomotopyEquiv.bijective_postcompose {i : X⟶Y} (h : IsHomotopyEquiv i) (Z : SSet.{u}) :
   Function.Bijective (postcompose (X := Z) i) := by
 rcases h with ⟨j, v, u⟩
 have t {X Y : SSet.{u}} {f g : X⟶Y} (e : SameClass f g)(x : HomotopyClasses Z X) :
     postcompose f x = postcompose g x := by
   induction x using Quot.inductionOn with
   | _ x=> exact congrArg (precompose x) e
 have e (X : SSet.{u})(x : HomotopyClasses Z X) : postcompose (𝟙 X) x = x := by
   induction x using Quot.inductionOn with
   | _ x=> exact congrArg (Quot.mk _) (Category.comp_id x)
 refine (show ∃ v, Function.LeftInverse v (postcompose (X := Z) i) ∧ Function.RightInverse v
     (postcompose (X := Z) i) from ?_).elim (fun v h => ⟨h.1.injective, h.2.surjective⟩)
 exact ⟨postcompose (X := Z) j, fun x => (postcompose_comp ..).trans ((t v x).trans (e _ _)),
     fun x => (postcompose_comp ..).trans ((t u x).trans (e _ _))⟩

end

theorem kanLLP_of_mono_homotopyEquiv {i : X⟶Y} [Mono i]
  (h : IsHomotopyEquiv i) : KanLLP i := by
 apply kanLLP_iff.mpr; intro Z hz; have := hz
 let p := (MonoidalClosed.pre i).app Z
 have t : IsHomotopyEquiv p := IsHomotopyEquiv.internalHom_pre h Z
 exact KanHomotopy.monoRLP_of_bijective_postcompose p (t.bijective_postcompose _).2
   (t.bijective_postcompose _).1

end

end OAI.AlgebraicTopology.SimplicialSet

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed SimplicialObject Opposite
  Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
universe u

namespace KanTest

open CartesianMonoidalCategory
open SSet.modelCategoryQuillen
variable {X Y T W Z : SSet.{u}}

def transpose (f : X⟶(ihom T).obj Z) : T ⟶ (ihom X).obj Z :=
 MonoidalClosed.curry ((β_ X T).hom ≫ MonoidalClosed.uncurry f)

lemma transpose_transpose (f : X⟶(ihom T).obj Z) : transpose (transpose f) = f := by
 rw [transpose, transpose, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]; exact MonoidalClosed.curry_uncurry f

private abbrev swapCylinder : X⊗(T⊗Δ[1]) ⟶ T⊗(X⊗Δ[1]) :=
 (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Δ[1]) ≫ (α_ _ _ _).hom

private lemma swapCylinder_zero : X ◁ ι₀ ≫ swapCylinder = (β_ X T).hom ≫ T ◁ ι₀ := rfl

private lemma swapCylinder_one : X ◁ ι₁ ≫ swapCylinder = (β_ X T).hom ≫ T ◁ ι₁ := rfl

private def transposeHomotopy {p q : X ⟶ (ihom T).obj Z} (H : SSet.Homotopy p q) :
    SSet.Homotopy (transpose p) (transpose q) := by
 refine ⟨MonoidalClosed.curry (swapCylinder ≫ MonoidalClosed.uncurry H.h), ?_, ?_, ?_⟩
 · rw [← curry_natural_left, ← Category.assoc, swapCylinder_zero, Category.assoc, ← MonoidalClosed.uncurry_natural_left, H.h₀]; rfl
 · rw [← curry_natural_left, ← Category.assoc, swapCylinder_one, Category.assoc, ← MonoidalClosed.uncurry_natural_left, H.h₁]; rfl
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨u, a⟩, t⟩; cases a

def transposeEquiv : HomotopyClasses X ((ihom T).obj Z) ≃ HomotopyClasses T ((ihom X).obj Z) where
 toFun := Quot.map transpose (fun _ _ ⟨H⟩ => ⟨transposeHomotopy H⟩)
 invFun := Quot.map transpose (fun _ _ ⟨H⟩ => ⟨transposeHomotopy H⟩)
 left_inv x:= by induction x using Quot.inductionOn with | _ x=> exact congrArg (Quot.mk _) (transpose_transpose x)
 right_inv x:= by induction x using Quot.inductionOn with | _ x=> exact congrArg (Quot.mk _) (transpose_transpose x)

lemma transposeEquiv_natural (i : X⟶Y) (x : HomotopyClasses Y ((ihom T).obj Z)) :
 transposeEquiv (precompose i x) = postcompose ((MonoidalClosed.pre i).app Z)
   (transposeEquiv x) := by
 induction x using Quot.inductionOn with | _ x=>

   change Quot.mk _ (transpose (i ≫ x)) = Quot.mk _ (transpose x ≫ ((MonoidalClosed.pre i).app Z))
   unfold transpose; rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.curry_pre_app]
   congr 2

open Function
open Lifting

private theorem bijective_precompose_iff (i : X⟶Y) :
    Function.Bijective (precompose (Z := (ihom T).obj Z) i) ↔
 Function.Bijective (postcompose ((MonoidalClosed.pre i).app Z) (X := T)) := by
 let p := postcompose ((MonoidalClosed.pre i).app Z) (X := T); let q := precompose i (Z := (ihom T).obj Z)
 have e(x) : transposeEquiv (q x) = p (transposeEquiv x) := transposeEquiv_natural i x
 constructor
 · intro h
   have t : p = transposeEquiv ∘ q ∘ transposeEquiv.symm := funext fun x => by
      change p x = transposeEquiv (q (transposeEquiv.symm x)); rw [e, Equiv.apply_symm_apply]
   change Bijective p; rw [t]; exact transposeEquiv.bijective.comp (h.comp transposeEquiv.symm.bijective)
 intro h
 have t : q = transposeEquiv.symm ∘ p ∘ transposeEquiv := funext fun x => by
   change q x = transposeEquiv.symm (p (transposeEquiv x)); rw [← e, Equiv.symm_apply_apply]
 change Bijective q; rw [t]; exact transposeEquiv.symm.bijective.comp (h.comp transposeEquiv.bijective)

def IsWeakEquiv (f : X⟶Y) := ∀ (Z : SSet.{u}), KanComplex Z → Bijective (precompose f (Z := Z))

theorem kanLLP_of_weakEquiv {i : X⟶Y} [Mono i] (h : IsWeakEquiv i) : KanLLP i := by
 apply kanLLP_iff.mpr; intro Z hz; have := hz
 let p := (MonoidalClosed.pre i).app Z
 have t (T : SSet.{u}) : Bijective (postcompose p (X := T)) :=
   (bijective_precompose_iff i).mp (h _ inferInstance)
 exact KanHomotopy.monoRLP_of_bijective_postcompose p (t _).2 (t _).1

private def unitHomIso (Y : SSet.{u}) : Y ≅ (ihom (𝟙_ _)).obj Y where
 hom := MonoidalClosed.curry (A := 𝟙_ (SSet.{u})) ((λ_ Y).hom)
 inv := (λ_ _).inv ≫ (ihom.ev (𝟙_ _)).app Y
 hom_inv_id := by
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]; change (λ_ Y).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (A := 𝟙_ (SSet.{u})) ((λ_ Y).hom)) = _; rw [MonoidalClosed.uncurry_curry]; simp
 inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalCategory.leftUnitor_naturality, MonoidalClosed.uncurry_id_eq_ev]
    simp

private lemma postcompose_id (x : HomotopyClasses X Y) : postcompose (𝟙 Y) x = x := by
 induction x using Quot.inductionOn with | _ x=> exact congrArg (Quot.mk _) (Category.comp_id x)

private lemma isHomotopyEquiv_of_monoRLP {p : X⟶Y} (h : MonoRLP p) : IsHomotopyEquiv p := by
 let A : (⊥ : Y.Subcomplex)=⊥:=rfl
 obtain ⟨s, -, i⟩ := exists_lift p h (⊥:Y.Subcomplex).ι
       (f := Subcomplex.isInitialBot.to X) (g := 𝟙 Y) ⟨Subsingleton.elim ..⟩
 have m: p≫s≫p=p:= by simp [i]
 refine ⟨s, Quot.sound ?_, congrArg (Quot.mk _) i⟩

 let d := X ◁ endpoints.{u}.ι
 have : Mono d := by
   rw [NatTrans.mono_iff_mono_app]
   intro n
   rw [mono_iff_injective]
   rintro ⟨x, a⟩ ⟨y, b⟩ k; change ((x, a.val) : ((X ⊗ Δ[1]).obj n)) = (y, b.val) at k
   apply Prod.ext
   · exact congrArg (fun v : (X ⊗ Δ[1]).obj n => v.1) k
   apply Subtype.ext; exact congrArg (fun v : (X ⊗ Δ[1]).obj n => v.2) k
 let D := endpointMap (p ≫ s) (𝟙 X)
 have C : CommSq D d p (fst X Δ[1] ≫ p) := by
   constructor; rw [show D = endpointMap (p≫s) _ from rfl, endpointMap_comp, Category.assoc p, i, Category.comp_id]; simp [endpointMap_self, d]
 obtain ⟨L, a, b⟩ := exists_lift _ h d C
 refine ⟨?_⟩
 refine { h := L, h₀ := ?_, h₁ := ?_, rel := ?_ }
 · change ι₀ ≫ L = p≫s
   rw [KanHomotopy.endpoint_zero, endpoint_factors, Category.assoc]
   let o : (sourceVertex.{u} : SSet) ⟶ (endpoints : SSet) :=
     Subcomplex.homOfLE (show sourceVertex ≤ endpoints from le_sup_left)
   have U : X ◁ sourceVertex.ι ≫ L=fst X (sourceVertex:SSet) ≫ p ≫ s := calc
    _ = X ◁ o ≫ d ≫ L := rfl
    _ = _ := by rw [a]; exact endpointMap_source ..
   rw [U]
   simp
 · change ι₁ ≫ L = 𝟙 X
   rw [KanHomotopy.endpoint_one, endpoint_factors, Category.assoc]
   let o : (targetVertex.{u} : SSet) ⟶ (endpoints : SSet) :=
     Subcomplex.homOfLE (show targetVertex ≤ endpoints from le_sup_right)
   have U : X ◁ targetVertex.ι ≫ L=fst X (targetVertex:SSet) ≫ 𝟙 X := calc
    _ = X ◁ o ≫ d ≫ L := rfl
    _ = _ := by rw [a]; exact endpointMap_target ..
   rw [U]
   simp
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨u, a⟩, j⟩; exact False.elim (Set.notMem_empty u a)

section home

private def postcomposeEquiv {A B : SSet.{u}} (μ : A ≅ B) :
    HomotopyClasses X A ≃ HomotopyClasses X B where
 toFun := postcompose μ.hom
 invFun := postcompose μ.inv
 left_inv z := by rw [postcompose_comp]; simp only [Iso.hom_inv_id]; exact postcompose_id z
 right_inv z:= by rw [postcompose_comp]; simp only [Iso.inv_hom_id]; exact postcompose_id z

private lemma unitHomIso_precompose (Z : SSet.{u}) (f : X⟶Y) (x : HomotopyClasses Y Z) :
 postcomposeEquiv (unitHomIso Z) (precompose f x) = precompose f
   (postcomposeEquiv (unitHomIso Z) x) := by
 induction x using Quot.inductionOn with | _ x=> exact congrArg (Quot.mk _) (Category.assoc f x _)

end home

theorem weakEquiv_of_kanLLP {i : X⟶Y} (h : KanLLP i) : IsWeakEquiv i := by
 intro Z hz
 have h' : MonoRLP ((MonoidalClosed.pre i).app Z) := (kanLLP_iff.mp h) Z hz
 have b : Bijective (precompose i (Z := (ihom (𝟙_ _)).obj Z)) :=
   (bijective_precompose_iff i).mpr ((isHomotopyEquiv_of_monoRLP h').bijective_postcompose _)
 constructor
 · intro x y g
   apply (postcomposeEquiv (unitHomIso Z)).injective; apply b.1
   exact ((unitHomIso_precompose Z i x).symm.trans (congrArg (postcomposeEquiv (unitHomIso Z))
         g)).trans (unitHomIso_precompose Z i y)
 intro x
 obtain ⟨w, d⟩ := b.2 ((postcomposeEquiv (unitHomIso Z)) x)
 obtain ⟨w, rfl⟩ := (postcomposeEquiv (unitHomIso Z)).surjective w
 exact ⟨w, (postcomposeEquiv (unitHomIso Z)).injective ((unitHomIso_precompose Z i w).trans d)⟩

theorem kanLLP_iff_weakEquiv {i : X⟶Y} [Mono i] : KanLLP i ↔ IsWeakEquiv i :=
  ⟨weakEquiv_of_kanLLP, kanLLP_of_weakEquiv⟩

namespace IsWeakEquiv
variable {i : X⟶Y} {j : Y⟶W}

private lemma precompose_comp_eq (i : X⟶Y) (j : Y⟶W) (Z : SSet.{u}) :
    precompose i (Z := Z) ∘ precompose j = precompose (i ≫ j) :=
  funext fun _x => precompose_comp ..

lemma comp (p : IsWeakEquiv i) (q : IsWeakEquiv j) : IsWeakEquiv (i≫j) := by
  intro Z h; rw [← precompose_comp_eq i j]; exact (p Z h).comp (q Z h)

lemma of_after (q : IsWeakEquiv j) (p : IsWeakEquiv (i≫j)) : IsWeakEquiv i := by
 intro Z h
 have b : Bijective (precompose i (Z := Z) ∘ precompose j) := precompose_comp_eq i j Z ▸ p Z h
 refine ⟨?_, Surjective.of_comp b.2⟩
 intro x y k; obtain ⟨x, rfl⟩ := (q Z h).2 x; obtain ⟨y, rfl⟩ := (q Z h).2 y; exact congrArg _ (b.1 k)

lemma of_before (q : IsWeakEquiv i) (p : IsWeakEquiv (i≫j)) : IsWeakEquiv j := by
 intro Z h
 have b : Bijective (precompose i (Z := Z) ∘ precompose j) := precompose_comp_eq i j Z ▸ p Z h
 refine ⟨Injective.of_comp b.1, ?_⟩; intro x; obtain ⟨y, v⟩ := b.2 (precompose i x); exact ⟨y, (q Z h).1 v⟩

end IsWeakEquiv
end KanTest

end

end OAI.AlgebraicTopology.SimplicialSet

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed SimplicialObject Opposite
  Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
universe u

namespace KanTest

open CartesianMonoidalCategory
open SSet.modelCategoryQuillen
variable {X Y T W Z : SSet.{u}}
open Function Lifting

lemma weakEquiv_of_homotopyEquiv {i : X⟶Y} (h : IsHomotopyEquiv i) : IsWeakEquiv i := by
 intro Z _; rcases h with ⟨j, g, p⟩
 suffices k :
     LeftInverse (precompose j (Z := Z)) (precompose i) ∧ RightInverse (precompose j)
       (precompose i (Z := Z))
   from ⟨k.1.injective, k.2.surjective⟩
 refine ⟨fun x => ?_, fun x => ?_⟩
 · rw [precompose_comp]; induction x using Quot.inductionOn with
   | _ x=> change Quot.mk _ ((j ≫ i) ≫ x)=_; apply Eq.trans (show postcompose x (Quot.mk _ _) = postcompose x (Quot.mk _ (𝟙 Y)) from congrArg _ p); change Quot.mk _ ((𝟙 _) ≫ _) = _; simp
 rw [precompose_comp]; induction x using Quot.inductionOn with
 | _ x=> change Quot.mk _ ((i ≫ j) ≫ x)=_; apply Eq.trans (show postcompose x (Quot.mk _ _) = postcompose x (Quot.mk _ (𝟙 X)) from congrArg _ g); change Quot.mk _ ((𝟙 _) ≫ _) = _; simp

end KanTest

end

end OAI.AlgebraicTopology.SimplicialSet
