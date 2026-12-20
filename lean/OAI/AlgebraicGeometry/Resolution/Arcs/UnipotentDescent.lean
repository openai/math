module

public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
public import OAI.LinearAlgebra.Unitriangular.Character

/-!
# Unipotent descent along the coordinate filtration

Let `k` be an infinite field of positive characteristic. Suppose `B` is
a subalgebra of a `k`-algebra `R` and every anisotropic
additive presentation over `k` taking a value in `B` has all its inputs
in `B`. If a point over `k` has wound stabilizer, every frame over `R`
carrying the point into `B` already has entries in `B`. This is
`entries_mem_of_woundStabilizer`.

`DescentDiagram.descendsModuloConstants` allows a larger field of
constants `C` and gives descent up to a frame over `C`. The proof fixes
coordinates in order of increasing rank. At each step the displacement
of the next coordinate is an additive character of a retract subgroup
fixing the previous coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent

open OAI.LinearAlgebra OAI.RingTheory.AdditivePolynomial

section Descent

open Unitriangular

universe u

variable {n : ℕ} {ι : Type}
variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
variable {H : RetractSubgroup n k} {U : FrameAction.{u} n ι} {t : Finset ι} {v : ι → k}

/-- Coordinates in `t` being fixed at values `v`. -/
def AgreesOn (t : Finset ι) (v : ι → k) (z : ι → A) : Prop :=
  ∀ i ∈ t, z i = algebraMap k A (v i)

theorem AgreesOn.map {B : Type u} [CommRing B] [Algebra k B]
    {z : ι → A} (hz : AgreesOn t v z) (φ : A →ₐ[k] B) :
    AgreesOn t v (φ ∘ z) :=
  fun i hi => by rw [Function.comp_apply, hz i hi, AlgHom.commutes]

theorem agreesOn_insert [DecidableEq ι] {i} (hi : i ∉ t) (a : k) (z : ι → A) :
    AgreesOn (insert i t) (Function.update v i a) z ↔
      AgreesOn t v z ∧ z i = algebraMap k A a := by
  simp only [AgreesOn, Finset.forall_mem_insert, Function.update_self]
  rw [and_comm]
  congr! 4 with j hj
  rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]

/-- The subgroup preserves the previously fixed coordinates. -/
def FixesCoordinates (H : RetractSubgroup n k) (U : FrameAction.{u} n ι)
    (t : Finset ι) (v : ι → k) : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra k A] {g : Unitriangular n A}, g ∈ H.group A →
    ∀ {z : ι → A}, AgreesOn t v z → AgreesOn t v (U.act g z)

namespace FixesCoordinates

theorem displacement (U : FrameAction.{u} n ι) {z : ι → A} (hz : AgreesOn t v z)
    {i} (hlt : ∀ j, U.rank j < U.rank i → j ∈ t) (g : Unitriangular n A) :
    U.act g z i - z i = U.act g (algebraMap k A ∘ v) i - algebraMap k A (v i) :=
  U.triangular g z _ i (fun j h => hz j (hlt j h))

/-- Displacement gives a character. -/
def displacementCharacter (hf : FixesCoordinates H U t v) {i} (hlt : ∀ j, U.rank j < U.rank i → j ∈ t) :
    Character H where
  val {A} _ _ g := U.act g (algebraMap k A ∘ v) i - algebraMap k A (v i)
  val_mul {A} _ _ {g h} _ hh := by
    rw [U.mul_act, ← displacement U (hf hh (z := algebraMap k A ∘ v)
      (fun _ _ => rfl)) hlt g, sub_add_sub_cancel]
  natural {A B} _ _ _ _ φ g := by
    rw [map_sub, AlgHom.commutes]
    congr 1
    rw [show algebraMap k B ∘ v = φ.toRingHom ∘ (algebraMap k A ∘ v) from
      funext (fun j => (φ.commutes (v j)).symm)]
    exact U.map_act_apply φ.toRingHom g _ i

theorem eq_displacementCharacter (hf : FixesCoordinates H U t v) {z : ι → A} (hz : AgreesOn t v z)
    {i} (hlt : ∀ j, U.rank j < U.rank i → j ∈ t) (g : Unitriangular n A) :
    U.act g z i - z i = (hf.displacementCharacter hlt).val g := displacement U hz hlt g

/-- A retract subgroup fixing every coordinate is trivial by woundedness. -/
theorem eq_one_of_woundStabilizer [Fintype ι] [Infinite k]
    (hf : FixesCoordinates H U Finset.univ v) (hw : U.WoundStabilizer v)
    {g : Unitriangular n A} (hg : g ∈ H.group A) : g = 1 := by
  rw [← H.proj_eq hg, ← ofUpper_upperEquiv g]
  apply ext_lt
  intro i j hij
  rw [one_apply_ne hij.ne]
  refine eq_zero_of_based_paths (k := k) (fun x => H.proj (ofUpper x) i j) ?_ ?_ _
  · intro _ _ _ _ _ _ φ x
    change Unitriangular.map φ.toRingHom (H.proj (ofUpper x)) i j = _
    rw [H.natural, map_ofUpper]; rfl
  · intro x hx
    suffices H.proj (ofUpper x) = 1 by rw [this, one_apply_ne hij.ne]
    apply hw
    · change Unitriangular.map (Polynomial.aeval 0 : Polynomial k →ₐ[k] k).toRingHom _ = _
      rw [H.natural, map_ofUpper, show
        (Polynomial.aeval 0 : Polynomial k →ₐ[k] k).toRingHom ∘ x = 0 from hx, ofUpper_zero, H.proj_one]
    · exact funext fun i => hf (H.proj_mem _) (z := Polynomial.C ∘ v)
        (fun _ _ => rfl) i (Finset.mem_univ i)

end FixesCoordinates

variable {p : ℕ} [Fact p.Prime] [CharP k p]
variable {C R S : Type u} [Field C] [CommRing R] [CommRing S]
variable [Algebra k C] [Algebra k R] [Algebra k S]

/-- Descent data for two maps agreeing on a field of constants. The additive
test requires compatible tuples to descend modulo constants whenever their
anisotropic additive combination does. -/
structure DescentDiagram (p : ℕ) (k C R S : Type u) [Field k] [Fact p.Prime] [CharP k p]
    [Field C] [CommRing R] [CommRing S] [Algebra k C] [Algebra k R] [Algebra k S] where
  constants : C →ₐ[k] R
  source : Subalgebra k R
  mem_base_of_mem_source (x : C) : constants x ∈ source → x ∈ Set.range (algebraMap k C)
  target : Subalgebra k S
  left : R →ₐ[k] S
  right : R →ₐ[k] S
  agree_constants (x : C) : left (constants x) = right (constants x)
  left_mem : ∀ x ∈ source, left x ∈ target
  right_mem : ∀ x ∈ source, right x ∈ target
  additive_test {τ : Type} [Fintype τ] {P : τ → Polynomial k} (hP : AnisotropicPresentation p P)
    (x : τ → R) (a : C) :
    columnMap p hP.additive R x - constants a ∈ source →
    (∀ j, left (x j) - right (x j) ∈ target) →
    ∀ j, ∃ a, x j - constants a ∈ source

namespace DescentDiagram

variable (d : DescentDiagram p k C R S)

/-- The two images of the frame agree up to multiplication by a frame over the target subalgebra. -/
def Compatible (g : Unitriangular n R) : Prop :=
  Unitriangular.map d.left.toRingHom g * (Unitriangular.map d.right.toRingHom g)⁻¹ ∈
    framesOver n d.target.toSubring

/-- The frame is a product of a frame over the source subalgebra and a constant frame. -/
def DescendsModuloConstants (g : Unitriangular n R) : Prop :=
  ∃ a : Unitriangular n C, g * (Unitriangular.map d.constants.toRingHom a)⁻¹ ∈
    framesOver n d.source.toSubring

private theorem compatibleMaps_shift {g : Unitriangular n R} (hg : d.Compatible g)
    {b : Unitriangular n R} (hb : b ∈ framesOver n d.source.toSubring) (a : Unitriangular n C) :
    d.Compatible (b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹) := by
  let T := framesOver n d.target.toSubring
  have hm := (mem_framesOver ..).mp hb
  have h₁ : Unitriangular.map d.left.toRingHom b ∈ T :=
    (mem_framesOver ..).mpr fun i j => d.left_mem _ (hm i j)
  have h₂ : Unitriangular.map d.right.toRingHom b ∈ T :=
    (mem_framesOver ..).mpr fun i j => d.right_mem _ (hm i j)
  have agree_constants : Unitriangular.map d.left.toRingHom (Unitriangular.map d.constants.toRingHom a) =
      Unitriangular.map d.right.toRingHom (Unitriangular.map d.constants.toRingHom a) :=
    Unitriangular.ext fun i j => d.agree_constants (a i j)
  unfold Compatible
  simpa only [map_mul, map_inv, agree_constants, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left] using T.mul_mem (T.mul_mem (T.inv_mem h₁) hg) h₂

private theorem descends_of_shift {b g : Unitriangular n R}
    (hb : b ∈ framesOver n d.source.toSubring) {a : Unitriangular n C}
    (h : d.DescendsModuloConstants (b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹)) :
    d.DescendsModuloConstants g := by
  obtain ⟨a', ha'⟩ := h
  refine ⟨a' * a, ?_⟩
  simpa only [map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
    (framesOver n d.source.toSubring).mul_mem hb ha'

/-- One application of the additive test shifts both sides so the frame
lies in a smaller retract subgroup (killing the character). -/
private theorem cancel {χ : Character H} {τ : Type} [Fintype τ]
    {P : τ → Polynomial k} {hP : AnisotropicPresentation p P} (s : CharacterSplitting χ hP)
    {g : Unitriangular n R} (hg : g ∈ H.group R) (hp : d.Compatible g)
    (z : C) (hz : χ.val g - d.constants z ∈ d.source) :
    ∃ a ∈ H.group C, ∃ b ∈ framesOver n d.source.toSubring,
      b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹ ∈ s.ker.group R := by
  rw [← s.column_coords hg] at hz
  have hdiff (j) : d.left (s.coords g j) - d.right (s.coords g j) ∈ d.target := by
    have h₁ := H.map_mem d.left hg
    have h₂ := H.map_mem d.right hg
    have := s.coords_over d.target hp j
    rw [s.coords_mul h₁ ((H.group S).inv_mem h₂), s.coords_inv h₂,
      ← s.map_coords, ← s.map_coords] at this
    rw [sub_eq_add_neg]
    exact this
  choose x hx using d.additive_test hP _ z hz hdiff
  let y := s.coords g - d.constants ∘ x
  refine ⟨s.slice x, s.slice_mem _, s.slice y, s.slice_over _ _ hx, ?_⟩
  rw [s.map_slice]

  have hx' := s.slice_mem (d.constants ∘ x)
  have hy := s.slice_mem y
  have hx'' := (H.group R).inv_mem hx'
  have hy' := (H.group R).inv_mem hy
  have hg' := (H.group R).mul_mem hy' hg
  refine ⟨(H.group R).mul_mem hg' hx'', ?_⟩
  rw [s.coords_mul hg' hx'', s.coords_mul hy' hg, s.coords_inv hy, s.coords_inv hx',
    s.coords_slice, s.coords_slice]
  change -(_ - _) + _ + _ = _
  rw [neg_sub, sub_add_cancel, add_neg_cancel]

variable [Fintype ι] [Infinite k]

private theorem descendCoordinates {w : ι → C} (hw : U.WoundStabilizer w)
    {g : Unitriangular n R} (hp : d.Compatible g) (hm : ∀ i, U.act g (d.constants ∘ w) i ∈ d.source)
    (hg : g ∈ H.group R) (hf : FixesCoordinates H U t v) (hmatch : AgreesOn t v w) :
    d.DescendsModuloConstants g := by
  classical
  induction t using (@WellFounded.induction (Finset ι) (· > ·) (wellFounded_gt)) generalizing
    v H w g with
  | h t ih =>
    by_cases ht : t = Finset.univ
    · subst t
      have : U.WoundStabilizer ((algebraMap k C) ∘ v) := by
        rwa [show (algebraMap k C) ∘ v = w from
          funext fun i => (hmatch i (Finset.mem_univ i)).symm]
      rw [hf.eq_one_of_woundStabilizer
        (FrameAction.WoundStabilizer.of_map _ (algebraMap k C).injective this) hg]
      exact ⟨1, by simp⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image tᶜ U.rank
      (by simpa [Finset.nonempty_iff_ne_empty] using ht)
    rw [Finset.mem_compl] at hi
    have hlt : ∀ j, U.rank j < U.rank i → j ∈ t :=
      fun j hj => by_contra fun h => hj.not_ge (hmin j (Finset.mem_compl.mpr h))
    let χ := hf.displacementCharacter hlt
    obtain ⟨τ, _, P, hP, ⟨s⟩⟩ := χ.exists_splitting p
    have hz : χ.val g - d.constants (-w i) ∈ d.source := by
      rw [← hf.eq_displacementCharacter (hmatch.map d.constants), Function.comp_apply, map_neg,
        sub_neg_eq_add, sub_add_cancel]
      exact hm i
    obtain ⟨a, ha, b, hb, hg'⟩ := d.cancel s hg hp _ hz
    let g' := b⁻¹ * g * (Unitriangular.map d.constants.toRingHom a)⁻¹
    let w' := U.act a w
    have hm' (j) : U.act g' (d.constants ∘ w') j ∈ d.source := by
      have hact : d.constants ∘ w' =
          U.act (Unitriangular.map d.constants.toRingHom a) (d.constants ∘ w) :=
        U.map_act d.constants.toRingHom a w
      unfold g'
      rw [hact, U.mul_act, U.inv_act_act, U.mul_act]
      exact U.act_mem d.source
        ((mem_framesOver ..).mp ((framesOver n d.source.toSubring).inv_mem hb)) hm j
    have hw' : AgreesOn t v w' := hf ha hmatch
    have hgeq : U.act g' (d.constants ∘ w') i = d.constants (w' i) :=
      sub_eq_zero.mp ((hf.eq_displacementCharacter (hw'.map d.constants) hlt g').trans (s.val_ker hg'))
    obtain ⟨x, hx⟩ := d.mem_base_of_mem_source _ (hgeq ▸ hm' i)
    refine d.descends_of_shift hb (ih (insert i t) (Finset.ssubset_insert hi)
      (hw.act a) (d.compatibleMaps_shift hp hb a) hm' hg' ?_
      ((agreesOn_insert hi x w').mpr ⟨hw', hx.symm⟩))
    intro A _ _ g hg z hz
    rw [agreesOn_insert hi] at hz ⊢
    exact ⟨hf hg.1 hz.1, (sub_eq_zero.mp
      ((hf.eq_displacementCharacter hz.1 hlt g).trans (s.val_ker hg))).trans hz.2⟩

/-- If a compatible frame carries a constant point with wound stabilizer into
the source subalgebra, the frame descends to this subalgebra modulo constants. -/
theorem descendsModuloConstants {w : ι → C} (hw : U.WoundStabilizer w)
    {g : Unitriangular n R} (hp : d.Compatible g) (hm : ∀ i, U.act g (d.constants ∘ w) i ∈ d.source) :
    d.DescendsModuloConstants g :=
  d.descendCoordinates (t := ∅) (v := 0) (H := .full n k) hw hp hm trivial
    (by simp [FixesCoordinates, AgreesOn]) (by simp [AgreesOn])

end DescentDiagram

/-- If the subalgebra is closed under anisotropic additive roots, every frame
carrying the given wound point into the subalgebra has all its entries there. -/
theorem entries_mem_of_woundStabilizer [Fintype ι] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {w : ι → k} (hw : U.WoundStabilizer w) (B : Subalgebra k R)
    (test : ∀ {τ : Type} [Fintype τ] {P : τ → Polynomial k} (hP : AnisotropicPresentation p P)
      (x : τ → R), columnMap p hP.additive R x ∈ B → ∀ j, x j ∈ B)
    {g : Unitriangular n R} (hm : ∀ i, U.act g (algebraMap k R ∘ w) i ∈ B) :
    ∀ i j, g i j ∈ B := by
  let d : DescentDiagram p k k R R := {
    constants := Algebra.ofId k R
    source := B
    mem_base_of_mem_source := fun x _ => ⟨x, rfl⟩
    target := B
    left := AlgHom.id k R
    right := AlgHom.id k R
    agree_constants := fun _ => rfl
    left_mem := fun _ h => h
    right_mem := fun _ h => h
    additive_test := by
      intro τ _ P hP x a hx _ j
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]

      apply test hP x
      rw [← sub_add_cancel (columnMap p hP.additive R x) (Algebra.ofId k R a)]
      exact B.add_mem hx (B.algebraMap_mem a)
  }
  obtain ⟨a, ha⟩ := d.descendsModuloConstants hw (g := g) (by
    unfold DescentDiagram.Compatible
    dsimp only [d]
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _) hm
  have ha' : Unitriangular.map d.constants.toRingHom a ∈ framesOver n d.source.toSubring :=
    (mem_framesOver ..).mpr (fun i j => B.algebraMap_mem (a i j))
  have := (framesOver n d.source.toSubring).mul_mem ha ha'
  rw [inv_mul_cancel_right] at this
  exact (mem_framesOver ..).mp this

end Descent

section AdditiveRoots

open OAI.Analysis.Nonarchimedean

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

/-- Closure condition on K inside M. For additive polynomials that
have anisotropic principal part in reduction, if the sum belongs
to K modulo the unit ball, so does every input. -/
def ClosedUnderAdditiveRoots (p : ℕ) (K : Subfield M) : Prop :=
  ∀ {τ : Type} [Fintype τ] (d : τ → ℕ) (a : τ → ℕ → UnitBall K),
    (∀ x : τ → ResidueRing K, ∑ i, ResidueRing.mk (a i (d i)) * x i ^ p ^ d i = 0 → x = 0) →
    ∀ z : τ → M, (∃ b ∈ K,
      ‖(∑ i, ∑ j ∈ Finset.range (d i+1), K.subtype (a i j) * z i ^ p ^ j) - b‖ ≤ 1) →
      ∀ i, ∃ b ∈ K, ‖z i - b‖ ≤ 1

end AdditiveRoots

end OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent
