import OAI.CategoryTheory.DG.CohomologyAndIdeals
import OAI.CategoryTheory.DG.SplitDiagram

/-!
Support conditions on morphism complexes and their cohomology, and compatibility with tensor
products.
-/

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG
set_option backward.isDefEq.respectTransparency false

structure SupportCone where
  contains : Degree → Prop
  zero : contains 0
  add : ∀ ⦃i j⦄, contains i → contains j → contains (i+j)

namespace SupportCone

variable {A B C : DG.DGCat} (p : SupportCone)

def Supported (A : DG.DGCat) : Prop :=
  ∀ a b, RepresentationTheory.Graded.SupportedIn (A.homComplex a b).cx.toGrading p.contains

def CohomologicallySupported (A : DG.DGCat) : Prop :=
  p.Supported (totalCohomology.obj A)

def universalKernel (A : DG.DGCat) (a b : A.Obj) : Submodule ℂ (A.homComplex a b) where
  carrier := {x | ∀ (B : DG.DGCat), p.Supported B → ∀ f : A ⟶ B, RepresentationTheory.Graded.chainMap (f.map _ _) x = 0}
  zero_mem' := by simp
  add_mem' h k B hb f := by rw [map_add,h B hb f,k B hb f,add_zero]
  smul_mem' _ _ h B hb f := by rw [map_smul,h B hb f,smul_zero]

def kernelIdeal (A : DG.DGCat) : DgIdeal A where
  ker := p.universalKernel A
  stable a b := {
    grade := fun z _ h B hb f => by
      rw [(RepresentationTheory.Graded.chainCompatible_map (f.map a b)).grade.scale, h B hb f,
          map_zero]
    d := fun {_} h B hb f => by
      rw [(RepresentationTheory.Graded.chainCompatible_map (f.map a b)).d, h B hb f, map_zero]
  }
  left _ y h B hb f := (f.map_comp ..).trans (by rw [show f.map _ _ y = 0 from h B hb f, map_zero])
  right {a b c x} _ h B hb f := (f.map_comp ..).trans (by rw [show f.map _ _ x = 0 from h B hb f, map_zero]; rfl)

def reflection (A : DG.DGCat) := (p.kernelIdeal A).quotientCategory

def projectTo (A : DG.DGCat) : A ⟶ p.reflection A := (p.kernelIdeal A).projection

instance (A : DG.DGCat) : Epi (p.projectTo A) :=
  inferInstanceAs (Epi (p.kernelIdeal A).projection)

theorem supported_reflection (A : DG.DGCat) : p.Supported (p.reflection A) := by
  intro a b i x hx hne
  obtain ⟨x, h, rfl⟩ := (p.kernelIdeal A).piece hx
  by_contra e
  exact hne ((p.kernelIdeal A).mem.mp fun B hb f =>
    by_contra fun nz => e (hb _ _ ((RepresentationTheory.Graded.chainCompatible_map (f.map _ _)).grade h) nz))

def desc (f : A ⟶ B) (h : p.Supported B) : p.reflection A ⟶ B :=
  (p.kernelIdeal A).lift f (fun _ _ _ hx => hx B h f)

@[reassoc]
theorem desc_project (f : A ⟶ B) (h : p.Supported B) : p.projectTo A ≫ p.desc f h = f := rfl

theorem chain_pair {X Y : Cochain}
    (h : RepresentationTheory.Graded.SupportedIn X.cx.toGrading p.contains)
      (k : RepresentationTheory.Graded.SupportedIn Y.cx.toGrading p.contains) :
    RepresentationTheory.Graded.SupportedIn (BigradedDG.tensor X Y).cx.toGrading p.contains := by
  change RepresentationTheory.Graded.SupportedIn (RepresentationTheory.Graded.tensorL X.cx.toGrading
      Y.cx.toGrading) _
  exact h.tensor k (fun _ _ h => p.add h)

theorem tensor (h : p.Supported A) (k : p.Supported B) : p.Supported (A ⊗ B) :=
  fun a b => p.chain_pair (X := A.homComplex a.1 b.1) (Y := B.homComplex a.2 b.2) (h ..) (k ..)

theorem supported_unit : p.Supported (𝟙_ DG.DGCat) := by
  rintro ⟨⟩ ⟨⟩ i x hx hne
  have h0 : x ∈ (𝟙_ Cochain).G 0 := by
    exact DGCat.TensorUnit.mem_degree_zero x
  by_cases e : i = 0
  · exact e ▸ p.zero
  exact False.elim (hne (((𝟙_ Cochain).cx.mem_component.mp hx).symm.trans
    ((𝟙_ Cochain).cx.proj_eq_zero_of_ne e h0)))

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
open Category

def reflectedDiagram (X : SplitDiagram J DG.DGCat) : SplitDiagram J DG.DGCat where
  obj x := p.reflection (X.obj x)
  map hf := p.desc (X.map hf ≫ p.projectTo _) (p.supported_reflection _)
  map_id x := (cancel_epi (p.projectTo _)).mp (by rw [desc_project, X.map_id, id_comp, comp_id])
  map_comp hf hg := (cancel_epi (p.projectTo _)).mp (by
    rw [desc_project, X.map_comp hf hg, desc_project_assoc, assoc, assoc, desc_project])
  unit hx := {
    hom := p.desc (X.unit hx).hom p.supported_unit
    inv := (X.unit hx).inv ≫ p.projectTo _
    hom_inv_id := (cancel_epi (p.projectTo _)).mp (by
      rw [desc_project_assoc, CategoryTheory.Iso.hom_inv_id_assoc, comp_id])
    inv_hom_id := by rw [assoc,desc_project,CategoryTheory.Iso.inv_hom_id] }
  unit_natural hf hx hy := by
    dsimp only
    apply (cancel_epi (p.projectTo _)).mp
    rw [desc_project_assoc, assoc, desc_project, X.unit_natural hf hx hy, desc_project]
  split c := p.desc (X.split c ≫ (p.projectTo _ ⊗ₘ p.projectTo _))
    (p.tensor (p.supported_reflection _) (p.supported_reflection _))
  natural cx cy hf hl hr el er := (cancel_epi (p.projectTo _)).mp (by
    rw [desc_project_assoc, assoc, desc_project,
      desc_project_assoc, assoc, tensorHom_comp_tensorHom, desc_project, desc_project,
      ← tensorHom_comp_tensorHom]
    exact X.natural_assoc cx cy hf hl hr el er _)
  flip c := (cancel_epi (p.projectTo _)).mp (by
    rw [desc_project, desc_project_assoc, X.flip c, assoc, assoc,
      BraidedCategory.braiding_naturality])

  cons c e he := by
    dsimp only
    apply (cancel_epi (p.projectTo _)).mp
    rw [desc_project_assoc, assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, desc_project, comp_id, tensorHom_def,
      X.cons_assoc c e he, leftUnitor_inv_naturality]
  coassoc d e f g e₁ e₂ e₃ := by
    apply (cancel_epi (p.projectTo _)).mp
    rw [desc_project_assoc, desc_project_assoc, assoc, assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, desc_project, comp_id,
      ← id_tensorHom, tensorHom_comp_tensorHom, desc_project, comp_id,
      tensorHom_def, assoc, comp_whiskerRight_assoc, ← tensorHom_def_assoc,
      associator_naturality, X.coassoc_assoc d e f g e₁ e₂ e₃,
      ← id_tensorHom, tensorHom_comp_tensorHom, id_comp]

def projectDiagram (X : SplitDiagram J DG.DGCat) : X ⟶ p.reflectedDiagram X where
  app x := p.projectTo (X.obj x)
  natural _ := rfl
  unit _ := rfl
  split _ := rfl

instance (X : SplitDiagram J DG.DGCat) : Epi (p.projectDiagram X) where
  left_cancellation _ _ h :=
    SplitDiagram.Hom.ext (funext fun x =>
      (cancel_epi (p.projectTo _)).mp (congrArg (fun f => SplitDiagram.Hom.app f x) h))

def descendDiagram {X Y : SplitDiagram J DG.DGCat} (f : X ⟶ Y) (hy : ∀ x, p.Supported (Y.obj x)) :
    p.reflectedDiagram X ⟶ Y where
  app x := p.desc (f.app x) (hy x)
  natural hf := by
    dsimp only [reflectedDiagram]
    apply (cancel_epi (p.projectTo _)).mp
    rw [desc_project_assoc, assoc, desc_project, desc_project_assoc, f.natural]
  unit he := by
    dsimp only [reflectedDiagram]
    apply (cancel_epi (p.projectTo _)).mp
    rw [desc_project_assoc, desc_project, f.unit]
  split c := by
    dsimp only [reflectedDiagram]
    apply (cancel_epi (p.projectTo _)).mp
    rw [desc_project_assoc, desc_project_assoc, assoc, tensorHom_comp_tensorHom, desc_project,
        desc_project, f.split]

@[reassoc]
theorem projectDiagram_drop {X Y : SplitDiagram J DG.DGCat} (f : X ⟶ Y)
    (hy : ∀ x, p.Supported (Y.obj x)) :
    p.projectDiagram X ≫ p.descendDiagram f hy = f := rfl

def reflectDiagram : SplitDiagram J DG.DGCat ⥤ SplitDiagram J DG.DGCat where
  obj := p.reflectedDiagram
  map {X Y} f := p.descendDiagram (f ≫ p.projectDiagram Y) (fun _ => p.supported_reflection _)
  map_id X := (cancel_epi (p.projectDiagram X)).mp (by rw [projectDiagram_drop, id_comp, comp_id])
  map_comp {X _ _} f g := (cancel_epi (p.projectDiagram X)).mp (by
    rw [projectDiagram_drop, projectDiagram_drop_assoc, assoc, assoc, projectDiagram_drop])

def diagramUnit : 𝟭 (SplitDiagram J DG.DGCat) ⟶ p.reflectDiagram where
  app := p.projectDiagram
  naturality _ _ _ := rfl

def zeroCone : SupportCone where
  contains := (· = 0)
  zero := rfl
  add := by rintro _ _ rfl rfl; exact add_zero _

end SupportCone

end

end OAI.CategoryTheory.DG.Truncation

/-! `SupportCone` reflection respects tensor. -/

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open DGCat.TensorUnit
variable {A B : DG.DGCat} {i j : A.Obj} {s t : B.Obj}

def tensorWithRight (A : DG.DGCat) (t : B.Obj) : A ⟶ (A ⊗ B) :=
  (ρ_ A).inv ≫ (A ◁ DGCat.point t)

def tensorWithLeft (B : DG.DGCat) (i : A.Obj) : B ⟶ (A ⊗ B) :=
  (λ_ B).inv ≫ (DGCat.point i ▷ B)

theorem tensorWithRight_apply (t : B.Obj) (x : A.homComplex i j) :
    RepresentationTheory.Graded.chainMap ((tensorWithRight A t).map i j) x =
      (product (A.homComplex i j) (B.homComplex t t)).e x (B.unit t) := by
  change Tensor.map _ ((DGCat.point t).map () ()) ((rightUnitorIso _).inv x) = _
  rw [rightUnitor_inv]
  exact congrArg ((product (A.homComplex i j) (B.homComplex t t)).e x) ((DGCat.point t).map_unit _)

theorem tensorWithLeft_apply (i : A.Obj) (y : B.homComplex s t) :
    RepresentationTheory.Graded.chainMap ((tensorWithLeft B i).map s t) y =
      (product (A.homComplex i i) (B.homComplex s t)).e (A.unit i) y := by
  change Tensor.map ((DGCat.point i).map () ()) _ ((leftUnitorIso _).inv y) = _
  exact congrArg (fun z => (product _ _).e z y) ((DGCat.point i).map_unit _)

theorem tensorInclusion_prod (x : A.homComplex i j) (y : B.homComplex s t) :
    ((A ⊗ B).comp (i, s) (i, t) (j, t)).e (RepresentationTheory.Graded.chainMap
        ((tensorWithRight A t).map i j) x)
      (RepresentationTheory.Graded.chainMap ((tensorWithLeft B i).map s t) y) =
    (product (A.homComplex i j) (B.homComplex s t)).e x y := by
  rw [tensorWithRight_apply, tensorWithLeft_apply]
  refine (DGCat.DGCategory.comp_prod (A := A) (B := B) (i, s) (i, t) (j, t)
    B.unit_deg A.unit_deg x y).trans ?_
  dsimp only
  rw [A.id_comp, B.comp_id, zero_koszulSign, one_smul]

namespace SupportCone
variable (p : SupportCone)

def tensorComparison (A B : DG.DGCat) : p.reflection (A ⊗ B) ⟶ p.reflection A ⊗ p.reflection B :=
  p.desc (p.projectTo A ⊗ₘ p.projectTo B) (p.tensor (p.supported_reflection A)
      (p.supported_reflection B))

private def tensorComparisonL (A : DG.DGCat) (t : B.Obj) :=
  p.desc (tensorWithRight A t ≫ p.projectTo _) (p.supported_reflection _)

private def tensorComparisonR (B : DG.DGCat) (i : A.Obj) :=
  p.desc (tensorWithLeft B i ≫ p.projectTo _) (p.supported_reflection _)

private def tensorComparisonInv (x y : (A ⊗ B).Obj) :
    (p.reflection A ⊗ p.reflection B).homComplex x y ⟶ (p.reflection (A ⊗ B)).homComplex x y :=
  (Tensor.lift ((p.reflection (A ⊗ B)).comp x (x.1, y.2) y)).comp (Tensor.map
    ((p.tensorComparisonL (B := B) A y.2).map x.1 y.1)
    ((p.tensorComparisonR (A := A) B x.1).map x.2 y.2))

private theorem back_sq (x y : (A ⊗ B).Obj) (z : (A ⊗ B).homComplex x y) :
    RepresentationTheory.Graded.chainMap (p.tensorComparisonInv x y)
      (RepresentationTheory.Graded.chainMap ((p.projectTo A ⊗ₘ p.projectTo B).map x y) z) =
    RepresentationTheory.Graded.chainMap ((p.projectTo (A ⊗ B)).map x y) z := by
  induction z using Tensor.induction with
  | _zero => simp only [map_zero]
  | _add => simp only [map_add, *]
  | _prod u v =>
    exact ((p.projectTo (A ⊗ B)).map_comp (a := x) (b := (x.1, y.2)) (c := y)
      (RepresentationTheory.Graded.chainMap ((tensorWithRight A y.2).map _ _) u)
      (RepresentationTheory.Graded.chainMap ((tensorWithLeft B x.1).map _ _) v)).symm.trans
      (congrArg _ (tensorInclusion_prod u v))

theorem tensorComparison_bijective (x y : (A ⊗ B).Obj) :
    Function.Bijective (RepresentationTheory.Graded.chainMap
        ((p.tensorComparison A B).map x y)) := by
  have surj :
      Function.Surjective (RepresentationTheory.Graded.chainMap
          ((p.projectTo A ⊗ₘ p.projectTo B).map x y)) := by
    intro z
    induction z using Tensor.induction with
    | _zero => exact ⟨0,map_zero _⟩
    | _add _ _ a b =>
      obtain ⟨z, rfl⟩ := a
      obtain ⟨w, rfl⟩ := b
      exact ⟨z+w, map_add _ _ _⟩
    | _prod a b =>
      obtain ⟨a, rfl⟩ := (p.kernelIdeal A).surj (a := x.1) (b := y.1) a
      obtain ⟨b, rfl⟩ := (p.kernelIdeal B).surj (a := x.2) (b := y.2) b
      exact ⟨(product (A.homComplex x.1 y.1) (B.homComplex x.2 y.2)).e a b, rfl⟩
  constructor
  · exact Function.LeftInverse.injective (g := RepresentationTheory.Graded.chainMap
        (p.tensorComparisonInv x y)) (fun z => by
      obtain ⟨z, rfl⟩ := (p.kernelIdeal (A ⊗ B)).surj (a := x) (b := y) z
      exact p.back_sq x y z)
  · intro z
    obtain ⟨w, rfl⟩ := surj z
    exact ⟨RepresentationTheory.Graded.chainMap ((p.projectTo _).map x y) w, rfl⟩

instance tensorComparison_iso : IsIso (p.tensorComparison A B) :=
  let e :=
    totalCohomologyIso (p.reflection (A ⊗ B)).bundled.underlying (p.reflection A ⊗
        p.reflection B).bundled.underlying
    (p.tensorComparison A B) (fun _ => rfl) p.tensorComparison_bijective
  inferInstanceAs (IsIso e.hom)

end SupportCone

end

end OAI.CategoryTheory.DG.Truncation

namespace OAI.CategoryTheory.DG.Truncation.SupportCone

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

variable {A B C : DG.DGCat} {a b c : A.Obj}

def lexNonnegative : SupportCone where
  contains i := 0 ≤ i.2 ∧ (i.2 = 0 → 0 ≤ totalDegree i)
  zero := by decide
  add := by
    rintro i j ⟨_, _⟩ ⟨_, _⟩
    simp only [totalDegree, Prod.fst_add, Prod.snd_add] at *
    omega

/-- Strict for disk. -/
def evenDiagonalCone : SupportCone where
  contains i := 0 ≤ i.2 ∧ i.2 % 2 = 0 ∧ 0 ≤ totalDegree i ∧ (totalDegree i = 0 → i.2 = 0)
  zero := by decide
  add := by
    rintro i j ⟨_, _, _, _⟩ ⟨_, _, _, _⟩
    simp only [totalDegree, Prod.fst_add, Prod.snd_add] at *
    omega

theorem lexNonnegative_step : lexNonnegative.contains step := by simp only [lexNonnegative]; decide

theorem evenDiagonalCone_step : evenDiagonalCone.contains step := by
  simp only [evenDiagonalCone]; decide

theorem evenDiagonalCone_lexNonnegative (i) :
    evenDiagonalCone.contains i → lexNonnegative.contains i :=
  fun h => ⟨h.1, fun _ => h.2.2.1⟩

theorem lexNonnegative_pos {i j} (hi : lexNonnegative.contains i) (hj : lexNonnegative.contains j)
    (e : i+j = 0) :
    i = 0 := by
  ext
  all_goals simp only [lexNonnegative, totalDegree, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at *
  all_goals omega

theorem Supported.mono {p q : SupportCone} (h : p.Supported A) (e : ∀ i, p.contains i →
      q.contains i) :
    q.Supported A :=
  fun _ _ => (h _ _).mono e

theorem Supported.lexNonnegative_of_evenDiagonal (h : evenDiagonalCone.Supported A) :
    lexNonnegative.Supported A :=
  h.mono evenDiagonalCone_lexNonnegative

def positiveIdeal (h : lexNonnegative.Supported A) : DgIdeal A where
  ker a b := RepresentationTheory.Graded.region (A.homComplex a b).cx.toGrading (fun i => lexNonnegative.contains i ∧ i ≠ 0)
  stable a b := RepresentationTheory.Graded.region_stable _ fun _ hi =>
    ⟨lexNonnegative.add hi.1 lexNonnegative_step, fun e => hi.2 (lexNonnegative_pos hi.1 lexNonnegative_step e)⟩
  left {a b c} x {y} hy := by
    refine RepresentationTheory.Graded.on_region hy (by simp) ?_ ?_
    · intro _ _ i j; rw [map_add]; exact Submodule.add_mem _ i j
    · intro j hj z hz
      refine (h b c).induction x (by simp) ?_ ?_
      · intro _ _ i j; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ i j
      · exact fun i hi w hw => RepresentationTheory.Graded.region_on ((A.comp a b c).deg hw hz)
          ⟨lexNonnegative.add hi hj.1, fun e => hj.2 (lexNonnegative_pos hj.1 hi ((add_comm ..).trans e))⟩
  right {a b c} {x} y hx := by
    refine RepresentationTheory.Graded.on_region hx (by simp) ?_ ?_
    · intro _ _ i j; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ i j
    · intro i hi w hw
      refine (h a b).induction y (by simp) ?_ ?_
      · intro _ _ s t; rw [map_add]; exact Submodule.add_mem _ s t
      · exact fun j hj z hz => RepresentationTheory.Graded.region_on ((A.comp a b c).deg hw hz)
          ⟨lexNonnegative.add hi.1 hj, fun e => hi.2 (lexNonnegative_pos hi.1 hj e)⟩

theorem Supported.high (h : lexNonnegative.Supported A) :
    zeroCone.Supported (positiveIdeal h).quotientCategory := by
  intro a b i x hx hne
  obtain ⟨x, hxx, rfl⟩ := (positiveIdeal h).piece hx
  by_contra e
  exact hne ((positiveIdeal h).mem.mp (RepresentationTheory.Graded.region_on hxx
    ⟨h a b hxx (fun eq => by simp [eq] at hne),e⟩))

theorem Supported.zeroCone_test (h : lexNonnegative.Supported A) {x : A.homComplex a b}
    (hx : x ∈ (A.homComplex a b).G 0) (hz : RepresentationTheory.Graded.chainMap
        ((zeroCone.projectTo A).map a b) x = 0) :
    x = 0 := by
  by_contra e
  have k :=
    (positiveIdeal h).mem.mpr ((zeroCone.kernelIdeal A).mem.mpr hz _ h.high
        (positiveIdeal h).projection)
  exact (RepresentationTheory.Graded.region_witness hx e k).2 rfl

theorem Supported.zeroCone (h : zeroCone.Supported A) (x : A.homComplex a b) :
    x ∈ (A.homComplex a b).G 0 := by
  refine (h _ _).induction x (Submodule.zero_mem _) (fun _ _ u v => Submodule.add_mem _ u v) ?_
  intro i (e : i = 0)
  subst i; exact fun _ => id

theorem Supported.differential_eq_zero (h : SupportCone.zeroCone.Supported A) (x : A.homComplex a b) :
    (A.homComplex a b).d x = 0 := by
  by_contra e
  have r := h a b ((A.homComplex a b).cx.d_mem (h.zeroCone x)) e
  exact (by decide : (0 : OAI.Algebra.BigradedComplex.Degree)+step ≠ 0) r

theorem Supported.d₀ (h : lexNonnegative.Supported A) (x : A.homComplex a b) :
    (A.homComplex a b).cx.proj 0 ((A.homComplex a b).d x) = 0 := by
  refine (h _ _).induction x (by simp) (by intros; simp [*]) fun i hi y hy =>
    (A.homComplex a b).cx.proj_eq_zero_of_ne (fun e => (by decide : step ≠ 0)
      (lexNonnegative_pos lexNonnegative_step hi ((add_comm ..).trans e.symm))) ((A.homComplex a b).cx.d_mem hy)

theorem Supported.classOf_inj (h : lexNonnegative.Supported A) {x y : A.homComplex a b}
    (hx : x ∈ (A.homComplex a b).G 0) (hy : y ∈ (A.homComplex a b).G 0)
    {dx : (A.homComplex a b).d x = 0} {dy : (A.homComplex a b).d y = 0}
    (e : (A.homComplex a b).cl x dx = (A.homComplex a b).cl y dy) : x = y := by
  obtain ⟨z, hz⟩ := ((A.homComplex a b).cl_eq dx dy).mp e
  apply sub_eq_zero.mp
  exact ((A.homComplex a b).cx.mem_component.mp (Submodule.sub_mem _ hx hy)).symm.trans
    ((congrArg _ hz.symm).trans (h.d₀ z))

theorem Supported.cohomologicallySupported {p : SupportCone} (h : p.Supported A) :
    p.CohomologicallySupported A := by
  intro a b i x hx hne
  obtain ⟨x, hxx, _, rfl⟩ := (A.homComplex a b).surj_G hx
  exact h _ _ hxx (fun e => hne (((A.homComplex a b).cl_congr e).trans
        ((A.homComplex a b).cl_zero (map_zero _))))

theorem CohomologicallySupported.mono {p q : SupportCone} (h : p.CohomologicallySupported A)
    (e : ∀ i, p.contains i → q.contains i) :
    q.CohomologicallySupported A :=
  Supported.mono h e

theorem CohomologicallySupported.back {p : SupportCone} {f : A ⟶ B}
    (h : p.CohomologicallySupported B) (e : DGCat.QuasiFullyFaithful f) :
    p.CohomologicallySupported A :=
  fun _ _ => (h _ _).preimage (RepresentationTheory.Graded.chainCompatible_map
      ((totalCohomology.map f).map _ _)).grade (TotalCohomology.ff_chain e _ _).1

theorem CohomologicallySupported.tensor {p : SupportCone} (h : p.CohomologicallySupported A)
    (k : p.CohomologicallySupported B) :
    p.CohomologicallySupported (A ⊗ B) := by
  let f := CategoryTheory.Functor.OplaxMonoidal.δ totalCohomology A B
  exact fun x y => (p.tensor h k x y).preimage (RepresentationTheory.Graded.chainCompatible_map
      (f.map _ _)).grade
    (DGCat.chain_iso_bijective (DGCat.on f (a := x) (b := y) rfl rfl)).1

end

end OAI.CategoryTheory.DG.Truncation.SupportCone
