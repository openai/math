module
public import OAI.NumberTheory.BSD.Cat.Gen.API
import OAI.NumberTheory.BSD.Cat.Gen.Right
import OAI.NumberTheory.BSD.Cat.Gen.Transfer

/-!
# Construction of a tensor product by two right exact extensions

And assembly of GenAPI.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.GenProof
open Stage Stage.Obj
open scoped AddSeed

structure Family (S I : AddSeed) (D : Stage) where
  right (i : I.Obj) : S.Model D
  map {i j : I.Obj} (v : i ⟶ₚ j) : (right i).NatTrans (right j)
  id (i X) : (map (I.id i)).app X = ((right i).obj X).id
  comp {i j k} (v : j ⟶ₚ k) (u : i ⟶ₚ j) (X) :
    (map (v ∘ₚ u)).app X = (map v).app X ∘ₒ (map u).app X
  add {i j} (u v : i ⟶ₚ j) (X) :
    (map (u+v)).app X = (map u).app X + (map v).app X

variable {S I : AddSeed} {C D E : Stage}

namespace Family

def left (P : Family S I D) (X : S.Obj) : I.Model D where
  obj i := (P.right i).obj X
  map u := (P.map u).app X
  map_id i := P.id i X
  map_comp v u := P.comp v u X
  map_add u v := P.add u v X

def flip (P : Family S I D) : Family I S D where
  right := P.left
  map f := {
    app i := (P.right i).map f
    naturality u := ((P.map u).naturality f).symm }
  id X i := (P.right i).map_id X
  comp g f i := (P.right i).map_comp g f
  add f g i := (P.right i).map_add f g

def right_fun (P : Family C.toAddSeed I E) (i : I.Obj) := (P.right i).toStage

def nat (P : Family C.toAddSeed I E) {i j : I.Obj} (v : i ⟶ₚ j) :
    (P.right_fun i).NatTrans (P.right_fun j) :=
  ⟨(P.map v).app, (P.map v).naturality⟩

def curry (P : Family C.toAddSeed D.toAddSeed E) : Curry C D E where
  right := P.right_fun
  map := P.nat
  map_id := P.id
  map_comp := P.comp
  map_add := P.add

structure Step (M : S.Model C) (P : Family S I D) where
  out : Family C.toAddSeed I D
  rex (i : I.Obj) : (out.right_fun i).RExact
  cell (X : S.Obj) (i : I.Obj) :
    (P.right i).obj X ≅ₒ (out.right i).obj (M.obj X)
  right {X Y : S.Obj} (f : X ⟶ₚ Y) (i : I.Obj) :
    Sq (cell X i).hom (cell Y i).hom ((P.right i).map f) ((out.right i).map (M.map f))
  left (X : S.Obj) {i j : I.Obj} (v : i ⟶ₚ j) :
    Sq (cell X i).hom (cell X j).hom ((P.left X).map v) ((out.left (M.obj X)).map v)

def plus {F G : AddFun C D} (a b : F.NatTrans G) : F.NatTrans G where
  app A := a.app A + b.app A
  naturality f := by rw [Hom.add_comp, Hom.comp_add, a.naturality, b.naturality]

variable {M : S.Model C} {P : Family S I D}

theorem step (b : Basis M) (h : ∀ i, M.PreservesRExact (P.right i)) :
    Nonempty (Step M P) := by
  choose e hr using fun i => extend_rexact M _ b.full b.covers (h i)
  let cell := fun i => (e i).natIso.symm

  -- Unique lifts of transformations give functoriality in the second slot.
  let Rel := fun {i j : I.Obj} (v : i ⟶ₚ j) (s : (e i).F.NatTrans (e j).F) =>
    ∀ X, Sq ((cell i).app X).hom ((cell j).app X).hom
      ((P.map v).app X) (s.app (M.obj X))
  have ex {i j : I.Obj} (v : i ⟶ₚ j) : ∃ s, Rel v s := by
    let t := (cell j).hom.comp ((P.map v).comp (cell i).symm.hom)
    obtain ⟨s, hs⟩ :=
      extend_natTrans M (e i).F (e j).F (.inl b.covers) t (.inl ⟨b.full, b.covers⟩)
    refine ⟨s, fun X => ⟨?_⟩⟩
    rw [hs]
    change _ = ((cell j).app X).hom ∘ₒ (P.map v).app X ∘ₒ
      ((cell i).app X).symm.hom ∘ₒ ((cell i).app X).hom
    rw [Iso.symm_hom_comp]; rfl
  choose s hs using @ex

  have unique {i j : I.Obj} (v : i ⟶ₚ j) (a : (e i).F.NatTrans (e j).F)
      (ha : Rel v a) (A) :
      (s v).app A = a.app A := by
    have eq := natTrans_ext M (.inl b.covers) (s v) a (fun X =>
      (Hom.cancel_right ((cell i).app X).surjective).mp
        ((hs v X).w.symm.trans (ha X).w))
    exact congrArg (fun t => t.app A) eq
  let Q : Family C.toAddSeed I D := {
    right i := (e i).F.toModel
    map v := ⟨(s v).app, (s v).naturality⟩
    id i := unique _ (.id (e i).F) (fun X => by rw [P.id]; exact Sq.hid _)
    comp v u := unique _ ((s v).comp (s u)) (fun X => by
      rw [P.comp]
      exact (hs u X).horiz (hs v X))
    add u v := unique _ (plus (s u) (s v)) (fun X => by
      rw [P.add]
      exact (hs u X).hadd (hs v X)) }
  exact ⟨⟨Q, hr, fun X i => (cell i).app X, fun f i => ⟨(cell i).naturality f⟩,
    fun X _ _ v => hs v X⟩⟩

/-- Commutation of cokernels, as a diagram chase. -/
theorem rex_spread {F G H : AddFun C D} [F.RExact] [G.RExact] [H.RExact]
    (b : Basis M) (u : F.NatTrans G) (v : G.NatTrans H)
    (h : ∀ X, (u.app (M.obj X)).RExact (v.app (M.obj X)))
    (A : C.Obj) :
    (u.app A).RExact (v.app A) := by
  obtain ⟨Y, p, hp⟩ := b.covers A
  obtain ⟨X, f, hf⟩ := b.kernel p
  let w := M.map f
  have t : w.RExact p := ⟨hf, hp⟩
  refine ⟨Hom.exact_iff.mpr ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := F.map_surjective hp x
      rw [u.naturality_apply, v.naturality_apply, (h Y).exact.apply_eq_zero, map_zero]
    · intro he
      obtain ⟨y, rfl⟩ := G.map_surjective hp y
      rw [v.naturality_apply] at he
      obtain ⟨z, hz⟩ := (H.map_rexact t).exact.exists_eq he
      obtain ⟨s, rfl⟩ := (h X).surjective z
      have hys : v.app (M.obj Y) (y - G.map w s) = 0 := by
        rw [map_sub, v.naturality_apply, hz, sub_self]
      obtain ⟨x, hx⟩ := (h Y).exact.exists_eq hys
      exact ⟨F.map p x, by
        rw [u.naturality_apply, hx, map_sub, (G.map_rexact t).exact.apply_eq_zero, sub_zero]⟩
  · intro z
    obtain ⟨z, rfl⟩ := H.map_surjective hp z
    obtain ⟨y, rfl⟩ := (h Y).surjective z
    exact ⟨G.map p y, v.naturality_apply p y⟩

theorem Step.spread (s : Step M P) (b : Basis M) {i j k : I.Obj}
    (u : i ⟶ₚ j) (v : j ⟶ₚ k)
    (h : ∀ X, ((P.left X).map u).RExact ((P.left X).map v)) (A : C.Obj) :
    ((s.out.left A).map u).RExact ((s.out.left A).map v) :=
  have := s.rex
  rex_spread b (s.out.nat u) (s.out.nat v)
    (fun X => (s.left X u).flip.rexact (s.left X v).flip (h X)) A

end Family

namespace Build

variable [S.Tensor]
variable (M : S.Model C)
variable {X X' Y Y' : S.Obj}

theorem horizontal (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    M.map (S.id X' ⊗ₘₚ g) ∘ₒ M.map (f ⊗ₘₚ S.id Y) = M.map (f ⊗ₘₚ g) := by
  rw [← M.map_comp, ← S.tens_comp, S.id_comp, S.comp_id]

theorem vertical (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    M.map (f ⊗ₘₚ S.id Y') ∘ₒ M.map (S.id X ⊗ₘₚ g) = M.map (f ⊗ₘₚ g) := by
  rw [← M.map_comp, ← S.tens_comp, S.comp_id, S.id_comp]

def tensor : Family S S C where
  right Y := M.pre (S.tensRight Y)
  map g := {
    app X := M.map (S.id X ⊗ₘₚ g)
    naturality f := (horizontal M f g).trans (vertical M f g).symm }
  id Y X := (M.pre (S.tensLeft X)).map_id Y
  comp v u X := (M.pre (S.tensLeft X)).map_comp v u
  add u v X := (M.pre (S.tensLeft X)).map_add u v

variable {M}

theorem braid (X : S.Obj) (g : Y ⟶ₚ Y') :
    Sq (M.mapIso (S.braid Y X)).hom (M.mapIso (S.braid Y' X)).hom
      (((tensor M).right X).map g) (((tensor M).left X).map g) := by
  constructor
  change M.map (S.braid Y' X).hom ∘ₒ M.map (g ⊗ₘₚ S.id X) =
    M.map (S.id X ⊗ₘₚ g) ∘ₒ M.map (S.braid Y X).hom
  rw [← M.map_comp, S.braid_nat, M.map_comp]

variable (s : Family.Step M (tensor M))
variable (t : Family.Step M s.out.flip)

/-- First extend in X; then flip and extend in Y. -/
def curry := t.out.flip.curry

def product := (curry s t).uncurry

def cell (X Y : S.Obj) :
    M.obj (X ⊗ₚ Y) ≅ₒ (product s t).obj (M.obj X) (M.obj Y) :=
  (s.cell X Y).trans (t.cell Y (M.obj X))

def biExt : M.BiExt (product s t) where
  tens := cell s t
  naturality {X X' Y Y'} f g := by
    have u : Sq (cell s t X Y).hom (cell s t X' Y).hom
        (M.map (f ⊗ₘₚ S.id Y)) (((curry s t).right (M.obj Y)).map (M.map f)) :=
      (s.right f Y).vert (t.left Y (M.map f))
    have v : Sq (cell s t X' Y).hom (cell s t X' Y').hom
        (M.map (S.id X' ⊗ₘₚ g)) (((curry s t).left (M.obj X')).map (M.map g)) :=
      (s.left X' g).vert (t.right g (M.obj X'))
    rw [← horizontal M f g]
    exact (u.horiz v).w

theorem rexact (b : Basis M) : (product s t).RExact where
  left A := by
    rw [product, Curry.uncurry_left]
    exact t.rex A
  right B := by
    rw [product, Curry.uncurry_right]
    constructor
    intro A A' A'' f g hf
    have := s.rex
    exact t.spread b f g (fun Y => (s.out.right_fun Y).map_rexact hf) B

end Build

open Build in
theorem tensor_exists [S.Tensor] (M : S.Model C) (hf : M.Full) (hc : M.Covers)
    (h : ∀ Y, M.PreservesRExact (M.pre (S.tensRight Y))) :
    ∃ _ : C.Tensor, Nonempty M.Monoidal := by
  have b : Basis M := ⟨hf, hc⟩
  obtain ⟨s⟩ := Family.step (P := tensor M) b h
  have second (A : C.Obj) : M.PreservesRExact (s.out.left A) :=
    fun u v he => s.spread b u v (fun X =>
      (Build.braid X u).flip.rexact (Build.braid X v).flip (h X u v he)) A
  obtain ⟨t⟩ := Family.step (P := s.out.flip) b second
  have := Build.rexact s t b
  obtain ⟨k⟩ := complete (biExt s t) (.inl hc) (.inl ⟨hf, hc⟩)
  exact ⟨k.tensor, ⟨k.monoidal⟩⟩

universe u v

public theorem genAPI : GenAPI.{u,v} where
  natTrans_ext := fun {_ _ _} M {_ _} _ => natTrans_ext M
  extend_natTrans := extend_natTrans
  extend_natIso := extend_natIso
  preservesRExact_of := preservesRExact_of
  extend_rexact := extend_rexact
  exact_of := exact_of
  complete := complete
  tensor_exists := tensor_exists
  monoidal_exists := monoidal_exists

public theorem generators : BSD.Generators := by
  constructor <;> exact genAPI

end OAI.NumberTheory.ShaFiniteness.GenProof
