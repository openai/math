module

public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Inducing tensor structure on a seed

Given a faithful model to a tensor category, lift objects, arrows, and
structural isomorphisms. All functoriality, bilinearity, naturality,
coherence follow.

We prove this using synchronized calculations: a relation on morphisms,
compatible with identities, composition, addition, tensor products, and
the structural isomorphisms. Thus any corresponding arrow expressions
on both sides are related.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

open Stage Stage.Obj

variable {S : AddSeed} {G : Stage} (M : S.Model G)

structure Induce [G.Tensor] where
  unit : S.Obj
  unitIso : M.obj unit ≅ₒ G.unit
  obj : S.Obj → S.Obj → S.Obj
  iso (X Y) : M.obj (obj X Y) ≅ₒ M.obj X ⊗ₒ M.obj Y
  map {X X' Y Y'} : (X ⟶ₚ X') → (Y ⟶ₚ Y') → obj X Y ⟶ₚ obj X' Y'
  assoc (X Y Z) : obj (obj X Y) Z ≅ₚ obj X (obj Y Z)
  braid (X Y) : obj X Y ≅ₚ obj Y X
  unitLeft (X) : obj unit X ≅ₚ X
  unitRight (X) : obj X unit ≅ₚ X

  sq {X X' Y Y'} (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    Sq (iso X Y).hom (iso X' Y').hom (M.map (map f g)) (M.map f ⊗ₕ M.map g)
  sq_assoc (X Y Z) :
    Sq ((iso X Y).hom ⊗ₕ (M.obj Z).id ∘ₒ (iso _ Z).hom)
       ((M.obj X).id ⊗ₕ (iso Y Z).hom ∘ₒ (iso X _).hom)
       (M.map (assoc X Y Z).hom) (Obj.assoc _ _ _).hom
  sq_braid (X Y) :
    Sq (iso X Y).hom (iso Y X).hom (M.map (braid X Y).hom) (Obj.braid _ _).hom
  sq_unitLeft (X) :
    Sq (unitIso.hom ⊗ₕ (M.obj X).id ∘ₒ (iso _ X).hom) (M.obj X).id
       (M.map (unitLeft X).hom) (Obj.unitLeft _).hom
  sq_unitRight (X) :
    Sq ((M.obj X).id ⊗ₕ unitIso.hom ∘ₒ (iso X _).hom) (M.obj X).id
       (M.map (unitRight X).hom) (Obj.unitRight _).hom

namespace Induce

/-- Related objects. -/
structure Pair where
  fst : S.Obj
  snd : G.Obj
  iso : M.obj fst ≅ₒ snd

@[implicit_reducible] def bp (X : S.Obj) : Pair M :=
  ⟨X, M.obj X, .refl _⟩

variable {M}

/-- Related arrows. -/
def Rel (x y : Pair M) (f : x.fst ⟶ₚ y.fst) (g : x.snd ⟶ₒ y.snd) : Prop :=
  Sq x.iso.hom y.iso.hom (M.map f) g

theorem Pair.id (x : Pair M) : Rel x x (S.id x.fst) x.snd.id := by
  rw [Rel, M.map_id]
  exact Sq.hid _

theorem basic (M : S.Model G) {X Y : S.Obj} (f : X ⟶ₚ Y) :
    Rel (bp M X) (bp M Y) f (M.map f) :=
  Sq.vid _

variable {x x' y y' z : Pair M}
variable {f : x.fst ⟶ₚ x'.fst} {f' : x.snd ⟶ₒ x'.snd}

theorem Rel.comp {g g'} (hg : Rel x' z g g') (hf : Rel x x' f f') :
    Rel x z (g ∘ₚ f) (g' ∘ₒ f') := by
  rw [Rel, M.map_comp]
  exact Sq.horiz hf hg

theorem Rel.add {g g'} (hf : Rel x x' f f') (hg : Rel x x' g g') :
    Rel x x' (f + g) (f' + g') := by
  rw [Rel, M.map_add]
  exact Sq.hadd hf hg

theorem Rel.check (hM : M.Faithful) {g g'}
    (hf : Rel x x' f f') (hg : Rel x x' g g') (e : f' = g') : f = g := by
  subst g'
  exact hM (Obj.Hom.ext fun p =>
    x'.iso.injective ((Sq.w_apply hf p).trans (Sq.w_apply hg p).symm))

variable [G.Tensor] (T : M.Induce)

@[implicit_reducible] def one : Pair M :=
  ⟨T.unit, G.unit, T.unitIso⟩

@[implicit_reducible] def mul (x y : Pair M) : Pair M :=
  ⟨T.obj x.fst y.fst, x.snd ⊗ₒ y.snd,
    (T.iso x.fst y.fst).trans (x.iso.tens y.iso)⟩

theorem rel_map {g g'} (hf : Rel x x' f f') (hg : Rel y y' g g') :
    Rel (T.mul x y) (T.mul x' y') (T.map f g) (f' ⊗ₕ g') :=
  (T.sq f g).vert (Sq.tens hf hg)

theorem rel_braid (x y : Pair M) :
    Rel (T.mul x y) (T.mul y x) (T.braid _ _).hom (Obj.braid _ _).hom :=
  (T.sq_braid x.fst y.fst).vert (Obj.braid_sq x.iso.hom y.iso.hom).flip

theorem rel_assoc (x y z : Pair M) :
    Rel (T.mul (T.mul x y) z) (T.mul x (T.mul y z))
      (T.assoc _ _ _).hom (Obj.assoc _ _ _).hom := by
  have h := (T.sq_assoc x.fst y.fst z.fst).vert
    (Obj.assoc_sq x.iso.hom y.iso.hom z.iso.hom).flip
  rw [Obj.Hom.tens_comp_tens_assoc, Obj.Hom.tens_comp_tens_assoc] at h
  exact h

theorem rel_unitLeft (x : Pair M) :
    Rel (T.mul T.one x) x (T.unitLeft _).hom (Obj.unitLeft _).hom := by
  have h := (T.sq_unitLeft x.fst).vert (Obj.unitLeft_sq x.iso.hom).flip
  rw [Obj.Hom.tens_comp_tens_assoc] at h
  exact h

theorem rel_unitRight (x : Pair M) :
    Rel (T.mul x T.one) x (T.unitRight _).hom (Obj.unitRight _).hom := by
  have h := (T.sq_unitRight x.fst).vert (Obj.unitRight_sq x.iso.hom).flip
  rw [Obj.Hom.tens_comp_tens_assoc] at h
  exact h

/-- Lift the tensor structure along a faithful model. -/
@[implicit_reducible] def tensor (hM : M.Faithful) : S.Tensor where
  unit := T.unit
  obj := T.obj
  map := T.map
  assoc := T.assoc
  braid := T.braid
  unitLeft := T.unitLeft
  unitRight := T.unitRight

  map_id X Y := Rel.check hM
    (T.rel_map (bp M X).id (bp M Y).id)
    (T.mul (bp M X) (bp M Y)).id
    (Stage.Obj.id_tens_id _ _)

  map_comp f' f g' g :=
    let a := basic M f
    let a' := basic M f'
    let b := basic M g
    let b' := basic M g'
    without_expected_type Rel.check hM
      (T.rel_map (a'.comp a) (b'.comp b))
      ((T.rel_map a' b').comp (T.rel_map a b))
      (Obj.Hom.tens_comp _ _ _ _)

  add_map f f' g :=
    let a := basic M f
    let a' := basic M f'
    let b := basic M g
    without_expected_type Rel.check hM
      (T.rel_map (a.add a') b)
      ((T.rel_map a b).add (T.rel_map a' b))
      (Obj.Hom.add_tens _ _ _)

  map_add f g g' :=
    let a := basic M f
    let b := basic M g
    let b' := basic M g'
    without_expected_type Rel.check hM
      (T.rel_map a (b.add b'))
      ((T.rel_map a b).add (T.rel_map a b'))
      (Obj.Hom.tens_add _ _ _)

  assoc_nat {X X' Y Y' Z Z'} f g h :=
    let a := basic M f
    let b := basic M g
    let c := basic M h
    without_expected_type Rel.check hM
      ((T.rel_assoc (bp M X') (bp M Y') (bp M Z')).comp (T.rel_map (T.rel_map a b) c))
      ((T.rel_map a (T.rel_map b c)).comp (T.rel_assoc (bp M X) (bp M Y) (bp M Z)))
      (Obj.assoc_nat _ _ _)

  braid_nat {X X' Y Y'} f g :=
    let a := basic M f
    let b := basic M g
    without_expected_type Rel.check hM
      ((T.rel_braid (bp M X') (bp M Y')).comp (T.rel_map a b))
      ((T.rel_map b a).comp (T.rel_braid (bp M X) (bp M Y)))
      (Obj.braid_nat _ _)

  unitLeft_nat {X X'} f :=
    let a := basic M f
    without_expected_type Rel.check hM
      ((T.rel_unitLeft (bp M X')).comp (T.rel_map T.one.id a))
      (a.comp (T.rel_unitLeft (bp M X)))
      (Obj.unitLeft_nat _)

  unitRight_nat {X X'} f :=
    let a := basic M f
    without_expected_type Rel.check hM
      ((T.rel_unitRight (bp M X')).comp (T.rel_map a T.one.id))
      (a.comp (T.rel_unitRight (bp M X)))
      (Obj.unitRight_nat _)

  pentagon W X Y Z :=
    let w := bp M W
    let x := bp M X
    let y := bp M Y
    let z := bp M Z
    without_expected_type Rel.check hM
      ((T.rel_map w.id (T.rel_assoc x y z)).comp
        ((T.rel_assoc w (T.mul x y) z).comp
          (T.rel_map (T.rel_assoc w x y) z.id)))
      ((T.rel_assoc w x (T.mul y z)).comp (T.rel_assoc (T.mul w x) y z))
      (Stage.Tensor.pentagon _ _ _ _)

  triangle X Y :=
    let x := bp M X
    let y := bp M Y
    without_expected_type Rel.check hM
      ((T.rel_map x.id (T.rel_unitLeft y)).comp (T.rel_assoc x T.one y))
      (T.rel_map (T.rel_unitRight x) y.id)
      (Stage.Tensor.triangle _ _)

  symmetry X Y :=
    let x := bp M X
    let y := bp M Y
    without_expected_type Rel.check hM
      ((T.rel_braid y x).comp (T.rel_braid x y))
      (T.mul x y).id
      (Stage.Tensor.symmetry _ _)

  hexagon X Y Z :=
    let x := bp M X
    let y := bp M Y
    let z := bp M Z
    without_expected_type Rel.check hM
      ((T.rel_assoc y z x).comp
        ((T.rel_braid x (T.mul y z)).comp
          (T.rel_assoc x y z)))
      ((T.rel_map y.id (T.rel_braid x z)).comp
        ((T.rel_assoc y x z).comp
          (T.rel_map (T.rel_braid x y) z.id)))
      (Stage.Tensor.hexagon _ _ _)

@[implicit_reducible] def monoidal (hM : M.Faithful) : letI := T.tensor hM; M.Monoidal :=
  letI := T.tensor hM
  { tens := T.iso
    unit := T.unitIso
    naturality := fun f g => (T.sq f g).w
    assoc := fun X Y Z => (T.sq_assoc X Y Z).w
    braid := fun X Y => (T.sq_braid X Y).w
    unitLeft := fun X => (T.sq_unitLeft X).w
    unitRight := fun X => (T.sq_unitRight X).w }

end Induce
end OAI.NumberTheory.ShaFiniteness.AddSeed.Model
