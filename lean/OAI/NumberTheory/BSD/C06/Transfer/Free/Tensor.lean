module
public import OAI.NumberTheory.BSD.C06.Transfer.Free.Matrices
public import OAI.NumberTheory.BSD.Cat.Gen.SMC

/-!
# Tensor on the additive completion

On matrices we take Kronecker products. Direct proof of coherence
by tracking pivots.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer.Free
open Cat SMC SMC.Obj Preadd
open scoped ShaFiniteness.AddSeed

variable {C : SMC} [Preadd C] [C.Tensor] [Biadd C]

namespace Biadd
variable {A B X Y : C.Obj}

def left (f : A ⟶ˢ B) : (X ⟶ˢ Y) →+ (A ⊗ˢ X ⟶ˢ B ⊗ˢ Y) :=
  AddMonoidHom.mk' (f ⊗ʰ ·) (tens_add f)
def right (g : X ⟶ˢ Y) : (A ⟶ˢ B) →+ (A ⊗ˢ X ⟶ˢ B ⊗ˢ Y) :=
  AddMonoidHom.mk' (· ⊗ʰ g) (fun _ _ => add_tens ..)

@[simp] theorem zero_tens (g : X ⟶ˢ Y) : (0 : A ⟶ˢ B) ⊗ʰ g = 0 :=
  map_zero (right g)
@[simp] theorem tens_zero (f : A ⟶ˢ B) : f ⊗ʰ (0 : X ⟶ˢ Y) = 0 :=
  map_zero (left f)

variable {I : Type*} [Fintype I]

theorem sum_tens (f : I → (A ⟶ˢ B)) (g : X ⟶ˢ Y) :
    (∑ i, f i) ⊗ʰ g = ∑ i, f i ⊗ʰ g :=
  map_sum (right g) _ _

theorem tens_sum (f : A ⟶ˢ B) (g : I → (X ⟶ˢ Y)) :
    f ⊗ʰ (∑ i, g i) = ∑ i, f ⊗ʰ g i :=
  map_sum (left f) _ _

end Biadd

namespace Mat

@[implicit_reducible] def mul (X Y : Family C) : Family C where
  I := X.I × Y.I
  get ij := X.get ij.1 ⊗ˢ Y.get ij.2

variable {X X' Y Y' Z Z' : Family C}

def tens (f : Arrow X Y) (g : Arrow X' Y') : Arrow (mul X X') (mul Y Y') :=
  fun i j => f i.1 j.1 ⊗ʰ g i.2 j.2

omit [Preadd C] [Biadd C] in
theorem tens_apply (f : Arrow X Y) (g : Arrow X' Y') (i i' j j') :
    tens f g (i,i') (j,j') = f i j ⊗ʰ g i' j' := rfl

theorem tens_comp (g : Arrow Y Z) (f : Arrow X Y) (g' : Arrow Y' Z') (f' : Arrow X' Y') :
    tens (comp g f) (comp g' f') = comp (tens g g') (tens f f') := by
  funext ⟨i,i'⟩ ⟨k,k'⟩
  rw [tens_apply, comp_apply, comp_apply, comp_apply, Biadd.sum_tens]
  erw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  rw [Biadd.tens_sum]
  apply Finset.sum_congr rfl; intro j' _
  exact Hom.tens_comp ..

theorem add_tens (f g : Arrow X Y) (h : Arrow X' Y') :
    tens (f + g) h = tens f h + tens g h := by
  funext ⟨i,i'⟩ ⟨j,j'⟩
  exact Biadd.add_tens (f i j) (g i j) (h i' j')

theorem tens_add (f : Arrow X Y) (g h : Arrow X' Y') :
    tens f (g + h) = tens f g + tens f h := by
  funext ⟨i,i'⟩ ⟨j,j'⟩
  exact Biadd.tens_add (f i j) (g i' j') (h i' j')

theorem Pivot.tens {f : Arrow X Y} {g : Arrow X' Y'} {i j i' j' u v}
    (hf : Pivot f i j u) (hg : Pivot g i' j' v) :
    Pivot (tens f g) (i,i') (j,j') (u ⊗ʰ v) where
  eq := congrArg₂ Hom.tens hf.eq hg.eq
  src := by
    rintro ⟨a,b⟩ h
    rw [tens_apply]
    by_cases e : a = i
    · rw [hg.src b (fun e' => h (Prod.ext e e')), Biadd.tens_zero]
    · rw [hf.src a e, Biadd.zero_tens]
  tgt := by
    rintro ⟨a,b⟩ h
    rw [tens_apply]
    by_cases e : a = j
    · rw [hg.tgt b (fun e' => h (Prod.ext e e')), Biadd.tens_zero]
    · rw [hf.tgt a e, Biadd.zero_tens]

theorem tens_id (X Y : Family C) : tens (ident X) (ident Y) = ident (mul X Y) := by
  funext ⟨i,i'⟩ j
  exact ((id_pivot X i).tens (id_pivot Y i')).ext
    (id_pivot (mul X Y) (i,i')) (id_tens_id ..) j

section
omit [Biadd C]
variable (X Y Z)

def assocIso : (seed C).Iso (mul (mul X Y) Z) (mul X (mul Y Z)) :=
  iso (Equiv.prodAssoc ..) (fun i => (X.get i.1.1).assoc (Y.get i.1.2) (Z.get i.2))

def braidIso : (seed C).Iso (mul X Y) (mul Y X) :=
  iso (Equiv.prodComm ..) (fun i => (X.get i.1).braid (Y.get i.2))

def leftIso : (seed C).Iso (mul (one C.unit) X) X :=
  iso (Equiv.punitProd ..) (fun i => (X.get i.2).unitLeft)

def rightIso : (seed C).Iso (mul X (one C.unit)) X :=
  iso (Equiv.prodPUnit ..) (fun i => (X.get i.1).unitRight)

theorem assoc_pivot (i j k) :
    Pivot (assocIso X Y Z).hom ((i,j),k) (i,j,k)
      ((X.get i).assoc (Y.get j) (Z.get k)).hom :=
  iso_pivot _ _ _

theorem braid_pivot (i j) :
    Pivot (braidIso X Y).hom (i,j) (j,i) ((X.get i).braid (Y.get j)).hom :=
  iso_pivot _ _ _

theorem left_pivot (i) : Pivot (leftIso X).hom ((),i) i (X.get i).unitLeft.hom :=
  iso_pivot _ _ _

theorem right_pivot (i) : Pivot (rightIso X).hom (i,()) i (X.get i).unitRight.hom :=
  iso_pivot _ _ _

end

section
omit [Biadd C]

theorem assoc_nat (f : Arrow X X') (g : Arrow Y Y') (h : Arrow Z Z') :
    comp (assocIso X' Y' Z').hom (tens (tens f g) h) =
      comp (tens f (tens g h)) (assocIso X Y Z).hom := by
  funext ⟨⟨i,j⟩,k⟩ ⟨i',j',k'⟩
  rw [(assoc_pivot X' Y' Z' i' j' k').pre, (assoc_pivot X Y Z i j k).post]
  exact Obj.assoc_nat (f i i') (g j j') (h k k')

theorem braid_nat (f : Arrow X X') (g : Arrow Y Y') :
    comp (braidIso X' Y').hom (tens f g) =
      comp (tens g f) (braidIso X Y).hom := by
  funext ⟨i,j⟩ ⟨j',i'⟩
  rw [(braid_pivot X' Y' i' j').pre, (braid_pivot X Y i j).post]
  exact Obj.braid_nat (f i i') (g j j')

theorem left_nat (f : Arrow X X') :
    comp (leftIso X').hom (tens (ident _) f) = comp f (leftIso X).hom := by
  funext ⟨⟨⟩,i⟩ i'
  rw [(left_pivot X' i').pre, (left_pivot X i).post, tens_apply,
    (id_pivot (one C.unit) ()).eq]
  exact Obj.unitLeft_nat (f i i')

theorem right_nat (f : Arrow X X') :
    comp (rightIso X').hom (tens f (ident _)) = comp f (rightIso X).hom := by
  funext ⟨i,⟨⟩⟩ i'
  rw [(right_pivot X' i').pre, (right_pivot X i).post, tens_apply,
    (id_pivot (one C.unit) ()).eq]
  exact Obj.unitRight_nat (f i i')

end

theorem pentagon (W X Y Z : Family C) :
    comp (tens (ident W) (assocIso X Y Z).hom)
      (comp (assocIso W (mul X Y) Z).hom
        (tens (assocIso W X Y).hom (ident Z))) =
      comp (assocIso W X (mul Y Z)).hom (assocIso (mul W X) Y Z).hom := by
  funext ⟨⟨⟨a,b⟩,c⟩,d⟩ j
  exact (((id_pivot W a).tens (assoc_pivot X Y Z b c d)).comp
    ((assoc_pivot W (mul X Y) Z a (b,c) d).comp
      ((assoc_pivot W X Y a b c).tens (id_pivot Z d)))).ext
    ((assoc_pivot W X (mul Y Z) a b (c,d)).comp
      (assoc_pivot (mul W X) Y Z (a,b) c d))
    (Tensor.pentagon ..) j

theorem triangle (X Y : Family C) :
    comp (tens (ident X) (leftIso Y).hom) (assocIso X _ Y).hom =
      tens (rightIso X).hom (ident Y) := by
  funext ⟨⟨a,⟨⟩⟩,b⟩ j
  exact (((id_pivot X a).tens (left_pivot Y b)).comp
    (assoc_pivot X (one C.unit) Y a () b)).ext
    ((right_pivot X a).tens (id_pivot Y b))
    (Tensor.triangle ..) j

omit [Biadd C] in
theorem symmetry (X Y : Family C) :
    comp (braidIso Y X).hom (braidIso X Y).hom = ident _ := by
  funext ⟨a,b⟩ j
  exact ((braid_pivot Y X b a).comp (braid_pivot X Y a b)).ext
    (id_pivot (mul X Y) (a,b)) (Tensor.symmetry ..) j

theorem hexagon (X Y Z : Family C) :
    comp (assocIso Y Z X).hom
      (comp (braidIso X (mul Y Z)).hom (assocIso X Y Z).hom) =
      comp (tens (ident Y) (braidIso X Z).hom)
        (comp (assocIso Y X Z).hom (tens (braidIso X Y).hom (ident Z))) := by
  funext ⟨⟨a,b⟩,c⟩ j
  exact ((assoc_pivot Y Z X b c a).comp
    ((braid_pivot X (mul Y Z) a (b,c)).comp (assoc_pivot X Y Z a b c))).ext
    (((id_pivot Y b).tens (braid_pivot X Z a c)).comp
      ((assoc_pivot Y X Z b a c).comp
        ((braid_pivot X Y a b).tens (id_pivot Z c))))
    (Tensor.hexagon ..) j

instance : (seed C).Tensor where
  obj := mul
  unit := one C.unit
  map := tens
  assoc := assocIso
  braid := braidIso
  unitLeft := leftIso
  unitRight := rightIso
  map_id := tens_id
  map_comp := tens_comp
  add_map := add_tens
  map_add := tens_add
  assoc_nat := assoc_nat
  braid_nat := braid_nat
  unitLeft_nat := left_nat
  unitRight_nat := right_nat
  pentagon := pentagon
  triangle := triangle
  symmetry := symmetry
  hexagon := hexagon

/-! ## Monoidal embedding -/

section

omit [Biadd C]

def split (A B : C.Obj) :
    (seed C).Iso (one (A ⊗ˢ B)) (mul (one A) (one B)) :=
  iso (Equiv.prodPUnit ..).symm (fun _ => .refl _)

theorem split_pivot (A B : C.Obj) :
    Pivot (split A B).hom () ((),()) (A ⊗ˢ B).id :=
  iso_pivot _ _ _

end

theorem split_nat {A A' B B' : C.Obj} (f : A ⟶ˢ A') (g : B ⟶ˢ B') :
    comp (split A' B').hom (single (f ⊗ʰ g)) =
      comp (tens (single f) (single g)) (split A B).hom := by
  have e : (A' ⊗ˢ B').id ∘ˢ f ⊗ʰ g = f ⊗ʰ g ∘ˢ (A ⊗ˢ B).id := by simp
  funext _ j
  exact ((split_pivot A' B').comp (single_pivot _)).ext
    (((single_pivot f).tens (single_pivot g)).comp (split_pivot A B))
    e j

theorem split_assoc (A B D : C.Obj) :
    comp (tens (ident (one A)) (split B D).hom)
      (comp (split A (B ⊗ˢ D)).hom (single (A.assoc B D).hom)) =
      comp (assocIso (one A) (one B) (one D)).hom
        (comp (tens (split A B).hom (ident (one D))) (split (A ⊗ˢ B) D).hom) := by
  have e : A.id ⊗ʰ (B ⊗ˢ D).id ∘ˢ (A ⊗ˢ B ⊗ˢ D).id ∘ˢ (A.assoc B D).hom =
      (A.assoc B D).hom ∘ˢ (A ⊗ˢ B).id ⊗ʰ D.id ∘ˢ ((A ⊗ˢ B) ⊗ˢ D).id := by simp
  funext _ j
  exact (((id_pivot (one A) ()).tens (split_pivot B D)).comp
    ((split_pivot A _).comp (single_pivot _))).ext
    ((assoc_pivot (one A) (one B) (one D) () () ()).comp
      (((split_pivot A B).tens (id_pivot (one D) ())).comp (split_pivot _ D)))
    e j

omit [Biadd C] in
theorem split_braid (A B : C.Obj) :
    comp (split B A).hom (single (A.braid B).hom) =
      comp (braidIso (one A) (one B)).hom (split A B).hom := by
  have e : (B ⊗ˢ A).id ∘ˢ (A.braid B).hom = (A.braid B).hom ∘ˢ (A ⊗ˢ B).id := by simp
  funext _ j
  exact ((split_pivot B A).comp (single_pivot _)).ext
    ((braid_pivot (one A) (one B) () ()).comp (split_pivot A B)) e j

theorem split_left (A : C.Obj) :
    single A.unitLeft.hom =
      comp (leftIso (one A)).hom
        (comp (tens (ident _) (ident _)) (split C.unit A).hom) := by
  rw [tens_id, id_comp]
  funext _ j
  exact (single_pivot _).ext
    ((left_pivot (one A) ()).comp (split_pivot C.unit A))
    (Hom.comp_id A.unitLeft.hom).symm j

theorem split_right (A : C.Obj) :
    single A.unitRight.hom =
      comp (rightIso (one A)).hom
        (comp (tens (ident _) (ident _)) (split A C.unit).hom) := by
  rw [tens_id, id_comp]
  funext _ j
  exact (single_pivot _).ext
    ((right_pivot (one A) ()).comp (split_pivot A C.unit))
    (Hom.comp_id A.unitRight.hom).symm j

variable (C) in
def embed : C.Fun (seed C).smc where
  obj := one
  map := single
  map_id := single_id
  map_comp := single_comp

instance : (embed C).Monoidal where
  tens A B := (split A B).toSMC
  unit := .refl _
  naturality := split_nat
  assoc := split_assoc
  braid := split_braid
  unitLeft := split_left
  unitRight := split_right

end Mat
end OAI.NumberTheory.BSD.Transfer.Free
