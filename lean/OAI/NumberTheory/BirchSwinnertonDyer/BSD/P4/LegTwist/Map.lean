module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat

variable {I J P P' S S' L L' : Type*}
  [AddCommGroup P] [PartialOrder P] [AddCommGroup P'] [PartialOrder P']
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup S'] [PartialOrder S'] [SeamFlip S']
  [AddCommGroup L] [PartialOrder L] [AddCommGroup L'] [PartialOrder L']

def twistHom : LegTwist I P S L →+o Twist I P S where
  toFun := twist
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h.1

def legHom : LegTwist I P S L →+o (I → L) where
  toFun := leg
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h.2

@[simp] theorem twistHom_apply (d : LegTwist I P S L) : twistHom d = d.twist := rfl
@[simp] theorem legHom_apply (d : LegTwist I P S L) : legHom d = d.leg := rfl

@[simp] theorem twist_sum {α : Type*} (s : Finset α) (f : α → LegTwist I P S L) :
    (∑ i ∈ s, f i).twist = ∑ i ∈ s, (f i).twist := map_sum twistHom f s

@[simp] theorem leg_sum {α : Type*} (s : Finset α) (f : α → LegTwist I P S L) :
    (∑ i ∈ s, f i).leg = ∑ i ∈ s, (f i).leg := map_sum legHom f s


/-- Ordinary twist slice through a fixed leg vector. -/
def slice (l : I → L) : TMap (Twist I P S) (LegTwist I P S L) where
  toFun d := ⟨d,l⟩
  lin := plain
  add _ _ := LegTwist.ext rfl (add_zero _).symm

@[simp] theorem twist_slice (l : I → L) (d : Twist I P S) : (slice l d).twist = d := rfl
@[simp] theorem leg_slice (l : I → L) (d : Twist I P S) : (slice l d).leg = l := rfl
@[simp] theorem slice_lin (l : I → L) : (slice (P := P) (S := S) l).lin = plain := rfl

section
variable (f : Twist I P S →+o Twist J P' S') (g : (I → L) →+o (J → L'))

def mkHom : LegTwist I P S L →+o LegTwist J P' S' L' where
  toFun d := ⟨f d.twist, g d.leg⟩
  map_zero' := LegTwist.ext (map_zero f) (map_zero g)
  map_add' _ _ := LegTwist.ext (map_add f _ _) (map_add g _ _)
  monotone' := fun _ _ h => ⟨f.monotone' h.1,g.monotone' h.2⟩

@[simp] theorem twist_mkHom (d : LegTwist I P S L) :
    (mkHom f g d).twist = f d.twist := rfl
@[simp] theorem leg_mkHom (d : LegTwist I P S L) :
    (mkHom f g d).leg = g d.leg := rfl
end

section
variable (f : TMap (Twist I P S) (Twist J P' S')) (g : TMap (I → L) (J → L'))

def mkTMap : TMap (LegTwist I P S L) (LegTwist J P' S' L') where
  toFun d := ⟨f d.twist, g d.leg⟩
  lin := mkHom f.lin g.lin
  add _ _ := LegTwist.ext (f.add ..) (g.add ..)

@[simp] theorem twist_mkTMap (d : LegTwist I P S L) :
    (mkTMap f g d).twist = f d.twist := rfl
@[simp] theorem leg_mkTMap (d : LegTwist I P S L) :
    (mkTMap f g d).leg = g d.leg := rfl
@[simp] theorem mkTMap_lin : (mkTMap f g).lin = mkHom f.lin g.lin := rfl
theorem mkTMap_slice (l : I → L) (d : Twist I P S) :
    mkTMap f g (slice l d) = slice (g l) (f d) := rfl
end

def piComp (g : L →+o L') : (I → L) →+o (I → L') where
  toFun l i := g (l i)
  map_zero' := funext fun _ => map_zero g
  map_add' _ _ := funext fun _ => map_add g _ _
  monotone' := fun _ _ h i => g.monotone' (h i)

@[simp] theorem piComp_apply (g : L →+o L') (l : I → L) (i : I) :
    piComp g l i = g (l i) := rfl

def piExtend (f : I ↪ J) : (I → L) →+o (J → L) where
  toFun l := Function.extend f l 0
  map_zero' := by funext; simp [Function.extend]
  map_add' _ _ := by funext; simp only [Pi.add_apply, Function.extend]; split <;> simp
  monotone' := by
    intro l m h j
    simp only [Function.extend]
    split
    · exact h _
    exact le_rfl

@[simp] theorem piExtend_apply (f : I ↪ J) (l : I → L) :
    piExtend f l = Function.extend f l 0 := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
