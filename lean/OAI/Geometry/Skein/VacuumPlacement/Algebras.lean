import OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClasses
import OAI.Geometry.Skein.SewingOperations
import OAI.Geometry.Skein.VacuumPlacement.Families

/-!
Simultaneous placements act on the endomorphism algebras of the empty boundary links.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita
open EnhancedSewing

variable (R : PhasedCategories) (h : PhaseMode)

abbrev emptyCategory : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory := ⟨_, Morita.scalarAlgebra⟩

abbrev componentCategory (M : Manifold.Collars.CollaredPiece 2) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory :=
  ⟨_, R.emptyBoundaryCategory h M⟩

inductive Presentation :
    ChamberFamily → (S : Morita.BundledCategory) → S → Morita.DGAlgebra → Type 1
  | none : Presentation .none emptyCategory () Morita.scalarAlgebra
  | one (M) : Presentation (.one M) (componentCategory R h M) emptyTangle (R.vacuumEnd h M)
  | pair {X S x A Y T y B} :
      Presentation X S x A → Presentation Y T y B →
      Presentation (X.pair Y) (S.tensorProduct T) (x, y) (A ▪ B)
  | transport {X Y S x A} : Presentation X S x A → (p : Placement X Y) → p.Surjective → Presentation Y S x A

structure VacuumData where
  chamberFamily : ChamberFamily
  category : Morita.BundledCategory
  vac : category
  algebra : Morita.DGAlgebra
  presentation : Presentation R h chamberFamily category vac algebra

namespace VacuumData

def none : VacuumData R h :=
  ⟨_, _, _, _, .none⟩

def one (M : Manifold.Collars.CollaredPiece 2) : VacuumData R h :=
  ⟨_, _, _, _, .one M⟩

variable {R h}

def pair (X Y : VacuumData R h) : VacuumData R h :=
  ⟨_, _, _, _, .pair X.presentation Y.presentation⟩

def transport (X : VacuumData R h) {Y : ChamberFamily} (p : Placement X.chamberFamily Y)
    (g : p.Surjective) :
    VacuumData R h :=
  ⟨_, _, _, _, .transport X.presentation p g⟩

lemma eq (X : VacuumData R h) : X.algebra = X.category.underlying.endAlgebra X.vac := by
  obtain ⟨Y, S, x, A, v⟩ := X
  change A = S.underlying.endAlgebra x
  induction v with
  | none => rfl
  | one => rfl
  | pair _ _ a b => rw [a,b]; rfl
  | transport _ _ _ ih => exact ih

variable (R h) {I : Type}

def categoryProduct (f : I → Morita.BundledCategory) : List I → Morita.BundledCategory
  | [] => emptyCategory
  | i::l => (f i).tensorProduct (categoryProduct f l)

def objectProduct (f : I → Morita.BundledCategory) (x : ∀ i, f i) : ∀ l, categoryProduct f l
  | [] => ()
  | i::l => (x i, objectProduct f x l)

def componentProduct (X : ChamberFamily) (l : List X.ι) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory :=
  categoryProduct (fun i => componentCategory R h (X.chamber i)) l

def productVacuum (X : ChamberFamily) (l : List X.ι) : componentProduct R h X l :=
  objectProduct _ (fun _ => emptyTangle) l

def slicePresentation (X : ChamberFamily) :
    ∀ l : List X.ι, l.Nodup →
      Presentation R h (X.slice l) (componentProduct R h X l) (productVacuum R h X l)
        (Morita.tensorList (fun i => R.vacuumEnd h (X.chamber i)) l)
  | [], _ => .transport .none _ (Placement.surjective_empty _ X.slice_empty)
  | i::l, d => .transport (.pair (.one (X.chamber i)) (slicePresentation X l (List.nodup_cons.mp d).2))
      _ (X.surjective_nextSlice i l (List.nodup_cons.mp d).1)

def slice (X : ChamberFamily) (l : List X.ι) (d : l.Nodup) : VacuumData R h :=
  ⟨_, _, _, _, slicePresentation R h X l d⟩

def all (X : ChamberFamily) [Fintype X.ι] : VacuumData R h :=
  (slice R h X _ (Finset.nodup_toList _)).transport _ X.surjective_includeAll

def ofFamily [Fintype I] (m : I → Manifold.Collars.CollaredPiece 2) : VacuumData R h :=
  @all R h (.ofFamily m) ‹Fintype I›

end VacuumData

def binaryAction (M N K : Manifold.Collars.CollaredPiece 2)
    (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    Morita.AlgebraMorphism (R.vacuumEnd h M ▪ R.vacuumEnd h N) (R.vacuumEnd h K) :=
  (R.binaryOp (R.emptyBoundaryOps.binaryOp h M N K p)).toEnd (emptyTangle, emptyTangle) emptyTangle
    (R.emptyBoundaryOps.binary_empty h M N K p)

open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

attribute [local irreducible] PhasedCategories.post binaryAction Morita.includeLeft
  Morita.includeRight Morita.AlgebraMorphism.prod

set_option genInjectivity false in
structure AlgebraAction where
  mapAlgebra (X Y : VacuumData R h) (p : Placement X.chamberFamily Y.chamberFamily) : Morita.AlgebraMorphismClass X.algebra Y.algebra
  ident (X) : mapAlgebra X X (.id _) = Morita.AlgebraMorphismClass.id _
  seq (X Y Z p q) : mapAlgebra X Z (p.seq q) = mapAlgebra X Y p ≫ₜ mapAlgebra Y Z q
  pair (X X' Y Y' p q) (a b) :
    mapAlgebra X Y p = Morita.QuasiFunctor.algebraClass a → mapAlgebra X' Y' q = Morita.QuasiFunctor.algebraClass b →
    mapAlgebra (X.pair X') (Y.pair Y') (p.pair q) = (Morita.AlgebraMorphism.prod a b).algebraClass
  inl (X Y) : mapAlgebra X (X.pair Y) (.inl _ _) = (Morita.includeLeft X.algebra Y.algebra).algebraClass
  inr (X Y : VacuumData R h) : mapAlgebra Y (X.pair Y) (.inr _ _) = (Morita.includeRight X.algebra Y.algebra).algebraClass
  transport (X) {Y : ChamberFamily} (p : Placement X.chamberFamily Y) (g : p.Surjective) :
    mapAlgebra X (X.transport p g) p = Morita.AlgebraMorphismClass.id _
  surjective (X Y p) : p.Surjective → (mapAlgebra X Y p).IsIso
  isotopic (X Y p q) : p.Isotopic q → mapAlgebra X Y p = mapAlgebra X Y q
  one (M N p) : mapAlgebra (.one R h M) (.one R h N) (.one _ _ p) = (R.post h M N p).algebraClass
  two (M N K p) :
    mapAlgebra ((VacuumData.one R h M).pair (.one R h N)) (.one R h K) (.two _ _ _ p) =
      (binaryAction R h M N K p).algebraClass

namespace AlgebraAction

variable {R h} (C : AlgebraAction R h)

lemma enter_transport (X Y : VacuumData R h) {Z : ChamberFamily}
    (p : Placement X.chamberFamily Y.chamberFamily)
    (q : Placement Y.chamberFamily Z) (g : q.Surjective) :
    C.mapAlgebra X (Y.transport q g) (p.seq q) = C.mapAlgebra X Y p := by
  erw [C.seq X Y (Y.transport q g) p q, C.transport]
  exact comp_id _

private lemma inlet_head {I : Type} (g : I → Morita.DGAlgebra) (i : I) (l : List I) :
    Morita.includeFactorList g i (i::l) List.mem_cons_self = Morita.includeLeft (g i)
      (Morita.tensorList g l) := by
  simp [Morita.includeFactorList]

private lemma inlet_tail {I : Type} (g : I → Morita.DGAlgebra) (i j : I) (l : List I)
    (h : i ∈ l) (k : i ≠ j) :
    Morita.includeFactorList g i (j::l) (List.mem_cons_of_mem _ h) =
      (Morita.includeFactorList g i l h).compose (Morita.includeRight (g j)
          (Morita.tensorList g l)) := by
  simp [Morita.includeFactorList, k]

lemma slice_inclusion (X : ChamberFamily) (l : List X.ι) (d : l.Nodup) (i : X.ι) (e : i ∈ l) :
    C.mapAlgebra (.one R h (X.chamber i)) (.slice R h X l d)
      (Placement.inclusion (X.slice l) ⟨i, e⟩) =
    (Morita.includeFactorList (fun i => R.vacuumEnd h (X.chamber i)) i l e).algebraClass := by
  induction l with
  | nil => cases e
  | cons j l ih =>
    obtain ⟨n, t⟩ := List.nodup_cons.mp d
    let J := VacuumData.one R h (X.chamber j)
    let Y := VacuumData.slice R h X l t
    rcases List.mem_cons.mp e with b | a
    · subst i
      rw [inlet_head]
      exact (C.enter_transport J (J.pair Y) (.inl _ _) _ (X.surjective_nextSlice j l n)).trans
        (C.inl _ _)
    · have ne : i ≠ j := fun h => n (h ▸ a)
      rw [inlet_tail _ i j l a ne, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp]
      let I := VacuumData.one R h (X.chamber i)
      let p := Placement.inclusion (X.slice l) ⟨i, a⟩
      calc
        _ = C.mapAlgebra I (J.pair Y) (p.seq (.inr _ _)) :=
          C.enter_transport I (J.pair Y) _ _ (X.surjective_nextSlice j l n)
        _ = _ := by
          erw [C.seq I Y (J.pair Y), C.inr]
          have k : C.mapAlgebra I Y p =
              (Morita.includeFactorList (fun i => R.vacuumEnd h (X.chamber i)) i l a).algebraClass := ih t a
          rw [k]; rfl

lemma all_inclusion (X : ChamberFamily) [Fintype X.ι] (i : X.ι) :
    C.mapAlgebra (.one R h (X.chamber i)) (.all R h X) (Placement.inclusion X i) =
    (Morita.includeFactor (fun i => R.vacuumEnd h (X.chamber i)) i).algebraClass := by
  let l := (Finset.univ (α := X.ι)).toList
  have d : l.Nodup := Finset.nodup_toList _
  have e : i ∈ l := by simp [l]
  exact (C.enter_transport (.one R h (X.chamber i)) (.slice R h X l d)
    (Placement.inclusion (X.slice l) ⟨i, e⟩) _ X.surjective_includeAll).trans
    (C.slice_inclusion X l d i e)

lemma ofFamily_inclusion {I : Type} [f : Fintype I] (m : I → Manifold.Collars.CollaredPiece 2)
    (i : I) :
    C.mapAlgebra (.one R h (m i)) (.ofFamily R h m) (Placement.inclusion (.ofFamily m) i) =
    (Morita.includeFactor (fun i => R.vacuumEnd h (m i)) i).algebraClass :=
  @all_inclusion _ _ C (.ofFamily m) f i

lemma singleComponent_inclusion {I : Type} [Fintype I] (m : I → Manifold.Collars.CollaredPiece 2)
    (N : Manifold.Collars.CollaredPiece 2)
    (p : Placement (.ofFamily m) (.one N)) (i : I) :
    (Morita.includeFactor (fun i => R.vacuumEnd h (m i)) i).algebraClass ≫ₜ C.mapAlgebra
      (.ofFamily R h m) (.one R h N) p =
    (R.post h (m i) N (p.place i)).algebraClass := by
  erw [← C.ofFamily_inclusion m i]
  erw [← C.seq]
  exact C.one (m i) N (p.place i)

end AlgebraAction

end

end OAI.Geometry.Skein.VacuumPlacement
