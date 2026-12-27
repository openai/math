module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Bound

universe v u₀

namespace BSD.Depth

variable {C : Type u₀} {n : ℕ}

/-!
# Path expansion of matrix composition

For a finite chain of matrices `F`, `Mat.chain F` is the recursive
composite as in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.chain`; `Mat.SummablePath F` asserts that for
fixed endpoints `x,y`, the `Mat.pathTerm`s are summable over the type
`MPath X x y` of paths between the endpoints. If this also holds for
all tails of `F`, we can conclude `Mat.PathsOK F`, asserting that these
terms sum to the `y,x` entry of `Mat.chain F`.
-/

@[ext] structure MPath (X : Fin (n+1) → DSeq C)
    (x : (X fstV).ι) (y : (X lastV).ι) where
  coord : ∀ i, (X i).ι
  first : coord fstV = x
  last : coord lastV = y

namespace MPath

section

variable {X : Fin (n+1) → DSeq C} {x : (X fstV).ι} {y : (X lastV).ι}

instance : CoeFun (MPath X x y) (fun _ => ∀ i, (X i).ι) := ⟨coord⟩

abbrev of (X : Fin (n+1) → DSeq C) (c : ∀ i, (X i).ι) : MPath X (c fstV) (c lastV) :=
  ⟨c, rfl, rfl⟩

attribute [simp] first last

@[simp] theorem of_apply (c : ∀ i, (X i).ι) (i) : of X c i = c i := rfl

end

section nil

variable {X : Fin (0+1) → DSeq C}

variable {x y : (X fstV).ι}

theorem nil_eq (p : MPath X x y) : x = y := p.first.symm.trans p.last

instance : Subsingleton (MPath X x y) := by
  constructor
  intro p q
  ext i
  cases i using casesV with
  | first => rw [first, first]
  | next i => exact Fin.elim0 i

abbrev nil (X : Fin (0+1) → DSeq C) (x : (X fstV).ι) : MPath X x x :=
  of X (consV x (fun i => Fin.elim0 i))

instance : Unique (MPath X x x) := uniqueOfSubsingleton (nil X x)

end nil

section cons

variable {X : Fin (n+2) → DSeq C} {x : (X fstV).ι} {y : (X lastV).ι} {z : (X (tgt fstV)).ι}

abbrev cons (x : (X fstV).ι)
    (p : MPath (fun i => X (tgt i)) z y) : MPath X x y :=
  ⟨consV x p.coord, rfl, p.last⟩

abbrev tail (p : MPath X x y) : MPath (fun i => X (tgt i)) (p (tgt fstV)) y :=
  ⟨(fun i => p (tgt i)), rfl, p.last⟩

theorem cons_tail (p : MPath X x y) : cons x p.tail = p := by
  ext i
  cases i using casesV
  · exact p.first.symm
  · rfl

def consEquiv (X : Fin (n+2) → DSeq C) (x y) :
    (Σ z, MPath (fun i => X (tgt i)) z y) ≃ MPath X x y where
  toFun p := cons x p.2
  invFun p := ⟨_, p.tail⟩
  left_inv := by
    rintro ⟨_, _, rfl, _⟩
    rfl
  right_inv := cons_tail

end cons

section short

abbrev one (X : Fin (1+1) → DSeq C) (x y) : MPath X x y :=
  cons x (nil (fun i => X (tgt i)) y)

instance {X : Fin (1+1) → DSeq C} {x y} : Unique (MPath X x y) where
  default := one X x y
  uniq p := by
    ext i
    cases i using casesV with
    | first => rw [first, first]
    | next i =>
      cases i using casesV with
      | first =>
        change p lastV = one X x y lastV
        rw [last, last]
      | next i => exact Fin.elim0 i

def two (X : Fin (2+1) → DSeq C) (x y) : (X (tgt fstV)).ι ≃ MPath X x y where
  toFun z := cons x (one (fun i => X (tgt i)) z y)
  invFun p := p (tgt fstV)
  left_inv _ := rfl
  right_inv p := by
    change cons (X:=X) x (one (fun i => X (tgt i)) (p (tgt fstV)) y) = p
    rw [Subsingleton.elim (one _ _ _) p.tail]
    exact p.cons_tail

def three (X : Fin (3+1) → DSeq C) (x y) :
    ((X (tgt fstV)).ι × (X (tgt (tgt fstV))).ι) ≃ MPath X x y :=
  ((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight (fun z => two (fun i => X (tgt i)) z y))).trans
  (consEquiv X x y)

end short

end MPath

namespace Mat

variable [Category.{v} C]

section pathTerm

variable {X : Fin (n+1) → DSeq C}
    (F : ∀ i : Fin n, Mat (X (src i)) (X (tgt i)))
    {x : (X fstV).ι} {y : (X lastV).ι}

def pathTerm (p : MPath X x y) : (X fstV).obj x ⟶ (X lastV).obj y :=
  cast (congrArg₂ (fun a b => (X fstV).obj a ⟶ (X lastV).obj b) p.first p.last)
    (BSD.chain (X := fun i => (X i).obj (p i))
      (fun i => F i (p (tgt i)) (p (src i))))

theorem pathTerm_of (c : ∀ i, (X i).ι) :
    pathTerm F (MPath.of X c) =
    BSD.chain (X := fun i => (X i).obj (c i))
      (fun i => F i (c (tgt i)) (c (src i))) :=
  rfl

theorem pathTerm_zero [Preadditive C] (p : MPath X x y) (i : Fin n)
    (h : F i (p (tgt i)) (p (src i)) = 0) : pathTerm F p = 0 := by
  rcases p with ⟨c,rfl,rfl⟩
  rw [show MPath.mk c _ _ = MPath.of X c from rfl, pathTerm_of]
  exact BSD.chain_zero _ i h

end pathTerm

section

variable {X : Fin (n+2) → DSeq C}
    (F : ∀ i : Fin (n+1), Mat (X (src i)) (X (tgt i)))
    {x : (X fstV).ι} {y : (X lastV).ι}

abbrev chainTail : ∀ i : Fin n, Mat (X (tgt (src i))) (X (tgt (tgt i))) :=
  fun i => F (tgt i)

theorem pathTerm_cons {z : (X (tgt fstV)).ι}
    (p : MPath (fun i => X (tgt i)) z y) :
    pathTerm F (MPath.cons x p) = F fstV z x ≫
    pathTerm (X := fun i => X (tgt i)) (chainTail F) p := by
  rcases p with ⟨c,rfl,rfl⟩
  let c' : ∀ i, (X i).ι := consV x c
  change pathTerm F (MPath.of X c') = _
  rw [pathTerm_of, BSD.chain_cons]
  rfl

end

section nil

variable {X : Fin (0+1) → DSeq C}
    (F : ∀ i : Fin 0, Mat (X (src i)) (X (tgt i)))

theorem pathTerm_nil (x) :
    pathTerm F (MPath.nil X x) = 𝟙 _ := by
  rw [MPath.nil, pathTerm_of, BSD.chain_nil]
  rfl

end nil

section one

variable {X : Fin (1+1) → DSeq C}
    (F : ∀ i : Fin 1, Mat (X (src i)) (X (tgt i)))

theorem pathTerm_one (x y) :
    pathTerm F (MPath.one X x y) = F fstV y x := by
  rw [MPath.one, pathTerm_cons, pathTerm_nil, Category.comp_id]

end one

section two

variable {X : Fin (2+1) → DSeq C}
    (F : ∀ i : Fin 2, Mat (X (src i)) (X (tgt i)))

theorem pathTerm_two (x y z) :
    pathTerm F (MPath.two X x y z) = F fstV z x ≫ F lastV y z := by
  change pathTerm F (MPath.cons x (MPath.one (fun i => X (tgt i)) z y)) = _
  rw [pathTerm_cons, pathTerm_one]

end two

section three

variable {X : Fin (3+1) → DSeq C}
    (F : ∀ i : Fin 3, Mat (X (src i)) (X (tgt i)))

theorem pathTerm_three (x y) (z : (X (tgt fstV)).ι × (X (tgt (tgt fstV))).ι) :
    pathTerm F (MPath.three X x y z) =
      F fstV z.1 x ≫ F (tgt fstV) z.2 z.1 ≫ F lastV y z.2 := by
  change pathTerm F (MPath.cons x (MPath.two (fun i => X (tgt i)) z.1 y z.2)) = _
  rw [pathTerm_cons, pathTerm_two]

end three

variable [Preadditive C] [∀ a b : C, TopologicalSpace (a ⟶ b)]

def chain : {n : ℕ} → {X : Fin (n+1) → DSeq C} →
    (∀ i : Fin n, Mat (X (src i)) (X (tgt i))) → Mat (X fstV) (X lastV)
  | 0, X, _ => Mat.id (X fstV)
  | _+1, X, F => (F fstV).comp (chain (X := fun i => X (tgt i)) (fun i => F (tgt i)))

@[simp] theorem chain_nil {X : Fin (0+1) → DSeq C}
    (F : ∀ i : Fin 0, Mat (X (src i)) (X (tgt i))) :
    chain F = Mat.id _ := by rw [chain]

theorem chain_cons {X : Fin (n+2) → DSeq C}
    (F : ∀ i : Fin (n+1), Mat (X (src i)) (X (tgt i))) :
    chain F = (F fstV).comp
      (chain (X := fun i => X (tgt i)) (fun i => F (tgt i))) := by rw [chain]

section

variable {X : Fin (n+1) → DSeq C}
    (F : ∀ i : Fin n, Mat (X (src i)) (X (tgt i)))
    {x : (X fstV).ι} {y : (X lastV).ι}

def SummablePath : Prop :=
  ∀ y x, Summable (fun p : MPath X x y => pathTerm F p)

def HasPath (G : Mat (X fstV) (X lastV)) : Prop :=
  ∀ y x, HasSum (fun p : MPath X x y => pathTerm F p) (G y x)

abbrev PathsOK : Prop := HasPath F (chain F)

variable {F} {G : Mat (X fstV) (X lastV)}

theorem HasPath.summable (h : HasPath F G) : SummablePath F :=
  fun y x => (h y x).summable

end

section

variable {X : Fin (n+2) → DSeq C}
    (F : ∀ i : Fin (n+1), Mat (X (src i)) (X (tgt i)))
    {x : (X fstV).ι} {y : (X lastV).ι}

variable {F} [IsTopCat C]
    {G : Mat (X fstV) (X lastV)}
    {T : Mat (X (tgt fstV)) (X lastV)}

theorem HasPath.cons (h : HasPath F G)
    (ht : HasPath (X := fun i => X (tgt i)) (fun i => F (tgt i)) T) :
    (F fstV).HasComp T G := by
  intro y x
  apply ((MPath.consEquiv X x y).hasSum_iff.mpr (h y x)).sigma
  intro z
  exact ((ht y z).pre (F fstV z x)).congr_fun fun p => pathTerm_cons F (x := x) p

theorem PathsOK.cons (h : SummablePath F)
    (ht : PathsOK (X := fun i => X (tgt i)) (fun i => F (tgt i))) :
    PathsOK F := by
  let G := Mat.of fun y x => ∑' p : MPath X x y, pathTerm F p
  have hg : HasPath F G := fun y x => (h y x).hasSum
  rw [PathsOK, chain_cons, (hg.cons ht).eq]
  exact hg

end

section nil

variable {X : Fin (0+1) → DSeq C}
    (F : ∀ i : Fin 0, Mat (X (src i)) (X (tgt i)))

theorem PathsOK.nil : PathsOK F := by
  intro y x
  change (X fstV).ι at y
  rw [chain_nil]
  by_cases h : y = x
  · subst y
    rw [Mat.id_self, ← pathTerm_nil F]
    exact hasSum_unique _
  · have : IsEmpty (MPath X x y) := ⟨fun p => h p.nil_eq.symm⟩
    rw [Mat.id_ne h]
    exact hasSum_empty

end nil

section one

variable {X : Fin (1+1) → DSeq C}
    (F : ∀ i : Fin 1, Mat (X (src i)) (X (tgt i)))

@[simp] theorem chain_one : chain F = F fstV := by
  rw [chain_cons, chain_nil, Mat.comp_id]

theorem PathsOK.one : PathsOK F := by
  intro y x
  rw [chain_one, ← pathTerm_one F]
  exact hasSum_unique _

end one

section two

variable {X : Fin (2+1) → DSeq C}
    (F : ∀ i : Fin 2, Mat (X (src i)) (X (tgt i)))

theorem chain_two : chain F = (F fstV).comp (F lastV) := by
  rw [chain_cons, chain_one]

theorem summablePath_two_iff : SummablePath F ↔ (F fstV).Pair (F lastV) := by
  apply forall_congr' fun y => forall_congr' fun x => ?_
  rw [← (MPath.two X x y).summable_iff]
  simp only [Function.comp_def, pathTerm_two]

theorem hasPath_two_iff {G} : HasPath F G ↔ (F fstV).HasComp (F lastV) G := by
  apply forall_congr' fun y => forall_congr' fun x => ?_
  rw [← (MPath.two X x y).hasSum_iff]
  simp only [Function.comp_def, pathTerm_two]

theorem SummablePath.pair {F : ∀ i : Fin 2, Mat (X (src i)) (X (tgt i))}
    (h : SummablePath F) : (F fstV).Pair (F lastV) :=
  (summablePath_two_iff F).mp h

end two

section three

variable {X : Fin (3+1) → DSeq C}
    (F : ∀ i : Fin 3, Mat (X (src i)) (X (tgt i)))

theorem chain_three : chain F = (F fstV).comp ((F (tgt fstV)).comp (F lastV)) := by
  rw [chain_cons, chain_two]

theorem summablePath_three_iff :
    SummablePath F ↔ (F fstV).Triple (F (tgt fstV)) (F lastV) := by
  apply forall_congr' fun y => forall_congr' fun x => ?_
  rw [← (MPath.three X x y).summable_iff]
  simp only [Function.comp_def, pathTerm_three]

variable {F}

theorem SummablePath.triple (h : SummablePath F) :
    (F fstV).Triple (F (tgt fstV)) (F lastV) :=
  (summablePath_three_iff F).mp h

end three

end Mat

namespace MatSystem

variable [Category.{v} C] [Preadditive C] [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {O : Type*} {S : MatSystem C O} [S.Law]
    {X : Fin (n+1) → S.Cat}
    (f : ∀ i : Fin n, X (src i) ⟶ X (tgt i))

@[simp] theorem mat_chain :
    (BSD.chain f).mat =
      Mat.chain (X := fun i => (X i).seq) (fun i => (f i).mat) := by
  induction n with
  | zero => rw [BSD.chain_nil, mat_id, Mat.chain_nil]
  | succ n ih => rw [BSD.chain_cons, mat_comp, ih, Mat.chain_cons (X:=fun i => (X i).seq)]

end MatSystem

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
