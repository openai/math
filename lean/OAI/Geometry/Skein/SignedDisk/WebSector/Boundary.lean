import OAI.Geometry.Skein.SignedDisk.Sectors
import OAI.Geometry.Skein.TangleMovie.Equivariant

/-!
A web carries boundary degrees and color constraints that are compatible with stacking and
juxtaposition.
-/

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie
open scoped Classical

def boundaryList (a : OrientedBoundary) : BoundaryList :=
  List.ofFn (fun i => SignedPoint.single (a.directions i))

abbrev Sector.port (F : Sector) (a b : OrientedBoundary) := F.cell (boundaryList a) (boundaryList b)

structure MatrixModel (F : Sectors) {a b : OrientedBoundary}
    (val : Word a b → F.formal.port a b) where
  matrix : ∀ x y, (F.formal.port a b).homComplex (val x) (val y) →ₗ[ℂ] Equivariant.WordMaps x y
  chart : ∀ x y h q, Set.BijOn (matrix x y)
    (((F.formal.port a b).homComplex (val x) (val y)).G ⟨h,q⟩) {f | Equivariant.HasDegree h q f}
  diff : ∀ x y h q, let C := (F.formal.port a b).homComplex (val x) (val y)
    ∀ f ∈ C.G ⟨h, q⟩, matrix x y (C.d f) = Equivariant.diff h (matrix x y f)
  mul : ∀ x y z f g, matrix x z (((F.formal.port a b).underlying.compPair _ (val y) _).e g f)
    = matrix y z g * matrix x y f
  one : ∀ x, matrix x x ((F.formal.port a b).underlying.id _) = 1

  /-- Specialize by quotient *before* taking cohomology. -/
  ker_reduce : ∀ x y h q f, f ∈ ((F.formal.port a b).homComplex (val x) (val y)).G ⟨h, q⟩ →
    ((F.reduce ..).map (val x) (val y) f = 0 ↔ Equivariant.HasDegree h (q-4) (matrix x y f))
  surj : ∀ x y, Function.Surjective ((F.reduce ..).map (val x) (val y))

  positiveEntry : ∀ x y, (F.formal.port a b).cohomology (val x) (val y) →ₗ[ℂ] ℂ
  positiveEntry_cl : ∀ x y f hf, positiveEntry x y (((F.formal.port a b).homComplex _ _).cl f hf)
    = matrix x y f (Equivariant.positiveState y) (Equivariant.positiveState x)

/-- Cochain-level change of objects. -/
structure ChainIso (S : Morita.BundledCategory) (x y : S) where
  val : S.homComplex x y
  inv : S.homComplex y x
  gr : val ∈ (S.homComplex _ _).G 0
  grInv : inv ∈ (S.homComplex _ _).G 0
  closed : (S.homComplex _ _).d val = 0
  closedInv : (S.homComplex _ _).d inv = 0
  cancel : (S.underlying.compPair ..).e val inv = S.underlying.id _
  cancelInv : (S.underlying.compPair ..).e inv val = S.underlying.id _

def change {S : Morita.BundledCategory} {x y x' y'} (u : ChainIso S x x') (v : ChainIso S y y')
    (f : S.homComplex x y) : S.homComplex x' y' :=
  (S.underlying.compPair ..).e v.val ((S.underlying.compPair ..).e f u.inv)

structure WordModel (F : Sectors) where
  cube : ∀ {a b}, Word a b → F.formal.port a b
  read : ∀ {a b}, MatrixModel F (@cube a b)
  nil : ∀ a, ChainIso (F.formal.port a a)
    (F.formal.through (boundaryList a)) (cube (.nil a))
  cat : ∀ {a b c} (x : Word a b) (y : Word b c),
    ChainIso (F.formal.port a c)
      ((F.formal.stack (boundaryList a) (boundaryList b) (boundaryList c)).obj (cube x, cube y))
      (cube (x.cat y))
  paste : ∀ {a b c} (x u : Word a b) (y v : Word b c) h q f g,
    g ∈ ((F.formal.port b c).homComplex (cube y) (cube v)).G ⟨h, q⟩ →
    read.matrix _ _ (change (cat x y) (cat u v)
      ((F.formal.stack ..).map _ _ ((product _ _).e f g))) =
    Equivariant.gradedTensor h (read.matrix x u f) (read.matrix y v g)

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)

@[ext] structure BoundaryDegree where
  size : ℕ
  charge : ℤ
  parity : (size : ℤ)%2 = charge%2

instance : Add BoundaryDegree where
  add a b :=
    ⟨a.size+b.size, a.charge+b.charge, by have := a.parity; have := b.parity; omega⟩

instance : Zero BoundaryDegree where
  zero := ⟨0, 0, by simp⟩

instance : AddCommMonoid BoundaryDegree where
  nsmul := nsmulRec
  zero_add a := BoundaryDegree.ext (zero_add _) (zero_add _)
  add_zero a := BoundaryDegree.ext (add_zero _) (add_zero _)
  add_assoc a b c := BoundaryDegree.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm a b := BoundaryDegree.ext (add_comm _ _) (add_comm _ _)

theorem charge_add (r s : BoundaryList) :
    charge (r++s) = charge r + charge s := by simp [charge]

theorem size_add (r s : BoundaryList) :
    size (r++s) = size r + size s := by simp [size]

def boundaryDegree (r : BoundaryList) : BoundaryDegree :=
  ⟨size r, charge r, by
    induction r with
    | nil => rfl
    | cons z zs ih =>
      cases z with
      | single b | double b =>
        cases b <;>
          simp [List.filter_cons, size, SignedPoint.isSingle, charge, SignedPoint.charge] at * <;>
          omega⟩

theorem boundaryDegree_add (r s : BoundaryList) :
    boundaryDegree (r++s) = boundaryDegree r + boundaryDegree s :=
  BoundaryDegree.ext (size_add ..) (charge_add ..)

theorem size_row (A : OrientedBoundary) : size (boundaryList A) = A.n := by
  unfold size
  rw [List.filter_eq_self.mpr (by simp [boundaryList, SignedPoint.isSingle])]
  simp [boundaryList]

def degreeOfBoundary (A : OrientedBoundary) : BoundaryDegree :=
  ⟨A.n, charge (boundaryList A), by
    have := (boundaryDegree (boundaryList A)).parity
    change (size (boundaryList A) : ℤ)%2 = _ at this
    rw [size_row] at this
    exact this⟩

theorem boundaryDegree_row (A : OrientedBoundary) :
    boundaryDegree (boundaryList A) = degreeOfBoundary A :=
  BoundaryDegree.ext (size_row A) rfl

inductive IndexType
| empty
| boundary (n : ℕ)
| sum (a b : IndexType)

def IndexType.carrier : IndexType → Type
| .empty => Empty
| .boundary n => (Lee.Diagram.boundary n).Points
| .sum a b => a.carrier ⊕ b.carrier

instance IndexType.finite (c : IndexType) : Fintype c.carrier :=
  match c with
  | .empty => inferInstanceAs (Fintype Empty)
  | .boundary n => inferInstanceAs (Fintype (Lee.Diagram.boundary n).Points)
  | .sum a b =>
    letI := IndexType.finite a
    letI := IndexType.finite b
    inferInstanceAs (Fintype (a.carrier ⊕ b.carrier))

@[ext] structure PhaseProfile where
  atHeight : ℤ → ℂˣ
  zero : atHeight 0 = 1

instance : One PhaseProfile := ⟨⟨1, rfl⟩⟩

instance : Mul PhaseProfile where
  mul x y := ⟨fun h => x.atHeight h * y.atHeight h, by simp [x.zero, y.zero]⟩

def PhaseProfile.shiftBy (t : PhaseProfile) (k : ℤ) : PhaseProfile :=
  ⟨fun h => t.atHeight (k+h) / t.atHeight k, by simp⟩

abbrev BoundaryEnds (a b : BoundaryDegree) := (boundary a.size).incoming ⊕ (boundary b.size).outgoing

structure BareWeb (a b : BoundaryDegree) where
  indexType : IndexType
  pairing : BoundaryEnds a b ⊕ indexType.carrier ≃ BoundaryEnds b a ⊕ indexType.carrier

variable {a b c : BoundaryDegree}

abbrev BareWeb.diagram (x : BareWeb a b) : Diagram.Resolution a.size b.size :=
  ⟨x.indexType.carrier, x.pairing⟩

structure Web (a b : BoundaryDegree) extends BareWeb a b where
  balanced : a.charge = b.charge
  planar : PreservesProduct toBareWeb.diagram
  phaseProfile : PhaseProfile := 1

def Web.stack (x : Web a b) (y : Web b c) : Web a c where
  indexType := .sum (.boundary b.size) (.sum x.indexType y.indexType)
  pairing := (Boundary.compose x.diagram y.diagram).strands
  balanced := x.balanced.trans y.balanced
  planar := BoundaryWord.preservesProduct_comp x.planar y.planar
  phaseProfile := x.phaseProfile * y.phaseProfile

def through (a : BoundaryDegree) : Web a a where
  indexType := .empty
  pairing := (Diagram.identityResolution a.size).strands
  balanced := rfl
  planar := BoundaryWord.preservesProduct_id _

end

end OAI.Geometry.Skein.SignedDisk.WebSector

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

section

/-! Foot colours of states, and the alternating word test on them. -/

variable {m n : ℕ} {X Y : Type}

def boundaryList (p : (boundary n).Points → X) := List.ofFn (p ∘ (endpointEquiv n).symm)

theorem boundaryColors_inj :
    Function.Injective (WebSector.boundaryList (n := n) (X := X)) := fun _ _ h =>
  (endpointEquiv n).symm.surjective.injective_comp_right (List.ofFn_injective h)

theorem boundaryColors_surj (xs : List X) (len : xs.length = n) :
    ∃ p : (boundary n).Points → X, WebSector.boundaryList p = xs := by
  subst n
  exact ⟨xs.get ∘ endpointEquiv _, by simp [WebSector.boundaryList, Function.comp_assoc]⟩

section
variable {M : Diagram.Resolution m n}

def leftBoundary (s : M.Coloring X) := WebSector.boundaryList (Boundary.sourceColors s)

def rightBoundary (s : M.Coloring X) := WebSector.boundaryList (Boundary.targetColors s)

theorem leftBoundary_length (s : M.Coloring X) : (leftBoundary s).length = m := List.length_ofFn

theorem rightBoundary_length (s : M.Coloring X) : (rightBoundary s).length = n := List.length_ofFn

theorem leftBoundary_colorMap (s : M.Coloring X) (f : X → Y) :
    leftBoundary (s.recolor f) = (leftBoundary s).map f := by
  unfold leftBoundary WebSector.boundaryList
  rw [List.map_ofFn]
  apply congrArg _
  ext i
  simp only [Function.comp_apply]
  cases (endpointEquiv m).symm i <;> rfl

theorem rightBoundary_colorMap (s : M.Coloring X) (f : X → Y) :
    rightBoundary (s.recolor f) = (rightBoundary s).map f := by
  unfold rightBoundary WebSector.boundaryList
  rw [List.map_ofFn]
  apply congrArg _
  ext i
  simp only [Function.comp_apply]
  cases (endpointEquiv n).symm i <;> rfl

theorem aligned_iff {N : Diagram.Resolution m n} (s : M.Coloring X) (t : N.Coloring X) :
    SameEnds s t ↔ leftBoundary s = leftBoundary t ∧ rightBoundary s = rightBoundary t := by
  simp only [leftBoundary, rightBoundary, boundaryColors_inj.eq_iff]
  exact sameEnds_iff ..

end

section
variable {G : Type} [Group G]

def alternatingProd : Bool → List G → G
| _, [] => 1
| b, x :: xs => (if b then x else x⁻¹) * alternatingProd (!b) xs

theorem alternatingProd_ofFn (f : Fin n → G) (b : Bool) :
    alternatingProd b (List.ofFn f) = (List.ofFn (fun i =>
      if checkerboard i = b then f i else (f i)⁻¹)).prod := by
  induction n generalizing b with
  | zero => simp [alternatingProd]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (n := n) (f := fun i =>
      if checkerboard i = b then f i else (f i)⁻¹), alternatingProd, ih, List.prod_cons]
    congr 1
    · cases b <;> simp [checkerboard]
    congr 2
    funext i
    have : checkerboard i = (!b) ↔ checkerboard i.succ = b := by
      cases b <;> simp [checkerboard] <;> omega
    simp only [this]

theorem alternatingProd_shift (b : Bool) (xs : List G) :
    alternatingProd b (xs.map (·⁻¹)) = alternatingProd (!b) xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, alternatingProd, alternatingProd, ih]
    cases b <;> simp

theorem alternatingProd_append (xs ys : List G) (b : Bool) :
    alternatingProd b (xs++ys) =
      alternatingProd b xs * alternatingProd (if xs.length % 2 = 0 then b else !b) ys := by
  induction xs generalizing b with
  | nil => simp [alternatingProd]
  | cons x xs ih =>
    rw [List.cons_append, alternatingProd, ih, alternatingProd, mul_assoc, List.length_cons]
    congr 3
    split_ifs <;> first | rfl | omega | simp

end

theorem preserves_iff (M : Diagram.Resolution m n) :
    PreservesProduct M ↔ ∀ s : M.Coloring SymmetricGroupThree, alternatingProd true
      (leftBoundary s) = alternatingProd true (rightBoundary s) := by
  simp only [leftBoundary, rightBoundary, WebSector.boundaryList, alternatingProd_ofFn]
  rfl

def PreservesAlternation (G : Type) [Group G] (w e : List X) : Prop :=
  ∀ f : X → G, alternatingProd true (w.map f) = alternatingProd true (e.map f)

section
variable {G : Type} [Group G] {w e : List X}

theorem PreservesAlternation.any (h : PreservesAlternation G w e) (b : Bool) (f : X → G) :
    alternatingProd b (w.map f) = alternatingProd b (e.map f) := by
  cases b
  · change alternatingProd (!true) _ = alternatingProd (!true) _
    rw [← alternatingProd_shift, ← alternatingProd_shift, List.map_map, List.map_map]
    exact h _
  · exact h f

theorem PreservesAlternation.map (h : PreservesAlternation G w e) (f : X → Y) :
    PreservesAlternation G (w.map f) (e.map f) := by
  intro g
  rw [List.map_map, List.map_map]
  exact h _

theorem PreservesAlternation.append {w' e' : List X} (h : PreservesAlternation G w e)
    (k : PreservesAlternation G w' e')
    (parity : w.length % 2 = e.length % 2) :
    PreservesAlternation G (w++w') (e++e') := by
  intro f
  rw [List.map_append, List.map_append, alternatingProd_append, alternatingProd_append, h f,
    List.length_map, List.length_map, parity, k.any]

end

theorem preservesAlternation_planar {M : Diagram.Resolution m n} (h : PreservesProduct M)
    (s : M.Coloring X) :
    PreservesAlternation SymmetricGroupThree (leftBoundary s) (rightBoundary s) := by
  intro f
  rw [← leftBoundary_colorMap, ← rightBoundary_colorMap]
  exact (preserves_iff _).mp h _

abbrev SignedCount := Multiplicative ℤ

private theorem alternatingProd_tally (p : (boundary n).Points → X) (f : X → SignedCount) :
    (alternatingProd true ((WebSector.boundaryList p).map f)).toAdd =
      (∑ i, (f (p (.inl i))).toAdd) - ∑ i, (f (p (.inr i))).toAdd := by
  unfold WebSector.boundaryList
  rw [List.map_ofFn, alternatingProd_ofFn, List.prod_ofFn, ← (endpointEquiv n).prod_comp,
      Fintype.prod_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have pos (i) : checkerboard (endpointEquiv n (.inl i)) = true := i.2
  have neg (i) : ¬ checkerboard (endpointEquiv n (.inr i)) = true := i.2
  simp [pos, neg, sub_eq_add_neg]

def weightSum (f : X → ℤ) (xs : List X) := (xs.map f).sum

theorem weightSum_append (f : X → ℤ) (xs ys : List X) :
    weightSum f (xs++ys) = weightSum f xs + weightSum f ys := by simp [weightSum]

theorem weightSum_boundaryColors (p : (boundary n).Points → X) (f : X → ℤ) :
    weightSum f (WebSector.boundaryList p) = (∑ i, f (p (.inl i))) + ∑ i, f (p (.inr i)) := by
  unfold WebSector.boundaryList weightSum
  rw [List.map_ofFn, List.sum_ofFn, ← (endpointEquiv n).sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

abbrev incomingColors (w : (boundary m).Points → X) (e : (boundary n).Points → X) :=
  Sum.elim (w ∘ Sum.inl) (e ∘ Sum.inr)

theorem tally_iff (w : (boundary m).Points → X) (e : (boundary n).Points → X) :
    PreservesAlternation SignedCount (WebSector.boundaryList w) (WebSector.boundaryList e) ↔
      ∀ f : X → ℤ, ∑ i, f (incomingColors w e i) = ∑ i, f (incomingColors e w i) := by
  simp only [Fintype.sum_sum_type, incomingColors, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  constructor
  · intro h f
    have := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd ∘ f))
    rw [alternatingProd_tally, alternatingProd_tally] at this
    simp only [Function.comp_apply, toAdd_ofAdd] at this
    omega
  intro h f
  apply Multiplicative.toAdd.injective
  rw [alternatingProd_tally, alternatingProd_tally]
  have := h (Multiplicative.toAdd ∘ f)
  simp only [Function.comp_apply] at this
  omega

theorem incomingColorsL {M : Diagram.Resolution m n} (s : M.Coloring X) :
    incomingColors (Boundary.sourceColors s) (Boundary.targetColors s) = s.L := by ext (_|_) <;> rfl

theorem incomingColorsR {M : Diagram.Resolution m n} (s : M.Coloring X) :
    incomingColors (Boundary.targetColors s) (Boundary.sourceColors s) = s.R := by ext (_|_) <;> rfl

theorem preservesAlternation_tally {M : Diagram.Resolution m n} (s : M.Coloring X) :
    PreservesAlternation SignedCount (leftBoundary s) (rightBoundary s) := by
  apply (tally_iff ..).mpr
  obtain ⟨_, _, p, ⟨w⟩⟩ := Components.exists_components M
  intro f
  rw [incomingColorsL, incomingColorsR, w.right_eq]
  exact (p.symm.sum_comp (f ∘ s.L)).symm

theorem tally_sum (w : (boundary m).Points → X) (e : (boundary n).Points → X)
    (h : PreservesAlternation SignedCount (WebSector.boundaryList w) (WebSector.boundaryList e))
      (f : X → ℤ) :
    weightSum f (WebSector.boundaryList w) + weightSum f (WebSector.boundaryList e) = 2 * ∑ i,
      f (incomingColors w e i) := by
  rw [weightSum_boundaryColors, weightSum_boundaryColors]
  have := (tally_iff w e).mp h f
  simp only [Fintype.sum_sum_type, incomingColors, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply] at *
  omega

theorem balancedCount {M : Diagram.Resolution m n} (s : M.Coloring X) (f : X → ℤ) :
    weightSum f (leftBoundary s) + weightSum f (rightBoundary s) = 2 * ∑ i, f (s.L i) := by
  rw [← incomingColorsL]
  exact tally_sum _ _ (preservesAlternation_tally s) _

end

section

variable {A B X Y Z : Type}

def UniversalColoring {M : Matching A B} (s : M.Coloring X) : Prop :=
  ∀ (Y : Type), Function.Bijective (fun f : X → Y => s.recolor f)

theorem UniversalColoring.planar {m n : ℕ} {M : Diagram.Resolution m n} {s : M.Coloring X}
    (p : UniversalColoring s) (t : PreservesAlternation SymmetricGroupThree (leftBoundary s)
        (rightBoundary s)) : PreservesProduct M := by
  apply (preserves_iff _).mpr
  intro u
  obtain ⟨f, rfl⟩ := (p _).2 u
  rw [leftBoundary_colorMap, rightBoundary_colorMap]
  exact t f

theorem UniversalColoring.inj {M : Matching A B} {s : M.Coloring X} (p : UniversalColoring s) :
    Function.Injective s.L := by
  intro i j h
  obtain ⟨_, _, _, ⟨w⟩⟩ := Components.exists_components M
  obtain ⟨f, hf⟩ := (p A).2 (w.coloringEquiv _ (id, fun _ => i))
  have hL : f ∘ s.L = id := (congrArg Coloring.L hf).trans (w.left_extend ..)
  exact (show Function.LeftInverse f s.L from congrFun hL).injective h

section
variable {M : Matching A B}

theorem universalColoring_ofEquiv {p : A ≃ B} {C : Type} (w : Components M p C) (e : A ⊕ C ≃ X) :
    UniversalColoring (w.coloringEquiv X (e ∘ Sum.inl, e ∘ Sum.inr)) := by
  intro Y
  simp only [w.natural]
  constructor
  · intro f g h
    have ⟨l, r⟩ := Prod.mk.inj ((w.coloringEquiv Y).injective h)
    apply e.surjective.injective_comp_right
    ext (i|i)
    · exact congrFun l i
    · exact congrFun r i
  intro s
  obtain ⟨⟨f, g⟩, rfl⟩ := (w.coloringEquiv Y).surjective s
  refine ⟨Sum.elim f g ∘ e.symm, congrArg _ (Prod.ext ?_ ?_)⟩ <;>
    funext i <;> simp

end

theorem exists_universalColoring [Finite A] (M : Matching A B) :
    ∃ (X : Type) (_ : Fintype X) (s : M.Coloring X), UniversalColoring s := by
  obtain ⟨V, _, _, ⟨w⟩⟩ := Components.exists_components M
  exact ⟨_, Fintype.ofFinite (A ⊕ V), _, universalColoring_ofEquiv w (.refl _)⟩

theorem extend_indexType [Fintype X] (f : A → X) (h : Function.Injective f) :
    ∃ (c : IndexType) (e : A ⊕ c.carrier ≃ X), e ∘ Sum.inl = f :=
  let e := Fintype.equivFin ↥(Set.range f)ᶜ
  ⟨.boundary _, (Equiv.sumCongr (.ofInjective f h) ((endpointEquiv _).trans e.symm)).trans
    (Equiv.Set.sumCompl _), rfl⟩

section
variable [Fintype A] [Fintype X]

theorem sum_le_preservesAlternation (f : A → X) :
    Function.Injective f ↔ ∀ g : X → ℤ, (∀ x, 0 ≤ g x) →
      ∑ i, g (f i) ≤ ∑ x, g x := by
  constructor
  · intro hf g hg
    obtain ⟨_, e, rfl⟩ := extend_indexType f hf
    rw [← e.sum_comp g, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hg _)
  intro t i j h
  by_contra hij
  let g : X → ℤ := fun x => if x = f j then 1 else 0
  have hg (x) : 0 ≤ g x := by dsimp [g]; split <;> simp
  have h1 : ∑ x, g x = 1 := by simp [g]
  have h2 : ∑ k ∈ ({i, j} : Finset A), g (f k) = 2 := by
    rw [Finset.sum_pair hij]; norm_num [g, h]
  have h3 : (2 : ℤ) ≤ 1 := by
    rw [← h1, ← h2]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hg _)) (t g hg)
  contradiction

private theorem route [Fintype B] (f : A → X) (g : B → X) (hf : Function.Injective f)
    (t : ∀ p : X → ℤ, ∑ i, p (f i) = ∑ i, p (g i)) :
    ∃ e : B ≃ A, g = f ∘ e := by
  have hg : Function.Injective g := by
    rw [sum_le_preservesAlternation] at *
    simpa only [t] using hf
  have : ∀ i, ∃ j, f j = g i := by
    intro i
    by_contra! h
    have := t (fun x => if x = g i then 1 else 0)
    simp [h, hg.eq_iff] at this
  choose u hu using this
  have card := t (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Int.natCast_inj] at card
  refine ⟨.ofBijective u (Fintype.bijective_iff_injective_and_card u |>.mpr ⟨?_, card.symm⟩),
    (funext hu).symm⟩
  intro i j h
  apply hg
  rw [← hu, ← hu, h]

end

/-- Precisely the restrictions on feet lists of an initial colouring. -/
structure BoundaryConstraint [Fintype X] (w e : List X) : Prop where
  tally : PreservesAlternation SignedCount w e
  twice : ∀ p : X → ℤ, (∀ x, 0 ≤ p x) →
    weightSum p w + weightSum p e ≤ 2 * ∑ x, p x

variable [Fintype X]

theorem UniversalColoring.boundaryConstraint {m n : ℕ} {M : Diagram.Resolution m n}
    {s : M.Coloring X}
    (h : UniversalColoring s) : BoundaryConstraint (leftBoundary s) (rightBoundary s) where
  tally := preservesAlternation_tally s
  twice p hp := by
    rw [balancedCount]
    exact Int.mul_le_mul_of_nonneg_left ((sum_le_preservesAlternation _).mp h.inj p hp) (by decide)

theorem BoundaryConstraint.bareWeb {a b : BoundaryDegree} {w e : List X}
    (h : BoundaryConstraint w e)
    (l : w.length = a.size) (r : e.length = b.size) :
    ∃ (z : BareWeb a b) (s : z.diagram.Coloring X), UniversalColoring s ∧ leftBoundary s = w ∧
      rightBoundary s = e := by
  obtain ⟨w, rfl⟩ := boundaryColors_surj w l
  obtain ⟨e, rfl⟩ := boundaryColors_surj e r
  have hf : Function.Injective (incomingColors w e) := by
    rw [sum_le_preservesAlternation]
    intro p hp
    have := h.twice p hp
    rw [tally_sum w e h.tally] at this
    omega
  obtain ⟨q, hq⟩ := route (incomingColors w e) (incomingColors e w) hf ((tally_iff w e).mp h.tally)
  obtain ⟨c, v, hv⟩ := extend_indexType (incomingColors w e) hf
  let z : BareWeb a b := ⟨c, (throughWithLoops (V := c.carrier) q.symm).strands⟩
  let table : Components z.diagram q.symm c.carrier := Components.throughComponents _ _
  let s := table.coloringEquiv X (v ∘ Sum.inl, v ∘ Sum.inr)
  have sl : s.L = incomingColors w e := (table.left_extend ..).trans hv
  have sr : s.R = incomingColors e w := by
    rw [table.right_eq, sl, hq]
    rfl
  refine ⟨z, s, universalColoring_ofEquiv table v, ?_, ?_⟩

  · unfold leftBoundary Boundary.sourceColors
    rw [sl, sr]
    exact congrArg WebSector.boundaryList (funext (by rintro (_|_) <;> rfl))
  · unfold rightBoundary Boundary.targetColors
    rw [sl, sr]
    exact congrArg WebSector.boundaryList (funext (by rintro (_|_) <;> rfl))

theorem BoundaryConstraint.web {a b : BoundaryDegree} {w e : List X} (h : BoundaryConstraint w e)
    (planar : PreservesAlternation SymmetricGroupThree w e) (l : w.length = a.size)
      (r : e.length = b.size)
    (ok : a.charge = b.charge) (t : PhaseProfile) :
    ∃ (z : Web a b) (s : z.diagram.Coloring X), UniversalColoring s ∧ leftBoundary s = w ∧
      rightBoundary s = e ∧
      z.phaseProfile = t := by
  obtain ⟨z, s, p, rfl, rfl⟩ := h.bareWeb l r
  exact ⟨⟨z, ok, p.planar planar, t⟩, s, p, rfl, rfl, rfl⟩

theorem BoundaryConstraint.side [Fintype Y] {w e : List X} {w' e' : List Y}
    (h : BoundaryConstraint w e) (g : BoundaryConstraint w' e') (parity : w.length % 2 =
        e.length % 2) :
    BoundaryConstraint (w.map Sum.inl ++ w'.map Sum.inr) (e.map Sum.inl ++ e'.map Sum.inr) where
  tally := (h.tally.map _).append (g.tally.map _) (by simpa)
  twice p hp := by
    have := h.twice (p ∘ Sum.inl) (fun _ => hp _)
    have := g.twice (p ∘ Sum.inr) (fun _ => hp _)
    rw [weightSum_append, weightSum_append, Fintype.sum_sum_type]
    simp only [weightSum, List.map_map, Function.comp_apply] at *
    omega

end

variable {a b c d e f : BoundaryDegree} {X Y : Type}

abbrev Web.Coloring (x : Web a b) (X : Type) := x.diagram.Coloring X

abbrev Web.BinaryColoring (x : Web a b) := x.Coloring Bool

abbrev Web.Matrix (x y : Web a b) := x.diagram.StateMatrix y.diagram

private structure Juxtaposition (x : Web a b) (y : Web c d) (e f : BoundaryDegree) where
  combined : Web e f
  phaseProfile : combined.phaseProfile = x.phaseProfile * y.phaseProfile.shiftBy a.charge
  split {X : Type} : combined.Coloring X ≃ x.Coloring X × y.Coloring X
  natural {X Y : Type} (s : combined.Coloring X) (g : X → Y) :
    split (s.recolor g) = ((split s).1.recolor g, (split s).2.recolor g)
  edges {X : Type} (s : combined.Coloring X) :
    leftBoundary s = leftBoundary (split s).1 ++ leftBoundary (split s).2 ∧
    rightBoundary s = rightBoundary (split s).1 ++ rightBoundary (split s).2

private theorem juxtaposition_exists (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d) :
    Nonempty (Juxtaposition x y e f) := by
  obtain ⟨X, _, u, hu⟩ := exists_universalColoring x.diagram
  obtain ⟨Y, _, v, hv⟩ := exists_universalColoring y.diagram
  have parity : (leftBoundary u).length % 2 = (rightBoundary u).length % 2 := by
    rw [leftBoundary_length, rightBoundary_length]
    have := a.parity
    have := b.parity
    have := x.balanced
    omega

  have ok : e.charge = f.charge := l ▸ r ▸ congrArg₂ (·+·) x.balanced y.balanced
  obtain ⟨z, w, hw, L, R, t⟩ := (hu.boundaryConstraint.side hv.boundaryConstraint parity).web
    (((preservesAlternation_planar x.planar u).map _).append ((preservesAlternation_planar y.planar v).map _) (by simpa))
    (by rw [l]; simp [leftBoundary_length]; rfl)
    (by rw [r]; simp [rightBoundary_length]; rfl)
    ok (x.phaseProfile * y.phaseProfile.shiftBy a.charge)
  let cut {V} : z.Coloring V ≃ x.Coloring V × y.Coloring V :=
    (Equiv.ofBijective _ (hw V)).symm.trans <| (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr (Equiv.ofBijective _ (hu V)) (Equiv.ofBijective _ (hv V))
  have cut_ink {V} (g : X ⊕ Y → V) :
      cut (w.recolor g) = (u.recolor (g ∘ Sum.inl), v.recolor (g ∘ Sum.inr)) :=
    congrArg (fun g => (u.recolor (g ∘ Sum.inl), v.recolor (g ∘ Sum.inr))) ((Equiv.ofBijective _ (hw V)).symm_apply_apply g)
  refine ⟨⟨z, t, cut, ?_, ?_⟩⟩
  · intro U V s g
    obtain ⟨p, rfl⟩ := (hw _).2 s
    rw [cut_ink]
    exact cut_ink (g ∘ p)
  · intro U s
    obtain ⟨p, rfl⟩ := (hw _).2 s
    simp [cut_ink, leftBoundary_colorMap, rightBoundary_colorMap, L, R]

private def juxtaposition (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d) :=
  (juxtaposition_exists x y l r).some

def Web.side (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d) :=
  (juxtaposition x y l r).combined

theorem phaseProfile_side (x : Web a b) (y : Web c d) (l : e = a+c) (r : f = b+d) :
    (x.side y l r).phaseProfile = x.phaseProfile * y.phaseProfile.shiftBy a.charge :=
  (juxtaposition x y l r).phaseProfile

variable {x x' : Web a b} {y y' : Web c d} {l : e = a+c} {r : f = b+d}

def sideOut : (x.side y l r).Coloring X ≃ x.Coloring X × y.Coloring X :=
  (juxtaposition x y l r).split

def lo (s : (x.side y l r).Coloring X) := (sideOut s).1

def hi (s : (x.side y l r).Coloring X) := (sideOut s).2

theorem leftBoundary_side (s : (x.side y l r).Coloring X) :
    leftBoundary s = leftBoundary (lo s) ++ leftBoundary (hi s) :=
  ((juxtaposition x y l r).edges s).1

theorem rightBoundary_side (s : (x.side y l r).Coloring X) :
    rightBoundary s = rightBoundary (lo s) ++ rightBoundary (hi s) :=
  ((juxtaposition x y l r).edges s).2

theorem lo_colorMap (s : (x.side y l r).Coloring X) (g : X → Y) :
    lo (s.recolor g) = (lo s).recolor g := congrArg Prod.fst ((juxtaposition x y l r).natural s g)

theorem hi_colorMap (s : (x.side y l r).Coloring X) (g : X → Y) :
    hi (s.recolor g) = (hi s).recolor g := congrArg Prod.snd ((juxtaposition x y l r).natural s g)

theorem side_ext {s t : (x.side y l r).Coloring X} (w : lo s = lo t) (z : hi s = hi t) : s = t :=
  sideOut.injective (Prod.ext w z)

section
variable (l r)

def pairColors (u : x.Coloring X) (v : y.Coloring X) : (x.side y l r).Coloring X :=
  sideOut.symm (u, v)

theorem lo_pairColors (u : x.Coloring X) (v : y.Coloring X) : lo (pairColors l r u v) = u :=
  congrArg Prod.fst (sideOut.apply_symm_apply _)

theorem hi_pairColors (u : x.Coloring X) (v : y.Coloring X) : hi (pairColors l r u v) = v :=
  congrArg Prod.snd (sideOut.apply_symm_apply _)

end

theorem aligned_side (s : (x.side y l r).Coloring X) (t : (x'.side y' l r).Coloring X) :
    SameEnds s t ↔ SameEnds (lo s) (lo t) ∧ SameEnds (hi s) (hi t) := by
  simp only [WebSector.aligned_iff, leftBoundary_side, rightBoundary_side]
  constructor
  · rintro ⟨w, z⟩
    have ⟨w₁, w₂⟩ := List.append_inj w (by simp [leftBoundary_length])
    have ⟨z₁, z₂⟩ := List.append_inj z (by simp [rightBoundary_length])
    exact ⟨⟨w₁, z₁⟩, w₂, z₂⟩
  · rintro ⟨⟨w, z⟩, u, v⟩
    rw [w, u, z, v]
    exact ⟨rfl, rfl⟩

theorem side_tally (s : (x.side y l r).Coloring X) (p : X → ℤ) :
    ∑ i, p (s.L i) = (∑ i, p ((lo s).L i)) + ∑ i, p ((hi s).L i) := by
  have h := balancedCount s p
  rw [leftBoundary_side, rightBoundary_side, weightSum_append, weightSum_append] at h
  have := balancedCount (lo s) p
  have := balancedCount (hi s) p
  omega

end

end OAI.Geometry.Skein.SignedDisk.WebSector
