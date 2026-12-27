module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Diagram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MuteH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Diagonal filtrations on cell totals

Install a filtration on a cellular total coming from the cell
coefficient complexes. If the associated graded is horizontally
mute, we can compute symbols cell by cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat.Tail

variable {I : Type*} [Preorder I] [_root_.Finite I]
  {C : Type*} [Category* C] [Abelian C]
  (c : Cell I) {X : ChDiagram I C} (T : Tail X)

/-- The induced filtration on total. -/
def total : Tail (c.total X) :=
  T.map c.totalFunctor

lemma Finite.total {T : Tail X} (h : T.Finite) : (T.total c).Finite :=
  h.map c.totalFunctor

/-- Mute associated graded. -/
def Quiet : Prop := ∀ n, c.Mute (T.G n)

omit [_root_.Finite I] in
lemma diagonal_quiet (p : ℤ) (mono : Monotone c.deg) :
    (T.diagonal (fun i => c.deg i+p)
      (fun f => add_le_add_left (mono (leOfHom f)) _)).Quiet c := by
  intro n i j
  by_cases z : c.inc i j = 0
  · exact c.edge_zero _ z
  rw [c.edge_of_le _ (c.le z), diagonal_zero, smul_zero]
  have := c.step z; omega

namespace Quiet

variable {c T} (h : T.Quiet c)

def parts (n) :
    Parts (fun t : c.Term n => ((T.G n).obj t.i).homology t.q) ((T.total c).term n) :=
  (h n).hParts n

def π (n q i) (hi : n - c.deg i = q) :
    (T.total c).term n ⟶ ((T.G n).obj i).homology q :=
  (h.parts n).π ⟨i,q,hi⟩

def ι (n q i) (hi : n - c.deg i = q) :
    ((T.G n).obj i).homology q ⟶ (T.total c).term n :=
  (h.parts n).ι ⟨i,q,hi⟩

include h in
lemma pure (hf : T.Finite)
    (z : ∀ n q i, c.deg i + q ≠ n → IsZero (((T.G n).obj i).homology q)) :
    (T.total c).Pure :=
  ⟨hf.total c, fun i j e =>
    ((h i).hParts j).isZero_iff.mpr (fun t => z i t.q t.i (by have := t.ok; omega))⟩

end Quiet

/-- Cellwise symbol with separate filtration index n. -/
def Local {P : C} (n q i) (x : P ⟶ (X.obj i).X q)
    (a : P ⟶ ((T.G n).obj i).homology q) : Prop :=
  ∃ y, y ≫ ((T.inc n).app i).f q = x ∧ IsClass (y ≫ ((T.proj n).app i).f q) a

namespace Quiet

variable {c T} (h : T.Quiet c)

lemma symbol_iff {P : C} {n : ℤ}
    (x : P ⟶ (c.total X).X n) (a : P ⟶ (T.total c).term n) :
    (T.total c).Symbol x a ↔
      ∀ q i hi, T.Local n q i (x ≫ c.totalπ X n q i) (a ≫ h.π n q i hi) := by
  constructor
  · rintro ⟨y, rfl, hy⟩ q i hi
    let z : P ⟶ (c.total (T.F n)).X n := y
    refine ⟨z ≫ c.totalπ _ n q i, ?_, ?_⟩
    · change _ = (z ≫ (c.totalMap (T.inc n)).f n) ≫ _
      rw [assoc, assoc, Cell.totalMap_totalπ]
    · change IsClass (z ≫ (c.totalMap (T.proj n)).f n) a at hy
      rw [assoc, ← Cell.totalMap_totalπ, ← assoc]
      exact (h n).proj hy _ _ hi
  · intro ha
    unfold Local at ha
    choose y hy zy using ha
    refine ⟨c.totalLift _ n y, ?_, ?_⟩
    · refine c.totalπ_ext _ (fun q i hi => ?_)
      change (_ ≫ (c.totalMap (T.inc n)).f n) ≫ _ = _
      rw [assoc, Cell.totalMap_totalπ, Cell.totalLift_totalπ_assoc _ _ _ _ _ hi,
        hy]
    · change IsClass (_ ≫ (c.totalMap (T.proj n)).f n) a
      refine (h n).of_proj (fun q i hi => ?_)
      rw [assoc, Cell.totalMap_totalπ, Cell.totalLift_totalπ_assoc _ _ _ _ _ hi]
      exact zy q i hi

set_option backward.isDefEq.respectTransparency false in
lemma symbol_cell {P : C} {n q : ℤ} {i : I}
    (hi : n - c.deg i = q) {x : P ⟶ (X.obj i).X q} {a}
    (ha : T.Local n q i x a) :
    (T.total c).Symbol (x ≫ c.totalι X n q i) (a ≫ h.ι n q i hi) := by
  obtain ⟨y, rfl, hy⟩ := ha
  refine ⟨y ≫ c.totalι (T.F n) n q i, ?_, ?_⟩
  · change _ ≫ (c.totalMap _).f n = _
    rw [assoc, assoc, Cell.totalι_totalMap]
  · change IsClass (_ ≫ (c.totalMap _).f n) _
    rw [assoc, Cell.totalι_totalMap, ← assoc]
    exact (h n).incl hy _

end Quiet

/-- Checking symbols on summands of a domain. -/
lemma Symbol.of_parts {K : CochainComplex C ℤ} {U : Tail K} {n : ℤ}
    {J : Type*} {P : C} {R : J → C} (p : Parts R P)
    {x : P ⟶ K.X n} {a : P ⟶ U.term n}
    (h : ∀ i, U.Symbol (p.ι i ≫ x) (p.ι i ≫ a)) : U.Symbol x a := by
  unfold Symbol at h
  choose y hy zy using h
  refine ⟨p.desc y, p.ι_ext (fun i => by rw [p.ι_desc_assoc, hy]), ⟨?_⟩⟩
  refine p.ι_ext (fun i => ?_)
  rw [assoc, p.ι_desc_assoc, ← assoc, (zy i).eqn, assoc]

end BSD.SharedCat.Tail

end OAI.NumberTheory.BirchSwinnertonDyer
