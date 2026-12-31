module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.BranchGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.API
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Branch.Extra

/-!
# Proof of stationary interchange from the tree theorem

See `BranchGoal` for scope and overview.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Branch

open CategoryTheory LatticeModifications.Tree

/-!
## A diamond of quotient maps

Notation for the axes and grid, and the local properties we will check on
it: UP in degree zero (`Spans`) and symmetry, again in degree zero, between
corresponding **axes** (`Switches`). Both at a single test.
-/

section

variable {M : Type}

section

variable {C : Type} [Category.{0} C] {S T S' T' : C ⥤ C}
  (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T')) (X : C)

variable (S') in
/-- Horizontal row: contact at the inner position. -/
def row (m : M) : S'.obj (S.obj X) ⟶ S'.obj (T.obj X) :=
  S'.map ((β m).app X)

variable (S) in
/-- Vertical row: contact at the outer position. -/
def col (m : M) : S'.obj (S.obj X) ⟶ T'.obj (S.obj X) :=
  (γ m).app (S.obj X)

/-- Whole grid: use the old contact and attach the vertical row. -/
def grid (p : M × M) : S'.obj (S.obj X) ⟶ T'.obj (T.obj X) :=
  col S γ X p.2 ≫ T'.map ((β p.1).app X)

lemma grid_col (m n : M) :
    grid β γ X (m, n) = col S γ X n ≫ T'.map ((β m).app X) := rfl

lemma grid_row (m n : M) :
    grid β γ X (m, n) = row S' β X m ≫ (γ n).app (T.obj X) :=
  ((γ n).naturality _).symm

variable {X} {Y : C} (f : X ⟶ Y)

lemma row_natural (m) :
    row S' β X m ≫ S'.map (T.map f) = S'.map (S.map f) ≫ row S' β Y m := by
  unfold row
  rw [← S'.map_comp, ← S'.map_comp, (β m).naturality]

lemma col_natural (n) :
    col S γ X n ≫ T'.map (S.map f) = S'.map (S.map f) ≫ col S γ Y n :=
  ((γ n).naturality _).symm

lemma grid_natural (m n) :
    grid β γ X (m, n) ≫ T'.map (T.map f) = S'.map (S.map f) ≫ grid β γ Y (m, n) := by
  rw [grid_col, grid_col, Category.assoc, ← T'.map_comp, ← (β m).naturality,
    T'.map_comp, ← Category.assoc, col_natural, Category.assoc]

end

variable {V : Ac.{0}} (N : Node ((↑) : ℚ → ℝ) V)
  {S T S' T' : N.Act ⥤ N.Act} (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T'))

structure Spans [Abel V] [Measured V] (X : N.Act) (r : ℚ) : Prop where
  goodRow : N.Good (row S' β X) r
  goodCol : N.Good (col S γ X) r
  goodGrid : N.Good (grid β γ X) r
  glues : Glues (N.row (row S' β X) r) (N.row (col S γ X) r) (N.row (grid β γ X) r)

structure Switches (X : N.Act)
    (b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)) (r : ℚ) : Prop where
  toRow : Factors (N.row (col S γ X) r) (N.row (fun m => b.hom ≫ row S γ X m) r)
  toCol : Factors (N.row (row S γ X) r) (N.row (fun m => b.inv ≫ col S γ X m) r)

open scoped Ac in
lemma map_comp {A B C : N.Act} (r) (f : A ⟶ B) (g : B ⟶ C) :
    N.map r (f ≫ g) = N.map r f ≫ₐ N.map r g := by
  unfold Node.map Node.val
  rw [Functor.map_comp]
  exact N.H.map_seq _ _

end

/-!
## Diamond UP via the tree theorem

With masks (m, n), view m as the old contact and n as the newly
attached edge. The source for the new edge on input Y, at width r, evaluates
S'Y. We arrange for this evaluation to be literally among the tests of the old
slot by installing an extra test. Then the tree step applies with passive
identity; the old row at the extra test is exactly the horizontal row, and
the new edge gives the vertical row.
-/

section

open scoped Ac

variable {V : Ac.{0}} (N : Node ((↑) : ℚ → ℝ) V)
  {S T S' T' : N.Act ⥤ N.Act} {M : Type} (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T'))

def edge (r : ℚ) : Edge (extra N (S' ⋙ N.Γ r) r) N T' r M where
  s := none
  F := AF.id _
  beta A m := N.map r ((γ m).app A)

variable [Abel V] [Measured V] [lc : LengthComplete V]
  {Seed : ℝ → N.Act → Prop} {d : ℕ} {r : ℚ}

variable {n : ℕ}
  (api : API) (hr : 0 ≤ r) (hb : N.Basis Seed d)
  (hs : TriCat.Exact S') (ht : TriCat.Exact T')
  (pos : ∀ a A, Seed a A → 0 < a → N.Good (fun m => (γ m).app A) r)
  (pr : Edge.Prices N N T' r 0) (sp : Split n (S' ⋙ N.Γ r) (N.Γ r))

include lc api hr hb hs ht pos pr sp

lemma sound : (edge N γ r).Sound (-1) := by
  obtain ⟨_, box⟩ := hb.boxes
  refine api.edge (c := 0) (basis_extra sp (hs.comp (box.exact r)) hb) ?_ (by norm_num)
  refine ⟨show (0 : ℝ) ≤ r by exact_mod_cast hr, ht.comp (box.exact r),
    ⟨pr.lower, pr.upper⟩, hb.zeroth, Passive.id, ?_, ?_⟩
  · intro A B f m
    change N.map r (S'.map f) ≫ₐ N.map r ((γ m).app B) =
      N.map r ((γ m).app A) ≫ₐ N.map r (T'.map f)
    erw [← map_comp, ← map_comp, (γ m).naturality]
  · intro a A hA ha
    have g := pos a A hA (by simpa using ha)
    exact ⟨g.target, g.generates⟩

lemma spans {X : N.Act}
    (reg : N.Regular (fun m => (β m).app X) (-1)) :
    Spans N β γ X r := by
  have snd := sound N γ api hr hb hs ht pos pr sp
  -- Old row, including its new test
  have old := regular_extra sp reg
  have horizontal := old none (show (-1 : ℝ) < r by
    have : (0 : ℝ) ≤ r := by exact_mod_cast hr
    linarith)
  have lift : (edge N γ r).Lift (A := S.obj X) (IsoA.refl _) (col S γ X) :=
    ⟨horizontal.source, fun _ => (Mor.aid_seq _).symm⟩
  have main := snd.step old lift
  refine ⟨⟨horizontal.source, horizontal.target, horizontal.generates⟩,
    ?_, main.good, ?_⟩
  · -- For the vertical axis alone, take identity as the old row.
    have startReg : (extra N (S' ⋙ N.Γ r) r).Regular (start (S.obj X)) (-1) :=
      fun t h => (api.start (old t h).source).1
    have g := (snd.step startReg lift).good
    refine ⟨g.source, g.target, fun C f f' h => g.generates (fun p => ?_)⟩
    unfold Node.row attach start
    erw [T'.map_id (S.obj X), Category.comp_id]
    exact h p.2
  · have g : Glues (fun m => aid _ ≫ₐ N.row (row S' β X) r m) (N.row (col S γ X) r)
        (N.row (grid β γ X) r) := main.glues
    simpa only [Mor.aid_seq] using g

end

/-!
## Symmetry on the axes

Combine the given compatibilities with each splitting component. This only
concerns each axis separately, not the grid.
-/

section

open Preadditive

variable {M : Type} {n : ℕ}

section

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive D]
  {S S' T' : C ⥤ C} {γ : M → (S' ⟶ T')} {E : C ⥤ D}
  {sp : Split n (S ⋙ E) E} {X : C} {b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)}

lemma toRow (h : Travels γ sp X b) :
    ∃ f, ∀ m, E.map (col S γ X m) ≫ f = E.map (b.hom ≫ row S γ X m) := by
  choose g hg using h.up
  refine ⟨∑ k, g k ≫ (sp.down k).app (T'.obj X), fun m => ?_⟩
  rw [comp_sum]
  calc
    _ = E.map (b.hom ≫ row S γ X m) ≫
        ∑ k, (sp.up k).app (T'.obj X) ≫ (sp.down k).app (T'.obj X) := by
      rw [comp_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      erw [← Category.assoc, col, hg, ← (sp.up k).naturality ((γ m).app X),
        E.map_comp, Category.assoc, Category.assoc, Category.assoc]
      rfl
    _ = _ := by erw [sp.total, Category.comp_id]

lemma toCol (h : Travels γ sp X b) :
    ∃ f, ∀ m, E.map (row S γ X m) ≫ f = E.map (b.inv ≫ col S γ X m) := by
  choose g hg using h.down
  refine ⟨∑ k, (sp.up k).app (T'.obj X) ≫ g k, fun m => ?_⟩
  rw [comp_sum]
  calc
    _ = (∑ k, (sp.up k).app (S'.obj X) ≫ (sp.down k).app (S'.obj X)) ≫
        E.map (b.inv ≫ col S γ X m) := by
      rw [sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (S ⋙ E).map ((γ m).app X) ≫ _ = _
      erw [← Category.assoc, (sp.up k).naturality ((γ m).app X), Category.assoc,
        hg, E.map_comp, Category.assoc]
      rfl
    _ = _ := by erw [sp.total, Category.id_comp]

end

variable {V : Ac.{0}} {N : Node ((↑) : ℚ → ℝ) V}
  {S S' T' : N.Act ⥤ N.Act} {γ : M → (S' ⟶ T')} {r : ℚ}

/-- Send a factorization to degree zero. -/
lemma factors {A B C : N.Act} {v : M → (A ⟶ B)} {w : M → (A ⟶ C)}
    (h : ∃ f, ∀ m, (N.Γ r).map (v m) ≫ f = (N.Γ r).map (w m)) :
    Factors (N.row v r) (N.row w r) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨N.H.map (N.Coef.packMor f), fun m => ?_⟩
  unfold Node.row Node.map Node.val
  rw [← hf]
  exact N.H.map_seq _ _

lemma switches {sp : Split n (S ⋙ N.Γ r) (N.Γ r)} {X : N.Act}
    {b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)}
    (h : Travels γ sp X b) : Switches N γ X b r :=
  ⟨factors (toRow h), factors (toCol h)⟩

end

/-!
## Active symmetry

Suppose the diamond has the universal property and axis symmetry
on a high range of tests.
* Promote generation and the UP to the active category (against
  bright objects), using one-grid.
* Lift the axis symmetry and use the UP to compare the two orders.
* Read off the crossed square and naturality on generators.
-/

section

variable {V : Ac.{0}} {N : Node ((↑) : ℚ → ℝ) V} {L : ℚ}
  {S T S' T' : N.Act ⥤ N.Act} {M : Type} {β : M → (S ⟶ T)} {γ : M → (S' ⟶ T')} {X : N.Act}

def GoodHigh (N : Node ((↑) : ℚ → ℝ) V) (L : ℚ) {A B : N.Act}
    (v : M → (A ⟶ B)) : Prop :=
  ∀ r, L - 1 ≤ r → N.Good v r

namespace GoodHigh

variable {A B C : N.Act} {v : M → (A ⟶ B)}

lemma source (h : GoodHigh N L v) : Bright L N A :=
  fun r hr => (h r hr).source

lemma target (h : GoodHigh N L v) : Bright L N B :=
  fun r hr => (h r hr).target

/-- Active generation against bright objects. -/
lemma ext (h : GoodHigh N L v) (hp : Polar L N) (hc : Bright L N C) {f g : B ⟶ C}
    (e : ∀ m, v m ≫ f = v m ≫ g) : f = g := by
  refine hp.faithful h.target hc f g (fun r hr => (h r (by linarith)).generates (fun m => ?_))
  simpa only [Node.row, ← map_comp] using congrArg (N.map r) (e m)

lemma factor (h : GoodHigh N L v) (hp : Polar L N) (hc : Bright L N C)
    (w : M → (A ⟶ C))
    (e : ∀ r, L - 1 ≤ r → Factors (N.row v r) (N.row w r)) :
    ∃ f, ∀ m, v m ≫ f = w m :=
  hp.grid h.source h.target hc v w (fun r hr => h r (by linarith))
    (fun r hr => e r (by linarith))

lemma iso {A' B' : N.Act} {v' : M → (A' ⟶ B')} (h : GoodHigh N L v) (h' : GoodHigh N L v')
    (hp : Polar L N) (b : A ≅ A') (s : M ≃ M)
    (fwd : ∃ f, ∀ m, v m ≫ f = b.hom ≫ v' (s m))
    (bwd : ∃ g, ∀ m, v' m ≫ g = b.inv ≫ v (s.symm m)) :
    ∃ i : B ≅ B', ∀ m, v m ≫ i.hom = b.hom ≫ v' (s m) := by
  obtain ⟨f, hf⟩ := fwd
  obtain ⟨g, hg⟩ := bwd
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · refine h.ext hp h.target fun m => ?_
    rw [← Category.assoc, hf, Category.assoc, hg, b.hom_inv_id_assoc, s.symm_apply_apply,
      Category.comp_id]
  · refine h'.ext hp h'.target fun m => ?_
    rw [← Category.assoc, hg, Category.assoc, hf, b.inv_hom_id_assoc, s.apply_symm_apply,
      Category.comp_id]

end GoodHigh

lemma factors_map {A B C : N.Act} {v : M → (A ⟶ B)} {w : M → (A ⟶ C)}
    (r : ℚ) (e : ∃ f, ∀ m, v m ≫ f = w m) :
    Factors (N.row v r) (N.row w r) := by
  obtain ⟨f, hf⟩ := e
  exact ⟨N.map r f, fun m => by rw [Node.row, Node.row, ← hf, map_comp]⟩

/-- Interchange for both the half-contact and the full contact,
simultaneously for all masks. -/
structure Swap (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T')) (X : N.Act)
    (b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)) where
  left : T'.obj (S.obj X) ≅ S.obj (T'.obj X)
  right : T'.obj (T.obj X) ≅ T.obj (T'.obj X)
  axis (m : M) : col S γ X m ≫ left.hom = b.hom ≫ row S γ X m
  all (m n : M) : grid β γ X (m, n) ≫ right.hom = b.hom ≫ grid γ β X (n, m)

variable [Abel V] [Measured V]

def High (N : Node ((↑) : ℚ → ℝ) V) (L : ℚ)
    {S T S' T' : N.Act ⥤ N.Act} (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T')) (X : N.Act) : Prop :=
  ∀ r, L - 1 ≤ r → Spans N β γ X r

namespace High

variable (h : High N L β γ X)
include h

lemma rows : GoodHigh N L (row S' β X) :=
  fun r hr => (h r hr).goodRow

lemma cols : GoodHigh N L (col S γ X) :=
  fun r hr => (h r hr).goodCol

lemma whole : GoodHigh N L (grid β γ X) :=
  fun r hr => (h r hr).goodGrid

/-- Active UP with bright target. -/
lemma glue [LengthComplete V] (hp : Polar L N) {C : N.Act} (hc : Bright L N C)
    (v : M × M → (S'.obj (S.obj X) ⟶ C))
    (hrow : ∀ n, ∃ f, ∀ m, row S' β X m ≫ f = v (m, n))
    (hcol : ∀ m, ∃ f, ∀ n, col S γ X n ≫ f = v (m, n)) :
    ∃ f, ∀ p, grid β γ X p ≫ f = v p := by
  refine h.whole.factor hp hc v fun r hr => ?_
  refine ((h r hr).glues _ Passive.id _).mpr ⟨fun n => ?_, fun m => ?_⟩
  · exact factors_map (w := fun m => v (m, n)) r (hrow n)
  · exact factors_map (w := fun n => v (m, n)) r (hcol m)

variable (h' : High N L γ β X) (hp : Polar L N)
  {b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)}
  (s : ∀ r, L - 1 ≤ r → Switches N γ X b r)
  (t : ∀ r, L - 1 ≤ r → Switches N β X b.symm r)

include h' hp s

lemma toRow :
    ∃ f, ∀ m, col S γ X m ≫ f = b.hom ≫ row S γ X m :=
  h.cols.factor hp h'.rows.target _ (fun r hr => (s r hr).toRow)

lemma toCol :
    ∃ g, ∀ m, row S γ X m ≫ g = b.inv ≫ col S γ X m :=
  h'.rows.factor hp h.cols.target _ (fun r hr => (s r hr).toCol)

variable [LengthComplete V]
include t

lemma send :
    ∃ d, ∀ p, grid β γ X p ≫ d = b.hom ≫ grid γ β X p.swap := by
  obtain ⟨f, hf⟩ := h.toRow h' hp s
  obtain ⟨g, hg⟩ := h'.toCol h hp t
  refine h.glue hp h'.whole.target _ (fun n => ?_) (fun m => ?_)
  · refine ⟨g ≫ T.map ((γ n).app X), fun m => ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Prod.swap_prod_mk, grid_col]
    rfl
  · refine ⟨f ≫ (β m).app (T'.obj X), fun n => ?_⟩
    rw [← Category.assoc, hf, Category.assoc, Prod.swap_prod_mk, grid_row]

lemma swap : Nonempty (Swap β γ X b) := by
  obtain ⟨i, hi⟩ := h.cols.iso h'.rows hp b (Equiv.refl _)
    (h.toRow h' hp s) (h.toCol h' hp s)
  obtain ⟨j, hj⟩ := h.whole.iso h'.whole hp b (Equiv.prodComm _ _)
    (h.send h' hp s t) (h'.send h hp t s)
  exact ⟨⟨i, j, hi, fun m n => hj (m, n)⟩⟩

end High

namespace Swap

variable {Y : N.Act} {b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)}
  {c : S'.obj (S.obj Y) ≅ S.obj (S'.obj Y)}

def cross (s : Swap β γ X b) (hp : Polar L N) (h : High N L β γ X)
    (h' : High N L γ β X) (m : M) :
    Adder S T (β m) T' X where
  left := s.left
  right := s.right
  square := by
    refine h.cols.ext hp h'.whole.target fun n => ?_
    rw [← Category.assoc, ← grid_col, s.all, grid_row,
      ← Category.assoc, ← s.axis, Category.assoc]

lemma motion (s : Swap β γ X b) (t : Swap β γ Y c) (hp : Polar L N)
    (h : High N L β γ X) (h' : High N L γ β X)
    (k : High N L β γ Y) (k' : High N L γ β Y)
    (q : M) (f : X ⟶ Y)
    (hf : S'.map (S.map f) ≫ c.hom = b.hom ≫ S.map (S'.map f)) :
    Adder.Motion f (s.cross hp h h' q) (t.cross hp k k' q) := by
  constructor
  · change _ ≫ t.left.hom = s.left.hom ≫ _
    refine h.cols.ext hp k'.rows.target fun m => ?_
    rw [← Category.assoc, col_natural, Category.assoc, t.axis, ← Category.assoc, hf,
      Category.assoc, ← row_natural, ← Category.assoc, ← s.axis, Category.assoc]
  · change _ ≫ t.right.hom = s.right.hom ≫ _
    apply h.whole.ext hp k'.whole.target
    rintro ⟨m, n⟩
    rw [← Category.assoc, grid_natural, Category.assoc, t.all, ← Category.assoc, hf,
      Category.assoc, ← grid_natural, ← Category.assoc, ← s.all, Category.assoc]

end Swap

variable {Seed : ℝ → N.Act → Prop} {d : ℕ}
  {I : Type} {bases : I → N.Act} {b : (i : I) → S'.obj (S.obj (bases i)) ≅ S.obj (S'.obj (bases i))}

lemma high [LengthComplete V] (api : API) (basis : N.Basis Seed d) (hL : 1 ≤ L)
    (p : BranchHyp N Seed β γ bases b L)
    (q : BranchHyp N Seed γ β bases (fun i => (b i).symm) L)
    (i : I) : High N L β γ (bases i) := by
  intro r hr
  obtain ⟨pos, pr, n, sp, _⟩ := q.high r hr
  exact spans N β γ api (by linarith) basis q.source q.target pos pr sp (p.regular i)

omit [Abel V] [Measured V] in
lemma switches_high (p : BranchHyp N Seed β γ bases b L)
    (i : I) (r : ℚ) (hr : L - 1 ≤ r) : Switches N γ (bases i) (b i) r := by
  obtain ⟨_, _, _, _, h⟩ := p.high r hr
  exact switches (h i)

end

public lemma flip (api : API) : BranchLaw := by
  constructor
  intro V _ _ _ N S T S' T' M I β γ X b Seed d L hL hp basis p q
  have a := high api basis hL p q
  have a' := high api basis hL q p
  let s (i) := ((a i).swap (a' i) hp (switches_high p i) (switches_high q i)).some
  constructor
  · exact fun m => ⟨fun i => (s i).cross hp (a i) (a' i) m,
      fun i j => (s i).motion (s j) hp (a i) (a' i) (a j) (a' j) m⟩
  · exact fun i => ⟨(a i).cols.target, (a' i).rows.target,
      (a i).whole.target, (a' i).whole.target⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Branch
