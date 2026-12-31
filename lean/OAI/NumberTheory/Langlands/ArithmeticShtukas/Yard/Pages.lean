module

public import OAI.NumberTheory.Langlands.LatticeModifications.Book.Valid.Grade
public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket

/-!
# Preparing a jacket

Variant of `../../LatticeModifications/Book/Valid/Grade` allowing the graded algebra to be
a previously given one: any grading displaying the pages of a book.
In particular we can decide on a graded algebra globally, before
moving to any station.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open LatticeModifications
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]

public structure Pages (R : Graded N (α → ℤ)) (b : Book N α) (F : Finset α) : Prop where
  focused (g) : ¬ IsDeg F g → IsZeroA (R.v g)
  grade_obj {A} : A ⊆ F → R.v (deg A) = b.v A
  grade_unit : ArrowEq R.unit.hom b.unit
  grade_mul {A B C} (p : CatWords A B C) : C ⊆ F → ArrowEq (R.mul p.add) (b.mul A B C)

namespace Pages

variable {F : Finset α} {b b' : Book N α}
variable {R S : Graded N (α → ℤ)}
variable (h : Pages R b F) (k : Pages S b' F)

public theorem of_valid (v : b.Valid F) : Pages (b.grade F) b F :=
  ⟨(Book.grade_spec v).1, v.grade_obj, v.grade_unit, v.grade_mul⟩

include h in
public theorem moveAlong {P : Ac.{0}} [Tensor P] (G : TFun N P) :
    Pages (R.moveAlong G) (b.map G) F where
  focused g x := G.map_isZero (h.focused g x)
  grade_obj s := congrArg G (h.grade_obj s)
  grade_unit := ArrowEq.seq .rfl (h.grade_unit.map G.toAF)
  grade_mul p s := (Book.arrow_mul G
      (h.grade_obj (p.left.trans s)) (h.grade_obj (p.right.trans s))).seq
      ((h.grade_mul p s).map G.toAF)

variable (f : (A : Finset α) → Mor (b.v A) (b'.v A))

public def gradeArrow (g) : Mor (R.v g) (S.v g) :=
  open Classical in
  if r : IsDeg F g then
    let z := r.choose_spec
    castArrow ((h.grade_obj z.1).symm.trans (congrArg _ z.2))
      ((k.grade_obj z.1).symm.trans (congrArg _ z.2))
      (f r.choose)
  else 0

public theorem gradeArrow_deg {A} (ha : A ⊆ F) :
    ArrowEq (h.gradeArrow k f (deg A)) (f A) := by
  have r : IsDeg F (deg A) := ⟨_,ha,rfl⟩
  rw [gradeArrow, dite_eq_left r]
  refine (castArrow_arrowEq ..).trans ?_
  have t {B} (e : B = A) : ArrowEq (f B) (f A) := by cases e; exact .rfl
  exact t (deg_injective r.choose_spec.2)

public theorem gradeArrow_zero :
    ArrowEq (h.gradeArrow k f 0) (f ∅) := by
  rw [← deg_empty]
  exact h.gradeArrow_deg k f (Finset.empty_subset _)

omit [Tensor N] in
private theorem uniq {X Y : N} (hx : IsZeroA X) (a b : Mor X Y) : a = b :=
  (hx.eq_from a).trans (hx.eq_from b).symm

@[expose] public def gradeHom
    (unit : b.unit ≫ₐ f ∅ = b'.unit)
    (mul : ∀ {A B C}, CatWords A B C → C ⊆ F →
      b.mul A B C ≫ₐ f C = f A ⊗ₐ f B ≫ₐ b'.mul A B C) :
    R.Hom S where
  app := h.gradeArrow k f
  unit :=
    ((h.grade_unit.seq (h.gradeArrow_zero ..)).trans ((ArrowEq.ofEq unit).trans k.grade_unit.symm)).eq
  mul {x y z} e := by
    by_cases hx : IsDeg F x
    case neg => exact uniq ((tRight _).map_isZero (h.focused x hx)) _ _
    by_cases hy : IsDeg F y
    case neg => exact uniq ((tLeft _).map_isZero (h.focused y hy)) _ _
    by_cases hz : IsDeg F z
    case neg =>
      have z0 := k.focused z hz
      exact (z0.eq_to _).trans (z0.eq_to _).symm

    obtain ⟨A,ha,rfl⟩ := hx
    obtain ⟨B,hb,rfl⟩ := hy
    obtain ⟨C,hc,rfl⟩ := hz
    have p := deg_cat e
    have L := (h.grade_mul p hc).seq (h.gradeArrow_deg k f hc)
    have R := ((h.gradeArrow_deg k f ha).tensor (h.gradeArrow_deg k f hb)).seq
      (k.grade_mul p hc)
    exact (L.trans ((ArrowEq.ofEq (mul p hc)).trans R.symm)).eq

public theorem gradeArrow_retract (r : (A : Finset α) → Mor (b'.v A) (b.v A))
    (e : ∀ A, A ⊆ F → f A ≫ₐ r A = aid _) (x) :
    h.gradeArrow k f x ≫ₐ k.gradeArrow h r x = aid _ := by
  by_cases hx : IsDeg F x
  case neg => exact uniq (h.focused x hx) _ _
  obtain ⟨A,ha,rfl⟩ := hx
  have I {X Y : N} (p : X = Y) : ArrowEq (aid X) (aid Y) := by cases p; exact .rfl
  exact (((h.gradeArrow_deg k f ha).seq (k.gradeArrow_deg h r ha)).trans
    ((ArrowEq.ofEq (e A ha)).trans (I (h.grade_obj ha).symm))).eq

end Pages

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

/-!
# Putting on the jacket

Make a jacket using column-book lemmas.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open LatticeModifications Dust Supply
open scoped Ac

public structure Palettes : Prop where
  cols {K : Ac.{0}} [Tensor K] {m : Mill K Badge} {T : Tray} :
    T.Names → m.Valid T.badges → (m.columnBook T).Valid T.kit.tokens
  split {K N : Ac.{0}} [Tensor K] [Tensor N] {m : Mill K Badge} {F : TFun K N}
      {g : Chart m F} {T : Tray} :
    T.Names → g.Valid T.badges → ∀ A ⊆ T.kit.tokens, (g.col (T.cell A)).Split
  sends {K N : Ac.{0}} [Tensor K] [Tensor N] {m : Mill K Badge} {F : TFun K N}
      {g : Chart m F} {T : Tray} :
    T.Names → g.Valid T.badges →
      Book.IsHom T.kit.tokens ((m.columnBook T).map F) (g.mill.columnBook T)
        (fun A => (g.col (T.cell A)).down)

public theorem Palettes.don (p : Palettes) : JacketKit where
  cols := p.cols
  garbed {K _ E S x a T} e n m v := by
    subst T
    have col := p.cols n v.signed.toValid
    have gear := Pages.of_valid (Tray.weaveBook_valid_of_col n v.signed col)
    have mid := Pages.of_valid col
    have amb := (Pages.of_valid (p.cols n m)).moveAlong x.wire
    have inc := Tray.inc_isHom n v.signed
    have quo := p.sends n v

    let colSlice := fun A => (x.chart a).col (a.tray.cell A)
    let down := fun A => (colSlice A).down
    let up := fun A => (colSlice A).up
    let f := fun A => (x.weave a).inc (a.tray.cell A)
    let r := fun A => (x.weave a).retract (a.tray.cell A)
    exact ⟨{
      π := amb.gradeHom mid down quo.unit quo.mul
      i := gear.gradeHom mid f inc.unit inc.mul
      σ := mid.gradeArrow amb up
      ρ := mid.gradeArrow gear r
      σπ := mid.gradeArrow_retract amb up down (p.split n v)
      iρ := gear.gradeArrow_retract mid f r (fun _ h => v.signed.split (n.fits h))
      π_deg := amb.gradeArrow_deg mid down
      σ_deg := mid.gradeArrow_deg amb up
      i_deg := gear.gradeArrow_deg mid f
      ρ_deg := mid.gradeArrow_deg gear r }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
