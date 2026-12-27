module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Wire.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Milnor

/-!
# Precision tests

On a tower Y, recover its test graph (up to isomorphism) from measurements,
using any model on each finite prefix of precisions. Thus, for P the termwise
limit of Y (surjective transitions), recover the test presheaf using Milnor.
This yields `FitsReport` for P in the lattice case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests

namespace Wire
open BSDSpec.Laurent.Layers.Unwire BSD.Common
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex Function Quizzes Opposite

universe u
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R] {d : ℕ}

abbrev Level (d : ℕ) := (Fin (d+1))ᵒᵖ

def asNat (d : ℕ) : Level d ⥤ ℕᵒᵖ := (show Fin (d+1) ⥤ ℕ from
  { obj := Fin.val, map := fun e => homOfLE (leOfHom e) }).op


def rows {K : Type} [SmallCategory K] : K ⥤ J ⥤ (J × K) :=
  (Functor.curry.obj (𝟭 _)).flip

def part (d : ℕ) : (J × Level d) ⥤ (J × ℕᵒᵖ) := (𝟭 _).prod (asNat d)

/-! Restricting a quiz to the precisions needed by its variables.

All expressions use precision transitions only from high to low.
-/

namespace Prefix

abbrev up (v : Sites J R (Level d)) : Sites J R ℕᵒᵖ := (v.1, (asNat d).obj v.2)

def cut (T : Tracer J R ℕᵒᵖ) (d : ℕ) : Tracer J R (Level d) where
  obj v := T.obj (up v)
  arr p := T.arr (p.1, (asNat d).map p.2)

lemma cut_base (Y : Chain (J × ℕᵒᵖ) R) (d : ℕ) :
    cut (base rows Y) d = base rows (part d ⋙ Y) := by
  rfl


variable (q : Checks J R ℕᵒᵖ) {v w : Sites J R ℕᵒᵖ}

def depth : ℕ := ⨆ i : q.I, (q.x i).2.unop

abbrev short (v : Sites J R ℕᵒᵖ) := v.2.unop ≤ depth q

lemma short_var (i : q.I) : short q (q.x i) :=
  le_ciSup (f := fun i => (q.x i).2.unop) (Set.finite_range _).bddAbove i

lemma short_expr (a : Expr (Dots J R ℕᵒᵖ) q.x v) : short q v := by
  induction a with
  | var i => exact short_var q i
  | sub _ _ h _ => exact h
  | arr p _ h => exact le_trans (leOfHom p.2.unop) h

def spot (h : short q v) : Sites J R (Level (depth q)) :=
  (v.1, op ⟨_,Nat.lt_succ_of_le h⟩)

def move (p : Dots J R ℕᵒᵖ v w) (h : short q v) (k : short q w) :
    Dots J R _ (spot q h) (spot q k) :=
  (p.1, (homOfLE (leOfHom p.2.unop)).op)

abbrev vars (i : q.I) := spot q (short_var q i)

def restrictExpr {v : Sites J R ℕᵒᵖ} (a : Expr (Dots J R ℕᵒᵖ) q.x v) :
    Expr (Dots J R (Level (depth q))) (vars q) (spot q (short_expr q a)) :=
  match a with
  | .var i => .var i
  | .sub x y => .sub (restrictExpr x) (restrictExpr y)
  | .arr p x => .arr (move q p _ _) (restrictExpr x)

def ask : Checks J R (Level (depth q)) where
  I := q.I
  J := q.J
  finI := inferInstance
  finJ := inferInstance
  x := vars q
  eqn i := ⟨_, restrictExpr q (q.eqn i).2⟩

lemma read_restrict (T : Tracer J R ℕᵒᵖ) (t : ∀ i, T.obj (q.x i))
    (a : Expr (Dots J R ℕᵒᵖ) q.x v) :
    (restrictExpr q a).read (cut T _) t = a.read T t := by
  induction a with
  | var => rw [restrictExpr, Expr.read, Expr.read]
  | sub x y hx hy => rw [restrictExpr, Expr.read, Expr.read, hx, hy]
  | arr p x hx => rw [restrictExpr, Expr.read, Expr.read, hx]; rfl

lemma count (T : Tracer J R ℕᵒᵖ) :
    q.count T = (ask q).count (cut T (depth q)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun x => forall_congr' fun j => ?_))
  rw [← read_restrict q]; rfl


end Prefix
open Prefix (ask depth)

/-- Measurements on the available models, one precision window at a time. -/
def scanTower {D : Type*} [Category* D] [Abelian D]
    (size : D → ℕ) (model : ∀ d, Net (J × Level d) R D)
    (q : Checks J R ℕᵒᵖ) : ℕ :=
  scan rows size (model (depth q)) (ask q)

lemma scanTower_passes {D : Type*} [Category* D] [Abelian D]
    (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {size : D → ℕ} (meter : Meter W size)
    {model : ∀ d, Net (J × Level d) R D} {Y : Chain (J × ℕᵒᵖ) R} (fin : FinCoh Y)
    (hx : ∀ d, Xi (record W (part d ⋙ Y)) (model d)) :
    Passes (scanTower size model) (base rows Y) := by
  refine ⟨base_fin rows fin, fun q => ?_⟩
  rw [Prefix.count, Prefix.cut_base]
  exact (scan_passes rows W meter (U := part _ ⋙ Y) (fun _ i => fin _ i) (hx _)).2 (ask q)

abbrev down (n : ℕ) : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op

/-! The test presheaf of an integral object by inverse limit. -/

variable {P Q : Chain J R} (A : Test J R)


def coord (P : Chain J R) (n : ℤ) :
    (small A P).X n ≃ (∀ s : A.cells.Slots, T P (s.i+n) s.a) :=
  Equiv.ofBijective _ (coords_bijective (coords A (rawNet P) n))

lemma coord_smap (f : P ⟶ Q) (n) (x : (small A P).X n) (s : A.cells.Slots) :
    coord A Q n ((smap A f).f n x) s =
    (f.app s.a).f (s.i+n) (coord A P n x s) :=
  ConcreteCategory.congr_hom (postTerm_proj (rawArrow f) n s) x

lemma smap_surj (f : P ⟶ Q) (hf : ∀ a i, Surjective ((f.app a).f i)) (n) :
    Surjective ((smap A f).f n) := by
  intro y
  choose w hw using fun s : A.cells.Slots => hf _ _ (coord A Q n y s)
  obtain ⟨x,rfl⟩ := (coord A P n).surjective w
  exact ⟨x, (coord A Q n).injective (funext fun s => (coord_smap ..).trans (hw s))⟩

lemma small_fin (fin : FinCoh P) (n) : Finite ((small A P).homology n) :=
  have := A.cells.finite_maps fin n
  Finite.of_injective _ (decode A P n).injective


lemma encode_post (f : P ⟶ Q) (x : H A.obj P) :
    (decode A Q 0).symm (post f x) =
    homologyMap (smap A f) 0 ((decode A P 0).symm x) := by
  apply (decode A Q 0).injective
  rw [AddEquiv.apply_symm_apply, decode_post, AddEquiv.apply_symm_apply]

lemma h_limit {X : ℕ → Chain J R} (t : ∀ n, X (n+1) ⟶ X n) (q : ∀ n, P ⟶ X n)
    (lim : ∀ a i, IsTowerLimit (fun n => ((t n).app a).f i) (fun n => ((q n).app a).f i))
    (surj : ∀ n a i, Surjective (((t n).app a).f i))
    (fin : ∀ n, FinCoh (X n)) :
    IsTowerLimit (fun n => post (t n) (P := A.obj)) (fun n => post (q n)) := by
  have fin' (n) := small_fin A (fin n) (0-1)
  refine (tower_homology (fun n => smap A (t n)) (fun n => smap A (q n))
    (fun i => ?_) (fun n => smap_surj A _ (surj n)) 0).of_equiv (s := fun n => post (t n) (P := A.obj))
      (g := fun n => post (q n) (P := A.obj))
      (decode A P 0).symm.toEquiv (fun n => (decode A (X n) 0).symm.toEquiv)
      (fun n => encode_post A (q n)) (fun n => encode_post A (t n))
  exact (IsTowerLimit.pi (fun s : A.cells.Slots => lim s.a (s.i+i))).of_equiv
    (s := fun n => (smap A (t n)).f i) (g := fun n => (smap A (q n)).f i)
    (coord A P i) (fun n => coord A (X n) i)
    (fun n x => funext (coord_smap A (q n) i x)) (fun n x => funext (coord_smap A (t n) i x))


variable {Y : Chain (J × ℕᵒᵖ) R}

/-- The arithmetic tower description: termwise limit with surjective transitions. -/
structure Tower (P : Chain J R) (Y : Chain (J × ℕᵒᵖ) R) where
  fin : FinCoh Y
  q (i : ℕᵒᵖ) : P ⟶ (row rows Y).obj i
  lim (a : J) (k : ℤ) :
    IsTowerLimit (fun n => (((row rows Y).map (down n)).app a).f k)
      (fun n => ((q (op n)).app a).f k)
  surj (n : ℕ) (a : J) (k : ℤ) :
    Surjective ((((row rows Y).map (down n)).app a).f k)

namespace Tower

variable (t : Tower P Y)

lemma comm {i j : ℕᵒᵖ} (e : i ⟶ j) : t.q i ≫ (row rows Y).map e = t.q j := by
  cases i with | op i =>
  cases j with | op j =>
  have h : j ≤ i := leOfHom e.unop
  induction i, h using Nat.le_induction with
  | base =>
    have : e = 𝟙 _ := Subsingleton.elim ..
    rw [this, CategoryTheory.Functor.map_id, Category.comp_id]
  | succ i h ih =>
    have step : t.q (op (i+1)) ≫ (row rows Y).map (down i) = t.q (op i) := by
      ext a k x
      exact (t.lim a k).comm i x
    rw [show e = down i ≫ (homOfLE h).op from Subsingleton.elim ..,
      CategoryTheory.Functor.map_comp, ← Category.assoc, step, ih]


lemma hl :
    IsTowerLimit (fun n => post ((row rows Y).map (down n)) (P := A.obj))
      (fun n => post (t.q (op n))) :=
  h_limit A _ _ t.lim t.surj (fun _ _ k => t.fin _ k)

def point (v : Sites J R ℕᵒᵖ) (x : H v.1.obj P) :=
  (read rows Y v).symm (post (t.q v.2) x)

lemma read_point (v : Sites J R ℕᵒᵖ) (x : H v.1.obj P) :
    read rows Y v (t.point v x) = post (t.q v.2) x :=
  AddEquiv.apply_symm_apply ..

def project : Projection P (base rows Y) where
  pt := t.point
  compat {v w} p x := by
    apply (read rows Y w).injective
    rw [read_natural, read_point, read_point, pre_post]
    obtain ⟨f,hf⟩ := exists_cl (pre p.1 x)
    rw [← hf, post_cl, post_cl, post_cl, Category.assoc, t.comm]
  unique A _ _ h := (t.hl A).ext fun n => by
    rw [← t.read_point (A, op n), ← t.read_point (A, op n), h]
  onto A x h := by
    obtain ⟨y,hy⟩ := (t.hl A).exists_lift (fun n => read rows Y _ (x (op n))) (by
      intro n
      have z := congrArg (read rows Y (A,op n)) (h _ _ (down n))
      rw [read_natural] at z
      simpa only [pre_id] using z)
    exact ⟨y, fun i => (read rows Y _).injective (by rw [read_point]; exact hy _)⟩

end Tower



/-- Integral prescription, with correctness. Use any model per prefix to take
the readings. Then take any candidate fitting that report. This works because
the true object fits and thus recovery applies. -/
theorem tower_fits {D : Type*} [Category* D] [Abelian D]
    (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {size : D → ℕ} (meter : Meter W size) {model : ∀ d, Net (J × Level d) R D}
    (t : Tower P Y) {r : Regime R} (hp : Modest r P)
    (hx : ∀ d, Xi (record W (part d ⋙ Y)) (model d)) :
    FitsReport r (scanTower size model) P :=
  ⟨hp, _, scanTower_passes W meter t.fin hx, ⟨t.project⟩⟩

end Wire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests
