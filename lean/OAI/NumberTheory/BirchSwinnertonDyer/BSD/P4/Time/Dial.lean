module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Tile
public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open CategoryTheory

structure Zone where
  val : Set ℝ
  tidy : Tidy val

namespace Zone

instance : SetLike Zone ℝ where
  coe := Zone.val
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl

@[ext] theorem ext {U V : Zone} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h

instance : Top Zone := ⟨⟨_, Tidy.univ⟩⟩
instance : Bot Zone := ⟨⟨_, Tidy.empty⟩⟩
instance : Compl Zone := ⟨fun U => ⟨_, U.tidy.compl⟩⟩
instance : Inter Zone := ⟨fun U V => ⟨_, U.tidy.inter V.tidy⟩⟩
instance : Union Zone := ⟨fun U V => ⟨_, U.tidy.union V.tidy⟩⟩

instance : Inhabited Zone := ⟨⊥⟩

variable (U V : Zone)

@[simp] theorem mem_top {x} : x ∈ (⊤ : Zone) := trivial
@[simp] theorem notMem_bot {x} : x ∉ (⊥ : Zone) := id
@[simp] theorem mem_compl {x} : x ∈ Uᶜ ↔ x ∉ U := Iff.rfl
@[simp] theorem mem_inter {x} : x ∈ U ∩ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
@[simp] theorem mem_union {x} : x ∈ U ∪ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

def interval (a b : ℝ) : Zone := ⟨_,tidy_Ico a b⟩
def below (a : ℝ) : Zone := ⟨_,tidy_Iio a⟩

theorem inter_comm : U ∩ V = V ∩ U := by ext; exact and_comm
theorem inter_self : U ∩ U = U := by ext; simp

end Zone

def Stair.level {α : Type*} {f : ℝ → α} (hf : Stair f) (j : α) : Zone :=
  ⟨_, hf.set (· = j)⟩

def Ticks.zone (g : Ticks) : Zone := ⟨_,g.tidy⟩
def Tile.zone (a : Tile) (m : a.Mark) : Zone := ⟨_,a.tidy m⟩

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C}

/-- Boolean projections for step sets. -/
@[ext] structure Dial (X : C) where
  p : Zone → End X
  top : p ⊤ = 1
  compl : ∀ U, p Uᶜ = 1 - p U
  inter : ∀ U V, p (U ∩ V) = p U * p V

namespace Dial
variable (d : Dial X)

theorem bot : d.p ⊥ = 0 := by
  rw [show (⊥ : Zone) = ⊤ᶜ by ext; simp, d.compl, d.top, sub_self]

theorem commute (U V) : Commute (d.p U) (d.p V) := by
  show _ * _ = _ * _
  rw [←d.inter, ←d.inter, Zone.inter_comm]

theorem idem (U) : d.p U * d.p U = d.p U := by
  rw [←d.inter, Zone.inter_self]

theorem disjoint {U V : Zone} (h : ∀ x ∈ U, x ∉ V) :
    d.p U * d.p V = 0 := by
  rw [←d.inter, show U ∩ V = ⊥ by simpa [Zone.ext_iff], d.bot]

theorem union_disjoint {U V : Zone} (h : ∀ x ∈ U, x ∉ V) :
    d.p (U ∪ V) = d.p U + d.p V := by
  rw [show U ∪ V = (Uᶜ ∩ Vᶜ)ᶜ by ext; simp [←not_or],
    d.compl, d.inter, d.compl, d.compl, sub_mul, one_mul, mul_sub,
    mul_one, d.disjoint h]
  abel

def Supports (s : ℝ → Prop) : Prop :=
  ∀ U : Zone, (∀ x, s x → x ∉ U) → d.p U = 0

def Around (B : ℝ) : Prop := d.Supports fun x => |x| ≤ B

def Bounded : Prop := ∃ B, d.Around B

def Through (e : Dial Y) (f : X ⟶ Y) : Prop :=
  ∀ U, d.p U ≫ f = f ≫ e.p U

theorem supports : d.Supports fun _ => True := by
  intro U h
  rw [show U = ⊥ by simpa [Zone.ext_iff] using h,d.bot]

variable {d} {s t : ℝ → Prop}

theorem Supports.mono (h : d.Supports s) (le : ∀ x, s x → t x) :
    d.Supports t :=
  fun U e => h U fun x hx => e x (le x hx)

theorem Around.mono {B B'} (h : d.Around B) (le : B ≤ B') : d.Around B' :=
  Supports.mono h fun _ hx => hx.trans le

theorem Supports.full (h : d.Supports s) {U : Zone} (hu : ∀ x, s x → x ∈ U) :
    d.p U = 1 := by
  rw [eq_comm,←sub_eq_zero,←d.compl]
  exact h _ (by simpa)

/-- Finite partition. -/
theorem Supports.sum_level {α : Type*} (h : d.Supports s)
    {f : ℝ → α} (hf : Stair f) (a : Finset α) (ha : ∀ x, s x → f x ∈ a) :
    ∑ j ∈ a, d.p (hf.level j) = 1 := by
  classical
  let U (b : Finset α) : Zone := ⟨_,hf.set (· ∈ b)⟩
  rw [←h.full (U := U a) ha]
  clear ha
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty,
      show U ∅ = ⊥ by ext x; show f x ∈ (∅ : Finset α) ↔ False; simp,d.bot]
  | @insert j a hj ih =>
    rw [Finset.sum_insert hj, ih, ←d.union_disjoint (by
      intro x (hx : f x = j) (hy : f x ∈ a)
      exact hj (hx ▸ hy))]
    congr 1
    ext x
    exact Finset.mem_insert.symm

theorem sum_mark (d : Dial X) (a : Tile) :
    ∑ m, d.p (a.zone m) = 1 :=
  d.supports.sum_level (a.fine.stair.then a.toMark) _ fun _ _ => Finset.mem_univ _

end Dial

/-- Two commuting rectangular dial systems. -/
@[ext] structure Pane (X : C) where
  x : Dial X
  y : Dial X
  commute (U V) : Commute (x.p U) (y.p V)

def Dial.diag (d : Dial X) : Pane X := ⟨d,d,d.commute⟩

namespace Pane
variable (p : Pane X)

def rect (U V : Zone) : End X := p.x.p U * p.y.p V

theorem rect_x (U) : p.rect U ⊤ = p.x.p U := by rw [rect, p.y.top, mul_one]
theorem rect_y (V) : p.rect ⊤ V = p.y.p V := by rw [rect, p.x.top, one_mul]
theorem rect_top : p.rect ⊤ ⊤ = 1 := (rect_x ..).trans p.x.top

theorem rect_mul (U V S T) :
    p.rect U V * p.rect S T = p.rect (U ∩ S) (V ∩ T) := by
  simp only [rect,Dial.inter]
  rw [mul_assoc,← mul_assoc (p.y.p V), ←(p.commute S V).eq,
    mul_assoc (p.x.p S),←mul_assoc]

theorem rect_commute (U V S T) : Commute (p.rect U V) (p.rect S T) := by
  show _ * _ = _ * _
  rw [rect_mul,rect_mul,Zone.inter_comm U,Zone.inter_comm V]

theorem rect_idem (U V) : p.rect U V * p.rect U V = p.rect U V := by
  rw [rect_mul,Zone.inter_self,Zone.inter_self]

def Covers (Ω : ℝ → ℝ → Prop) : Prop :=
  ∀ U V : Zone, (∀ x y, Ω x y → x ∈ U → y ∉ V) → p.rect U V = 0

theorem covers : p.Covers fun _ _ => True := by
  intro U V h
  by_cases e : ∃ x, x ∈ U
  · obtain ⟨x,hx⟩ := e
    rw [rect, p.y.supports V (fun _ _ => h x _ trivial hx),mul_zero]
  rw [rect,p.x.supports U (fun x _ hx => e ⟨x,hx⟩),zero_mul]

def Through (q : Pane Y) (f : X ⟶ Y) : Prop :=
  ∀ U V, p.rect U V ≫ f = f ≫ q.rect U V

def cell (a : Tile) (c : a.Cell) : End X :=
  p.rect (a.zone c.1) (a.zone c.2)

open Classical in
def cells (a : Tile) (s : Set a.Cell) : End X :=
  ∑ c ∈ Finset.univ.filter (· ∈ s), p.cell a c

theorem sum_cell (a : Tile) : ∑ c, p.cell a c = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [cell,rect, ←Finset.mul_sum,p.y.sum_mark,mul_one,p.x.sum_mark]

theorem orthogonal (a : Tile) {c d : a.Cell} (h : c ≠ d) :
    p.cell a c * p.cell a d = 0 := by
  rw [cell,cell,rect_mul]
  exact p.covers _ _ fun _ _ _ hx hy => h <| Prod.ext
    (Eq.trans (Eq.symm hx.1) hx.2) (Eq.trans (Eq.symm hy.1) hy.2)

theorem cells_compl (a : Tile) (s) : p.cells a sᶜ = 1 - p.cells a s := by
  classical
  rw [cells,cells, ←p.sum_cell a, eq_sub_iff_add_eq, add_comm]
  simpa only [Set.mem_compl_iff] using Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s) (p.cell a)

open Classical in
theorem cells_cell (a : Tile) (s) (c) :
    p.cells a s * p.cell a c = if c ∈ s then p.cell a c else 0 := by
  rw [cells, Finset.sum_mul]
  split
  · rw [Finset.sum_eq_single_of_mem c (by simpa)
      (fun _ _ ne => p.orthogonal a ne),cell,rect_idem]
  · exact Finset.sum_eq_zero fun _ hb => p.orthogonal a (by rintro rfl; simp_all)

/-- Stripe approximant. -/
def light (g : Ticks) (r : ℝ) : End X :=
  p.cells (g.two r) (g.two r).lit

/-- Ambiguous-rectangle projector. -/
def dark (g : Ticks) (r : ℝ) : End X :=
  p.cells (g.two r) (g.two r).brightᶜ

variable {p} {Ω Ω' : ℝ → ℝ → Prop}

theorem Covers.mono (h : p.Covers Ω) (le : ∀ x y, Ω x y → Ω' x y) :
    p.Covers Ω' :=
  fun U V e => h U V fun x y hx => e x y (le x y hx)

theorem Covers.box (h : p.Covers Ω) {S T : Zone}
    (hx : p.x.p S = 1) (hy : p.y.p T = 1) :
    p.Covers fun x y => Ω x y ∧ x ∈ S ∧ y ∈ T := by
  intro U V e
  have : p.rect S T = 1 := by rw [rect,hx,hy,mul_one]
  rw [←mul_one (p.rect U V),← this,rect_mul]
  exact h _ _ fun x y k m n => e x y ⟨k,m.2,n.2⟩ m.1 n.1

theorem Covers.x {s} (h : p.Covers Ω) (i : ∀ x y, Ω x y → s x) :
    p.x.Supports s := by
  intro U e
  rw [←rect_x]
  exact h _ _ fun x y k m _ => e x (i x y k) m

theorem Covers.y {s} (h : p.Covers Ω) (i : ∀ x y, Ω x y → s y) :
    p.y.Supports s := by
  intro V e
  rw [←rect_y]
  exact h _ _ fun x y k _ => e y (i x y k)

variable {q : Pane Y} {f : X ⟶ Y}

theorem Through.of (hx : p.x.Through q.x f) (hy : p.y.Through q.y f) :
    p.Through q f := by
  intro U V
  rw [rect,rect,End.mul_def,End.mul_def,Category.assoc,hx,
    ← Category.assoc,hy,Category.assoc]

theorem Through.x (h : p.Through q f) : p.x.Through q.x f :=
  fun _ => by rw [←rect_x,←rect_x,h]

theorem Through.y (h : p.Through q f) : p.y.Through q.y f :=
  fun _ => by rw [←rect_y,←rect_y,h]

theorem Through.cells (h : p.Through q f) (a s) :
    p.cells a s ≫ f = f ≫ q.cells a s := by
  rw [Pane.cells,Pane.cells]
  erw [Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

end Pane

theorem Dial.Supports.diag {d : Dial X} {s}
    (h : d.Supports s) :
    d.diag.Covers fun x y => x = y ∧ s x := by
  intro U V e
  change d.p _ * d.p _ = _
  rw [←d.inter]
  exact h _ fun x k m => e x x ⟨rfl,k⟩ m.1 m.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
