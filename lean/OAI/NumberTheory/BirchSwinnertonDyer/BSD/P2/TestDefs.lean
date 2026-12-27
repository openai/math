module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Single-cell decrement for a rectangle test. -/
@[ext]
structure Tick where
  cell : TimeCell
  depth : ℝ
  pos : 0 < depth

namespace Tick
variable (x : Tick)

def pole : Pole := x.depth • x.cell.pole

def Thin (δ : ℝ) : Prop := x.cell.dur ≤ δ ∧ x.depth ≤ δ

open Classical in
lemma pole_inr (u) : x.pole (.inr u) = if u ∈ x.cell.set then x.depth else 0 := by
  by_cases h : u ∈ x.cell.set <;>
    simp [pole, TimeCell.pole, Cell.pole, Set.indicator, Cell.set, h]

lemma isAnchor : x.pole.IsAnchor := by
  intro w
  simp [pole, TimeCell.pole, Cell.pole, Set.indicator, Cell.set]

lemma nonneg : 0 ≤ x.pole := by
  rintro (w|u)
  · exact le_of_eq (x.isAnchor w).symm
  · rw [Pole.zero_apply, pole_inr]
    split
    · exact x.pos.le
    · exact le_rfl

end Tick

/-- Thickness of an anchor in common units. -/
def Pole.thick (A : Pole) (u : TimeAxis) : ℝ := u.R * A (.inr u)

/-- Seam thickness in common units. -/
def Profile.thick (p : Profile) (u v : TimeAxis) : ℝ := u.R * p (u/v)


namespace Profile

/-- Apex is auxiliary. No effectiveness hypotheses included in these predicates. -/
structure Covers (p : Profile) (A B : Pole) : Prop where
  left : A.IsAnchor
  right : B.IsAnchor
  bound : ∀ u v, 0 < A.thick u → 0 < B.thick v →
    A.thick u + B.thick v ≤ p.thick u v

/-- One side to an auxiliary vertex. -/
structure Side (p : Profile) (A B : Pole) : Prop where
  left : A.IsAnchor
  right : B.IsAnchor
  bound : ∀ u v, 0 < p.thick u v → 0 < A.thick u →
    p.thick u v + A.thick u ≤ B.thick v

/-- The case with three real vertices. -/
def Triangle (p q r : Profile) : Prop :=
  ∀ u v w, 0 < p.thick u v → 0 < q.thick u w →
    p.thick u v + q.thick u w ≤ r.thick v w

def Margin (p : Profile) (x y : Tick) (ε : ℝ) : Prop :=
  ∀ u ∈ closure x.cell.set, ∀ v ∈ closure y.cell.set,
    u.R * x.depth + v.R * y.depth + ε ≤ p.thick u v

/-- Qualifying test: strict uniform margin on cell closures. For continuous
profiles this is equivalent to the uniform margin in first-axis units on
the original cells. -/
def Qual (p : Profile) (x y : Tick) : Prop :=
  ∃ ε > 0, p.Margin x y ε

end Profile

namespace Pole
variable (a b : Pole) (u : TimeAxis)

lemma thick_pos : 0 < a.thick u ↔ 0 < a (.inr u) :=
  mul_pos_iff_of_pos_left u.R_pos

lemma thick_mono {a b : Pole} (h : a ≤ b) : a.thick u ≤ b.thick u :=
  mul_le_mul_of_nonneg_left (h _) u.R_pos.le

@[simp] lemma thick_zero : thick 0 u = 0 := by simp [thick]
@[simp] lemma thick_add : (a+b).thick u = a.thick u + b.thick u := mul_add ..
@[simp] lemma thick_neg : (-a).thick u = -a.thick u := mul_neg ..
@[simp] lemma thick_sub : (a-b).thick u = a.thick u - b.thick u := mul_sub ..
@[simp] lemma thick_smul (r : ℝ) : (r • a).thick u = r * a.thick u :=
  mul_left_comm ..

lemma thick_nonneg {a : Pole} (h : 0 ≤ a) : 0 ≤ a.thick u :=
  mul_nonneg u.R_pos.le (h _)

@[simp] lemma thick_sup : (a ⊔ b).thick u = max (a.thick u) (b.thick u) :=
  mul_max_of_nonneg _ _ u.R_pos.le

@[simp] lemma thick_inf : (a ⊓ b).thick u = min (a.thick u) (b.thick u) :=
  mul_min_of_nonneg _ _ u.R_pos.le

end Pole

namespace Profile
variable (a b : Profile) (u v : TimeAxis)

lemma thick_pos : 0 < a.thick u v ↔ 0 < a (u/v) :=
  mul_pos_iff_of_pos_left u.R_pos

lemma thick_mono {a b : Profile} (h : a ≤ b) : a.thick u v ≤ b.thick u v :=
  mul_le_mul_of_nonneg_left (h _) u.R_pos.le

@[simp] lemma thick_zero : thick 0 u v = 0 := by simp [thick]
@[simp] lemma thick_add : (a+b).thick u v = a.thick u v + b.thick u v := mul_add ..
@[simp] lemma thick_neg : (-a).thick u v = -a.thick u v := mul_neg ..
@[simp] lemma thick_sub : (a-b).thick u v = a.thick u v - b.thick u v := mul_sub ..
@[simp] lemma thick_smul (r : ℝ) : (r • a).thick u v = r * a.thick u v :=
  mul_left_comm ..

lemma thick_nonneg {a : Profile} (h : 0 ≤ a) : 0 ≤ a.thick u v :=
  mul_nonneg u.R_pos.le (h _)

@[simp] lemma thick_sup : (a ⊔ b).thick u v = max (a.thick u v) (b.thick u v) :=
  mul_max_of_nonneg _ _ u.R_pos.le

@[simp] lemma thick_inf : (a ⊓ b).thick u v = min (a.thick u v) (b.thick u v) :=
  mul_min_of_nonneg _ _ u.R_pos.le

end Profile

namespace Tick

variable {x : Tick} {u : TimeAxis}

@[simp] lemma pole_inr_pos : 0 < x.pole (.inr u) ↔ u ∈ x.cell.set := by
  rw [pole_inr]
  split <;> simp_all [x.pos]

@[simp] lemma thick_pos : 0 < x.pole.thick u ↔ u ∈ x.cell.set := by
  rw [Pole.thick_pos, pole_inr_pos]

lemma thick_eq (hu : u ∈ x.cell.set) : x.pole.thick u = u.R * x.depth := by
  rw [Pole.thick, pole_inr, _root_.ite_eq_left hu]

lemma center_mem (x : Tick) : x.cell.center ∈ x.cell.set := by
  rw [TimeCell.mem_set, TimeCell.res_center_g, TimeCell.center_t, Set.mem_Ico,
    TimeCell.mid]
  exact ⟨⟨by linarith [x.cell.lt], by linarith [x.cell.lt]⟩, rfl⟩

lemma pole_le_pole {y : Tick} :
    x.pole ≤ y.pole ↔ x.cell.set ⊆ y.cell.set ∧ x.depth ≤ y.depth := by
  constructor
  · intro h
    have hs : x.cell.set ⊆ y.cell.set :=
      fun _ hu => pole_inr_pos.mp ((pole_inr_pos.mpr hu).trans_le (h _))
    refine ⟨hs, ?_⟩
    simpa only [pole_inr, _root_.ite_eq_left x.center_mem, _root_.ite_eq_left (hs x.center_mem)]
      using h (.inr x.cell.center)
  · rintro ⟨hs,hd⟩ (w|u)
    · rw [x.isAnchor w, y.isAnchor w]
    · rw [pole_inr]
      split
      next hu => rwa [pole_inr, _root_.ite_eq_left (hs hu)]
      · exact y.nonneg _

end Tick

namespace Profile
variable {p q r p' q' r' : Profile} {x y x' y' : Tick}
  {A B A' B' : Pole} {ε : ℝ}

@[simp] lemma thick_transpose (p : Profile) (u v) :
    p.transpose.thick u v = p.thick v u := by
  rw [thick, thick, transpose_apply, inv_div, TimeType.div_R,
    inv_div, ← mul_assoc, mul_div_cancel₀ _ u.R_ne_zero]

lemma Covers.transpose (h : p.Covers A B) : p.transpose.Covers B A :=
  ⟨h.right, h.left, fun u v hu hv => by
    rw [thick_transpose,add_comm]
    exact h.bound v u hv hu⟩

lemma Triangle.symm (h : p.Triangle q r) : q.Triangle p r.transpose := by
  intro u v w hq hp
  rw [thick_transpose,add_comm]
  exact h u w v hp hq

lemma Triangle.mono (h : p.Triangle q r) (hp : p' ≤ p) (hq : q' ≤ q) (hr : r ≤ r') :
    p'.Triangle q' r' := by
  intro u v w hx hy
  have lx := thick_mono u v hp
  have ly := thick_mono u w hq
  exact (add_le_add lx ly).trans ((h u v w (hx.trans_le lx) (hy.trans_le ly)).trans
    (thick_mono _ _ hr))


lemma Covers.mono (h : p.Covers A B) (hp : p ≤ p') (ha : A' ≤ A) (hb : B' ≤ B)
    (ha' : A'.IsAnchor) (hb' : B'.IsAnchor) :
    p'.Covers A' B' := by
  refine ⟨ha',hb',?_⟩
  intro u v hx hy
  have lx := Pole.thick_mono u ha
  have ly := Pole.thick_mono v hb
  exact (add_le_add lx ly).trans ((h.bound u v (hx.trans_le lx) (hy.trans_le ly)).trans
    (thick_mono _ _ hp))

lemma Side.mono (h : p.Side A B) (hp : p' ≤ p) (ha : A' ≤ A) (hb : B ≤ B')
    (ha' : A'.IsAnchor) (hb' : B'.IsAnchor) :
    p'.Side A' B' := by
  refine ⟨ha',hb',?_⟩
  intro u v hx hy
  have lx := thick_mono u v hp
  have ly := Pole.thick_mono u ha
  exact (add_le_add lx ly).trans ((h.bound u v (hx.trans_le lx) (hy.trans_le ly)).trans
    (Pole.thick_mono _ hb))

lemma Margin.transpose (h : p.Margin x y ε) : p.transpose.Margin y x ε := by
  intro u hu v hv
  rw [thick_transpose, add_comm (u.R * y.depth)]
  exact h _ hv _ hu

lemma Qual.transpose (h : p.Qual x y) : p.transpose.Qual y x :=
  let ⟨ε,hε,hm⟩ := h
  ⟨ε,hε,hm.transpose⟩

@[simp] lemma qual_transpose : p.transpose.Qual x y ↔ p.Qual y x :=
  ⟨fun h => by simpa only [transpose_transpose] using h.transpose, Qual.transpose⟩

lemma Margin.mono (h : p.Margin x y ε) {ε'} (hp : p ≤ q)
    (hx : x'.pole ≤ x.pole) (hy : y'.pole ≤ y.pole) (he : ε' ≤ ε) :
    q.Margin x' y' ε' := by
  rw [Tick.pole_le_pole] at hx hy
  intro u hu v hv
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hx.2 u.R_pos.le)
    (mul_le_mul_of_nonneg_left hy.2 v.R_pos.le)) he).trans
      ((h _ (closure_mono hx.1 hu) _ (closure_mono hy.1 hv)).trans
        (thick_mono _ _ hp))

lemma Qual.mono (h : p.Qual x y) (hp : p ≤ q) : q.Qual x y :=
  let ⟨ε,hε,hm⟩ := h
  ⟨ε,hε,hm.mono hp le_rfl le_rfl le_rfl⟩

lemma Qual.sub (h : p.Qual x y)
    (hx : x'.pole ≤ x.pole) (hy : y'.pole ≤ y.pole) :
    p.Qual x' y' :=
  let ⟨ε,hε,hm⟩ := h
  ⟨ε,hε,hm.mono le_rfl hx hy le_rfl⟩

lemma Qual.bound (h : p.Qual x y)
    {u v} (hu : u ∈ closure x.cell.set) (hv : v ∈ closure y.cell.set) :
    u.R * x.depth + v.R * y.depth < p.thick u v :=
  let ⟨_,hε,hm⟩ := h
  (lt_add_of_pos_right _ hε).trans_le (hm _ hu _ hv)

lemma Qual.covers (h : p.Qual x y) : p.Covers x.pole y.pole := by
  refine ⟨x.isAnchor,y.isAnchor,?_⟩
  simp only [Tick.thick_pos]
  intro u v hu hv
  rw [Tick.thick_eq hu, Tick.thick_eq hv]
  exact (h.bound (subset_closure hu) (subset_closure hv)).le

@[simp] lemma not_qual_zero : ¬ Qual 0 x y := by
  intro h
  have he := h.bound (subset_closure x.center_mem) (subset_closure y.center_mem)
  rw [thick_zero] at he
  exact he.not_ge (add_nonneg
    (mul_nonneg x.cell.center.R_pos.le x.pos.le)
    (mul_nonneg y.cell.center.R_pos.le y.pos.le))

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
