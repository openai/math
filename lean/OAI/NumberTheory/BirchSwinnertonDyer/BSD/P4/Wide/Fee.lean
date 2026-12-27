module
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Real.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

/-- A finitely supported vector of poles at places in `V`. -/
abbrev Pole (V : Type) := V →₀ ℝ

variable {V : Type}

/-- Width, i.e. sum of all poles. -/
def deg (a : Pole V) : ℝ := a.sum fun _ x ↦ x

section
variable (a b : Pole V)

@[simp] theorem deg_zero : deg (0 : Pole V) = 0 := by simp [deg]

@[simp] theorem deg_add : deg (a+b) = deg a + deg b :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp] theorem deg_neg : deg (-a) = -deg a :=
  eq_neg_of_add_eq_zero_left (by rw [← deg_add, neg_add_cancel, deg_zero])

@[simp] theorem deg_sub : deg (a-b) = deg a - deg b := by
  simp [sub_eq_add_neg]

@[simp] theorem deg_single (v : V) (x : ℝ) : deg (Finsupp.single v x) = x := by simp [deg]

@[gcongr] theorem deg_mono : Monotone (deg (V:=V)) := by
  intro a b hab
  rw [← sub_nonneg, ← deg_sub]
  apply Finsupp.sum_nonneg
  exact fun v _ ↦ sub_nonneg.mpr (hab v)

@[simp] theorem deg_update (v : V) (x : ℝ) :
    deg (a.update v x) = deg a + (x - a v) := by
  classical
  have : a.update v x = a + Finsupp.single v (x - a v) := by
    ext i
    simp only [Finsupp.update_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : i = v
    · simp [h]
    · simp [h, Ne.symm h]
  simp [this]

theorem update_self_apply (v : V) (x : ℝ) : a.update v x v = x := by
  classical exact (Finsupp.update_apply ..).trans (_root_.ite_eq_left rfl)

theorem update_of_ne {v w : V} (x : ℝ) (h : w ≠ v) : a.update v x w = a w := by
  classical exact (Finsupp.update_apply ..).trans (_root_.ite_eq_right h)

variable {a b}

theorem le_update (hab : a ≤ b) {v : V} {x : ℝ} (hv : a v ≤ x) : a ≤ b.update v x := by
  intro w
  by_cases h : w = v
  · rw [h, update_self_apply]; exact hv
  rw [update_of_ne _ _ h]
  exact hab w

theorem update_le (hab : a ≤ b) {v : V} {x : ℝ} (hv : x ≤ b v) : a.update v x ≤ b := by
  intro w
  by_cases h : w = v
  · rw [h, update_self_apply]; exact hv
  rw [update_of_ne _ _ h]
  exact hab w

@[gcongr]
theorem update_le_update (hab : a ≤ b) (v : V) {x y : ℝ} (hxy : x ≤ y) :
    a.update v x ≤ b.update v y := by
  intro w
  by_cases h : w = v
  · rw [h, update_self_apply, update_self_apply]; exact hxy
  rw [update_of_ne _ _ h, update_of_ne _ _ h]
  exact hab w

end

/-- Cost at a single place. -/
structure Toll where
  cost : ℝ → ℝ
  monotone' : Monotone cost
  unbdd_below' : ∀ y, ∃ x, cost x ≤ y
  unbdd_above' : ∀ y, ∃ x, y ≤ cost x

namespace Toll

instance : FunLike Toll ℝ ℝ := ⟨cost, fun f g h ↦ by cases f; cases g; cases h; rfl⟩

variable (f g : Toll)

@[ext] theorem ext (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem cost_eq (f : Toll) : f.cost = f := rfl
@[simp] theorem coe_mk (f : ℝ → ℝ) (hm hl hu) : ⇑(mk f hm hl hu) = f := rfl

@[gcongr] theorem mono : Monotone f := f.monotone'

theorem low : ∀ y, ∃ x, f x ≤ y := f.unbdd_below'

theorem high : ∀ y, ∃ x, y ≤ f x := f.unbdd_above'

instance : Monoid Toll where
  one := ⟨id, monotone_id, fun x ↦ ⟨x,le_rfl⟩, fun x ↦ ⟨x,le_rfl⟩⟩
  mul f g := ⟨f ∘ g, f.mono.comp g.mono, fun y ↦ by
    obtain ⟨x,hx⟩ := f.low y; obtain ⟨z,hz⟩ := g.low x
    exact ⟨z,(f.mono hz).trans hx⟩, fun y ↦ by
    obtain ⟨x,hx⟩ := f.high y; obtain ⟨z,hz⟩ := g.high x
    exact ⟨z,hx.trans (f.mono hz)⟩⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

@[simp] theorem one_apply (x : ℝ) : (1 : Toll) x = x := rfl
@[simp] theorem mul_apply (x : ℝ) : (f*g) x = f (g x) := rfl

instance : LE Toll := ⟨fun f g ↦ ⇑f ≤ ⇑g⟩
instance : LT Toll := ⟨fun f g ↦ ⇑f < ⇑g⟩

instance : Max Toll where
  max f g := ⟨⇑f ⊔ ⇑g, f.mono.sup g.mono, fun y ↦ by
    obtain ⟨x,hx⟩ := f.low y; obtain ⟨z,hz⟩ := g.low y
    exact ⟨x ⊓ z, sup_le ((f.mono inf_le_left).trans hx) ((g.mono inf_le_right).trans hz)⟩,
    fun y ↦ let ⟨x,hx⟩ := f.high y; ⟨x,hx.trans le_sup_left⟩⟩
instance : Min Toll where
  min f g := ⟨⇑f ⊓ ⇑g, f.mono.inf g.mono, (fun y ↦ let ⟨x,hx⟩ := f.low y; ⟨x,inf_le_left.trans hx⟩),
    fun y ↦ by
    obtain ⟨x,hx⟩ := f.high y; obtain ⟨z,hz⟩ := g.high y
    exact ⟨x ⊔ z, le_inf (hx.trans (f.mono le_sup_left)) (hz.trans (g.mono le_sup_right))⟩⟩

instance : Lattice Toll :=
  DFunLike.coe_injective.lattice DFunLike.coe Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : MulLeftMono Toll where
  elim f _ _ h x := f.mono (h x)
instance : MulRightMono Toll where
  elim f _ _ h x := h (f x)

theorem le_iff : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl
@[simp] theorem sup_apply (x : ℝ) : (f ⊔ g) x = f x ⊔ g x := rfl
@[simp] theorem inf_apply (x : ℝ) : (f ⊓ g) x = f x ⊓ g x := rfl

/-- Largest admissible output depth. -/
def edge (x : ℝ) : ℝ := -f (-x)

@[simp] theorem one_edge (x : ℝ) : (1 : Toll).edge x = x := neg_neg x
@[simp] theorem mul_edge (x : ℝ) : (f*g).edge x = f.edge (g.edge x) := by simp [edge]
@[simp] theorem sup_edge (x : ℝ) : (f ⊔ g).edge x = f.edge x ⊓ g.edge x := neg_sup ..
@[simp] theorem inf_edge (x : ℝ) : (f ⊓ g).edge x = f.edge x ⊔ g.edge x := neg_inf ..
@[simp] theorem edge_neg (x : ℝ) : f.edge (-x) = -f x := by simp [edge]

@[gcongr] theorem edge_le_edge {f g : Toll} (h : g ≤ f) {x y : ℝ} (hxy : x ≤ y) :
    f.edge x ≤ g.edge y := neg_le_neg ((g.mono (neg_le_neg hxy)).trans (h _))

theorem edge_mono : Monotone f.edge := fun _ _ h ↦ edge_le_edge le_rfl h

theorem edge_low (y : ℝ) : ∃ x, f.edge x ≤ y := by
  obtain ⟨x,hx⟩ := f.high (-y); exact ⟨-x, by simpa using neg_le_neg hx⟩

theorem edge_high (y : ℝ) : ∃ x, y ≤ f.edge x := by
  obtain ⟨x,hx⟩ := f.low (-y); exact ⟨-x, by simpa using neg_le_neg hx⟩

def shift (t : ℝ) : Toll :=
  ⟨(·+t), fun _ _ h ↦ add_le_add h le_rfl, fun y ↦ ⟨y-t,(sub_add_cancel ..).le⟩,
   fun y ↦ ⟨y-t,(sub_add_cancel ..).ge⟩⟩

variable (s t : ℝ)

@[simp] theorem shift_apply : shift t s = s + t := rfl
@[simp] theorem shift_edge : (shift t).edge s = s - t := by simp [edge, sub_eq_add_neg, add_comm]
@[simp] theorem shift_zero : shift 0 = 1 := by ext; simp
theorem shift_add : shift (s+t) = shift s * shift t := by
  ext; simp only [shift_apply, mul_apply]; rw [add_assoc, add_comm t s]
@[simp] theorem shift_le_shift : shift s ≤ shift t ↔ s ≤ t := by simp [le_iff]

end Toll

open Function

/-- Allowance profile across places, with the property that any pole
is taken to a pole (`Fee.pay`). -/
structure Fee (V : Type) where
  get : V → Toll
  finite : HasFiniteSupport (fun v ↦ get v 0)

namespace Fee

instance : FunLike (Fee V) V Toll := ⟨get, fun f g h ↦ by cases f; cases g; cases h; rfl⟩

variable (f g : Fee V)

@[ext] theorem ext (h : ∀ v, f v = g v) : f = g := DFunLike.ext _ _ h
@[simp] theorem get_eq : f.get = f := rfl
@[simp] theorem coe_mk (f : V → Toll) (h) : ⇑(mk f h) = f := rfl

theorem finite_combo {p q r : V → ℝ} (hp : HasFiniteSupport p) (hq : HasFiniteSupport q)
    (h : ∀ v, p v = 0 → q v = 0 → r v = 0) : HasFiniteSupport r := by
  refine (Set.Finite.union hp hq).subset ?_
  intro v
  simp only [mem_support, Set.mem_union]
  exact fun hv ↦ not_and_or.mp (fun z ↦ hv (h v z.1 z.2))

instance : Monoid (Fee V) where
  one := ⟨fun _ ↦ 1, by simp [HasFiniteSupport]⟩
  mul f g := ⟨⇑f * ⇑g, finite_combo f.finite g.finite (by
    intro v h₁ h₂
    change f v 0 = 0 at h₁
    change g v 0 = 0 at h₂
    simp [h₁,h₂])⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

@[simp] theorem one_apply (v : V) : (1 : Fee V) v = 1 := rfl
@[simp] theorem mul_apply (v : V) : (f*g) v = f v * g v := rfl

instance : LE (Fee V) := ⟨fun f g ↦ ⇑f ≤ ⇑g⟩
instance : LT (Fee V) := ⟨fun f g ↦ ⇑f < ⇑g⟩
instance : Max (Fee V) where
  max f g := ⟨⇑f ⊔ ⇑g, finite_combo f.finite g.finite (by
    simp +contextual)⟩
instance : Min (Fee V) where
  min f g := ⟨⇑f ⊓ ⇑g, finite_combo f.finite g.finite (by
    simp +contextual)⟩
instance : Lattice (Fee V) :=
  DFunLike.coe_injective.lattice DFunLike.coe Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : MulLeftMono (Fee V) where
  elim _ _ _ h v := mul_le_mul_right (h v) _
instance : MulRightMono (Fee V) where
  elim _ _ _ h v := mul_le_mul_left (h v) _

theorem le_iff : f ≤ g ↔ ∀ v, f v ≤ g v := Iff.rfl
@[simp] theorem sup_apply (v : V) : (f ⊔ g) v = f v ⊔ g v := rfl
@[simp] theorem inf_apply (v : V) : (f ⊓ g) v = f v ⊓ g v := rfl

variable (a b : Pole V)

def pay : Pole V := Finsupp.ofSupportFinite (fun v ↦ f v (a v))
  (finite_combo f.finite a.hasFiniteSupport (by simp +contextual))

@[simp] theorem pay_apply (v : V) : f.pay a v = f v (a v) := rfl
@[simp] theorem one_pay : (1 : Fee V).pay a = a := by ext; rfl
@[simp] theorem mul_pay : (f*g).pay a = f.pay (g.pay a) := by ext; rfl
@[simp] theorem sup_pay : (f ⊔ g).pay a = f.pay a ⊔ g.pay a := by ext; rfl
@[simp] theorem inf_pay : (f ⊓ g).pay a = f.pay a ⊓ g.pay a := by ext; rfl

@[gcongr]
theorem pay_mono {f g : Fee V} (h : f ≤ g) {a b : Pole V} (hab : a ≤ b) :
    f.pay a ≤ g.pay b := fun v ↦ (h v (a v)).trans ((g v).mono (hab v))

def shift : Fee V :=
  ⟨fun v ↦ Toll.shift (a v), by simpa using a.hasFiniteSupport⟩

@[simp] theorem shift_apply (v : V) : shift a v = Toll.shift (a v) := rfl
@[simp] theorem shift_pay : (shift a).pay b = b + a := by ext; rfl
@[simp] theorem shift_zero : shift (0 : Pole V) = 1 := by ext; simp
theorem shift_add : shift (a+b) = shift a * shift b := by ext; simp [Toll.shift_add]
@[simp] theorem shift_le_shift : shift a ≤ shift b ↔ a ≤ b := by simp [le_iff]; rfl

end Fee
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
