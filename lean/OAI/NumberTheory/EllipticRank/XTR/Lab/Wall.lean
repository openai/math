module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

namespace Cut
variable (a b c d : E.Cut)

@[simp] theorem dim_top : (⊤ : E.Cut).dim = 1 := by pilot E; simp
@[simp] theorem dim_bot : (⊥ : E.Cut).dim = 0 := by pilot E; simp

theorem dim_mono {a b : E.Cut} (h : a ≤ b) : a.dim ≤ b.dim := by
  pilot E; exact fun w => Sub.dim_mono (h w)

@[trop_trigger dim] theorem dim_nonneg : 0 ≤ a.dim := dim_bot (E := E) ▸ dim_mono bot_le

theorem unit : a.dim ≤ 1 := (dim_mono (le_top (a := a))).trans_eq dim_top

@[trop_trigger leak] theorem nonneg : 0 ≤ a.leak b := by
  pilot E; intro; exact Sub.leak_nonneg ..

theorem valuation : (a ⊓ b).dim + (a ⊔ b).dim = a.dim + b.dim := by
  pilot E; intro; exact Sub.dim_inf_add_sup ..

theorem leak_def : a.leak b = a.dim - (a ⊓ b).dim := by pilot E; intro; rfl

theorem leak_eq : a.leak b = (a ⊔ b).dim - b.dim := by pilot E; intro; exact Sub.leak_eq ..

theorem leak_zero {a b : E.Cut} (h : a ≤ b) : a.leak b = 0 := by
  rw [leak_def,inf_eq_left.mpr h,sub_self]

theorem leak_dim : a.dim ≤ b.dim + a.leak b := by
  pilot E; intro; exact Sub.dim_le_add_leak ..

theorem triangle : a.leak c ≤ a.leak b + b.leak c := by
  pilot E; intro; exact Sub.leak_triangle ..

theorem leak_inf : (a ⊓ b).leak (c ⊓ d) ≤ a.leak c + b.leak d := by
  pilot E; intro; exact Sub.leak_inf_le ..

theorem leak_sup : (a ⊔ b).leak (c ⊔ d) ≤ a.leak c + b.leak d := by
  pilot E; intro; exact Sub.leak_sup_le ..

@[trop_unfold] def Below (p : G.R) (a b : E.Cut) := a.leak b ≺ₐ[p] 1

variable {a b c d} {p : G.R}

theorem below (h : a ≤ b) : Below p a b := by trop only [leak_zero h]

@[refl] theorem Below.refl (a : E.Cut) : Below p a a := below le_rfl

theorem Below.trans (h : Below p a b) (k : Below p b c) : Below p a c := by
  trop only [a.triangle b c,h,k]

theorem Below.inf (h : Below p a c) (k : Below p b d) : Below p (a ⊓ b) (c ⊓ d) := by
  trop only [a.leak_inf b c d,h,k]

theorem Below.sup (h : Below p a c) (k : Below p b d) : Below p (a ⊔ b) (c ⊔ d) := by
  trop only [a.leak_sup b c d,h,k]

def rough (E : Lab C) (p : G.R) : Setoid E.Cut where
  r a b := Below p a b ∧ Below p b a
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, fun h => h.symm,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

end Cut

/-- Modular lattice of ensemble cuts modulo tiny leakage
at p (both directions). Order by one-way tiny leakage. Dimension
well defined through p and detects strict order along a chain. -/
def Wall (E : Lab C) (p : G.R) := Quotient (Cut.rough E p)
def wall (p : G.R) (a : E.Cut) : E.Wall p := Quotient.mk _ a

open Cut
variable {p : G.R}

theorem wall_eq {a b : E.Cut} :
    wall p a = wall p b ↔ Below p a b ∧ Below p b a :=
  Quotient.eq

theorem wall_rep (a : E.Wall p) : ∃ x, wall p x = a := Quotient.exists_rep a

@[elab_as_elim, cases_eliminator] theorem wall_induction
    {motive : E.Wall p → Prop} (a : E.Wall p) (wall : ∀ x, motive (wall p x)) : motive a :=
  Quotient.inductionOn a wall

instance : LE (E.Wall p) :=
  ⟨Quotient.lift₂ (Below p) (fun _ _ _ _ h k => propext
    ⟨fun g => h.2.trans (g.trans k.1), fun g => h.1.trans (g.trans k.2)⟩)⟩

section
local instance : Min (E.Wall p) :=
  ⟨Quotient.lift₂ (fun a b => wall p (a ⊓ b)) (fun _ _ _ _ h k =>
    wall_eq.mpr ⟨h.1.inf k.1,h.2.inf k.2⟩)⟩

local instance : Max (E.Wall p) :=
  ⟨Quotient.lift₂ (fun a b => wall p (a ⊔ b)) (fun _ _ _ _ h k =>
    wall_eq.mpr ⟨h.1.sup k.1,h.2.sup k.2⟩)⟩

theorem wall_le {a b : E.Cut} : wall p a ≤ wall p b ↔ Below p a b := .rfl

theorem wall_inf_aux (a b : E.Cut) : wall p (a ⊓ b) = wall p a ⊓ wall p b := rfl
theorem wall_sup_aux (a b : E.Cut) : wall p (a ⊔ b) = wall p a ⊔ wall p b := rfl

instance : Lattice (E.Wall p) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl := by intro a; cases a; exact wall_le.mpr (.refl _)
  le_antisymm := by intro a b; cases a; cases b; intro h k; exact wall_eq.mpr ⟨h,k⟩
  le_trans := by intro a b c; cases a; cases b; cases c; simp only [wall_le]; exact Below.trans
  inf_le_left := by intro a b; cases a; cases b; rw [← wall_inf_aux,wall_le]; exact below inf_le_left
  inf_le_right := by intro a b; cases a; cases b; rw [← wall_inf_aux,wall_le]; exact below inf_le_right
  le_sup_left := by intro a b; cases a; cases b; rw [← wall_sup_aux,wall_le]; exact below le_sup_left
  le_sup_right := by intro a b; cases a; cases b; rw [← wall_sup_aux,wall_le]; exact below le_sup_right
  le_inf := by
    intro a b c; cases a; cases b; cases c; simp only [← wall_inf_aux,wall_le]
    intro h k; simpa using h.inf k
  sup_le := by
    intro a b c; cases a; cases b; cases c; simp only [← wall_sup_aux,wall_le]
    intro h k; simpa using h.sup k

end

@[simp] theorem wall_inf (a b : E.Cut) : wall p (a ⊓ b) = wall p a ⊓ wall p b := rfl
@[simp] theorem wall_sup (a b : E.Cut) : wall p (a ⊔ b) = wall p a ⊔ wall p b := rfl

instance : BoundedOrder (E.Wall p) where
  top := wall p ⊤
  bot := wall p ⊥
  le_top := by intro a; cases a; exact wall_le.mpr (below le_top)
  bot_le := by intro a; cases a; exact wall_le.mpr (below bot_le)

@[simp] theorem wall_top : wall p (⊤ : E.Cut) = ⊤ := rfl
@[simp] theorem wall_bot : wall p (⊥ : E.Cut) = ⊥ := rfl

instance : IsModularLattice (E.Wall p) where
  sup_inf_le_assoc_of_le := by
    have e (x y z : E.Wall p) :
        (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ (x ⊔ z)) := by
      cases x; cases y; cases z
      simp only [← wall_inf,← wall_sup,wall_le]
      exact below (sup_inf_le_assoc_of_le _ le_sup_left)
    intro x y z h
    rw [← sup_eq_right.mpr h]
    exact e x y z

variable {a b : E.Cut}

theorem wall_mono (p : G.R) : Monotone (wall (E := E) p) :=
  fun _ _ h => wall_le.mpr (below h)

theorem wall_dim_le (h : wall p a ≤ wall p b) : a.dim ≤ₐ[p] b.dim := by
  trop only [wall_le.mp h,a.leak_dim b]

theorem wall_dim (h : wall p a = wall p b) : a.dim =ₐ[p] b.dim := by
  trop only [wall_dim_le h.le, wall_dim_le h.ge]

theorem wall_eq_of_dim (h : wall p a ≤ wall p b) (k : b.dim ≤ₐ[p] a.dim) :
    wall p a = wall p b := by
  apply le_antisymm h
  rw [wall_le]
  have e := b.leak_def a
  rw [inf_comm] at e
  trop only [e,k,wall_le.mp h,a.leak_def b]

theorem wall_eq_iff (h : wall p a ≤ wall p b) :
    wall p a = wall p b ↔ a.dim =ₐ[p] b.dim :=
  ⟨wall_dim, fun k => wall_eq_of_dim h (by trop only [k])⟩

theorem wall_eq_bot : wall p a = ⊥ ↔ a.dim =ₐ[p] 0 := by
  rw [eq_comm, ← wall_bot,wall_eq_iff (wall_mono p bot_le),dim_bot]
  exact ⟨fun h => h.symm,fun h => h.symm⟩

theorem wall_eq_top : wall p a = ⊤ ↔ a.dim =ₐ[p] 1 := by
  rw [← wall_top,wall_eq_iff (wall_mono p le_top),dim_top]

end OAI.NumberTheory.RankCircuits.XTR.Lab
