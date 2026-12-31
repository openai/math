module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Algebra.Group.Commute.Defs

/-!
# Gap-adjoint endomorphisms

As `LocalLaw.RMap` without deflationary hypothesis.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

structure End (L : Type*) [Lattice L] [Ranked L] where
  img : L → L
  pre : L → L
  gap_img (x y) : gap (img x) y = gap x (pre y)

namespace End

variable {L M : Type*} [Lattice L] [Ranked L] [Lattice M] [Ranked M]
  (s t : End L) {x y : L}

def Fix (x : L) : Prop := s.img x ≤ x

theorem gc : GaloisConnection s.img s.pre := by
  intro x y
  rw [← gap_eq_zero, s.gap_img, gap_eq_zero]

theorem img_mono : Monotone s.img := s.gc.monotone_l
theorem pre_mono : Monotone s.pre := s.gc.monotone_u

@[ext] theorem ext (h : ∀ x, s.img x = t.img x) : s = t := by
  have k : s.pre = t.pre := by
    funext x
    exact eq_of_forall_le_iff (fun y => by rw [← s.gc, h, t.gc])
  have h' := funext h
  cases s; cases t; cases h'; cases k; rfl

@[simp] theorem img_sup (x y) : s.img (x ⊔ y) = s.img x ⊔ s.img y := s.gc.l_sup
@[simp] theorem pre_inf (x y) : s.pre (x ⊓ y) = s.pre x ⊓ s.pre y := s.gc.u_inf

@[simp] theorem img_bot [OrderBot L] : s.img ⊥ = ⊥ := s.gc.l_bot
@[simp] theorem pre_top [OrderTop L] : s.pre ⊤ = ⊤ := s.gc.u_top

@[simp] theorem fix_bot [OrderBot L] : s.Fix ⊥ := s.img_bot.le
@[simp] theorem fix_top [OrderTop L] : s.Fix ⊤ := le_top
protected theorem Fix.sup {s : End L} (hx : s.Fix x) (hy : s.Fix y) : s.Fix (x ⊔ y) :=
  (s.img_sup _ _).le.trans (sup_le_sup hx hy)
protected theorem Fix.inf {s : End L} (hx : s.Fix x) (hy : s.Fix y) : s.Fix (x ⊓ y) :=
  le_inf ((s.img_mono inf_le_left).trans hx) ((s.img_mono inf_le_right).trans hy)

instance : One (End L) := ⟨⟨id, id, fun _ _ => rfl⟩⟩

@[simp] theorem one_img (x : L) : (1 : End L).img x = x := rfl
@[simp] theorem one_pre (x : L) : (1 : End L).pre x = x := rfl

instance : Mul (End L) where
  mul s t := {
    img x := s.img (t.img x)
    pre x := t.pre (s.pre x)
    gap_img x y := by rw [s.gap_img, t.gap_img] }

@[simp] theorem mul_img (x : L) : (s * t).img x = s.img (t.img x) := rfl
@[simp] theorem mul_pre (x : L) : (s * t).pre x = t.pre (s.pre x) := rfl

instance : Monoid (End L) where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

variable {s t}

protected theorem Fix.mul (hx : s.Fix x) (hy : t.Fix x) : (s * t).Fix x :=
  (s.img_mono hy).trans hx

theorem Fix.img (hx : s.Fix x) (h : Commute s t) : s.Fix (t.img x) :=
  (congrArg (·.img x) h.eq).le.trans (t.img_mono hx)

theorem Fix.pre (hx : s.Fix x) (h : Commute s t) : s.Fix (t.pre x) :=
  (s.gc ..).mpr ((t.pre_mono ((s.gc ..).mp hx)).trans (congrArg (·.pre x) h.eq).le)

/-- If x has a complement and both are invariant, inverse image is
x plus the kernel. -/
theorem pre_eq_of_compl [BoundedOrder L] (hx : s.Fix x) (hy : s.Fix y) (h : IsCompl x y) :
    s.pre x = x ⊔ s.pre ⊥ := by
  have a := (s.gc ..).mp hx
  refine le_antisymm ?_ (sup_le a (s.pre_mono bot_le))
  have e : s.pre x = x ⊔ (y ⊓ s.pre x) := by
    rw [← sup_inf_assoc_of_le _ a, h.sup_eq_top, top_inf_eq]
  rw [e]
  refine sup_le_sup le_rfl ((s.gc ..).mp ?_)
  exact h.disjoint ((s.gc ..).mpr inf_le_right) ((s.img_mono inf_le_left).trans hy)

variable [BoundedOrder L]

/-- s on L is represented on the image interval by t. -/
def Lifts (f : LatticeHom L M) (s : End L) (t : End M) :=
  ∀ x, f (s.img x) = f ⊥ ⊔ t.img (f x)

variable {f : LatticeHom L M} {u v : End M}

theorem Fix.map (hx : s.Fix x) (h : Lifts f s u) : u.Fix (f x) :=
  le_sup_right.trans ((h x).ge.trans (OrderHomClass.monotone f hx))

protected theorem Lifts.one (f : LatticeHom L M) : Lifts f 1 1 :=
  fun _ => (sup_eq_right.mpr (OrderHomClass.monotone f bot_le)).symm

protected theorem Lifts.mul (h : Lifts f s u) (k : Lifts f t v) : Lifts f (s*t) (u*v) := by
  intro x
  rw [mul_img, mul_img, h, k, img_sup, ← sup_assoc, sup_eq_left.mpr (s.fix_bot.map h)]

omit [Ranked L] in
private theorem gap_top_eq (z : M) : gap (f ⊤) (f ⊤ ⊓ z) = gap (f ⊤) z := by
  rw [gap, gap, ← inf_assoc, inf_idem]

theorem Lifts.pre (h : Lifts f s u) (c : ℝ) (hc : ∀ x y, gap (f x) (f y) = c * gap x y) (x) :
    f (s.pre x) = f ⊤ ⊓ u.pre (f x) := by
  have m := OrderHomClass.monotone f
  have h₁ : f (s.pre x) ≤ f ⊤ ⊓ u.pre (f x) := le_inf (m le_top) ((u.gc ..).mp
    (le_sup_right.trans ((h _).ge.trans (m ((s.gc ..).mpr le_rfl)))))
  have h₂ : gap (f ⊤) (f (s.pre x)) = gap (f ⊤) (f ⊤ ⊓ u.pre (f x)) := by
    rw [gap_top_eq, hc, ← gap_img, ← gap_img, ← hc, h]
    rw [gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr ((m bot_le).trans le_sup_right)]
  rw [gap, gap, inf_eq_right.mpr (m le_top), ← inf_assoc, inf_idem,
    sub_right_inj] at h₂
  exact eq_of_le_of_rk_ge h₁ h₂.ge

end End
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
