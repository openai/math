module

public import OAI.NumberTheory.BSD.Cat.Henkin.Defs

/-!
# Regularity from a strict valuation

Given an inclusion of images in the predicate lattices, show that
the usual relational witness (pullback) has full projection, using strict
monotonicity and rank-nullity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Doctrine

open AddSeed
variable {S : AddSeed} (D : Doctrine S) {X Y Z : S.Obj}

/-! ## Wire calculus -/

theorem push_mono (f : X ⟶ₚ Y) : Monotone (D.push f) :=
  (D.gc f).monotone_l
theorem pull_mono (f : X ⟶ₚ Y) : Monotone (D.pull f) :=
  (D.gc f).monotone_u

theorem inf_le_left {U V : D.Cut X} : U ⊓ V ≤ U :=
  (D.le_inf.mp le_rfl).1
theorem inf_le_right {U V : D.Cut X} : U ⊓ V ≤ V :=
  (D.le_inf.mp le_rfl).2

theorem push_id (U V : D.Cut X) : D.push (S.id X) U ≤ V ↔ U ≤ V := by
  rw [D.gc, D.pull_id]

theorem push_comp (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) (U : D.Cut X) (W : D.Cut Z) :
    D.push (g ∘ₚ f) U ≤ W ↔ D.push g (D.push f U) ≤ W := by
  rw [D.gc, D.gc, D.gc, D.pull_comp]

theorem push_zero (U : D.Cut X) (V : D.Cut Y) : D.push 0 U ≤ V :=
  (D.gc _ _ _).mpr (D.pull_zero U V)

/-- Wires sending one predicate into another. -/
def fits (U : D.Cut X) (V : D.Cut Y) : AddSubgroup (X ⟶ₚ Y) :=
  AddSubgroup.ofSub
    {f | D.push f U ≤ V}
    ⟨0, D.push_zero _ _⟩
    (by
      intro f hf g hg
      change D.push (f + -g) U ≤ V
      rw [← sub_eq_add_neg]
      exact (D.gc _ _ _).mpr ((D.le_inf.mpr
        ⟨(D.gc _ _ _).mp hf, (D.gc _ _ _).mp hg⟩).trans (D.pull_sub _ _ _)))

variable {f g : X ⟶ₚ Y} {U : D.Cut X} {V : D.Cut Y}

theorem push_sub (h : D.push f U ≤ V) (k : D.push g U ≤ V) :
    D.push (f - g) U ≤ V :=
  (D.fits U V).sub_mem h k

theorem push_add (h : D.push f U ≤ V) (k : D.push g U ≤ V) :
    D.push (f + g) U ≤ V :=
  (D.fits U V).add_mem h k

theorem fit_comp {g : Y ⟶ₚ Z} {W : D.Cut Z}
    (hg : D.push g V ≤ W) (hf : D.push f U ≤ V) :
    D.push (g ∘ₚ f) U ≤ W :=
  (D.push_comp ..).mpr ((D.push_mono _ hf).trans hg)

theorem push_bot (f : X ⟶ₚ Y) (V : D.Cut Y) :
    D.push f ⊥ ≤ V :=
  (D.gc ..).mpr bot_le

/-! ### Rectangles -/

/-- Product predicate. -/
def rect (U : D.Cut X) (V : D.Cut Y) : D.Cut (S.prod X Y) :=
  D.pull (S.fst X Y) U ⊓ D.pull (S.snd X Y) V

theorem le_rect {W : D.Cut (S.prod X Y)} :
    W ≤ D.rect U V ↔ D.push (S.fst X Y) W ≤ U ∧ D.push (S.snd X Y) W ≤ V := by
  rw [rect, D.le_inf, D.gc, D.gc]

theorem fst_rect (U : D.Cut X) (V : D.Cut Y) : D.push (S.fst X Y) (D.rect U V) ≤ U :=
  (D.le_rect.mp le_rfl).1

theorem snd_rect (U : D.Cut X) (V : D.Cut Y) : D.push (S.snd X Y) (D.rect U V) ≤ V :=
  (D.le_rect.mp le_rfl).2

theorem inl_rect (U : D.Cut X) (V : D.Cut Y) : D.push (S.inl X Y) U ≤ D.rect U V := by
  rw [D.le_rect, ← D.push_comp, ← D.push_comp, S.fst_inl, S.snd_inl, D.push_id]
  exact ⟨le_rfl, D.push_zero ..⟩

theorem inr_rect (U : D.Cut X) (V : D.Cut Y) : D.push (S.inr X Y) V ≤ D.rect U V := by
  rw [D.le_rect, ← D.push_comp, ← D.push_comp, S.fst_inr, S.snd_inr, D.push_id]
  exact ⟨D.push_zero .., le_rfl⟩

theorem le_fst_rect (U : D.Cut X) (V : D.Cut Y) : U ≤ D.push (S.fst X Y) (D.rect U V) := by
  have h := D.push_mono (S.fst X Y) (D.inl_rect U V)
  rw [← D.push_comp, S.fst_inl, D.push_id] at h
  exact h

theorem le_snd_rect (U : D.Cut X) (V : D.Cut Y) : V ≤ D.push (S.snd X Y) (D.rect U V) := by
  have h := D.push_mono (S.snd X Y) (D.inr_rect U V)
  rw [← D.push_comp, S.snd_inr, D.push_id] at h
  exact h

theorem le_inr {W : D.Cut (S.prod X Y)}
    (hl : D.push (S.fst X Y) W ≤ ⊥)
    (hr : D.push (S.snd X Y) W ≤ V) :
    W ≤ D.push (S.inr X Y) V := by
  rw [← D.push_id, ← S.total]
  exact D.push_add (D.fit_comp (D.push_bot _ _) hl) (D.fit_comp le_rfl hr)

theorem wt_nonneg (U : D.Cut X) : 0 ≤ D.wt U :=
  (D.wt_bot _).symm.trans_le (D.wt_mono bot_le)

theorem wt_push_le (f : X ⟶ₚ Y) (U : D.Cut X) : D.wt (D.push f U) ≤ D.wt U :=
  (le_add_of_nonneg_right (D.wt_nonneg _)).trans_eq (D.wt_push f U)

theorem wt_rect (U : D.Cut X) (V : D.Cut Y) :
    D.wt (D.rect U V) = D.wt U + D.wt V := by
  let K := D.rect U V ⊓ D.pull (S.fst X Y) ⊥
  have k₁ : D.push (S.inr X Y) V ≤ K := by
    apply D.le_inf.mpr
    rw [← D.gc, ← D.push_comp, S.fst_inr]
    exact ⟨D.inr_rect .., D.push_zero ..⟩
  have k₂ : K ≤ D.push (S.inr X Y) V :=
    D.le_inr ((D.gc ..).mpr D.inf_le_right)
      ((D.push_mono _ D.inf_le_left).trans (D.snd_rect ..))
  symm
  refine Eq.trans ?_ (D.wt_push (S.fst X Y) _)
  refine congrArg₂ (· + ·)
    (le_antisymm (D.wt_mono (D.le_fst_rect ..)) (D.wt_mono (D.fst_rect ..))) ?_
  apply le_antisymm
  · have h := D.push_mono (S.snd X Y) k₁
    rw [← D.push_comp, S.snd_inr, D.push_id] at h
    exact (D.wt_mono h).trans (D.wt_push_le ..)
  · exact (D.wt_mono k₂).trans (D.wt_push_le ..)

/-- Strict rank detects witnesses: the relation formed by imposing the
single matching equation on a pair projects onto the left predicate
whenever the image inclusion holds. -/
theorem regular_of_strict (h : D.Strict) : D.Regular := by
  intro X Y Z f g U V hi
  let p := S.fst X Y
  let q := S.snd X Y
  let d := f ∘ₚ p - g ∘ₚ q
  let W := D.rect U V ⊓ D.pull d ⊥

  obtain ⟨h₁,h₂⟩ := D.le_rect.mp (show W ≤ D.rect U V from D.inf_le_left)
  have hd : D.push d W ≤ ⊥ := (D.gc ..).mpr D.inf_le_right
  refine ⟨W, h h₁ (le_antisymm (D.wt_mono h₁) ?_), h₁, h₂, hd⟩

  let L := V ⊓ D.pull g ⊥
  -- Lower bound from imposing the matching equation.
  have lower : D.wt U + D.wt L ≤ D.wt W := by
    have h₀ : D.push d (D.rect U V) ≤ D.push g V :=
      D.push_sub (D.fit_comp hi (D.fst_rect ..)) (D.fit_comp le_rfl (D.snd_rect ..))
    have h₃ : D.wt (D.push d (D.rect U V)) + D.wt W = D.wt U + D.wt V :=
      (D.wt_push d _).trans (D.wt_rect U V)
    have h₄ : D.wt (D.push g V) + D.wt L = D.wt V := D.wt_push g V
    linarith only [D.wt_mono h₀, h₃, h₄]

  -- The kernel of the left projection on W is controlled by L.
  let K := W ⊓ D.pull p ⊥
  have hk : K ≤ W := D.inf_le_left
  have kp : D.push p K ≤ ⊥ := (D.gc ..).mpr D.inf_le_right
  have kq : D.push q K ≤ L := by
    refine D.le_inf.mpr ⟨(D.push_mono q hk).trans h₂, (D.gc ..).mp ?_⟩
    rw [← D.push_comp, show g ∘ₚ q = f ∘ₚ p - d by simp [d]]
    exact D.push_sub (D.fit_comp (D.push_bot ..) kp) ((D.push_mono d hk).trans hd)
  have hK : D.wt K ≤ D.wt L :=
    (D.wt_mono (D.le_inr kp kq)).trans (D.wt_push_le ..)
  have h₅ : D.wt (D.push p W) + D.wt K = D.wt W := D.wt_push p W
  change D.wt U ≤ D.wt (D.push p W)
  linarith only [lower, hK, h₅]

end OAI.NumberTheory.ShaFiniteness.Doctrine
