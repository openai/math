module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Sub

/-!
# Good upper truncation
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

variable (X : DC R)

/-- Good upper truncation: retain cochains x for which both x and dx
are concentrated in degrees ≤ n. -/
def truncSub (n : ℤ) : DC.Sub X where
  space := {
    carrier := {x | ∀ i, n < i → X.p i x = 0 ∧ X.p i (X.d x) = 0}
    zero_mem' := by simp
    add_mem' {x y} hx hy i hi := by simp [(hx i hi).1, (hx i hi).2, (hy i hi).1, (hy i hi).2]
    smul_mem' a x hx i hi := by simp [(hx i hi).1, (hx i hi).2]
  }
  d_mem hx i hi := ⟨(hx i hi).2, by simp⟩
  p_mem j x hx i hi := by
    rw [X.dp, X.pp, X.pp, (hx i hi).1, (hx i hi).2]
    simp

abbrev trunc (n : ℤ) : DC R := (X.truncSub n).cx

theorem trunc_p_zero {n i} (h : n < i) (x) : (X.trunc n).p i x = 0 :=
  Subtype.ext (x.2 i h).1

theorem trunc_van {n i} (h : n < i) : (X.trunc n).Van i :=
  van_of _ i (trunc_p_zero X h)

theorem mem_truncSub {n} {x : X} :
    x ∈ (X.truncSub n).space ↔ ∀ i, n < i → X.p i x = 0 ∧ X.p i (X.d x) = 0 := .rfl

theorem mem_truncSub_of_lt {n i} (h : i < n) {x} (hx : X.p i x = x) :
    x ∈ (X.truncSub n).space := by
  intro j hj
  rw [← hx, X.dp, X.pp, X.pp, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨rfl, rfl⟩

theorem mem_truncSub_of_cycle {n i} (h : i ≤ n) {x} (hx : X.p i x = x) (dx : X.d x = 0) :
    x ∈ (X.truncSub n).space := by
  intro j hj
  rw [dx, map_zero, ← hx, X.pp, ite_eq_right (by omega)]
  exact ⟨rfl, rfl⟩

theorem truncSub_mono : Monotone X.truncSub :=
  fun _ _ h _ hx i hi ↦ hx i (h.trans_lt hi)

/-- Truncation inclusion. -/
def truncIn (n : ℤ) : X.trunc n ⟶d X := (X.truncSub n).incl

@[simp] theorem truncIn_f (n x) : (X.truncIn n).f x = x.val := rfl

theorem truncIn_H {n i} (h : i ≤ n) : Bijective ((X.truncIn n).H i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨x, px, dx, rfl⟩ := (X.trunc n).exists_cls a
    rw [(X.truncIn n).H_cls i dx, (X.trunc n).cls_eq_zero px dx]
    intro e
    obtain ⟨y, py, dy⟩ := X.exists_primitive (i-1) (by omega) ((X.truncIn n).homog px)
      ((X.truncIn n).cycle dx) e
    exact ⟨⟨y, X.mem_truncSub_of_lt (by omega) py⟩, Subtype.ext dy⟩
  · intro a
    obtain ⟨x, px, dx, rfl⟩ := X.exists_cls a
    let y : X.trunc n := ⟨x, X.mem_truncSub_of_cycle h px dx⟩
    exact ⟨(X.trunc n).cls i y, (X.truncIn n).H_cls i (x := y) (Subtype.ext dx)⟩

theorem truncIn_through (n) : (X.truncIn n).Through (n+1) := by
  constructor
  · intro i _
    rcases le_or_gt i n with h | h
    · exact (X.truncIn_H h).1
    · exact fun _ _ _ ↦ (X.trunc_van h).elim ..
  · intro i hi
    exact (X.truncIn_H (by omega)).2

theorem truncIn_quasi (n) (h : ∀ i, n < i → X.Van i) : (X.truncIn n).Quasi := by
  intro i
  rcases le_or_gt i n with hi | hi
  · exact X.truncIn_H hi
  · exact ⟨fun _ _ _ ↦ (X.trunc_van hi).elim .., fun _ ↦ ⟨0, (h i hi).elim ..⟩⟩

variable {X} {Y Z : DC R}

theorem Hom.mem_truncSub (f : X ⟶d Y) (n)
    (x : X) (hx : x ∈ (X.truncSub n).space) :
    f.f x ∈ (Y.truncSub n).space := by
  intro i hi; simp [(hx i hi).1, (hx i hi).2]

def Hom.trunc (f : X ⟶d Y) (n : ℤ) : X.trunc n ⟶d Y.trunc n :=
  f.restrict _ _ (f.mem_truncSub n)

@[simp] theorem Hom.trunc_val (f : X ⟶d Y) (n) (x) :
    ((f.trunc n).f x).val = f.f x.val := rfl

@[simp] theorem trunc_id (X : DC R) (n) : X.id.trunc n = (X.trunc n).id := rfl

@[simp] theorem Hom.trunc_comp (g : Y ⟶d Z) (f : X ⟶d Y) (n) :
    (g.comp f).trunc n = (g.trunc n).comp (f.trunc n) := rfl

/-- Top class of a truncated cochain. -/
def topCycle (X : DC R) (n : ℤ) : X.trunc n →ₗ[R] X.cycles n :=
  ((X.p n).comp (X.truncIn n).f).codRestrict _ (fun x ↦
    ⟨X.pp_self n _, by simp [X.dp, (x.2 (n+1) (by omega)).2]⟩)

def truncOut (X : DC R) (n : ℤ) : X.trunc n ⟶d single n (X.H n) :=
  toSingle _ _ _ ((X.mkH n).comp (X.topCycle n))
    (fun _ ↦ congrArg (X.mkH n) (Subtype.ext (X.pp_self n _)))
    (fun x ↦ (X.mkH_eq_zero n _).mpr ⟨_, (X.pd n x.val).symm⟩)

theorem truncOut_f (X : DC R) (n x) :
    (X.truncOut n).f x = X.mkH n (X.topCycle n x) := rfl

theorem Hom.truncOut_natural (f : X ⟶d Y) (n) (x) :
    f.H n ((X.truncOut n).f x) = (Y.truncOut n).f ((f.trunc n).f x) := by
  rw [truncOut_f, truncOut_f, H_mkH]
  exact congrArg _ (Subtype.ext (f.p_f _ x.val).symm)

theorem truncOut_H_apply (X : DC R) (n a) :
    (X.truncOut n).H n a = singleEquiv n (X.H n) ((X.truncIn n).H n a) := by
  obtain ⟨x, -, dx, rfl⟩ := (X.trunc n).exists_cls a
  rw [(X.truncOut n).H_cls n dx, (X.truncIn n).H_cls n dx,
    X.cls_of n ((X.truncIn n).cycle dx)]
  rfl

theorem truncOut_H (X : DC R) (n) : Bijective ((X.truncOut n).H n) := by
  have e : ⇑((X.truncOut n).H n) = singleEquiv n (X.H n) ∘ (X.truncIn n).H n :=
    funext (X.truncOut_H_apply n)
  rw [e]
  exact (singleEquiv ..).bijective.comp (X.truncIn_H le_rfl)

theorem truncOut_quasi (X : DC R) (n) (h : ∀ i, i < n → X.Van i) :
    (X.truncOut n).Quasi := by
  intro i
  by_cases e : i = n
  · subst i; exact X.truncOut_H _
  have v : (X.trunc n).Van i := by
    rcases lt_or_gt_of_ne e with hi | hi
    · exact ⟨fun _ _ ↦ (X.truncIn_H hi.le).1 ((h i hi).elim ..)⟩
    · exact X.trunc_van hi
  exact ⟨fun _ _ _ ↦ v.elim .., fun _ ↦ ⟨0, (single_van _ _ _ e).elim ..⟩⟩

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
