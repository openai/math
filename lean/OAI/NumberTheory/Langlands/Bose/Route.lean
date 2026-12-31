module

public import OAI.NumberTheory.Langlands.Bose.Excess
import Mathlib.Data.Fintype.BigOperators

/-! # Paths of tap claims -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


structure Route where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  f : I → Fan Space

attribute [instance] Route.finite Route.nonempty

namespace Route

def prof (C : Route) (z : Space) := Finset.univ.inf' Finset.univ_nonempty
  (fun i => (C.f i).prof z)

def single (f : Fan Space) : Route := ⟨Unit, fun _ => f⟩

instance : Add Route := ⟨fun C D => ⟨C.I ⊕ D.I, Sum.elim C.f D.f⟩⟩

theorem prof_le (C : Route) (i : C.I) : C.prof ≤ (C.f i).prof :=
  fun z => Finset.inf'_le (fun i => (C.f i).prof z) (Finset.mem_univ i)

theorem le_iff (C : Route) {z b} : b ≤ C.prof z ↔ ∀ i, b ≤ (C.f i).prof z := by
  simp [prof]

theorem exists_eq (C : Route) (z) : ∃ i, C.prof z = (C.f i).prof z := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (C.f i).prof z)
  exact ⟨i, h⟩

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem prof_single (f) : (single f).prof = f.prof := by ext; simp [single, prof]

@[simp] theorem prof_add (C D : Route) : (C+D).prof = C.prof ⊓ D.prof := by
  ext z
  apply eq_of_forall_le_iff
  intro
  rw [Pi.inf_apply, le_min_iff, le_iff, le_iff, le_iff]
  exact Sum.forall


theorem pl (C : Route) : IsPL C.prof := by
  unfold prof
  simp_rw [Finset.inf'_univ_eq_ciInf]
  exact IsPL.iInf (u := fun i => (C.f i).prof) (fun i => (C.f i).pl)

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]

def Has (C : Route) (σ : Stage Space K) (s : Back Space K A) (x : Sheet Space A) (y : A) : Prop :=
  ∃ u : C.I → A, ∑ i, u i = y ∧ ∀ i, Covers σ s x (u i) (C.f i)

namespace Has

variable {C D : Route} {σ : Stage Space K} {s : Back Space K A}
  {x : Sheet Space A} {y y' : A}

set_option backward.isDefEq.respectTransparency.types false in
theorem single {f} (h : Covers σ s x y f) : (Route.single f).Has σ s x y :=
  ⟨fun _ => y, by simp [Route.single], fun _ => h⟩

theorem zero : C.Has σ s x 0 := ⟨fun _ => 0, by simp, fun _ => Covers.zero⟩

theorem left (h : C.Has σ s x y) (z) : C.Has σ s (z*x) y := by
  obtain ⟨u, e, h⟩ := h; exact ⟨u, e, fun _ => (h _).left z⟩

theorem right (h : C.Has σ s x y) (z) : C.Has σ s (x*z) y := by rw [mul_comm]; exact h.left _

theorem neg (h : C.Has σ s x y) : C.Has σ s x (-y) := by
  obtain ⟨u, e, h⟩ := h; exact ⟨fun i => -u i, by rw [Finset.sum_neg_distrib, e], fun _ => (h _).neg⟩

theorem add (h : C.Has σ s x y) (g : D.Has σ s x y') : (C+D).Has σ s x (y+y') := by
  obtain ⟨u, e, h⟩ := h
  obtain ⟨v, e', g⟩ := g
  exact ⟨Sum.elim u v,
    (Fintype.sum_sum_type (Sum.elim u v)).trans (congrArg₂ (· + ·) e e'), Sum.forall.mpr ⟨h, g⟩⟩

end Has

end Route
end OAI.NumberTheory.Langlands.Bose
