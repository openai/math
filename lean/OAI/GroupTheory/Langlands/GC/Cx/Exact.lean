module

public import Mathlib.Algebra.Exact.Basic
public import OAI.GroupTheory.Langlands.GC.Cx.Complex

/-!
# Long exact sequence of concrete complexes
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Cx

variable {A B C : Cx} {i : ℕ}

/-- Short exact sequence of nonnegative complexes. -/
structure Exact (f : Hom A B) (g : Hom B C) : Prop where
  inj : ∀ i, Function.Injective (f.f i)
  exact : ∀ i, Function.Exact (f.f i) (g.f i)
  surj : ∀ i, Function.Surjective (g.f i)

namespace Exact

variable {f : Hom A B} {g : Hom B C} (h : Exact f g)
include h

theorem comp (x) : g.f i (f.f i x) = 0 := (h.exact i).apply_apply_eq_zero _

/-- Boundaries lift to boundaries. -/
theorem lift_boundary {x} (hx : x ∈ C.boundaries i) :
    ∃ b ∈ B.boundaries i, g.f i b = x := by
  cases i with
  | zero =>
    refine ⟨0, rfl, ?_⟩
    rwa [map_zero, eq_comm]
  | succ i =>
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := h.surj i y
    exact ⟨_, ⟨b,rfl⟩, (g.comm _ _).symm⟩

theorem exists_boundary_pair {x} (hx : C.d i x = 0) :
    ∃ b a, g.f i b = x ∧ B.d i b = f.f (i+1) a := by
  obtain ⟨b,rfl⟩ := h.surj i x
  rw [g.comm] at hx
  obtain ⟨a,ha⟩ := (h.exact _ _).mp hx
  exact ⟨b,a,rfl,ha.symm⟩

theorem cycle_left {a b} (hab : B.d i b = f.f (i+1) a) : A.d (i+1) a = 0 := by
  apply h.inj _
  rw [← f.comm, ← hab, d_d, map_zero]

private theorem exists_δ (i : ℕ) :
    ∃ δ : C.H i →+ A.H (i+1), ∀ x, C.d i x = 0 →
      ∀ b a, g.f i b = x → B.d i b = f.f (i+1) a → δ (C.cls x) = A.cls a := by
  have ex (x : C.cycles i) := h.exists_boundary_pair x.2
  choose bl al hb ha using ex
  have spec (x) (b a) (hg : g.f i b = x.1) (hab : B.d i b = f.f (i+1) a) :
      A.cls (al x) = A.cls a := by
    rw [A.cls_eq (h.cycle_left (ha x)) (h.cycle_left hab)]
    have hz : g.f i (bl x - b) = 0 := by rw [map_sub, hb, hg, sub_self]
    obtain ⟨y,hy⟩ := (h.exact i _).mp hz
    refine ⟨y, h.inj _ ?_⟩
    rw [← f.comm, hy, map_sub, map_sub, ha, hab]
  let π : C.cycles i →+ A.H (i+1) := AddMonoidHom.mk' (fun x ↦ A.cls (al x)) <| by
    intro x y
    rw [← A.cls_add (h.cycle_left (ha x)) (h.cycle_left (ha y))]
    apply spec _ (bl x + bl y)
    · rw [map_add, hb, hb]
      rfl
    · rw [map_add, ha, ha, map_add]

  have hπ (x : C.cycles i) (hx : x.1 ∈ C.boundaries i) : π x = 0 := by
    obtain ⟨b,hb',hg⟩ := h.lift_boundary hx
    have zb : B.d i b = f.f _ 0 := by rw [map_zero]; exact B.boundaries_le _ hb'
    exact (spec x b 0 hg zb).trans A.cls_zero
  refine ⟨lift π hπ, ?_⟩
  intro x hx b a hg hab
  rw [lift_cls _ _ hx]
  exact spec _ b a hg hab

/-- Connecting homomorphism. -/
def δ (h : Exact f g) (i : ℕ) : C.H i →+ A.H (i+1) :=
  (h.exists_δ i).choose

theorem δ_cls {x} (hx : C.d i x = 0)
    (b a) (hg : g.f i b = x) (hab : B.d i b = f.f (i+1) a) :
    h.δ i (C.cls x) = A.cls a :=
  (h.exists_δ i).choose_spec x hx b a hg hab

theorem exact_right (i : ℕ) : Function.Exact (g.h i) (h.δ i) := by
  intro x
  constructor
  · obtain ⟨x,hx,rfl⟩ := C.exists_cls x
    obtain ⟨b,a,hg,hab⟩ := h.exists_boundary_pair hx
    rw [h.δ_cls hx b a hg hab, A.cls_eq_zero (h.cycle_left hab)]
    rintro ⟨y,hy⟩
    have hz : B.d i (b-f.f i y) = 0 := by rw [map_sub, f.comm, hy, hab, sub_self]
    refine ⟨B.cls (b-f.f i y), ?_⟩
    rw [g.h_cls hz, map_sub, h.comp, sub_zero, hg]

  · rintro ⟨y,rfl⟩
    obtain ⟨y,hy,rfl⟩ := B.exists_cls y
    rw [g.h_cls hy, h.δ_cls (g.cycle hy) y 0 rfl (by rw [hy, map_zero]), A.cls_zero]

theorem exact_left (i : ℕ) : Function.Exact (h.δ i) (f.h (i+1)) := by
  intro x
  constructor
  · obtain ⟨a,ha,rfl⟩ := A.exists_cls x
    rw [f.h_cls ha, B.cls_eq_zero (f.cycle ha)]
    rintro ⟨b,hab⟩
    have hx : C.d i (g.f i b) = 0 := by rw [g.comm, hab, h.comp]
    exact ⟨_, h.δ_cls hx b a rfl hab⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,hy,rfl⟩ := C.exists_cls y
    obtain ⟨b,a,hg,hab⟩ := h.exists_boundary_pair hy
    rw [h.δ_cls hy b a hg hab, f.h_cls (h.cycle_left hab), ← hab, B.cls_d]

theorem inj_zero : Function.Injective (f.h 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨a,ha,rfl⟩ := A.exists_cls x
  rw [f.h_cls ha, B.cls_eq_zero (f.cycle ha), A.cls_eq_zero ha,
      mem_boundaries_zero, mem_boundaries_zero]
  exact fun hz ↦ h.inj _ (hz.trans (map_zero _).symm)

theorem exact_mid (i : ℕ) : Function.Exact (f.h i) (g.h i) := by
  intro x
  constructor
  · obtain ⟨x,hx,rfl⟩ := B.exists_cls x
    rw [g.h_cls hx, C.cls_eq_zero (g.cycle hx)]
    intro hb
    obtain ⟨b,hb',hg⟩ := h.lift_boundary hb
    have hz : g.f i (x-b) = 0 := by rw [map_sub, hg, sub_self]
    obtain ⟨y,hy⟩ := (h.exact i _).mp hz
    have hz' : B.d i b = 0 := B.boundaries_le _ hb'
    have hd : A.d i y = 0 := by
      apply h.inj _
      rw [← f.comm, hy, map_sub, hx, hz', sub_zero, map_zero]
    refine ⟨A.cls y, ?_⟩
    rw [f.h_cls hd, hy, B.cls_sub hx hz', (B.cls_eq_zero hz').mpr hb', sub_zero]
  · rintro ⟨y,rfl⟩
    obtain ⟨y,hy,rfl⟩ := A.exists_cls y
    rw [f.h_cls hy, g.h_cls (f.cycle hy), h.comp, C.cls_zero]

end Exact

end OAI.GroupTheory.Langlands.GC.Cx
