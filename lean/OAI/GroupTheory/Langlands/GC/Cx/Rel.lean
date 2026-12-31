module

public import Mathlib.Algebra.Group.PUnit
public import OAI.GroupTheory.Langlands.GC.Cx.Exact

/-!
# Relative complex
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Cx

variable {A B C D : Cx} {i : ℕ}

-- The match returning a function is deliberate: even after unfolding,
-- instance search can recover A when A.X reduces.
abbrev Prev (A : Cx) (i : ℕ) : Type :=
  (match i with
    | 0 => fun _ : Cx ↦ Unit
    | j+1 => fun B : Cx ↦ B.X j) A

instance (A : Cx) : ∀ i, AddCommGroup (A.Prev i)
  | 0 => inferInstanceAs <| AddCommGroup Unit
  | i+1 => inferInstanceAs <| AddCommGroup (A.X i)

def dPrev (A : Cx) : ∀ i, A.Prev i →+ A.X i
  | 0 => 0
  | i+1 => A.d i

@[simp] theorem dPrev_zero (x) : A.dPrev 0 x = 0 := rfl
@[simp] theorem dPrev_succ (x) : A.dPrev (i+1) x = A.d i x := rfl

@[simp] theorem d_prev (x) : A.d i (A.dPrev i x) = 0 := by
  cases i with
  | zero => exact map_zero _
  | succ => exact A.d_d _ _

theorem mem_boundaries_iff {x} :
    x ∈ A.boundaries i ↔ ∃ y, A.dPrev i y = x := by
  cases i with
  | zero => rw [mem_boundaries_zero]
            exact ⟨fun h ↦ ⟨(),h.symm⟩, fun ⟨_,h⟩ ↦ h.symm⟩
  | succ => rfl

def Hom.prev (f : Hom A B) : ∀ i, A.Prev i →+ B.Prev i
  | 0 => 0
  | i+1 => f.f i

theorem Hom.prev_succ (f : Hom A B) (x) :
    f.prev (i+1) x = f.f i x := rfl

theorem Hom.prev_comm (f : Hom A B) (x) :
    B.dPrev i (f.prev i x) = f.f i (A.dPrev i x) := by

  cases i with
  | zero => exact (map_zero _).symm
  | succ => exact f.comm _ _

/-- Fiber of a map of complexes, with differential (dx, f x - dy). -/
abbrev Hom.rel (f : Hom A B) : Cx where
  X i := A.X i × B.Prev i
  d i := AddMonoidHom.mk'
    (fun x ↦ (A.d i x.1, f.f i x.1 - B.dPrev i x.2))
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
      rw [add_sub_add_comm])
  d_d i x := by
    apply Prod.ext
    · exact A.d_d _ _
    · change f.f (i+1) (A.d i x.1) - B.d i (f.f i x.1 - B.dPrev i x.2) = 0
      rw [map_sub, f.comm, d_prev, sub_zero, sub_self]

namespace Hom

variable (f : Hom A B)

theorem rel_d (x) :
    f.rel.d i x = (A.d i x.1, f.f i x.1 - B.dPrev i x.2) := rfl

theorem rel_cycle (x) :
    f.rel.d i x = 0 ↔ A.d i x.1 = 0 ∧ f.f i x.1 = B.dPrev i x.2 := by
  rw [rel_d, Prod.ext_iff]
  change (_ ∧ _ - _ = 0) ↔ _
  rw [sub_eq_zero]
  rfl

/-- Map from relative to absolute cochains. -/
def relFst : Hom f.rel A where
  f _ := AddMonoidHom.fst _ _
  comm _ _ := rfl

theorem relFst_apply (x) : f.relFst.f i x = x.1 := rfl

def relIn (i : ℕ) : B.X i →+ f.rel.X (i+1) := AddMonoidHom.inr _ _

theorem relIn_apply (x) : f.relIn i x = (0,x) := rfl

theorem d_relIn (x) :
    f.rel.d (i+1) (f.relIn i x) = f.relIn (i+1) (-(B.d i x)) := by
  rw [relIn_apply, rel_d, relIn_apply]
  change (A.d (i+1) 0, f.f (i+1) 0 - B.d i x) = _
  rw [map_zero, map_zero, zero_sub]

theorem cycle_relIn {x} (hx : B.d i x = 0) :
    f.rel.d (i+1) (f.relIn i x) = 0 := by
  rw [d_relIn, hx, neg_zero, map_zero]

theorem cls_relIn_boundary {x} (hx : x ∈ B.boundaries i) :
    f.rel.cls (f.relIn i x) = 0 := by
  cases i with
  | zero => rw [(B.mem_boundaries_zero x).mp hx, map_zero, cls_zero]
  | succ i =>
    obtain ⟨y,rfl⟩ := hx
    have h := f.d_relIn (-y)
    rw [map_neg (B.d i), neg_neg] at h
    rw [← h, cls_d]

/-- Boundary into relative cohomology; no sign. -/
@[no_expose] def bd (i : ℕ) : B.H i →+ f.rel.H (i+1) :=
  mkLift (fun x ↦ f.rel.cls (f.relIn i x)) (by
    intro x y hx hy
    rw [map_add, f.rel.cls_add (f.cycle_relIn hx) (f.cycle_relIn hy)])
    fun _ hx ↦ f.cls_relIn_boundary hx

theorem bd_cls {x} (hx : B.d i x = 0) :
    f.bd i (B.cls x) = f.rel.cls (f.relIn i x) :=
  mkLift_cls _ _ _ hx

theorem rel_exact (i) : Function.Exact (f.relFst.h i) (f.h i) := by
  intro x
  constructor
  · obtain ⟨x,hx,rfl⟩ := A.exists_cls x
    rw [f.h_cls hx, B.cls_eq_zero (f.cycle hx), mem_boundaries_iff]
    rintro ⟨y,hy⟩
    have hz := (f.rel_cycle (x,y)).2 ⟨hx,hy.symm⟩
    exact ⟨_, f.relFst.h_cls hz⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz,rfl⟩ := f.rel.exists_cls y
    rw [f.relFst.h_cls hz, relFst_apply]
    obtain ⟨hx,hy⟩ := (f.rel_cycle z).1 hz
    rw [f.h_cls hx, B.cls_eq_zero (f.cycle hx), mem_boundaries_iff]
    exact ⟨_,hy.symm⟩

theorem rel_exact_bd (i) : Function.Exact (f.h i) (f.bd i) := by
  intro x
  constructor
  · obtain ⟨x,hx,rfl⟩ := B.exists_cls x
    rw [f.bd_cls hx, f.rel.cls_eq_zero (f.cycle_relIn hx), mem_boundaries_succ]
    rintro ⟨z,hz⟩
    rw [rel_d, relIn_apply, Prod.mk.injEq] at hz
    obtain ⟨ha,hb⟩ := hz
    refine ⟨A.cls z.1, ?_⟩
    rw [f.h_cls ha, B.cls_eq (f.cycle ha) hx, mem_boundaries_iff]
    exact ⟨z.2, by rw [← hb, sub_sub_cancel]⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,hy,rfl⟩ := A.exists_cls y
    rw [f.h_cls hy, f.bd_cls (f.cycle hy)]

    rw [f.rel.cls_eq_zero (f.cycle_relIn (f.cycle hy)), mem_boundaries_succ]
    refine ⟨(y,0), ?_⟩
    change (A.d i y, f.f i y - B.dPrev i 0) = (0, f.f i y)
    rw [hy, map_zero, sub_zero]

theorem rel_exact_fst (i) : Function.Exact (f.bd i) (f.relFst.h (i+1)) := by
  intro x
  constructor
  · obtain ⟨x,hx,rfl⟩ := f.rel.exists_cls x
    rw [f.relFst.h_cls hx, A.cls_eq_zero (f.relFst.cycle hx), mem_boundaries_succ,
        relFst_apply]
    rintro ⟨y,hy⟩
    have hz : B.d i (x.2 - f.f i y) = 0 := by
      rw [map_sub, f.comm, hy, ((f.rel_cycle x).mp hx).2]
      exact sub_self _
    refine ⟨B.cls (x.2 - f.f i y), ?_⟩
    rw [f.bd_cls hz, eq_comm, f.rel.cls_eq hx (f.cycle_relIn hz), mem_boundaries_succ]
    refine ⟨(y,0), ?_⟩
    apply Prod.ext
    · change A.d i y = x.1 - 0
      rw [hy, sub_zero]
    · change f.f i y - B.dPrev i 0 = x.2 - (x.2 - f.f i y)
      rw [map_zero, sub_zero, sub_sub_cancel]
  · rintro ⟨y,rfl⟩
    obtain ⟨y,hy,rfl⟩ := B.exists_cls y
    rw [f.bd_cls hy, f.relFst.h_cls (f.cycle_relIn hy)]
    exact A.cls_zero

theorem relFst_inj_zero : Function.Injective (f.relFst.h 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨x,hx,rfl⟩ := f.rel.exists_cls x
  rw [f.relFst.h_cls hx, A.cls_eq_zero (f.relFst.cycle hx), mem_boundaries_zero,
    f.rel.cls_eq_zero hx, mem_boundaries_zero]
  exact fun h ↦ Prod.ext h (by rfl)

/-- Functoriality of relative complexes in commutative squares. -/
def relMap (g : Hom C D) (a : Hom A C) (b : Hom B D)
    (h : ∀ i x, g.f i (a.f i x) = b.f i (f.f i x)) :
    Hom f.rel g.rel where
  f i := (a.f i).prodMap (b.prev i)
  comm i x := by
    change
      (C.d i (a.f i x.1), g.f i (a.f i x.1) - D.dPrev i (b.prev i x.2)) =
      (a.f _ (A.d i x.1), b.f i (f.f i x.1 - B.dPrev i x.2))
    rw [a.comm, b.prev_comm, h, map_sub]

theorem relMap_apply (g : Hom C D) (a : Hom A C) (b : Hom B D) (h) (x) :
    (f.relMap g a b h).f i x = (a.f i x.1, b.prev i x.2) := rfl

end Hom

theorem Exact.relMap {E F : Cx} {a : Hom A C} {b : Hom B D}
    {c : Hom C E} {d : Hom D F} (hx : Exact a c) (hy : Exact b d)
    (f : Hom A B) (g : Hom C D) (h : Hom E F) (p q) :
    Exact (f.relMap g a b p) (g.relMap h c d q) := by

  have haux (i) : Function.Exact (b.prev i) (d.prev i) := by
    cases i with
    | zero => exact fun _ ↦ ⟨fun _ ↦ ⟨(),rfl⟩, fun _ ↦ rfl⟩
    | succ => exact hy.exact _
  constructor
  · intro i x y hxy
    rw [Hom.relMap_apply, Hom.relMap_apply, Prod.mk.injEq] at hxy
    apply Prod.ext (hx.inj _ hxy.1)
    cases i with
    | zero => rfl
    | succ => exact hy.inj _ hxy.2
  · intro i x
    constructor
    · intro h0
      obtain ⟨y,h1⟩ := (hx.exact _ x.1).mp (congrArg Prod.fst h0)
      obtain ⟨z,h2⟩ := (haux _ x.2).mp (congrArg Prod.snd h0)
      exact ⟨(y,z), Prod.ext h1 h2⟩
    · rintro ⟨y,rfl⟩
      exact Prod.ext (hx.comp _) ((haux _).apply_apply_eq_zero _)
  · intro i x
    obtain ⟨y,h1⟩ := hx.surj _ x.1
    obtain ⟨z,h2⟩ : ∃ z, d.prev i z = x.2 := by
      cases i with
      | zero => exact ⟨(),rfl⟩
      | succ => exact hy.surj _ _
    exact ⟨(y,z), Prod.ext h1 h2⟩

end OAI.GroupTheory.Langlands.GC.Cx
