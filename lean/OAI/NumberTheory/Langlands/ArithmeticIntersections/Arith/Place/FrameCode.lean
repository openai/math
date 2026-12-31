module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.BT.Frame

/-!
# Total BT windows as reduced cuts

At any frame, identify total LMS window with the subobject lattice of
the corresponding `reduce`. Intertwines integral arrows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open BT

variable {R : Arith} [LMS.CompletionTheory.{0}] [R.Complete] (v : R.Place)

abbrev Wall (A : Row R.B) (w : PosReal) := BTWin (0 : v.Total A) w

variable {w : PosReal} {A : Row R.B}

/-- The zero-based window lattice. -/
lemma reads (x : v.Wall A w) :
    ∃ a : v.Lat A.bdl, a.pt = x.val.val.val :=
  (exists_pt_iff _).mpr (.of_le (s := 0) (t := w)
    (by rw [shift_zero]; exact x.val.lower)
    x.val.upper)

def read (x : v.Wall A w) : v.Lat A.bdl := (v.reads x).choose

lemma pt_read (x : v.Wall A w) :
    (v.read x).pt = x.val.val.val :=
  (v.reads x).choose_spec

def readAt (f : BT.Frame) (x : v.Wall A f.w) : v.Lat A.bdl :=
  BT.shift (v.read x) f.lo

lemma pt_readAt (f : BT.Frame) (x : v.Wall A f.w) :
    (v.readAt f x).pt = (f.make x).val := by
  rw [readAt, Lat.pt_shift, pt_read]
  rfl

def latWall (f : BT.Frame) (A : Row R.B) :
    v.Wall A f.w ≃o Set.Icc
      (v.scalarLat A.bdl (min f.lo f.hi)) (v.scalarLat A.bdl f.hi) where
  toFun x := ⟨v.readAt f x, by
    rw [Set.mem_Icc, ← Lat.pt_le, ← Lat.pt_le, Lat.pt_scalarLat,
      Lat.pt_scalarLat, pt_readAt, min_eq_left f.lo_lt_hi.le]
    exact f.has_make x⟩
  invFun a := f.view 0 ⟨a.val.pt⟩
  left_inv x := by
    change f.view 0 ⟨(v.readAt f x).pt⟩ = x
    rw [pt_readAt]
    exact BT.Frame.view_make x
  right_inv a := by
    have h : f.Has 0 (⟨a.val.pt⟩ : v.Total A) := by
      have ha := a.property
      rw [Set.mem_Icc, ← Lat.pt_le, ← Lat.pt_le, Lat.pt_scalarLat,
        Lat.pt_scalarLat] at ha
      rw (occs := .pos [1]) [min_eq_left f.lo_lt_hi.le] at ha
      exact ha
    apply Subtype.ext
    rw [← Lat.pt_inj, pt_readAt, h.make_view]
  map_rel_iff' := by
    intro x y
    change v.readAt f x ≤ v.readAt f y ↔ _
    rw [← Lat.pt_le, pt_readAt, pt_readAt]
    exact (show f.make x ≤ f.make y ↔ x ≤ y from BT.Frame.make_le_make)

def wallCode (f : BT.Frame) (A : Row R.B) :
    v.Wall A f.w ≃o Sb (v.reduce f.lo f.hi A.bdl.obj) :=
  (v.latWall f A).trans (v.growEquiv f.lo f.hi A.bdl).symm

lemma grow_code (f : BT.Frame) (x : v.Wall A f.w) :
    v.grow _ _ A.bdl (v.wallCode f A x) = v.readAt f x :=
  congrArg Subtype.val ((v.growEquiv f.lo f.hi A.bdl).apply_symm_apply _)

lemma pt_grow_code (f : BT.Frame) (x : v.Wall A f.w) :
    (v.grow _ _ A.bdl (v.wallCode f A x)).pt = (f.make x).val := by
  rw [grow_code, pt_readAt]

lemma len_code (f : BT.Frame) (x : v.Wall A f.w) :
    v.len (v.wallCode f A x).obj = f.w * Ranked.rk x := by
  have h := BT.Frame.rk_make x
  rw [Weight.rk_def, ← pt_grow_code, Lat.rank_pt, Weight.rk_def,
    Weight.val_zero, LMS.rk_zero, mul_zero, sub_zero, Weight.mass_eq,
    LMS.mass, Row.coe_dimPos, mul_div_cancel₀ _ A.dim_ne_zero, rank_grow,
    min_eq_left f.lo_lt_hi.le, Row.rank_bdl, mul_one] at h
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
