module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell
import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Axis

/-!
# Simplicial modules on a finite simplex

Faces nonempty. Chains indexed by face *size*.
We also use cochains on intervals: require faces to include I, use
only vertices in V. A required nonempty I corresponds to a kernel
of omission(s).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical

/-- Domain for nonempty faces of a fixed finite simplex. -/
structure Face (J s : Finset ℕ) : Prop where
  ne : s.Nonempty
  sub : s ⊆ J

structure Range (J I V s : Finset ℕ) : Prop extends Face J s where
  lo : I ⊆ s
  hi : s ⊆ V

/-- Modules on nonempty faces. -/
structure Easel (R : Type) [Ring R] (J : Finset ℕ) where
  obj (s) : Face J s → Ob R
  arr {s t : Finset ℕ} (a : s ⊆ t) (h k) : obj s h →ₗ[R] obj t k
  self {s} (h) (x : obj s h) : arr le_rfl h h x = x
  paste {s t u : Finset ℕ} (a : s ⊆ t) (b : t ⊆ u) (h k l) (x) :
    arr b k l (arr a h k x) = arr (a.trans b) h l x

namespace Easel

variable {R : Type} [Ring R] {J : Finset ℕ}
  {I V s t u : Finset ℕ} {i j : ℕ} {d : ℤ}
  (A : Easel R J)

abbrev cell (I V : Finset ℕ) : Cell R ℕ where
  live := Range J I V
  convex a b h k := ⟨⟨h.ne.mono a, b.trans k.sub⟩, h.lo.trans a, b.trans k.hi⟩
  X s h := single 0 (A.obj s h.toFace)
  res a h k := singleMap 0 _ _ (A.arr a h.toFace k.toFace)
  res_self _ h x := A.self h.toFace x
  res_res a b h k l x := A.paste a b h.toFace k.toFace l.toFace x

abbrev cx (I V) := (A.cell I V).total

/-- All faces. -/
abbrev whole := A.cx ∅ J

/-- Access to cochains as linear maps. -/
def get (h : Range J I V s) : A.cx I V →ₗ[R] A.obj s h.toFace where
  toFun x := x s ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext {x y : A.cx I V} (e : ∀ s (h : Range J I V s), A.get h x = A.get h y) :
    x = y := funext fun s => funext fun ⟨h⟩ => e s h

def cochain (f : ∀ s (h : Range J I V s), A.obj s h.toFace) : A.cx I V :=
  fun s h => f s h.down

@[simp] theorem at_cochain (f) (h : Range J I V s) :
    A.get h (A.cochain f) = f s h := rfl

theorem at_p (h : Range J I V s) (d x) :
    A.get h ((A.cx I V).p d x) = if d = #s then A.get h x else 0 :=
  (single_p 0 _ (d - #s) (A.get h x)).trans (if_congr sub_eq_zero rfl rfl)

theorem at_d (h : Range J I V s) (x) :
    A.get h ((A.cx I V).d x) =
      ∑ i ∈ s, if k : Range J I V (s.erase i) then
        Cell.sign s i • A.arr (erase_subset _ _) k.toFace h.toFace (A.get k x)
      else 0 := by
  have e : ((A.cell I V).X s h).d (x s ⟨h⟩) = 0 := rfl
  exact ((A.cell I V).total_d_live x s h).trans (by rw [e, smul_zero, add_zero]; rfl)

theorem ext_grade {x y : A.cx I V} (hx : (A.cx I V).p d x = x) (hy : (A.cx I V).p d y = y)
    (e : ∀ s (h : Range J I V s), d = #s → A.get h x = A.get h y) : x = y := by
  rw [← hx, ← hy]
  refine A.ext (fun s h => ?_)
  rw [A.at_p, A.at_p]; split; exact e s h ‹_›; rfl

theorem van_blank (h : ∀ s (h : Range J I V s), d = #s → Subsingleton (A.obj s h.toFace)) :
    (A.cx I V).Van d := by
  apply van_of
  intro x
  refine A.ext (fun s hs => ?_)
  rw [A.at_p, map_zero]; split
  · exact @Subsingleton.elim _ (h s hs ‹_›) _ _
  · rfl

theorem van_above (hd : (#V : ℤ) < d) : (A.cx I V).Van d :=
  A.van_blank (fun _ h e => by have := card_le_card h.hi; omega)

/-- Contraction in one axis, allowing for the missing empty face. -/
theorem van_axis (hi : i ∈ J) (hV : i ∈ V) (hI : i ∉ I)
    (hd : I.Nonempty ∨ d ≠ 1)
    (bij : ∀ s, i ∉ s → ∀ (h : Range J I V s) (k : Range J I V (insert i s)),
      Bijective (A.arr (subset_insert i s) h.toFace k.toFace)) :
    (A.cx I V).Van d := by
  refine ((A.cell I V).van_iff_axis i d).mpr ?_
  apply Cell.Hom.total_cone_van
  intro s
  by_cases e : s.Nonempty ∨ I.Nonempty
  · apply Cell.Hom.map_cone_van_of_same
    · refine and_congr_left' ?_
      change Range J I V s ↔ Range J I V (insert i s)
      constructor
      · intro h
        exact ⟨⟨insert_nonempty .., insert_subset hi h.sub⟩,
          h.lo.trans (subset_insert ..), insert_subset hV h.hi⟩
      · intro k
        have a := subset_insert i s
        have is : I ⊆ s := fun x hx =>
          (mem_insert.mp (k.lo hx)).resolve_left (ne_of_mem_of_not_mem hx hI)
        exact ⟨⟨e.elim id (·.mono is), a.trans k.sub⟩, is, a.trans k.hi⟩
    · intro h k
      rw [Cell.axis_app]
      exact Hom.quasi_iff _ |>.mp (Hom.quasi_of_bijective _ (bij _ h.2 h.1 k.1)) _
  · apply Hom.cone_van
    · apply (Cell.full_van_iff ..).mpr
      intro _
      apply single_van
      have d1 := hd.resolve_left (fun h => e (.inr h))
      have z : s = ∅ := not_nonempty_iff_eq_empty.mp (fun h => e (.inl h))
      simpa [z,sub_eq_zero] using d1
    · exact (Cell.full_van_iff ..).mpr (fun h => (e (.inl h.1.ne)).elim)

@[ext]
structure Pipe (A B : Easel R J) where
  app (s h) : A.obj s h →ₗ[R] B.obj s h
  comm {s t : Finset ℕ} (a : s ⊆ t) (h k x) :
    B.arr a h k (app s h x) = app t k (A.arr a h k x)

def id : A.Pipe A where
  app _ _ := .id
  comm _ _ _ _ := rfl

namespace Pipe

variable {A} {B C : Easel R J} (f : A.Pipe B) (g : B.Pipe C)
  {I' V' : Finset ℕ}

def comp (g : B.Pipe C) (f : A.Pipe B) : A.Pipe C where
  app s h := (g.app s h).comp (f.app s h)
  comm a h k x := by simp [comm]

/-- General construction of a map on complexes, allowing change of domain. -/
def shift (a : I' ⊆ I) (b : V' ⊆ V) : A.cx I V ⟶d B.cx I' V' :=
  (Cell.Hom.mkCompat (A.cell I V) (B.cell I' V')
    (fun e h k => ⟨⟨h.toFace,a.trans h.lo,e.trans k.hi⟩,
      ⟨k.toFace,h.lo.trans e,k.hi.trans b⟩⟩)
    (fun s h _ => singleMap 0 _ _ (f.app s h.toFace))
    (fun e h _ k _ => f.comm e h.toFace k.toFace)).total

theorem shift_get (a : I' ⊆ I) (b : V' ⊆ V) (h : Range J I V s) (k : Range J I' V' s) (x) :
    B.get k ((f.shift a b).f x) = f.app s h.toFace (A.get h x) := by
  simp only [get, LinearMap.coe_mk, AddHom.coe_mk, shift]
  erw [Cell.Hom.total_live _ x s h, Cell.Hom.mkCompat_app]
  rfl

theorem shift_zero (a : I' ⊆ I) (b : V' ⊆ V)
    (h : ¬Range J I V s) (k : Range J I' V' s) (x) :
    B.get k ((f.shift a b).f x) = 0 := by
  simp only [get, LinearMap.coe_mk, AddHom.coe_mk, shift]
  rw [Cell.Hom.total_f, Cell.Hom.map_dead _ h]
  rfl

def cx (I V) : A.cx I V ⟶d B.cx I V := f.shift le_rfl le_rfl

@[simp] theorem cx_get (h : Range J I V s) (x) :
    B.get h ((f.cx I V).f x) = f.app s h.toFace (A.get h x) :=
  f.shift_get _ _ h h x

abbrev whole : A.whole ⟶d B.whole := f.cx ∅ J

@[simp] theorem comp_cx (I V) : (g.comp f).cx I V = (g.cx I V).comp (f.cx I V) :=
  Hom.ext_apply (fun x => C.ext (fun _ _ => by
    rw [Hom.comp_f, LinearMap.comp_apply, cx_get, cx_get, cx_get]; rfl))

theorem cx_inj (h : ∀ s (k : Range J I V s), Injective (f.app s k.toFace)) :
    Injective (f.cx I V).f := fun x y e =>
  A.ext (fun s k => h s k (by rw [← cx_get, ← cx_get, e]))

theorem cx_range (y : B.cx I V)
    (h : ∀ s (k : Range J I V s), ∃ x, f.app s k.toFace x = B.get k y) :
    ∃ x, (f.cx I V).f x = y := by
  choose x e using h
  exact ⟨A.cochain x,B.ext (fun s k => by rw [cx_get]; exact e s k)⟩

theorem cx_surj (h : ∀ s (k : Range J I V s), Surjective (f.app s k.toFace)) :
    Surjective (f.cx I V).f := fun y => f.cx_range y (fun s k => h s k _)

theorem quasi (h : ∀ s (k : Range J I V s), Bijective (f.app s k.toFace)) :
    (f.cx I V).Quasi :=
  Hom.quasi_of_bijective _ ⟨f.cx_inj (fun s k => (h s k).1), f.cx_surj (fun s k => (h s k).2)⟩

theorem ses (h : ∀ s (k : Range J I V s), SES (f.app s k.toFace) (g.app s k.toFace)) :
    SES (f.cx I V).f (g.cx I V).f := by
  refine ⟨f.cx_inj (fun s k => (h s k).inj), fun y => ⟨?_,?_⟩,
    g.cx_surj (fun s k => (h s k).surj)⟩
  · intro e
    exact f.cx_range y (fun s k => ((h s k).ex _).mp (by rw [← cx_get,e,map_zero]))
  · rintro ⟨x,rfl⟩
    exact C.ext (fun s k => by rw [cx_get,cx_get,(h s k).zero,map_zero])

end Pipe

def require (I V) : A.cx I V ⟶d A.cx ∅ V := A.id.shift (empty_subset _) le_rfl

theorem require_get (h : Range J ∅ V s) (a : I ⊆ s) (x) :
    A.get h ((A.require I V).f x) = A.get ⟨h.toFace,a,h.hi⟩ x :=
  A.id.shift_get _ _ ⟨h.toFace,a,h.hi⟩ h x

theorem require_zero (h : Range J ∅ V s) (a : ¬ I ⊆ s) (x) :
    A.get h ((A.require I V).f x) = 0 :=
  A.id.shift_zero _ _ (fun k => a k.lo) h x

theorem require_range {x} :
    (∃ y, (A.require I V).f y = x) ↔
      ∀ s (h : Range J ∅ V s), ¬ I ⊆ s → A.get h x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ s h a; exact A.require_zero h a y
  · intro e
    refine ⟨A.cochain (fun _ h => A.get ⟨h.toFace,empty_subset _,h.hi⟩ x),
      A.ext (fun s h => ?_)⟩
    by_cases a : I ⊆ s
    · rw [A.require_get h a,A.at_cochain]
    · rw [A.require_zero h a,e s h a]

theorem require_inj : Injective (A.require I V).f := by
  intro x y e
  refine A.ext (fun s h => ?_)
  have k : Range J ∅ V s := ⟨h.toFace,empty_subset _,h.hi⟩
  rw [← A.require_get k h.lo, ← A.require_get k h.lo, e]

variable {V' V'' : Finset ℕ}

def restrict (b : V' ⊆ V) : A.cx ∅ V ⟶d A.cx ∅ V' := A.id.shift le_rfl b

theorem restrict_get (b : V' ⊆ V) (k : Range J ∅ V' s) (x) :
    A.get k ((A.restrict b).f x) = A.get ⟨k.toFace,k.lo,k.hi.trans b⟩ x :=
  A.id.shift_get _ _ ⟨k.toFace,k.lo,k.hi.trans b⟩ k x

theorem restrict_self : A.restrict (show V ⊆ V from le_rfl) = (A.cx ∅ V).id :=
  Hom.ext_apply (fun x => A.ext (fun _ k => A.restrict_get le_rfl k x))

theorem restrict_comp (b : V' ⊆ V) (c : V'' ⊆ V') :
    (A.restrict c).comp (A.restrict b) = A.restrict (c.trans b) :=
  Hom.ext_apply (fun _ => A.ext (fun _ _ => by
    rw [Hom.comp_f,LinearMap.comp_apply,restrict_get,restrict_get,restrict_get]))

theorem Pipe.restrict_comm {A B : Easel R J} (f : A.Pipe B) (b : V' ⊆ V) :
    (B.restrict b).comp (f.cx ∅ V) = (f.cx ∅ V').comp (A.restrict b) :=
  Hom.ext_apply (fun _ => B.ext (fun _ _ => by
    simp only [Hom.comp_f, LinearMap.comp_apply]
    rw [restrict_get,f.cx_get,f.cx_get,restrict_get]))

theorem restrict_surj (b : V' ⊆ V) : Surjective (A.restrict b).f :=
  fun x => ⟨A.cochain (fun s h => if a : s ⊆ V' then A.get ⟨h.toFace,h.lo,a⟩ x else 0),
    A.ext (fun _ k => by rw [restrict_get,at_cochain,dite_eq_left k.hi])⟩

theorem erase_short (V i) :
    Short (A.require {i} V) (A.restrict (erase_subset i V)) := by
  let b := erase_subset i V
  refine Short.ofSES ⟨A.require_inj,fun x => ?_,A.restrict_surj _⟩
  rw [Set.mem_range, A.require_range]
  constructor
  · intro h s k hi
    have k' : Range J ∅ (V.erase i) s :=
      ⟨k.toFace,k.lo, subset_erase.mpr ⟨k.hi,by simpa using hi⟩⟩
    rw [← A.restrict_get b k', h,map_zero]
  · intro h
    exact A.ext (fun s k => by
      rw [restrict_get,map_zero]
      exact h s _ (by simpa using (subset_erase.mp k.hi).2))

theorem erase_bij (h : (A.cx {i} V).Van d) (h' : (A.cx {i} V).Van (d+1)) :
    Bijective ((A.restrict (erase_subset i V)).H d) := by
  have q (x y) (e : x+1=y) (hv : (A.cx {i} V).Van y) :=
    (Hom.cone_van_iff _ x y e).mp (((A.erase_short V i).cone_van_second x).mpr (e.symm ▸ hv))
  exact ⟨(q (d-1) d (by omega) h).2, (q d (d+1) rfl h').1⟩

theorem restrict_quasi (a : V' ⊆ V)
    (h : ∀ U, V' ⊆ U → U ⊆ V → ∀ i ∈ U, i ∉ V' → ∀ d, (A.cx {i} U).Van d) :
    (A.restrict a).Quasi := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases a.eq_or_lt with rfl|hlt
    · rw [restrict_self]
      exact Hom.quasi_of_bijective _ bijective_id
    obtain ⟨i,hi,ni⟩ := exists_of_ssubset hlt
    have b := erase_subset i V
    have c := subset_erase.mpr ⟨a,ni⟩
    rw [← restrict_comp A b c]
    exact (ih _ (erase_ssubset hi) c (fun U p q => h U p (q.trans b))).comp
      (fun _ => A.erase_bij (h V a le_rfl i hi ni _) (h V a le_rfl i hi ni _))

/-- Omission pieces vanish in degree d. -/
def Thin (d : ℤ) := ∀ I : Finset ℕ, I.Nonempty → I ⊆ J → (A.cx I J).Van d

private theorem square_bij {W X Y Z : DC R}
    {f : W ⟶d X} {g : Y ⟶d Z} {a : W ⟶d Y} {b : X ⟶d Z}
    (e : b.comp f = g.comp a) (ha : Bijective (a.H d)) (hb : Bijective (b.H d))
    (hg : Bijective (g.H d)) : Bijective (f.H d) := by
  apply (hb.of_comp_iff' _).mp
  change Bijective ((b.H d).comp (f.H d))
  rw [← Hom.comp_H,e,Hom.comp_H]
  exact hg.comp ha

theorem Pipe.whole_bij {A B : Easel R J} (f : A.Pipe B) (hi : i ∈ J)
    (ha : A.Thin d) (ha' : A.Thin (d+1)) (hb : B.Thin d) (hb' : B.Thin (d+1))
    (bij : ∀ s (h : Face J s), i ∉ s → Bijective (f.app s h)) :
    Bijective (f.whole.H d) := by
  let a := erase_subset i J
  have restrict (C : Easel R J) (hc : C.Thin d) (hc' : C.Thin (d+1)) :=
    C.erase_bij (hc _ (singleton_nonempty _) (singleton_subset_iff.mpr hi))
      (hc' _ (singleton_nonempty _) (singleton_subset_iff.mpr hi))
  exact square_bij (f.restrict_comm a) (restrict A ha ha') (restrict B hb hb')
    (f.quasi (fun s k => bij s _ (subset_erase.mp k.hi).2) d)

/-- Primitive supported on faces containing I. -/
def Supported (I : Finset ℕ) (x : A.whole) :=
  ∀ s (h : Range J ∅ J s), ¬ I ⊆ s → A.get h x = 0

theorem primitive (h : A.Thin d) (hi : I.Nonempty) (hj : I ⊆ J)
    {x} (px : A.whole.p d x = x) (dx : A.whole.d x = 0) (sx : A.Supported I x) :
    ∃ y, A.Supported I y ∧ A.whole.d y = x := by
  obtain ⟨x,rfl⟩ := A.require_range.mpr sx
  have p : (A.cx I J).p d x = x := by
    apply A.require_inj; rw [← Hom.p_f]; exact px
  have e : (A.cx I J).d x = 0 := by
    apply A.require_inj; rw [← Hom.d_f,map_zero]; exact dx
  obtain ⟨y,rfl⟩ := (van_iff _ _).mp (h I hi hj) x p e
  exact ⟨_,A.require_range.mp ⟨y,rfl⟩,(A.require I J).d_f y⟩

end Easel

theorem Face.range {J s} (h : Face J s) : Range J ∅ J s := ⟨h,empty_subset _,h.sub⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
