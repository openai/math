module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LES

/-! # Gaps in relative cohomology -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx

open Function

variable {A B C A' B' C' : Cx}

/-- Says relative cohomology in degree n vanishes. -/
structure Hom.Gap (u : A.Hom B) (n : ℕ) : Prop where
  inj : Injective (u.H n)
  surj : ∀ {i}, n = i+1 → Surjective (u.H i)

lemma Hom.qi_iff (u : A.Hom B) : u.QI ↔ ∀ n, u.Gap n :=
  ⟨fun h n => ⟨(h n).1, fun {i} _ => (h i).2⟩,
   fun h n => ⟨(h n).inj, (h _).surj rfl⟩⟩

lemma comm_H {u : A.Hom B} {v : B.Hom B'} {f : A.Hom A'} {g : A'.Hom B'}
    (h : ∀ i x, g.f i (f.f i x) = v.f i (u.f i x))
    (i : ℕ) (x : A.H i) :
    g.H i (f.H i x) = v.H i (u.H i x) := by
  induction x using Cx.induction
  simp only [Hom.H_cls]
  exact B'.cls_congr (h ..)

lemma SES.gap {f : A.Hom B} {g : B.Hom C} {f' : A'.Hom B'} {g' : B'.Hom C'}
    (s : SES f g) (s' : SES f' g') {u : A.Hom A'} {v : B.Hom B'} {w : C.Hom C'}
    (hu : ∀ i x, f'.f i (u.f i x) = v.f i (f.f i x))
    (hv : ∀ i y, g'.f i (v.f i y) = w.f i (g.f i y))
    {n : ℕ} (ha : u.Gap n) (hc : w.Gap n) :
    v.Gap n where
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨a, rfl⟩ := (s.exact_middle n b).mp (hc.inj (by rw [← comm_H hv, hb, map_zero, map_zero]))
    rw [← comm_H hu] at hb
    cases n with
    | zero =>
      have h : a = 0 := ha.inj (s'.injective (by rw [hb, map_zero, map_zero]))
      rw [h, map_zero]
    | succ i =>
      obtain ⟨c', hc'⟩ := (s'.exact_left i _).mp hb
      obtain ⟨c, rfl⟩ := hc.surj rfl c'
      rw [s.naturality s' u v w hu hv] at hc'
      exact (s.exact_left i a).mpr ⟨c, ha.inj hc'⟩
  surj := by
    rintro i rfl b'
    obtain ⟨c, hc'⟩ := hc.surj rfl (g'.H i b')
    have h : s.δ i c = 0 := ha.inj (by
      rw [← s.naturality s' u v w hu hv, hc', map_zero]
      exact (s'.exact_right i _).mpr ⟨_, rfl⟩)
    obtain ⟨b, rfl⟩ := (s.exact_right i c).mp h
    obtain ⟨a', ha'⟩ := (s'.exact_middle i (b' - v.H i b)).mp
      (by rw [map_sub, comm_H hv, hc', sub_self])
    obtain ⟨a, rfl⟩ := ha.surj rfl a'
    exact ⟨f.H i a + b, by rw [map_add, ← comm_H hu, ha', sub_add_cancel]⟩

/-! ## Shift -/

@[instance_reducible]
def shiftX (A : Cx) : ℕ → Ab
  | 0 => .of PUnit
  | i+1 => A.X i

/-- Up one cohomological degree (shift by -1). -/
@[instance_reducible]
def shift (A : Cx) : Cx where
  X := A.shiftX
  d
    | 0 => 0
    | i+1 => -A.d i
  d_d i x := by
    cases i with
    | zero => simp
    | succ i => simp; exact A.d_d ..

@[simp] lemma shift_d_zero : A.shift.d 0 = 0 := rfl

lemma shift_d_succ (i) : A.shift.d (i+1) = -A.d i := rfl

@[instance_reducible]
def Hom.shift (u : A.Hom B) : A.shift.Hom B.shift where
  f
    | 0 => 0
    | i+1 => u.f i
  comm i x := by
    cases i with
    | zero => simp
    | succ i =>
      change -(B.d i (u.f i x)) = u.f _ (-(A.d i x))
      rw [u.comm, map_neg]

def unshiftH (A : Cx) (i : ℕ) : A.shift.H (i+1) →+ A.H i :=
  A.shift.lift
    ((A.π i).comp ((A.shift.cycles (i+1)).subtype.codRestrict _
      (fun x => neg_eq_zero.mp x.2)))
    (by
      intro x
      cases i with
      | zero => exact A.cls_zero
      | succ i =>
        apply Eq.trans _ (A.cls_d (i := i) (-x))
        exact A.cls_congr (map_neg (A.d i) x).symm)

@[simp] lemma unshiftH_cls {i} (x) (hx) :
    A.unshiftH i (A.shift.cls x hx) = A.cls x (neg_eq_zero.mp hx) := rfl

lemma unshiftH_bijective (A : Cx) (i) : Bijective (A.unshiftH i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c
    induction c using Cx.induction with
    | cls x hx =>
      rw [unshiftH_cls]
      intro h
      cases i with
      | zero =>
        obtain rfl := A.eq_zero_of_cls h
        exact A.shift.cls_zero
      | succ i =>
        obtain ⟨y, rfl⟩ := A.exact_of_cls h
        apply Eq.trans _ (A.shift.cls_d (i := i+1) (-y))
        exact A.shift.cls_congr (by rw [shift_d_succ, AddMonoidHom.neg_apply, map_neg, neg_neg])
  · intro c
    induction c using Cx.induction with
    | cls x hx => exact ⟨A.shift.cls x (neg_eq_zero.mpr hx), rfl⟩

lemma Hom.unshiftH_shift (u : A.Hom B) (i : ℕ) (c) :
    B.unshiftH i (u.shift.H (i+1) c) = u.H i (A.unshiftH i c) := by
  induction c using Cx.induction
  rfl

instance (A : Cx) : Subsingleton (A.shift.H 0) where
  allEq x y := by
    induction x using Cx.induction
    induction y using Cx.induction
    rfl

lemma Hom.shift_gap_zero (u : A.Hom B) : u.shift.Gap 0 where
  inj := fun _ _ _ => Subsingleton.elim _ _
  surj := by simp

lemma Hom.Gap.shift {u : A.Hom B} {i} (h : u.Gap i) : u.shift.Gap (i+1) where
  inj := fun _ _ e => (unshiftH_bijective _ _).1
    (h.inj (by rw [← unshiftH_shift, ← unshiftH_shift, e]))
  surj := by
    intro l e
    obtain rfl := Nat.succ.inj e
    cases i with
    | zero => exact fun _ => ⟨0, Subsingleton.elim _ _⟩
    | succ i =>
      intro c
      obtain ⟨x, hx⟩ := h.surj rfl (B.unshiftH i c)
      obtain ⟨y, rfl⟩ := (unshiftH_bijective _ _).2 x
      rw [← unshiftH_shift] at hx
      exact ⟨y, (unshiftH_bijective _ _).1 hx⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx
