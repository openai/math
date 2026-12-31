module
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Truncate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Detect
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Range

/-! # Cubes with pure corners -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell

variable {R : Type} [Ring R]

/-- Reindex a single cohomology group. -/
theorem H_regrade {A : Ob R} (x y : DCData A) (i j : ℤ)
    (hd : ∀ z, x.d z = y.d z) (hp : ∀ z, x.p i z = y.p j z) :
    (DC.mk A x).H i = (DC.mk A y).H j := by
  have e : (DC.mk A x).cycles i = (DC.mk A y).cycles j := by
    ext z
    change (x.p i z = z ∧ x.d z = 0) ↔ y.p j z = z ∧ y.d z = 0
    rw [hp, hd]
  exact congrArg₂ (fun (L : Submodule R A) (d : A →ₗ[R] A) =>
    Ob.of R (L ⧸ d.range.comap L.subtype)) e (LinearMap.ext hd)

section
variable {X Y Z : DC R}

lemma H_refl (f : X ⟶d X) (h : ∀ x, f.f x = x) (i) (x) : f.H i x = x := by
  have : f = X.id := by ext; apply h
  simp [this]

lemma H_trans (f : X ⟶d Y) (g : Y ⟶d Z) (w : X ⟶d Z)
    (h : ∀ x, g.f (f.f x) = w.f x) (i) (x) :
    g.H i (f.H i x) = w.H i x := by
  have : w = g.comp f := by ext; symm; apply h
  rw [this, Hom.comp_H]; rfl

lemma H_square {T : DC R} (f : X ⟶d Y) (g : Y ⟶d Z) (u : X ⟶d T) (v : T ⟶d Z)
    (h : ∀ x, g.f (f.f x) = v.f (u.f x)) (i) (x) :
    g.H i (f.H i x) = v.H i (u.H i x) := by
  rw [H_trans f g (v.comp u) h, Hom.comp_H]; rfl
end

variable (C : Cell R ℕ) (n : ℤ)

/-- Take cohomology degree `n` on corners; place it at single degree `m`. -/
abbrev layer (m : ℤ := 0) : Cell R ℕ where
  live := C.live
  convex := C.convex
  X s h := single m ((C.X s h).H n)
  res a h k := singleMap m _ _ ((C.res a h k).H n)
  res_self s h := H_refl _ (C.res_self s h) n
  res_res a b h k l := H_trans _ _ _ (C.res_res a b h k l) n

lemma layer_p (m i : ℤ) (x : (layer C n m).total) (s : Finset ℕ) :
    (layer C n m).total.p i x s = if i = m + s.card then x s else 0 := by
  funext h
  rw [Cell.total_p]
  change (single m _).p _ _ = _
  simp only [single_p, sub_eq_iff_eq_add]
  split <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma layer_d (m : ℤ) (x : (layer C n m).total) (s : Finset ℕ) (h : C.live s) :
    (layer C n m).total.d x s ⟨h⟩ =
      ∑ i ∈ s, if k : C.live (s.erase i) then
        Cell.sign s i • (C.res (Finset.erase_subset ..) k h).H n
          (x (s.erase i) ⟨k⟩) else 0 := by
  rw [Cell.total_d_live]
  simp [layer]

lemma layer_regrade (i j : ℤ) (e : n+i = j) :
    (layer C n).total.H i = (layer C n n).total.H j := by
  refine H_regrade (layer C n).total.ops (layer C n n).total.ops i j ?_ ?_
  · intro x
    funext s ⟨h⟩
    exact (layer_d C n 0 x s h).trans (layer_d C n n x s h).symm
  intro x
  funext s
  change (layer C n).total.p i x s = (layer C n n).total.p j x s
  simp only [layer_p, ← e, zero_add, add_right_inj]

abbrev shaded : Cell R ℕ where
  live := C.live
  convex := C.convex
  X s h := (C.X s h).trunc n
  res a h k := (C.res a h k).trunc n
  res_self s h x := Subtype.ext (C.res_self s h x.val)
  res_res a b h k l x := Subtype.ext (C.res_res a b h k l x.val)

def come : shaded C n ⟶c C :=
  .mkCompat _ _ (fun _ h k => ⟨h,k⟩) (fun s h _ => (C.X s h).truncIn n)
    (by intros; rfl)

def depart : shaded C n ⟶c layer C n n :=
  .mkCompat _ _ (fun _ h k => ⟨h,k⟩) (fun s h _ => (C.X s h).truncOut n)
    (fun a h _ k _ => (C.res a h k).truncOut_natural n)

def Clear : Prop := ∀ s h, (C.X s h).Pure n

variable {C n}

lemma Clear.come_quasi (p : Clear C n) :
    (come C n).total.Quasi := by
  refine Cell.Hom.total_quasi_of_same _ (fun _ => .rfl) ?_
  intro s h k
  simp only [come, Cell.Hom.mkCompat_app]
  exact DC.truncIn_quasi _ n (fun i hi => p _ _ _ hi.ne')

set_option backward.isDefEq.respectTransparency.types false in
lemma Clear.depart_quasi (p : Clear C n) :
    (depart C n).total.Quasi := by
  refine Cell.Hom.total_quasi_of_same _ (fun _ => .rfl) ?_
  intro s h k
  simp only [depart, Cell.Hom.mkCompat_app]
  exact DC.truncOut_quasi _ n (fun i hi => p _ _ _ hi.ne)

theorem Clear.total (p : Clear C n) (i j : ℤ) (e : n+i = j) :
    Nonempty ((layer C n).total.H i ≃ₗ[R] C.total.H j) := by
  rw [layer_regrade C n i j e]
  exact ⟨(p.depart_quasi.equiv j).symm.trans (p.come_quasi.equiv j)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
