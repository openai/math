module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Pi

/-!
# Adic completion at one shift

Inverse limit of slots at multiples of a cut. No injectivity hypothesis is needed
for the basic completion properties (completion idempotent, same quotients).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {m n : ℕ} {a : Cut T}

/-- Refinement along multiples of a cut. -/
theorem Refines.nsmul (a : Cut T) (h : m ≤ n) : Refines [m • a] [n • a] :=
  .singleton (nsmul_le_nsmul_left zero_le h)

/-- Compatible families in the defining tower for completion. -/
def compCone (X : Space C T) (a : Cut T) :
    Subspace (pi (fun n : ℕ => X.slot [n • a])) where
  group :=
    { carrier := {x | ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
        X.res (.nsmul a h) (proj n x) = proj m x}
      zero_mem' := by intro m n h; simp
      add_mem' := by
        intro x y hx hy m n h
        rw [map_add, map_add, hx h, hy h, map_add]
      neg_mem' := by
        intro x hx m n h
        rw [map_neg, map_neg, hx h, map_neg] }
  shift_mem b x hx := by
    intro m n h
    rw [proj_shift, Map.map_shift, hx h, proj_shift]
  peek_mem hle t x hx := by
    intro m n h
    rw [proj_peek, (degree_res ..).peek, hx h, proj_peek]

/-- Adic completion. -/
def compAt (X : Space C T) (a : Cut T) : Space C T := (X.compCone a).sub

/-- Evaluation out of completion. -/
def ev (X : Space C T) (a : Cut T) (n : ℕ) : Map (X.compAt a) (X.slot [n • a]) :=
  (proj n).comp (X.compCone a).incl

theorem degree_ev (X : Space C T) (a n) : (X.ev a n).Degree 0 :=
  (degree_proj _ n).comp_zero (X.compCone a).degree_incl

theorem res_ev (h : m ≤ n) (x : X.compAt a) :
    X.res (.nsmul a h) (X.ev a n x) = X.ev a m x :=
  (X.compCone a).incl_mem x h

theorem comp_ext {x y : X.compAt a} (h : ∀ n, X.ev a n x = X.ev a n y) : x = y :=
  (X.compCone a).injective_incl (pi_ext h)

/-- Build an element of completion. -/
def compMk (X : Space C T) (a : Cut T) (x : ∀ n : ℕ, X.slot [n • a])
    (h : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), X.res (.nsmul a h) (x n) = x m) : X.compAt a :=
  ⟨piMk _ x, h⟩

@[simp] theorem ev_compMk (x : ∀ n : ℕ, X.slot [n • a]) (h) (n) :
    X.ev a n (X.compMk a x h) = x n := rfl

/-- Map into completion by additional compatible maps. -/
def compLift (f : ∀ n : ℕ, Map Y (X.slot [n • a]))
    (h : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) y, X.res (.nsmul a h) (f n y) = f m y) :
    Map Y (X.compAt a) :=
  (X.compCone a).lift (piLift f) fun y _ _ hm => h hm y

@[simp] theorem ev_compLift (f : ∀ n : ℕ, Map Y (X.slot [n • a])) (h) (y n) :
    X.ev a n (compLift f h y) = f n y := rfl

theorem degree_compLift {f : ∀ n : ℕ, Map Y (X.slot [n • a])}
    (hd : ∀ n, (f n).Degree d) (h) : (compLift f h).Degree d :=
  (X.compCone a).degree_lift (degree_piLift hd) _

/-- Map to completion. -/
def toComp (X : Space C T) (a : Cut T) : Map X (X.compAt a) :=
  compLift (fun _ => X.π _) fun _ _ h x => res_π (.nsmul a h) x

@[simp] theorem ev_toComp (x : X) (a n) :
    X.ev a n (X.toComp a x) = X.π [n • a] x := rfl

theorem degree_toComp (X : Space C T) (a) : (X.toComp a).Degree 0 :=
  degree_compLift (fun _ => X.degree_π _) _

theorem surjective_ev (X : Space C T) (a n) : Surjective (X.ev a n) := by
  intro y
  obtain ⟨x, rfl⟩ := X.surjective_π [n • a] y
  exact ⟨_, ev_toComp ..⟩

/-- Build a limit from an inductive approximation relation. -/
theorem approx (a : Cut T) (P : ℕ → X → Prop) (base : ∃ x, P 0 x)
    (step : ∀ i x, P i x → ∃ z, P (i+1) z ∧ X.π [i • a] z = X.π [i • a] x) :
    ∃ y : X.compAt a, ∀ i, ∃ x, P i x ∧ X.ev a i y = X.π [i • a] x := by
  let g : ∀ i, {x // P i x} :=
    Nat.rec ⟨base.choose, base.choose_spec⟩ fun i x =>
      ⟨(step i x x.prop).choose, (step i x x.prop).choose_spec.1⟩
  have hg i : X.π [i • a] (g (i+1)).val = X.π [i • a] (g i).val :=
    (step i (g i).val (g i).prop).choose_spec.2
  refine ⟨X.compMk a (fun i => X.π _ (g i).val) ?_, fun i => ⟨_, (g i).prop, rfl⟩⟩
  intro i j h
  rw [res_π]
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    have he := congrArg (X.res (.nsmul a h)) (hg j)
    rw [res_π, res_π] at he
    exact he.trans ih

namespace Map

/-- Map on completions. -/
def compAt (f : Map X Y) (a : Cut T) : Map (X.compAt a) (Y.compAt a) :=
  compLift (fun n => (f.slot _).comp (X.ev a n)) (by
    intro m n h x
    simp only [comp_apply]
    rw [← slot_res, res_ev h])

@[simp] theorem ev_compAt (f : Map X Y) (a n) (x) :
    Y.ev a n (f.compAt a x) = f.slot [n • a] (X.ev a n x) := rfl

theorem Degree.compAt {f : Map X Y} (h : f.Degree d) (a : Cut T) : (f.compAt a).Degree d :=
  degree_compLift (fun n => (h.slot _).comp_zero (X.degree_ev a n)) _

@[simp] theorem compAt_toComp (f : Map X Y) (a) (x) :
    f.compAt a (X.toComp a x) = Y.toComp a (f x) :=
  comp_ext fun _ => f.slot_π _ x

theorem compAt_comp (g : Map Y Z) (f : Map X Y) (a) :
    (g.comp f).compAt a = (g.compAt a).comp (f.compAt a) :=
  ext fun _ => comp_ext fun _ => by simp [slot_comp]

@[simp] theorem compAt_id (X : Space C T) (a) : (Map.id X).compAt a = Map.id _ :=
  ext fun _ => comp_ext fun _ => by simp

@[simp] theorem compAt_zero (a) : (0 : Map X Y).compAt a = 0 :=
  ext fun _ => comp_ext fun _ => by simp

theorem compAt_add (f g : Map X Y) (a) : (f + g).compAt a = f.compAt a + g.compAt a :=
  ext fun _ => comp_ext fun _ => by simp [slot_add]

@[simp] theorem compAt_shift (X : Space C T) (b a) :
    (X.shift b).compAt a = (X.compAt a).shift b :=
  ext fun _ => comp_ext fun _ => by rw [ev_compAt, slot_shift, map_shift]

/-- Lifting one extra digit on a ball suffices to lift in the completion. -/
theorem exists_compAt (f : Map X Y) (y : Y.compAt a) (n : ℕ)
    (hl : ∀ v, ∃ u w, Y.shift (n • a) v = f u + Y.shift ((n + 1) • a) w)
    (h0 : ∃ x, Y.π [n • a] (f x) = Y.ev a n y) :
    ∃ x, f.compAt a x = y := by
  let P (i : ℕ) (x : X) := Y.π [(n+i) • a] (f x) = Y.ev a (n+i) y
  have step (i) (x) (hx : P i x) : ∃ z, P (i+1) z ∧ X.π [i • a] z = X.π [i • a] x := by
    obtain ⟨v', hv'⟩ := Y.surjective_π _ (Y.ev a (n + (i+1)) y)
    have hv0 : Y.π [(n+i) • a] (v' - f x) = 0 := by
      rw [map_sub, sub_eq_zero]
      refine Eq.trans ?_ hx.symm
      rw [← res_ev (show n+i ≤ n+(i+1) by omega), ← hv', res_π]
    obtain ⟨v, hv⟩ := (π_singleton_eq_zero _).mp hv0
    obtain ⟨u, w, huw⟩ := hl v
    refine ⟨x + X.shift (i • a) u, ?_, by rw [map_add, π_shift (by simp), add_zero]⟩
    unfold P
    rw [← hv', map_add f, f.map_shift]
    have he : v' = f x + (Y.shift (i • a) (f u) + Y.shift ((n+(i+1)) • a) w) := by
      rw [← sub_eq_iff_eq_add', ← hv]
      rw [add_comm n i, add_nsmul, shift_add_apply, huw, map_add]
      rw [show n + (i+1) = i + (n+1) by omega]
      simp only [add_nsmul, shift_add_apply]
    rw [he, map_add, map_add, map_add, π_shift (by simp) w, add_zero]
  obtain ⟨x, hx⟩ := approx a P h0 step
  refine ⟨x, comp_ext fun i => ?_⟩
  obtain ⟨u, hu, he⟩ := hx i
  rw [ev_compAt, he, slot_π]
  have hle : i ≤ n + i := by omega
  unfold P at hu
  rw [← res_ev hle, ← hu, res_π]

end Map

/-- The quotients of the completion are the original quotients. -/
theorem isSlot_ev (X : Space C T) (a n) : IsSlot [n • a] (X.ev a n) where
  degree := X.degree_ev a n
  surjective := X.surjective_ev a n
  ker x := by
    rw [mem_rel_singleton]
    constructor
    · intro hx
      rw [← Map.compAt_shift]
      apply Map.exists_compAt _ _ n
      · exact fun v => ⟨v, 0, by simp⟩
      · exact ⟨0, by rw [map_zero, map_zero, hx]⟩
    · rintro ⟨y, rfl⟩
      rw [Map.map_shift, slot_shift_zero X (by simp)]
      rfl

theorem bijective_slot_toComp (X : Space C T) (a) (n : ℕ) :
    Bijective ((X.toComp a).slot [n • a]) := by
  have he : (X.toComp a).slot [n • a] =
      (X.isSlot_ev a n).compare ((X.compAt a).isSlot_π _) := by
    ext z
    obtain ⟨x, rfl⟩ := X.surjective_π _ z
    rw [Map.slot_π, ← ev_toComp x, IsSlot.compare_apply]
  rw [he]
  exact IsSlot.bijective_compare ..

theorem Map.surjective_compAt_iff (f : Map X Y) (a) :
    Surjective (f.compAt a) ↔ Surjective (f.slot [a]) := by
  constructor
  · intro h
    suffices Surjective (f.slot [1 • a]) by rwa [one_nsmul] at this
    intro y
    obtain ⟨z, rfl⟩ := Y.surjective_ev a 1 y
    obtain ⟨x, rfl⟩ := h z
    exact ⟨_, (f.ev_compAt ..).symm⟩
  · intro h y
    apply f.exists_compAt _ 0
    · intro v
      obtain ⟨z, hz⟩ := h (Y.π [a] v)
      obtain ⟨u, rfl⟩ := X.surjective_π _ z
      rw [slot_π] at hz
      have he : Y.π [a] (v - f u) = 0 := by rw [map_sub, hz, sub_self]
      obtain ⟨w, hw⟩ := (π_singleton_eq_zero _).mp he
      exact ⟨u, w, by simp [one_nsmul, hw]⟩
    · refine ⟨0, ?_⟩
      obtain ⟨v, hv⟩ := Y.surjective_π _ (Y.ev a 0 y)
      rw [map_zero, map_zero, ← hv, eq_comm, π_singleton_eq_zero]
      exact ⟨v, by simp⟩

theorem Map.surjective_compAt {f : Map X Y} (h : Surjective f) (a) :
    Surjective (f.compAt a) :=
  (f.surjective_compAt_iff a).mpr (Map.surjective_slot h _)

theorem Map.injective_compAt {f : Map X Y}
    (h : ∀ n : ℕ, Injective (f.slot [n • a])) :
    Injective (f.compAt a) :=
  fun _ _ he => comp_ext fun n => h n (by rw [← f.ev_compAt, ← f.ev_compAt, he])

theorem Map.bijective_compAt {f : Map X Y}
    (h : ∀ n : ℕ, Bijective (f.slot [n • a])) : Bijective (f.compAt a) :=
  ⟨Map.injective_compAt fun n => (h n).1, (f.surjective_compAt_iff a).mpr (one_nsmul a ▸ (h 1).2)⟩

/-- Separated in one adic direction. -/
def Separated (X : Space C T) (a : Cut T) : Prop := Injective (X.toComp a)

/-- Complete and separated. -/
def Complete (X : Space C T) (a : Cut T) : Prop := Bijective (X.toComp a)

theorem Complete.separated (h : X.Complete a) : X.Separated a := h.1

theorem Separated.ext (h : X.Separated a) {x y : X}
    (he : ∀ n : ℕ, X.π [n • a] x = X.π [n • a] y) : x = y :=
  h (comp_ext he)

theorem toComp_slot_ev (x : X.compAt a) (n) :
    (X.toComp a).slot [n • a] (X.ev a n x) = (X.compAt a).π [n • a] x := by
  obtain ⟨y, hy⟩ := X.surjective_π _ (X.ev a n x)
  rw [← hy, Map.slot_π, ← sub_eq_zero, ← map_sub, π_eq_zero,
    ← (X.isSlot_ev a n).ker, map_sub, ev_toComp, hy, sub_self]

theorem compAt_toComp_eq (X : Space C T) (a) :
    (X.toComp a).compAt a = (X.compAt a).toComp a :=
  Map.ext fun x => comp_ext fun n => toComp_slot_ev x n

theorem complete_compAt (X : Space C T) (a) : (X.compAt a).Complete a := by
  unfold Complete
  rw [← compAt_toComp_eq]
  exact Map.bijective_compAt (X.bijective_slot_toComp a)

theorem Separated.hom_ext_of_dense (h : Z.Separated a) {f : Map X Y}
    (hd : ∀ n : ℕ, Surjective (f.slot [n • a])) {g₁ g₂ : Map Y Z}
    (he : ∀ x, g₁ (f x) = g₂ (f x)) : g₁ = g₂ := by
  ext y
  apply h.ext
  intro n
  obtain ⟨u, hu⟩ := hd n (Y.π _ y)
  obtain ⟨x, rfl⟩ := X.surjective_π _ u
  rw [Map.slot_π] at hu
  rw [← Map.slot_π, ← Map.slot_π, ← hu, Map.slot_π, Map.slot_π, he]

theorem Separated.hom_ext (h : Y.Separated a) {f g : Map (X.compAt a) Y}
    (he : ∀ x, f (X.toComp a x) = g (X.toComp a x)) : f = g :=
  h.hom_ext_of_dense (fun n => (X.bijective_slot_toComp a n).2) he

/-- Extend to the completion. -/
def Complete.desc (h : Y.Complete a) (f : Map X Y) : Map (X.compAt a) Y :=
  ((Y.toComp a).inverse h).comp (f.compAt a)

@[simp] theorem Complete.desc_toComp (h : Y.Complete a) (f : Map X Y) (x) :
    h.desc f (X.toComp a x) = f x := by simp [desc]

theorem Complete.degree_desc (h : Y.Complete a) {f : Map X Y} (hd : f.Degree d) :
    (h.desc f).Degree d :=
  ((Y.degree_toComp a).inverse_zero h).zero_comp (hd.compAt a)

theorem injective_shift_compAt (hi : Injective (X.shift a)) :
    Injective ((X.compAt a).shift a) := by
  intro x y he
  apply comp_ext
  intro n
  obtain ⟨u, hu⟩ := X.surjective_π _ (X.ev a (n+1) (x-y))
  have hh : X.π [(n+1) • a] (X.shift a u) = 0 := by
    rw [Map.map_shift, hu, ← Map.map_shift, map_sub, he, sub_self, map_zero]
  obtain ⟨v, hv⟩ := (π_singleton_eq_zero _).mp hh
  rw [succ_nsmul', shift_add_apply] at hv
  rw [← sub_eq_zero, ← map_sub, ← res_ev (Nat.le_succ n), ← hu, res_π, π_singleton_eq_zero]
  exact ⟨v, hi hv⟩

/-- Additive map to completed morphisms. -/
def compAdd (a) : Map X Y →+ Map (X.compAt a) (Y.compAt a) where
  toFun f := f.compAt a
  map_zero' := Map.compAt_zero a
  map_add' f g := Map.compAt_add f g a

@[simp] theorem compAdd_apply (a) (f : Map X Y) : compAdd a f = f.compAt a := rfl

/-- Ring map to completed endomorphisms. -/
def compEnd (X : Space C T) (a) : Map X X →+* Map (X.compAt a) (X.compAt a) where
  __ := compAdd a
  map_one' := Map.compAt_id X a
  map_mul' f g := Map.compAt_comp f g a

@[simp] theorem compEnd_apply (a) (f : Map X X) : X.compEnd a f = f.compAt a := rfl

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
