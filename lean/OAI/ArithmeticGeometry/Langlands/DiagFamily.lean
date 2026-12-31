module

public import OAI.NumberTheory.Langlands.LabelUltra
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.KitFun.Functor

/-!
# A constant family for the finite kit

The auxiliary family with finite component kits and admitting just
constant sequences of labels. Used in taking ultraproducts of repetition
functors out of the finite kit.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DiagFamily

open NumberTheory.Langlands

open Filter Lab

variable {I : Type} (U : UFrame I)

/-- Only constant families are eligible. -/
abbrev fam : LabelFamily I where
  U := U
  K _ := finiteKit
  ok A := ∃ B, A = fun _ => B
  ok_unit := ⟨_, rfl⟩
  ok_prod := by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, rfl⟩

variable {α : Type} [Finite α]

lemma exists_lim (x : I → α) : ∃ a, ∀ᶠ i in U.f, x i = a :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)

def lim (x : I → α) : α := (exists_lim U x).choose

lemma eventually_lim (x : I → α) : ∀ᶠ i in U.f, x i = lim U x :=
  (exists_lim U x).choose_spec

lemma lim_eq (x : I → α) (a : α) (h : ∀ᶠ i in U.f, x i = a) : lim U x = a :=
  let ⟨_, hx, ha⟩ := ((eventually_lim U x).and h).exists
  hx.symm.trans ha

lemma lim_map {β} [Finite β] (f : α → β) (x) :
    lim U (fun i => f (x i)) = f (lim U x) :=
  lim_eq U _ _ ((eventually_lim U x).mono fun _ => congrArg f)

abbrev obj (A : Lab finiteKit) : Lab (fam U).kit :=
  ⟨A, {
    seq := fun _ => A
    ok := ⟨A, rfl⟩
    cls := lim U
    surj a := ⟨fun _ => a, lim_eq U _ _ (.of_forall fun _ => rfl)⟩
    eq_iff := by
      intro x y
      change lim U x = lim U y ↔ ∀ᶠ i in U.f, x i = y i
      constructor
      · intro h
        filter_upwards [eventually_lim U x, eventually_lim U y] with i hx hy
        exact hx.trans (h.trans hy.symm)
      · intro h
        apply lim_eq
        filter_upwards [h, eventually_lim U y] with i hx hy
        exact hx.trans hy
  }⟩

lemma reps_map {A B : Lab finiteKit} (f : Map A B) :
    (obj U A).Reps (obj U B) f (fun _ => f) :=
  fun x => (lim_map U f x).symm

lemma reps_pair (A B : Lab finiteKit) :
    ((obj U A).prod (obj U B)).Reps (obj U (A.prod B)) id (fun _ => id) :=
  fun x => Prod.ext (lim_map U (@Prod.fst A B) x) (lim_map U (@Prod.snd A B) x)

/-- Constant embedding. -/
def diag : KitFun finiteKit (fam U).kit where
  obj := obj U
  map f := ⟨f, ⟨fun _ => f, reps_map U f⟩⟩
  pairMap A B := ⟨id, ⟨fun _ => .id _, reps_pair U A B⟩⟩
  Coord := Unit
  read _ x := x
  read_map _ _ _ := rfl
  read_pairMap _ _ := rfl
  read_ext h := h ()

end OAI.ArithmeticGeometry.Langlands.DiagFamily
