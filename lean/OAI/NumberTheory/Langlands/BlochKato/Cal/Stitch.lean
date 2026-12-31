module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Echo
import Mathlib.Tactic.Abel

/-!
# Gates on ports

Inserting vector values in word coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open port

variable {I C W D : Type} [AddCommGroup W]

def see (s : I ↪ C) : Ribbon W C →+ Ribbon W I where
  toFun v := v ∘ s
  map_zero' := rfl
  map_add' _ _ := rfl

def ins (s : I ↪ C) : Ribbon W I →+ Ribbon W C where
  toFun := patch s 0
  map_zero' :=
    ribbon_ext s (fun _ => patch_at ..) (fun _ h => patch_off _ _ _ _ h)
  map_add' _ _ := ribbon_ext s (by simp [patch_at])
    (fun c h => by simp [patch_off _ _ _ c h])

variable (s : I ↪ C)

lemma ins_at (v : Ribbon W I) (i) : ins s v (s i) = v i := patch_at ..

lemma ins_off (v : Ribbon W I) (c : C) (h : ∀ i, s i ≠ c) :
    ins s v c = 0 := patch_off _ _ _ _ h

lemma see_ins (v : Ribbon W I) : see s (ins s v) = v := funext (ins_at s v)

lemma apart_see_ins {s : I ↪ C} {t : D ↪ C} (h : Apart s t) (v : Ribbon W D) :
    see s (ins t v) = 0 :=
  funext fun i => ins_off _ _ _ (fun j => (h i j).symm)

lemma see_trans (t : D ↪ I) (v : Ribbon W C) :
    see (t.trans s) v = see t (see s v) := rfl

lemma ins_trans (t : D ↪ I) (v : Ribbon W D) :
    ins (t.trans s) v = ins s (ins t v) := by
  apply ribbon_ext s
  · intro i
    rw [ins_at]
    by_cases h : ∃ j, t j = i
    · obtain ⟨j,rfl⟩ := h
      rw [ins_at]
      exact ins_at (t.trans s) v j
    · rw [ins_off t _ _ (not_exists.mp h)]
      exact ins_off _ _ _ (fun j e => h ⟨j,s.injective e⟩)
  · intro c h
    rw [ins_off _ _ _ h]
    exact ins_off _ _ _ (fun j e => h _ e)

lemma see_patch (v : Ribbon W C) (x : Ribbon W I) :
    see s (patch s v x) = x := funext (patch_at s v x)

lemma patch_eq (v : Ribbon W C) (x : Ribbon W I) :
    patch s v x = v + ins s (x - see s v) :=
  ribbon_ext s (fun i => by
    rw [patch_at, Pi.add_apply,ins_at,Pi.sub_apply]
    change x i = v (s i) + (x i - v (s i))
    abel) (fun c h => by simp [patch_off _ _ _ _ h,ins_off _ _ _ h])

lemma patch_shift (v b : Ribbon W C) (x z : Ribbon W I) :
    patch s (v+b) (x+z) = patch s v x + b + ins s (z - see s b) := by
  rw [patch_eq,patch_eq,map_add,add_sub_add_comm,map_add]
  abel

lemma see_out {s : I ↪ C} {t : D ↪ C} (h : Apart s t)
    (v : Ribbon W C) (x : Ribbon W I) :
    see t (patch s v x) = see t v :=
  funext fun j => patch_off _ _ _ _ (fun i => h i j)

variable {s} {t : D ↪ C} (h : Apart s t)

/-- Edit destination using value from source. -/
def stitch (f : Ribbon W I → Ribbon W D) : Equiv.Perm (Ribbon W C) where
  toFun v := v + ins t (f (see s v))
  invFun v := v - ins t (f (see s v))
  left_inv v := by dsimp only; rw [map_add,apart_see_ins h, add_zero, add_sub_cancel_right]
  right_inv v := by dsimp only; rw [map_sub,apart_see_ins h, sub_zero, sub_add_cancel]

lemma stitch_apply (f : Ribbon W I → Ribbon W D) (v) :
    stitch h f v = v + ins t (f (see s v)) := rfl

omit [AddCommGroup W] in
lemma apart_trans {J : Type} (l : C ↪ J) (h : Apart s t) :
    Apart (s.trans l) (t.trans l) :=
  fun i j e => h i j (l.injective e)

end OAI.NumberTheory.Langlands.BlochKato.Cal
