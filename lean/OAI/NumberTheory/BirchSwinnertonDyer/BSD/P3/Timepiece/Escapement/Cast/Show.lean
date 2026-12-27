module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Inlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cell
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Cells on a cube
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Preadditive Ramp

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I : Type}

abbrev lull (I : Type) : I → Act := fun _ ↦ passive

abbrev screen (s : I → Seg) : I → Act := fun i ↦ win (s i)

theorem screen_anti : Antitone (screen (I := I)) := fun _ _ h i ↦ win_anti (h i)

structure Show (W : C) (I : Type) extends Stage C I where
  iso : W ≅ obj (lull I)

def reads (s : I → Seg) (j : I → ℤ) : Dance C (screen s) (lull I) :=
  fun i ↦ read (s i) (j i)

def sends (s : I → Seg) (j : I → ℤ) : Dance C (lull I) (screen s) :=
  fun i ↦ send (s i) (j i)

variable [Fintype I]

namespace Stage

variable (F : Stage C I) {x y : I → Act}

theorem fire_sum {K : I → Type} (f : ∀ i, K i → Hop C (x i) (y i))
    (S : ∀ i, Finset (K i)) [DecidableEq I] :
    F.fire (fun i ↦ ∑ j ∈ S i, f i j) = ∑ j ∈ Fintype.piFinset S, F.fire (fun i ↦ f i (j i)) := by
  let w [DecidableEq I] (g : Dance C x y) (i : I) : Hop C (x i) (y i) →+ (F.obj x ⟶ F.obj y) :=
    { toFun h := F.fire (Function.update g i h)
      map_zero' := F.fire_zero i (by simp)
      map_add' a b := (eq_sub_iff_add_eq.mp (F.fire_sub (i := i)
        ⟨by simp, fun _ h ↦ by simp [h]⟩)).symm }
  let m : MultilinearMap ℤ (fun i ↦ Hop C (x i) (y i)) (F.obj x ⟶ F.obj y) :=
    ⟨F.fire, fun g i ↦ map_add (w g i), fun g i z a ↦ map_zsmul (w g i) z a⟩
  exact m.map_sum_finset f S

end Stage

namespace Show

variable {W : C} (F : Show W I)
variable {s t : I → Seg} {j k : I → ℤ} {i : I} {a b : ℝ}

def read (s : I → Seg) (j : I → ℤ) : F.obj (screen s) ⟶ W :=
  F.fire (reads s j) ≫ F.iso.inv

def send (s : I → Seg) (j : I → ℤ) : W ⟶ F.obj (screen s) :=
  F.iso.hom ≫ F.fire (sends s j)

def pane (s : I → Seg) (i : I) (a b : ℝ) : F.obj (screen s) ⟶ F.obj (screen s) :=
  F.fire (spin (screen s) i (streak (s i) a b))

def run (g : Dance C (lull I) (lull I)) : W ⟶ W := F.iso.hom ≫ F.fire g ≫ F.iso.inv

def play (i : I) : End (mark C passive) →+* End W :=
  (across F.iso).comp (F.spindle (lull I) i)

theorem play_eq (g : End (mark C passive)) :
    F.play i g = F.iso.hom ≫ F.fire (spin (lull I) i g) ≫ F.iso.inv := by rfl

theorem read_zero (h : (s i).misses (j i)) : F.read s j = 0 := by
  unfold read
  rw [F.fire_zero i (Cast.read_zero h), zero_comp]

theorem send_zero (h : (s i).misses (j i)) : F.send s j = 0 := by
  unfold send
  rw [F.fire_zero i (Cast.send_zero h), comp_zero]

theorem shift_read (h : t ≤ s) (c : ∀ i, (t i).covers (j i)) :
    F.arr (screen_anti h) ≫ F.read t j = F.read s j := by
  rw [read, read, ← F.fire_walk, ← assoc, F.fire_comp]
  have : (walk (C := C) (screen_anti h)).comp (reads t j) = reads s j :=
    funext fun i ↦ step_read (h i) (c i)
  rw [this]

theorem send_shift (h : t ≤ s) (c : ∀ i, (s i).covers (j i)) :
    F.send s j ≫ F.arr (screen_anti h) = F.send t j := by
  have : (sends (C := C) s j).comp (walk (screen_anti h)) = sends t j :=
    funext fun i ↦ send_step (h i) (c i)
  rw [send, send, ← F.fire_walk, assoc, F.fire_comp, this]

theorem pane_read :
    F.pane s i a b ≫ F.read s j = F.read s j ≫ F.play i (band (j i) a b) := by
  rw [pane, play_eq, read, assoc, Iso.inv_hom_id_assoc, ← assoc, F.fire_comp,
    ← assoc, F.fire_comp]
  congr 2
  funext u
  by_cases h : u = i
  · subst u; rw [Dance.comp, Dance.comp, spin_here, spin_here]
    exact streak_read
  rw [Dance.comp, Dance.comp, spin_ne _ h, spin_ne _ h, id_comp, comp_id]

theorem send_pane :
    F.send s j ≫ F.pane s i a b = F.play i (band (j i) a b) ≫ F.send s j := by
  rw [pane, play_eq, send, assoc, assoc, assoc, Iso.inv_hom_id_assoc, F.fire_comp,
    F.fire_comp]
  congr 2
  funext u
  by_cases h : u = i
  · subst u; rw [Dance.comp, Dance.comp, spin_here, spin_here]
    exact send_streak
  rw [Dance.comp, Dance.comp, spin_ne _ h, spin_ne _ h, id_comp, comp_id]

theorem run_comp (f g : Dance C (lull I) (lull I)) :
    F.run f ≫ F.run g = F.run (f.comp g) := by
  rw [run, run, assoc, assoc, Iso.inv_hom_id_assoc, ← assoc (F.fire f), F.fire_comp]
  rfl

def shutter (s : I → Seg) (j : I → ℤ) : W ⟶ W :=
  F.run (fun i ↦ band (j i) (s i).lo (s i).hi)

theorem shutter_id (h : ∀ i, (s i).covers (j i)) : F.shutter s j = 𝟙 W := by
  have p : (fun i ↦ band (C := C) (j i) (s i).lo (s i).hi) = (fun _ ↦ (𝟙 _)) :=
    funext fun i ↦ band_of_covers (h i)
  rw [shutter, p, run, F.fire_unit (x := lull I), id_comp, Iso.hom_inv_id]

theorem send_shift_read (h : t ≤ s) [Decidable (j = k)] :
    F.send s j ≫ F.arr (screen_anti h) ≫ F.read t k =
      if j = k then F.shutter s j ≫ F.shutter t k else 0 := by
  rw [send, read, assoc, ← F.fire_walk, ← assoc _ _ F.iso.inv, F.fire_comp,
    ← assoc (F.fire (sends s j)), F.fire_comp]
  have entry (i : I) :
      ((sends (C := C) s j).comp ((walk (screen_anti h)).comp (reads t k))) i =
        if j i = k i then band (j i) (s i).lo (s i).hi ≫ band (k i) (t i).lo (t i).hi else 0 :=
    send_step_read (h i)
  split
  next e =>
    rw [shutter, shutter, F.run_comp]
    refine congrArg F.run (funext fun i ↦ ?_)
    rw [entry, _root_.ite_eq_left (congrFun e i)]
    rfl
  next e =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp e
    rw [F.fire_zero i ((entry i).trans (_root_.ite_eq_right hi)), zero_comp, comp_zero]

theorem send_read (h : ∀ i, (s i).covers (j i)) [Decidable (j = k)] :
    F.send s j ≫ F.read s k = if j = k then 𝟙 W else 0 := by
  have a := F.send_shift_read (le_refl s) (j := j) (k := k)
  rw [F.refl, id_comp] at a
  rw [a]
  split
  · subst k; rw [F.shutter_id h, id_comp]
  rfl

theorem read_send : F.read s j ≫ F.send s j = F.fire ((reads s j).comp (sends s j)) := by
  rw [read, send, assoc, Iso.inv_hom_id_assoc, F.fire_comp]

theorem sum_read_send (s : I → Seg) (S : Finset (I → ℤ))
    (h : ∀ j : I → ℤ, (∀ i, ¬ (s i).misses (j i)) → j ∈ S) :
    ∑ j ∈ S, F.read s j ≫ F.send s j = 𝟙 _ := by
  classical
  let spots (i : I) := (s i).spots
  have hs : Fintype.piFinset spots ⊆ S := by
    intro j hj
    exact h j fun i ↦ Seg.mem_spots.mp (Fintype.mem_piFinset.mp hj i)
  rw [← Finset.sum_subset hs]
  · simp_rw [read_send]
    have e := F.fire_sum (x := screen s) (y := screen s)
      (fun i j ↦ Cast.read (s i) j ≫ Cast.send (s i) j) spots
    refine e.symm.trans ((congrArg F.fire (funext fun i ↦ ?_)).trans F.fire_unit)
    exact Cast.sum_read_send _ (fun _ ↦ Seg.mem_spots.mpr)
  intro j _ hj
  simp only [spots, Fintype.mem_piFinset, Seg.mem_spots, not_forall, not_not] at hj
  obtain ⟨i, hi⟩ := hj
  rw [F.read_zero hi, zero_comp]

theorem run_pair (F : Show W Bool) (i k : Bool) (ne : k ≠ i)
    (g : Bool → End (mark C passive)) :
    F.run g = F.play i (g i) ≫ F.play k (g k) := by
  change F.run g = F.run (spin _ i (g i)) ≫ F.run (spin _ k (g k))
  rw [F.run_comp]
  apply congrArg
  funext j
  have : j = i ∨ j = k := by cases j <;> cases i <;> cases k <;> simp_all
  rcases this with rfl | rfl
  · rw [Dance.comp, spin_here, spin_ne _ (Ne.symm ne), comp_id]
  · rw [Dance.comp, spin_here, spin_ne _ ne, id_comp]

end Show

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
