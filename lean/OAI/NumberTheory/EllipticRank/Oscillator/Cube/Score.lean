module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Time

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

/-- Chip tables indexed by beat and pipe numbers (use an initial rectangle). -/
abbrev Score (E : EC.Env) := ℕˢ ⟶ᵢ ℕˢ ⟶ᵢ SongChip E

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}
variable {i j n : ℕˢ}

/-- Load the first n beats. -/
@[internal] def sheet (s : Score E) (n : ℕˢ) : Sheet E :=
  ★[b := blank E] (fun ω i j => if i.val < n then s i.val j.val ω else b)

theorem stripe_sheet (s : Score E) (n : ℕˢ) (hi : i < breaths) (hj : j < 2^full) :
    stripe (sheet s n) i j = if i < n then s i j else opack (fun _ => blank E) := by
  standardize with hi hj
  funext ω; norm_num at hj; simp [hi,hj]; split <;> rfl

namespace Horn

variable (h : Horn E V)

def run (s : Score E) (n : ℕˢ) := h.coat (sheet s n)

@[legal] theorem legal_run : Legal h.run := by unfold run; legal

variable [Oven V]

open Arena.Pt

theorem runs (s : Score E) :
    h.run s 0 = 0 ∧
      ∀ i < breaths, h.run s (i+1) =
        update full (fun j => h.chip (s i j)) (h.run s i) := by
  obtain ⟨v,lv,z,_,e⟩ := h.cook (sheet s breaths)
  have step (i) (hi : i < breaths) :
      v (i+1) = update full (fun j => h.chip (s i j)) (v i) := by
    rw [← (e i hi).bake le_rfl]
    unfold update
    refine bake_congr (by legal) (by legal) (fun j hj => ?_)
    rw [stripe_sheet _ _ hi hj,ite_eq_left hi]

  have read (n) (hn : n ≤ breaths) : h.run s n = v n := by
    rw [run,h.coat_of _ (fun i => v (min i n)) (by legal)]
    · rw [min_eq_right hn]
    · rw [min_eq_left (by standardize; omega),z]
    intro i hi
    by_cases a : i < n
    · rw [min_eq_left (by standardize with a; omega),min_eq_left a.le,step i hi]
      refine update_congr (by legal) (by legal) (fun j hj => ?_) _
      rw [stripe_sheet _ _ hi hj,ite_eq_left a]
    · rw [min_eq_right (by standardize with a; omega),min_eq_right (le_of_not_gt a)]
      unfold update
      refine (bake_const (le_refl full) (v n)).symm.trans
        (bake_congr (by legal) (by legal) (fun j hj => ?_))
      beta_reduce; rw [stripe_sheet _ _ hi hj,ite_eq_right a,h.blank_chip]
      simp
  constructor
  · rw [read _ (by standardize; omega),z]
  · intro i hi; rw [read _ (by standardize with hi; omega),read _ hi.le,step i hi]

theorem run_act (s t : Score E) (hn : n ≤ breaths) (p : V.Aut)
    (c : ∀ i < n, ∀ j < 2^full, p (h.chip (s i j)) = h.chip (t i j)) :
    p (h.run s n) = h.run t n := by
  rw [← d_eq_zero]
  refine le_antisymm ?_ (d_nonneg ..)
  refine (fall_total (breaths_mod hn) (fun i => (p (h.run s i)).d (h.run t i))
    (by legal) ?_).trans (by rw [(h.runs s).1,(h.runs t).1,p.map_zero,d_self])
  intro i hi
  rw [(h.runs _).2 i (hi.trans_le hn),(h.runs _).2 i (hi.trans_le hn),update_map _ (by legal)]
  exact update_d le_rfl (by legal) (by legal) (c i hi) _ _

theorem run_congr (s t : Score E) (hn : n ≤ breaths)
    (c : ∀ i < n, ∀ j < 2^full, h.chip (s i j) = h.chip (t i j)) :
    h.run s n = h.run t n :=
  h.run_act s t hn 1 c
