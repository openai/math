module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Integer
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

structure Reel (p : G.R) where
  r : ℤˢ
  nn : 0 ≤ r
  tame : (r : ℝˢ) ≼ₐ[p.val] 1

namespace Reel

variable (R : Reel p)

/-- Number of unit steps along the reel from -r to r. -/
def count : ℕˢ := let z := 2*R.r; ★(z.toNat)

abbrev Edge := HFin R.count

theorem count_val : (R.count : ℤˢ) = 2*R.r := by
  have h : 0 ≤ 2*R.r := mul_nonneg (by standardize; norm_num) R.nn
  unfold count
  standardize with h; exact Int.toNat_of_nonneg h

theorem mod : G.Mod R.r := by rtrop only [R.tame]

theorem R_tame : G.res R.r ≼ₐ[p] 1 := by rtrop only [R.tame]

instance : G.Small R.Edge :=
  Scale.small_hFin (by xrtrop +cash only [R.count_val,R.mod])

theorem short : G.res (hcard R.Edge) ≼ₐ[p] 1 := by
  rw [hcard_hFin]; xrtrop +cash only [R.count_val,R.tame]

def mark (i : R.Edge) := -R.r + hval i + 1
@[legal] theorem legal_mark : Legal R.mark := by unfold mark; legal

theorem bounds (i : R.Edge) : -R.r < R.mark i ∧ R.mark i ≤ R.r := by
  have c := R.count_val
  unfold mark; standardize with c; norm_num at c; omega

theorem telescope (f : ℤˢ → G.R) (l : Legal f) :
    f R.r - f (-R.r) =
      Scale.sum (fun i => f (R.mark i) - f (R.mark i - 1)) := by
  have h := Legal.sum_step (f := fun j => f (-R.r + j)) (by legal) R.count
  simp only [mark, add_sub_cancel_right]
  push_cast at h
  rw [R.count_val,show -R.r + 2*R.r = R.r by ring,add_zero] at h
  simp only [← add_assoc] at h
  exact h.symm

def clip (i : ℤˢ) : ℝˢ := min R.r (max (-R.r : ℝˢ) i)
theorem clip_mod (i) : G.Mod (R.clip i) := by unfold clip; trop only [R.mod]

def head (i : ℤˢ) : Curve G where
  run x := min x (R.clip i)
  mono := fun _ _ h => min_le_min h le_rfl
  mod := fun _ m => m.min (R.clip_mod i)
  legal := by legal

@[legal] theorem legal_clip : Legal R.clip := by unfold clip; legal
@[legal] theorem legal_head : Legal R.head := by unfold head; legal

theorem clip_eq {j : ℤˢ} (a : -R.r ≤ j) (b : j ≤ R.r) : R.clip j = j := by
  unfold clip; xrtrop +cash

theorem clip_step (i) :
    R.clip (R.mark i) = R.mark i ∧ R.clip (R.mark i-1) = (R.mark i : ℝˢ)-1 := by
  have h := R.bounds i
  exact ⟨R.clip_eq h.1.le h.2, by
    rw [clip_eq] <;> xrtrop +cash⟩

def track (j : ℤˢ) : Curve G where
  run x := R.head j x + (R.r - R.clip j)/2
  mono := fun _ _ h => add_le_add ((R.head j).mono h) le_rfl
  mod := fun x m => by trop only [(R.head j).mod m,R.mod,R.clip_mod j]
  legal := by legal
@[legal] theorem legal_track : Legal R.track := by unfold track; legal

/-- Two-state spin ±1/2. -/
def spin (G : Scale) (j : ℤˢ) : Curve G where
  run x := if (j : ℝˢ) ≤ x then 1/2 else -(1/2)
  mono := by intro x y h; dsimp; split_ifs <;> trop
  mod := by intros; split_ifs <;> trop
  legal := by legal
@[legal] theorem legal_spin : Legal (spin G) := by unfold spin; legal

theorem spin_run (j : ℤˢ) (x : ℝˢ) :
    spin G j x = if (j : ℝˢ) ≤ x then 1/2 else -(1/2) := rfl
theorem spin_tame (j) : (spin G j).Tame p := by intro x _; rw [spin_run]; split_ifs <;> trop

theorem track_ends (x : ℝˢ) (h : -(R.r:ℝˢ) ≤ x) (k : x ≤ R.r) :
    R.track R.r x - R.track (-R.r) x = x := by
  dsimp [track,head,clip]
  push_cast
  trop

theorem track_step (i : R.Edge) (x : ℝˢ) (h : ↑(hfloor x) = x) :
    R.track (R.mark i) x - R.track (R.mark i - 1) x = spin G (R.mark i) x := by
  dsimp [track,head]
  obtain ⟨a,b⟩ := R.clip_step i
  rw [a,b,spin_run]
  rw [← h]
  split_ifs <;> xrtrop +cash

theorem pair (h : X.ZBox R.r) (Z : E.Ray) :
    X.pair Z = Scale.sum (fun i => (X.bend (spin G (R.mark i))).pair Z) := by
  have t := R.telescope (fun j => (X.bend (R.track j)).pair Z) (by legal)
  refine Eq.trans ?_ (t.trans ?_)
  · pilot E; intro w; stage (X w) (Z w) [h w]
    push_cast; rintro x _ _ _ ⟨_,a,b⟩
    rw [← sub_mul,R.track_ends x a b]
  · focus_sum; intro i; pilot E; intro w; stage (X w) (Z w) [h w]
    rintro x _ _ _ ⟨a,_,_⟩
    rw [← sub_mul,R.track_step i x a]

@[internal] def turn {n : ℕˢ} (i : HFin n) : HFin n := ★(i.rev)

theorem mark_turn (i : R.Edge) : R.mark (turn i) = 1 - R.mark i := by
  have c := R.count_val
  unfold mark
  standardize with c; norm_num [Fin.val_rev] at c ⊢; omega

theorem sum_back (f : ℤˢ → G.R) (l : Legal f) :
    Scale.sum (fun i => f (R.mark i)) = Scale.sum (fun i => f (1 - R.mark i)) := by
  symm
  refine Scale.sum_bij turn (by legal) (Function.Involutive.bijective ?_) (by legal)
    (fun i => by rw [mark_turn])
  intro i; standardize; simp

theorem head_span (x y : ℝˢ) (_a : -(R.r:ℝˢ) ≤ x) (b : x ≤ R.r)
    (c : -(R.r:ℝˢ) ≤ y) (d : y ≤ R.r) :
    max (R.head R.r x - R.head R.r y) 0 - max (R.head (-R.r) x - R.head (-R.r) y) 0 =
      max (x-y) 0 := by
  dsimp [head,clip]
  push_cast; trop

theorem over (h : X.ZBox R.r) (k : Y.ZBox R.r) :
    X.over Y = Scale.sum (fun i => (X.cut (R.mark i)).leak (Y.cut (R.mark i))) := by
  have t := R.telescope (fun j => (X.bend (R.head j)).over (Y.bend (R.head j))) (by legal)
  refine Eq.trans ?_ (t.trans ?_)
  · pilot E; intro w; stage (X w) (Y w) [h w,k w]
    push_cast; rintro x y _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (R.head_span x y a b c d).symm
  · focus_sum; intro i; pilot E; intro w; stage (X w) (Y w) [h w,k w]
    rintro x y _ _ ⟨a,_⟩ ⟨b,_⟩
    dsimp [head]
    obtain ⟨e,f⟩ := R.clip_step i
    rw [e,f,← a,← b]
    split_ifs <;> xrtrop +cash

theorem spin_pair (X Y : E.Ray) (i j : ℤˢ) :
    (X.bend (spin G i)).pair (Y.bend (spin G j)) =
      (X.cut i ⊓ Y.cut j).dim - ((X.cut i).dim + (Y.cut j).dim)/2 + 1/4 := by
  pilot E; intro w; stage (X w) (Y w)
  intro x y _ _
  rw [spin_run,spin_run]
  split_ifs with h k l <;> try norm_num
  all_goals grind

theorem spin_flip (h : X.Integral) (i) :
    X.bend (spin G i).flip = X.bend (spin G (1-i)) := by
  pilot E; intro w; stage (X w) (X w) [h w]
  intro x _ _ _ hx
  rw [Curve.flip_run,spin_run,spin_run,← hx]
  split_ifs <;> xrtrop +cash

end Reel
end OAI.NumberTheory.RankCircuits.XTR.Lab
