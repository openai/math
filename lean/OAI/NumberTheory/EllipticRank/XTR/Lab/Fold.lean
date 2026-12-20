module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bay
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

open Ray
namespace Bay

variable (F : Bay E p)
variable {I : NSA.Obj.{0}} [G.Small I]

/-- A sum certificate. 'Exact' through p. -/
structure Score (a : I → E.Ray) (X : E.Ray) : Prop where
  legal : Legal a
  card : G.res (hcard I) ≼ₐ[p] 1
  span : ∀ i, F.Span (a i)
  cal : F.Cal X
  eq {Z : E.Ray} : F.Cal Z → X.pair Z =ₐ[p] Scale.sum (fun i => (a i).pair Z)
  le {Z : E.Ray} : Z.Mild p → Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] X.pair Z

variable {F} {a b : I → E.Ray}

theorem Score.beam (h : F.Score a X) (k : F.Score b X')
    (g : ∀ i, F.Beam (a i) (b i)) : F.Beam X X' := by
  refine ⟨h.cal,k.cal,?_⟩
  intro Z mz
  have c := h.card
  have la : Legal a := h.legal
  have lb : Legal b := k.legal
  have zero : Scale.sum (fun i => (a i).pair Z) + Scale.sum (fun i => (b i).pair Z) =ₐ[p] 0 := by
    focus_sum
    intro i
    exact ((g i).splits mz).eq
  trop only [zero,h.eq mz,k.eq mz,Z.pair_comm X,Z.pair_comm X']

/-- Two sums of the same atoms, even in unrelated frames. -/
theorem match_values {F' : Bay E p} {J : NSA.Obj.{0}} [G.Small J] {b : J → E.Ray}
    (h : F.Score a X) (k : F'.Score b Y)
    (g : ∀ Z, Z.Mild p →
      Scale.sum (fun i => (a i).pair Z) =ₐ[p] Scale.sum (fun j => (b j).pair Z)) :
    X ≈ᵣ[p] Y := by
  rw [Near,d2_formula]
  unfold energy
  trop only [h.eq h.cal,k.le h.cal.mild,k.eq k.cal,h.le k.cal.mild,
    g X h.cal.mild, g Y k.cal.mild, Y.pair_comm X,
    X.d2_nonneg Y,X.d2_formula Y,show X.energy = X.pair X from rfl,
    show Y.energy = Y.pair Y from rfl]

theorem cal_of_support (l : Legal a) (c : G.res (hcard I) ≼ₐ[p] 1)
    (ha : ∀ i, F.Cal (a i)) (m : X.Mild p)
    (s : ∀ Z, Z.Mild p → Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] X.pair Z) :
    F.Cal X := by
  refine ⟨m, ?_⟩
  intro y y' k
  have zero : Scale.sum (fun i => (a i).pair y) + Scale.sum (fun i => (a i).pair y') =ₐ[p] 0 := by
    focus_sum
    intro i
    exact (ha i).splits k
  have u := (F.beam k).opp
  trop only [zero,u.upper m,s y u.fst,s y' u.snd]

end Bay

variable {n : ℕˢ}

/-- Additive through p; required path values 0 through n. -/
structure Fold (p : G.R) (a : HFin n → E.Ray) (path : ℕˢ → E.Ray) : Prop where
  leg : Legal a
  legal : Legal path
  zero : path 0 ≈ᵣ[p] 0
  mild : ∀ i ≤ n, (path i).Mild p
  step : ∀ i, path (hval i + 1) ≈ᵣ[p] path (hval i) + a i

namespace Fold
variable {a : HFin n → E.Ray} {path : ℕˢ → E.Ray}

def mask {α : Type*} [Zero α] (a : HFin n → α) (j : ℕˢ) (i : HFin n) :=
  if hval i < j then a i else 0

theorem mask_all {α : Type*} [Zero α] (a : HFin n → α) : mask a n = a := by
  ext i; rw [mask, ite_eq_left (by standardize; omega)]

theorem clip (h : Fold p a path) (j : ℕˢ) : Fold p (mask a j) (fun i => path (min i j)) where
  leg := by have l : Legal a := h.leg; unfold mask; legal
  legal := by have l : Legal path := h.legal; legal
  zero := by simpa [show min 0 j = 0 by standardize; omega] using h.zero
  mild _ k := h.mild _ ((min_le_left ..).trans k)
  step i := by
    unfold mask
    split_ifs with k
    · rw [min_eq_left k.le,min_eq_left (by standardize with k; omega)]
      exact h.step i
    · rw [min_eq_right (le_of_not_gt k), min_eq_right (by standardize with k; omega),plus_zero]

variable [G.Small (HFin n)] (c : G.res (hcard (HFin n)) ≼ₐ[p] 1)
include c

theorem support (h : Fold p a path) (m : Z.Mild p) :
    Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] (path n).pair Z := by
  have la : Legal a := h.leg
  have l : Legal path := h.legal
  have u : Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] (path n).pair Z - (path 0).pair Z := by
    rw [← Legal.sum_step (f := fun i => (path i).pair Z) (by legal)]
    focus_sum
    intro i
    trop only [(h.step i).pair_l m,(path (hval i)).pair_super (a i) Z]
  trop only [u,h.zero.pair_l m,zero_pair Z]

variable {F : Bay E p}

theorem cal (h : Fold p a path) (g : ∀ i, F.Cal (a i)) (j) (hj : j ≤ n) :
    F.Cal (path j) := by
  have k := h.clip j
  rw [← min_eq_right hj]
  refine Bay.cal_of_support k.leg c ?_ (k.mild _ le_rfl) (fun _ m =>
    support (path := fun i => path (min i j)) c k m)
  intro i; unfold mask; split_ifs
  · exact g i
  · exact .zero

theorem score (h : Fold p a path) (g : ∀ i, F.Span (a i)) :
    F.Score a (path n) := by
  have la : Legal a := h.leg
  have l : Legal path := h.legal
  have ca := h.cal c (fun i => (g i).cal)
  refine ⟨la,c,g,ca n le_rfl,?_,fun m => h.support c m⟩
  intro Z m
  have u : (path n).pair Z - (path 0).pair Z =ₐ[p] Scale.sum (fun i => (a i).pair Z) := by
    rw [← Legal.sum_step (f := fun i => (path i).pair Z) (by legal)]
    focus_sum
    intro i
    trop only [(h.step i).pair_l m.mild,
      (g i).add_pair (ca (hval i) (by standardize; omega)) m]
  trop only [u,h.zero.pair_l m.mild,zero_pair Z]

theorem score_at (h : Fold p a path) (g : ∀ i, F.Span (a i)) (j) (hj : j ≤ n) :
    F.Score (mask a j) (path j) := by
  conv => rhs; rw [← min_eq_right hj]
  refine (h.clip j).score c ?_
  intro i; unfold mask; split_ifs
  · exact g i
  · exact .zero

theorem beam {b : HFin n → E.Ray} {path' : ℕˢ → E.Ray}
    (h : Fold p a path) (k : Fold p b path') (g : ∀ i, F.Beam (a i) (b i))
    (j) (hj : j ≤ n) : F.Beam (path j) (path' j) := by
  refine (h.score_at c (fun i => (g i).span) j hj).beam
    (k.score_at c (fun i => (g i).symm.span) j hj) ?_
  intro i; unfold mask; split_ifs
  · exact g i
  · exact .zero

end Fold
end OAI.NumberTheory.RankCircuits.XTR.Lab
