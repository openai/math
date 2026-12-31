module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs
public import OAI.NumberTheory.Langlands.EN.Sun
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.Carries
import Mathlib.Tactic.LinearCombination

/-!
# Solar specialization on states

Elementary lemmas, including transfer of cap tests and readings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G H I : Geo K} {A B : Lab K}

namespace Solar

@[ext] lemma ext {R S : Solar G H} (h : ∀ (A : Lab K) (x : State G A), R x = S x) : R = S := by
  cases R; cases S
  congr
  exact funext fun A => funext (h A)

@[simp] lemma id_apply (x : State G A) : id G x = x := rfl

/-- Composition. -/
def comp (S : Solar H I) (R : Solar G H) : Solar G I where
  app x := S (R x)
  norm x := (S.norm _).trans (R.norm x)
  dist_le _ _ := (S.dist_le ..).trans (R.dist_le ..)
  map_push e x := by rw [R.map_push, S.map_push]
  map_tens x y := by rw [R.map_tens, S.map_tens]
  map_warm x t := by rw [R.map_warm, S.map_warm]

@[simp] lemma comp_apply (S : Solar H I) (R : Solar G H) (x : State G A) :
    S.comp R x = S (R x) := rfl

variable (R : Solar G H)

@[simp] lemma atLab_apply (x : State G A) : R.atLab A x = R x := rfl

@[simp] lemma map_zero (A : Lab K) : R (0 : State G A) = 0 :=
  (R.atLab A).map_zero

lemma lipschitz (A : Lab K) : LipschitzWith 1 (R.app : State G A → _) :=
  (R.atLab A).lipschitz

@[fun_prop] lemma continuous (A : Lab K) : Continuous (R.app : State G A → _) :=
  (R.lipschitz A).continuous

lemma pairing_le (x y : State G A) : pairing x y ≤ pairing (R x) (R y) :=
  (R.atLab A).pairing_le x y

lemma map_interp_zero (x : State G A) (t : ℝ) :
    R (interp 0 x t) = interp 0 (R x) t :=
  (R.atLab A).map_interp_zero x t

lemma map_dilate [IsCone G] [IsCone H] (x : State G A) (r : ℝ) :
    R (dilate r x) = dilate r (R x) :=
  (R.atLab A).map_dilate x r

@[simp] lemma map_anchor (A : Lab K) (t : ℝ) :
    R (anchor G A t) = anchor H A t := by rw [anchor, R.map_warm, R.map_zero, anchor]

include R in
lemma rate_target (A : Lab K) : rate H A = rate G A := by
  rw [rate_eq, rate_eq G, ← R.map_anchor, R.norm]

@[simp] lemma lon_map (x : State G A) : lon (R x) = lon x := by
  have h := congrArg (· ^ 2) (R.norm (warm x 1))
  rw [R.map_warm, dist_warm_zero_sq, dist_warm_zero_sq, R.norm, R.rate_target] at h
  linear_combination h / 2

@[simp] lemma map_readLine (p : Piece A B) (t : ℝ) :
    R (readLine G p t) = readLine H p t := by
  rw [readLine, R.map_push, R.map_tens, R.map_anchor, R.map_zero, readLine]

@[simp] lemma map_tag (p : Piece A B) : R (tag G p) = tag H p :=
  R.map_readLine p 1

lemma displacement_le (g : Gate A A) (x : State G A) :
    displacement g (R x) ≤ displacement g x := by
  rw [displacement, ← R.map_push]; exact R.dist_le _ _

lemma disp_le (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab) :
    disp B f (R x) (R y) ≤ disp B f x y := by
  rw [disp, ← R.map_tens]; exact R.displacement_le _ _

/-- Isometric embedding. -/
def Isometric : Prop :=
  ∀ (A : Lab K), Isometry (R.app : State G A → _)

end Solar

lemma Carries.solar {e : Gate A B} {x : State G A} {y : State G B}
    (h : Carries e x y) (R : Solar G H) : Carries e (R x) (R y) := by
  rw [Carries, ← R.map_push, h.eq]

section Cap

variable {C : ALab K} {x : State G A} {y : State G C.lab}
variable {f : Map A C.lab} {s : Shift A C} {l u : ℝ}

lemma Emit.solar (h : Emit C f x y) (R : Solar G H) : Emit C f (R x) (R y) := by
  rw [Emit, ← R.map_tens]; exact (carries h).solar R

lemma Low.solar (h : Low C f x l) (R : Solar G H) : Low C f (R x) l := by
  rw [Low, ← R.map_anchor]; exact Emit.solar h R

lemma High.solar (h : High s x u) (R : Solar G H) : High s (R x) u := by
  rw [High, ← R.map_anchor, ← R.map_tens]; exact (carries h).solar R

lemma Caps.solar (h : Caps C y l u) (R : Solar G H) : Caps C (R y) l u :=
  ⟨h.le, h.low.solar R, h.high.solar R⟩

lemma Capped.solar (h : Capped C y) (R : Solar G H) : Capped C (R y) := by
  obtain ⟨l,u,h⟩ := h; exact ⟨l,u,h.solar R⟩

lemma IsEven.solar (h : IsEven C y) (R : Solar G H) : IsEven C (R y) :=
  (carries h).solar R

namespace Solar.Isometric

variable {R : Solar G H}

lemma dist_map (h : R.Isometric) (x y : State G A) : dist (R x) (R y) = dist x y :=
  (h A).dist_eq x y

lemma inj (h : R.Isometric) (x y : State G A) : R x = R y ↔ x = y :=
  (h A).injective.eq_iff

lemma displacement_eq (h : R.Isometric) (g : Gate A A) (x : State G A) :
    displacement g (R x) = displacement g x := by
  rw [displacement, ← R.map_push, h.dist_map, displacement]

lemma disp_eq (h : R.Isometric) (C : ALab K) (f : Map A C.lab)
    (x : State G A) (y : State G C.lab) :
    disp C f (R x) (R y) = disp C f x y := by
  rw [disp, ← R.map_tens, h.displacement_eq, disp]

lemma emit_iff (h : R.Isometric) : Emit C f (R x) (R y) ↔ Emit C f x y := by
  rw [Emit, ← R.map_tens, ← R.map_push, h.inj, Emit]

lemma low_iff (h : R.Isometric) : Low C f (R x) l ↔ Low C f x l := by
  rw [Low, ← R.map_anchor, h.emit_iff, Low]

lemma high_iff (h : R.Isometric) : High s (R x) u ↔ High s x u := by
  rw [High, ← R.map_anchor, ← R.map_tens, ← R.map_push, h.inj, High]

lemma caps_iff (h : R.Isometric) : Caps C (R y) l u ↔ Caps C y l u :=
  ⟨fun k => ⟨k.le, h.low_iff.mp k.low, h.high_iff.mp k.high⟩, fun k => k.solar R⟩

lemma isEven_iff (h : R.Isometric) : IsEven C (R y) ↔ IsEven C y := by
  rw [IsEven, ← R.map_push, h.inj, IsEven]

lemma control [Control H] (h : R.Isometric) : Control G := by
  refine ⟨fun B _ f x t e => ?_⟩
  rw [← h.displacement_eq, ← h.disp_eq, R.map_tens, R.map_anchor, R.map_anchor]
  exact Control.bound B f (R x) t e

end Solar.Isometric

end Cap
end OAI.NumberTheory.Langlands.EN
