module

public import OAI.NumberTheory.Langlands.EN.DefectDefs
public import OAI.NumberTheory.Langlands.EN.HeatOps
public import OAI.NumberTheory.Langlands.EN.DispAlg
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Shear defect

`Wflag:lem:EN2-defect`, `Wv:gates:displacement`, basic part of
`Wv:gates:defect`. Consistently use the difference convention of
wave-measurements (inverse shear); the plus convention of wave-entropy
corresponds to negating the value map.
For entropy subadditivity we use testing with the grade (equivalent
argument with CAT midpoint also works).
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter

variable {K : LabelKit} {G : Geo K} {A B C : Lab K}

lemma Carries.entropy_eq {D : Lab K} {e : Gate A C} {x : State G A} {y : State G C}
    (he : Carries e x y) (p : Piece A B) (q : Piece C D)
    (h : ∀ a b, p a = p b ↔ q (e a) = q (e b)) :
    entropy p x = entropy q y := by
  rw [← he.eq, entropy_push_of _ _ _ h]

lemma entropy_fst_plus_snd (x : State G (A.prod B)) :
    -lon x ≤ entropy (.fst ..) x + entropy (.snd ..) x := by
  have h := entropy_grade_le x (.empty _) (.all _)
  rw [entropy_empty, zero_add, entropy_all,
    entropy_eq _ (.snd ..) (by intros; rw [Piece.prod_eq_iff]; simp)] at h
  linear_combination h + lon_grade x - lon_grade_fst x

section

variable (T : ALab K) (f : Map A T.lab) (x x' : State G A) (y y' : State G T.lab) {s : ℝ}

/-- Difference reading for a value map. -/
@[expose]
def diffPiece (T : ALab K) (f : Map A T.lab) : Piece (A.prod T.lab) T.lab :=
  (Piece.snd ..).pull (shear T f).symm

@[simp] lemma diffPiece_apply (a : A.prod T.lab) :
    diffPiece T f a = (a.2 : T) - (f a.1 : T) := by rw [sub_eq_add_neg]; rfl

lemma defect_eq : defect T f x y = entropy (diffPiece T f) (x ⊗ₑ y) + lon y := by
  rw [defect, entropy_push, entropy_snd, sub_neg_eq_add, diffPiece]

lemma defect_nonneg : 0 ≤ defect T f x y := by
  have h := entropy_fst_plus_snd (push (shear T f).symm (x ⊗ₑ y))
  rw [lon_push, lon_tens, entropy_push_of _ (.fst ..) _ (fun _ _ => Iff.rfl), entropy_fst] at h
  rw [defect, entropy_snd]
  linear_combination h

lemma defect_warm (t : ℝ) : defect T f (warm x t) (warm y t) = defect T f x y := by
  rw [defect_eq, defect_eq, ← warm_tens, entropy_warm, lon_warm]
  ring

lemma defect_interp_le (hs : 0 ≤ s) (hs' : s ≤ 1) :
    defect T f (interp x x' s) (interp y y' s) ≤
      (1-s)*defect T f x y + s*defect T f x' y' := by
  rw [defect_eq, defect_eq, defect_eq, ← interp_tens, lon_interp _ _ hs hs']
  linear_combination entropy_interp_le (diffPiece T f) (x ⊗ₑ y) (x' ⊗ₑ y') hs hs'

lemma defect_dilate [IsCone G] (hs : 0 ≤ s) :
    defect T f (dilate s x) (dilate s y) = s * defect T f x y := by
  rw [defect_eq, defect_eq, ← dilate_tens, entropy_dilate _ _ hs, lon_dilate _ hs, mul_add]

lemma defect_coneAdd_le [IsCone G] :
    defect T f (coneAdd x x') (coneAdd y y') ≤ defect T f x y + defect T f x' y' := by
  rw [coneAdd, coneAdd, defect_dilate _ _ _ _ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (defect_interp_le _ _ _ _ _ _ (by norm_num) (by norm_num))
    (by norm_num)).trans_eq ?_
  ring

lemma abs_defect_sub : |defect T f x y - defect T f x' y'| ≤
    (dist x x' + 2 * dist y y') * √(rate G T.lab) := by
  rw [defect_eq, defect_eq, add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (abs_entropy_sub ..) (abs_lon_sub_le ..)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [two_mul, ← add_assoc]
  exact add_le_add_left (dist_tens_le ..) _

@[fun_prop] lemma continuous_defect {ι : Type*} [TopologicalSpace ι]
    {a : ι → State G A} {b : ι → State G T.lab} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun i => defect T f (a i) (b i)) := by
  simp only [defect_eq]
  fun_prop

lemma defect_le_disp : defect T f x y ≤ disp T f x y * √(rate G T.lab) := by
  rw [defect, disp, ← displacement_symm]
  exact le_trans (le_abs_self _) (abs_entropy_sub ..)

variable {T f x y}

lemma Emit.defect_zero (h : Emit T f x y) : defect T f x y = 0 := by
  rw [defect, h.carries.symm.eq, sub_self]

lemma defect_warm_le (T : ALab K) (f : Map A T.lab) (x : State G A) (y : State G T.lab)
    {s t : ℝ} (ht : t ≤ s) :
    defect T f (warm x s) (warm y t) ≤ defect T f x y :=
  warm_pair_le (defect T f) (continuous_defect T f continuous_fst continuous_snd)
    (fun _ _ _ _ _ => defect_interp_le _ _ _ _ _ _)
    (fun _ _ h => (emit_anchor _ _ _ h).defect_zero) x y ht

lemma disp_sq_of_emit (hs : 0 ≤ s) (h : Emit T f x (warm y (-s))) :
    disp T f x y ^ 2 ≤ 2*s*defect T f x y := by
  let z := push (shear T f).symm (x ⊗ₑ y)
  have hd : dist (x ⊗ₑ warm y (-s)) z ^ 2 = (-s)^2 * rate G T.lab := by
    rw [← h.carries.symm.eq]
    dsimp only [z]
    rw [dist_push, dist_tens_sq, dist_self, dist_warm_self_sq]; ring
  have k := dist_heat_sq_le (.snd ..) (x ⊗ₑ warm y (-s)) z hs
  rw [hd, heat_snd _ _ hs, warm_warm_neg, entropy_snd, lon_warm] at k
  dsimp only [z] at k
  rw [defect, entropy_snd, disp, ← displacement_symm, displacement, dist_comm]
  linear_combination k

variable {l u : ℝ}
lemma disp_sq_le (h : Low T f x l) (k : High (.reg T) y u) (hu : l ≤ u) :
    disp T f x y ^ 2 ≤ 2*(u-l)*defect T f x y :=
  disp_sq_of_emit (sub_nonneg.mpr hu) (h.emit_of (k.warm _) (by rw [neg_sub, add_sub_cancel]))

lemma defect_zero_iff (h : Low T f x l) (k : High (.reg T) y u) :
    defect T f x y = 0 ↔ Emit T f x y := by
  refine ⟨fun he => disp_eq_zero.mp ?_, Emit.defect_zero⟩
  simpa [he] using disp_sq_le h (k.mono (le_max_right l u)) (le_max_left ..)

/-- The plus convention of wave-entropy uses `valueNeg`. -/
lemma defect_neg_value (T : ALab K) (f : Map A T.lab) (x : State G A) (y : State G T.lab) :
    defect T (valueNeg T f) x y =
      entropy (.snd ..) (push (shear T f) (x ⊗ₑ y)) - entropy (.snd ..) (x ⊗ₑ y) := by
  rw [defect, shear_neg]
  rfl

end

section Identity

variable (T : ALab K) (x y : State G T.lab)

lemma gapD_nonneg : 0 ≤ gapD T y x := defect_nonneg ..

lemma gapD_sub : gapD T y x - gapD T x y = lon y - lon x := by
  let p := diffPiece T (.id _)
  have h (a) : p (Gate.swap _ _ a) = -(p a : T) := by simp [p]
  have he := (Carries.swap x y).entropy_eq p p (fun a b => by rw [h, h, neg_inj])
  rw [gapD, gapD, defect_eq, defect_eq, he, add_sub_add_left_eq_sub]

lemma defect_plus_sub :
    defect T (valueNeg T (.id _)) x y - defect T (valueNeg T (.id _)) y x =
      lon y - lon x := by
  let p := diffPiece T (valueNeg T (.id _))
  have h (a) : p (Gate.swap _ _ a) = p a := by simp [p]; exact add_comm (a.1 : T) a.2
  have he := (Carries.swap x y).entropy_eq p p (fun a b => by rw [h, h])
  rw [defect_eq, defect_eq, he, add_sub_add_left_eq_sub]

lemma gapD_lon : lon y - lon x ≤ gapD T y x := by
  rw [← gapD_sub T]
  exact sub_le_self _ (gapD_nonneg ..)

variable {T x y} {s : ℝ}

lemma Emits.gapD_zero (h : Emits T x y) : gapD T y x = 0 := h.defect_zero

lemma Emits.gapD_rev (h : Emits T x y) : gapD T x y = lon x - lon y := by
  rw [← gapD_sub T, h.gapD_zero, sub_zero]

lemma Emits.lon_le (h : Emits T x y) : lon y ≤ lon x :=
  sub_nonpos.mp ((gapD_lon ..).trans_eq h.gapD_zero)

lemma Emits.signed_sq_le (h : Emits T x y) (hs : 0 ≤ s)
    (k : Emits T y (warm x (-s))) :
    dist (push (negGate T) y) x ^ 2 + dist x y ^ 2 ≤ 2*s*(lon x - lon y) := by
  rw [← dist_tens_sq, h.signed, ← h.gapD_rev]
  exact disp_sq_of_emit hs k

/-- The ordered estimate (`Wflag:eq:EN2-ordered`). -/
lemma Emits.dist_sq_le (h : Emits T x y) (hs : 0 ≤ s)
    (k : Emits T y (warm x (-s))) (hy : IsEven T y) :
    dist x y ^ 2 ≤ s*(lon x - lon y) := by
  have a := h.signed_sq_le hs k
  rw [hy.eq, dist_comm y x] at a
  linear_combination a / 2

lemma Caps.emits_warm {l u : ℝ} (hx : Caps T x l u) (hy : Caps T y l u) :
    Emits T x (EN.warm y (-(u-l))) :=
  hx.low.emit_of (hy.high.warm _) (by rw [neg_sub, add_sub_cancel])

lemma Emits.eq_of_lon (h : Emits T x y) (hx : Capped T x) (hy : Capped T y)
    (hl : lon x ≤ lon y) :
    x = y := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  apply h.antisymm ((defect_zero_iff hy.low hx.high).mp _)
  exact h.gapD_rev.trans (sub_eq_zero.mpr (le_antisymm hl h.lon_le))

lemma gapD_anchor (G : Geo K) (T : ALab K) (s t : ℝ) :
    gapD T (anchor G _ s) (anchor G _ t) = max (s-t) 0 * rate G T.lab := by
  rcases le_total s t with h|h
  · rw [(emits_anchor _ _ h).gapD_zero, max_eq_right (sub_nonpos.mpr h), zero_mul]
  · rw [(emits_anchor _ _ h).gapD_rev, lon_anchor, lon_anchor,
      max_eq_left (sub_nonneg.mpr h), sub_mul]

end Identity
end OAI.NumberTheory.Langlands.EN
