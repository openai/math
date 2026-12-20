module
public import OAI.NumberTheory.BSD.RADCOM.C13.CenterDefs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import Mathlib.Tactic.Module

/-!
# Widths for vertical comparison

Operations with centers, and the geometric setup for doubling a single
marker width. In particular, a doubling with change of center costs an
additional twist (quadratic in the change).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Center
open QMat Function Finset

variable {d : ℕ} {Y : Fin d → ℕ} {l : ℕ} {a t u : Fin d → ℚ} {i : Fin d}

abbrev Pos (a : Fin d → ℚ) := ∀ i, 0 < a i

lemma Pos.update (ha : Pos a) (i) {b} (hb : 0 < b) :
    Pos (update a i b) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hb
  · rw [update_of_ne h]; exact ha j

abbrev volume (a : Fin d → ℚ) := ∏ i, (a i : ℝ)

def other (a : Fin d → ℚ) (i) := ∏ j ∈ univ.erase i, (a j : ℝ)

lemma volume_update (a : Fin d → ℚ) (i b) :
    volume (update a i b) = b * other a i := by
  rw [volume, ← mul_prod_erase _ _ (mem_univ i), update_self]
  unfold other
  congr 1
  exact prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])

def Neighbor (t u : Fin d → ℚ) (i : Fin d) : Prop :=
  ∀ j, j ≠ i → t j = u j

lemma Neighbor.symm (h : Neighbor t u i) : Neighbor u t i :=
  fun j hj => (h j hj).symm

lemma Neighbor.refl (t : Fin d → ℚ) (i) : Neighbor t t i :=
  fun _ _ => rfl

/-- Change centers one coordinate at a time. -/
lemma along {P : (Fin d → ℚ) → Prop} (t : Fin d → ℚ) (base : P t)
    (step : ∀ s u i, Neighbor s u i → s i = t i → P s → P u)
    (u : Fin d → ℚ) : P u := by
  let f (S : Finset (Fin d)) := fun i => if i ∈ S then u i else t i
  have h (S : Finset (Fin d)) : P (f S) := by
    induction S using Finset.induction_on with
    | empty => simpa [f]
    | @insert i S hi ih =>
      exact step (f S) _ i (fun j hj => by simp [f, hj]) (by simp [f, hi]) ih
  simpa [f] using h univ

/-! ## Squared displacement -/

def sqd (a t u : Fin d → ℚ) : ℚ := ∑ i, a i * (u i - t i)^2

@[simp] lemma sqd_self (a t : Fin d → ℚ) : sqd a t t = 0 := by simp [sqd]

lemma sqd_comm (a t u : Fin d → ℚ) : sqd a t u = sqd a u t :=
  sum_congr rfl (fun i _ => by ring)

lemma sqd_next (a : Fin d → ℚ) {s : Fin d → ℚ} (h : Neighbor s u i) (he : s i = t i) :
    sqd a t u = sqd a t s + a i * (u i - s i)^2 := by
  rw [← sub_eq_iff_eq_add', sqd, sqd, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · rw [he]; ring
  · intro j _ hj
    rw [h j hj, sub_self]

lemma sqd_mid (a t u : Fin d → ℚ) :
    ∃ m, sqd a t m = sqd a t u / 4 ∧ sqd a m u = sqd a t u / 4 := by
  refine ⟨fun i => (t i + u i)/2, ?_, ?_⟩ <;>
    rw [sqd, sqd, sum_div] <;> exact sum_congr rfl (fun i _ => by ring)

/-! ## Frames -/

abbrev mkrs (Y : Fin d → ℕ) := univ.image Y

abbrev coords (Y : Fin d → ℕ) (l : ℕ) := mkrs Y ∪ {l}

structure Frame (Y : Fin d → ℕ) (l : ℕ) : Prop where
  inj : Injective Y
  outside : l ∉ mkrs Y
  color (i : Fin d) : color (Y i) = color l

lemma Vertical.frame {T : Tower} {W : Coh} {F : Pen T W.C} {ρ D c}
    (v : Vertical Y l F ρ D c) : Frame Y l where
  inj := v.inj
  outside h := by obtain ⟨i,-,hi⟩ := mem_image.mp h; exact v.ne i hi
  color i := (v.color_y i).trans v.color_l.symm

lemma mem_mkrs (Y : Fin d → ℕ) (i) : Y i ∈ mkrs Y :=
  mem_image_of_mem _ (mem_univ _)

structure Block (Y : Fin d → ℕ) (l : ℕ) (Q : HMat ℕ) (a : Fin d → ℚ) : Prop where
  pos : Pos a
  width : Q.Width (coords Y l)
  diag : Q.onSet (mkrs Y) = diagWidth Y a

lemma block_diag (Y : Fin d → ℕ) (l : ℕ) (ha : Pos a) :
    Block Y l (diagWidth Y a) a :=
  ⟨ha, (diagWidth_width ..).mono subset_union_left, (diagWidth_width ..).on.onSet_eq⟩

lemma Block.mem {Q : HMat ℕ} (h : Block Y l Q a) (f : Frame Y l) :
    Q ∈ dom Y l :=
  (mixedDom.mem_of_onSet h.width h.diag).mpr ((diagWidth_mem_zero f.inj).mpr h.pos)

namespace Frame
variable (f : Frame Y l)
include f

lemma block (ha : Pos a) (t r) : Block Y l (width Y l a t r) a := by
  have h : (r • (unitRow l).sq).Width {l} := by
    rw [sq_unitRow]; exact (HMat.Width.diagId _).rat_smul _
  refine ⟨ha, (centerWidth_width
    (fun i => subset_union_left (mem_mkrs _ i))
    (fun _ => subset_union_right (mem_singleton_self _)) f.color _ _).add (h.mono subset_union_right),
    ?_⟩
  rw [width, HMat.onSet_add, centerWidth_onSet _ _ _ _ _ (mem_mkrs Y) (fun _ => f.outside),
    h.on.onSet_eq_zero (by simpa using f.outside), add_zero]

lemma step (i) {q : ℚ} (hq : 0 < q) (z : ℚ) :
    (q • (unitRow (Y i) - z • unitRow l).sq).Step :=
  ⟨_, _, q, ray_center (f.color i) z, hq, rfl⟩

end Frame

lemma width_add (Y : Fin d → ℕ) (l : ℕ) (a t i) (b q r : ℚ) :
    width Y l (update a i (b+q)) t r = width Y l (update a i b) t r +
      q • (unitRow (Y i) - t i • unitRow l).sq := by
  rw [width, width, centerWidth_update, centerWidth_update]
  module

/-! ## Doubling widths -/

/-- All positive widths along the step have diagonal marker block with
volume proportional to the ray parameter, with source and target at 1 and 2.
This is suitable to apply the zero-ray doubling lemma. -/
structure Double (Y : Fin d → ℕ) (l : ℕ) (Q R : HMat ℕ) : Prop where
  step : (R-Q).Step
  ray : ∃ m : ℝ, ∀ q : ℚ, 0 < q → ∃ a,
    Block Y l (Q - (R-Q) + q • (R-Q)) a ∧ volume a = q * m

variable {Q R : HMat ℕ}

lemma Double.left (h : Double Y l Q R) (f : Frame Y l) : Q ∈ dom Y l := by
  obtain ⟨_,hr⟩ := h.ray
  obtain ⟨_,hb,_⟩ := hr 1 one_pos
  simpa using hb.mem f

lemma Double.right (h : Double Y l Q R) (f : Frame Y l) : R ∈ dom Y l := by
  obtain ⟨_,hr⟩ := h.ray
  obtain ⟨_,hb,_⟩ := hr 2 zero_lt_two
  simpa [two_smul, ← add_assoc] using hb.mem f

lemma double_of_block (ha : Pos a) {b : ℚ} (hb : 0 < b)
    (hQ : Block Y l Q (update a i b)) (hR : Block Y l R (update a i (2*b)))
    (hs : (R-Q).Step) : Double Y l Q R := by
  refine ⟨hs, volume (update a i b), ?_⟩
  intro q hq
  have w := hR.width.sub hQ.width
  refine ⟨update a i (q*b), ⟨ha.update i (mul_pos hq hb),
    (hQ.width.sub w).add (w.rat_smul _), ?_⟩, ?_⟩
  · rw [HMat.onSet_add, HMat.onSet_sub, HMat.onSet_rat_smul, HMat.onSet_sub,
      hQ.diag, hR.diag, diagWidth_update, diagWidth_update, diagWidth_update]
    module
  · rw [volume_update, volume_update, Rat.cast_mul, _root_.mul_assoc]

lemma Frame.double (f : Frame Y l) (ha : Pos a) {b : ℚ} (hb : 0 < b)
    (h : Neighbor t u i) (r : ℚ) :
    Double Y l (width Y l (update a i b) t r)
      (width Y l (update a i (2*b)) u (r + 2*b*(u i - t i)^2)) := by
  refine double_of_block ha hb (f.block (ha.update i hb) _ _)
    (f.block (ha.update i (mul_pos zero_lt_two hb)) _ _) ?_
  convert f.step i hb (2 * u i - t i) using 1
  rw [width, width, centerWidth_change _ _ (update a i b) _ t u i
    (fun j hj => by simp only [update_of_ne hj]) h, update_self, update_self]
  simp only [QMat.sq_sub, QMat.sq_rat_smul, QMat.cross_rat_smul]
  module

lemma Frame.double_half (f : Frame Y l) (ha : Pos a) (h : Neighbor t u i) (r : ℚ) :
    Double Y l (width Y l (update a i (a i / 2)) t r)
      (width Y l a u (r + a i*(u i - t i)^2)) := by
  simpa [mul_div_cancel₀] using f.double ha (half_pos (ha i)) h r

lemma Frame.double_self (f : Frame Y l) (ha : Pos a) (t r i) :
    Double Y l (width Y l (update a i (a i / 2)) t r) (width Y l a t r) := by
  simpa using f.double_half ha (Neighbor.refl t i) r

lemma width_upper (Y : Fin d → ℕ) (l : ℕ) (ha : Pos a) (t) :
    centerWidth Y (fun _ => l) a t ≤
      width Y l (fun i => 2 * a i) 0 (∑ i, 2 * a i * (t i)^2) := by
  refine (le_add_of_nonneg_right (centerWidth_nonneg Y (fun _ => l)
    (fun i => (ha i).le) (-t))).trans_eq ?_
  rw [width, centerWidth_zero, centerWidth, centerWidth, diagWidth, sum_smul,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.neg_apply, QMat.sq_sub, QMat.sq_rat_smul, QMat.cross_rat_smul]
  module

end OAI.NumberTheory.BSD.RADCOM.C13.Center
