module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Twist
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Blurred frames

A blur parameter controls both a neighborhood of parameters and a maximum
width of a disturbance subspace. This latter width is *strictly*
budgeted, to leave room for further disturbance during interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Filter

variable {p : ℕ} [Fact p.Prime] {X Y : Block}

/-- A cost-zero idempotent with a narrow factorization. -/
structure Ink.Halo (P : Ink Y Y (QpBar p)) (δ : ℝ) : Prop where
  fixed : P.Fixed
  bound : P.Bound 0
  idem : ∀ᶠ l in atTop, P l * P l = P l
  span : ∃ (Z : Block) (L : Ink Y Z (QpBar p)) (R : Ink Z Y (QpBar p)), Z.rank < δ ∧
    L.Small ∧ R.Small ∧ L.Bound 0 ∧ R.Bound 0 ∧ ∀ᶠ l in atTop, R l * L l = P l

/-- Widen a subspace by the given rate. -/
def Ink.widen (P : Ink Y Y (QpBar p)) (t : ℝ) : Twist p Y Y where
  hom := (.id Y : Ink ..) - P + P.seq (Twist.shift p Y t).hom
  inv := (.id Y : Ink ..) - P + P.seq (Twist.shift p Y t).inv

namespace Request

variable (r : Request p)

/-- Exact frame on a blue parameter. -/
def frame (y : r.f.Space) : Twist p r.block r.block :=
  Twist.frame r.r r.s (r.f.entry y).pull


def gain := 2 * r.cost + 1

def blurCost := r.gain + r.cost

def swell (P : Ink r.Y r.Y (QpBar p)) : Twist p r.block r.block :=
  (Twist.refl p r.X).pair (P.widen r.gain)

/-- Set of possible frames after blurring (including widening).
Use with `0 < δ ≤ r.f.radius`. -/
def blur (δ : ℝ) (z : Ground p) : Set (Twist p r.block r.block) :=
  {F | ∃ y ∈ r.f.blue, r.f.sep y (r.f.obs z) ≤ δ ∧
    ∃ P : Ink r.Y r.Y (QpBar p), P.Halo δ ∧ F = (r.swell P).seq (r.frame y)}

end Request

namespace Ink.Halo

lemma zero {δ : ℝ} (hδ : 0 < δ) : Halo (0 : Ink Y Y (QpBar p)) δ where
  fixed := .zero
  bound := .zero
  idem := .of_forall fun _ => zero_mul _
  span := ⟨Y.copies 0, 0, 0, by simpa [Block.copies], .zero, .zero, .zero, .zero,
    .of_forall fun _ => Matrix.zero_mul _⟩

variable {P : Ink Y Y (QpBar p)} {δ t : ℝ} (h : P.Halo δ)

include h

lemma small : P.Small := ⟨h.fixed, _, h.bound⟩

lemma bound_widen (ht : 0 ≤ t) : (P.widen t).Bound t := by
  have k := Twist.bound_shift (X := Y) (p := p) (c := t)
  rw [abs_of_nonneg ht] at k
  exact ⟨.add (.mono (.sub .id h.bound) ht) ((h.bound.seq k.hom).mono (zero_add _).le),
    .add (.mono (.sub .id h.bound) ht) ((h.bound.seq k.inv).mono (zero_add _).le)⟩


lemma good_widen : (P.widen t).Good := by
  have core {l : ℕ} {a b : QpBar p} (e : a * b = 1) (k : P l * P l = P l) :
      (1 - P l + (a • 1) * P l) * (1 - P l + (b • 1) * P l) = 1 := by
    have hl : P l * (1 - P l) = 0 := by rw [mul_sub, mul_one, k, sub_self]
    have hr : (1 - P l) * P l = 0 := by rw [sub_mul, one_mul, k, sub_self]
    have hid : (1 - P l) * (1 - P l) = 1 - P l := by rw [sub_mul, one_mul, hl, sub_zero]
    simp only [smul_mul_assoc, one_mul]
    rw [add_mul, mul_add, hid, mul_smul_comm, hr, smul_zero, add_zero]
    rw [smul_mul_assoc, mul_add, hl, zero_add, mul_smul_comm, k, smul_smul, e,
      one_smul, sub_add_cancel]
  constructor
  · exact .add (.sub .id h.small) (h.small.seq Twist.good_shift.small)
  · exact .add (.sub .id h.small) (h.small.seq Twist.good_shift.inv_small)
  · filter_upwards [h.idem] with _ k using core (inv_mul_cancel₀ ((OC.rounding p).ne_zero _)) k
  · filter_upwards [h.idem] with _ k using core (mul_inv_cancel₀ ((OC.rounding p).ne_zero _)) k

end Ink.Halo

namespace Ink.Blue

variable {M : Ink X Y (Cp p)} (h : M.Blue)
include h

lemma pull_fixed : M.pull.Fixed := by
  rw [Ink.Blue, Literal.stages, eventually_map] at h
  filter_upwards [h] with E hE
  refine .of_forall fun l i j => ?_
  obtain ⟨a, ha, e⟩ := hE l i j
  have hinj := (algebraMap (QpBar p) (Cp p)).injective
  simp only [pull, Matrix.map_apply, ← e, Function.leftInverse_invFun hinj _]
  exact ha

lemma map_pull (l i j) : algebraMap _ _ (M.pull l i j) = M l i j := by
  rw [Ink.Blue, Literal.stages, eventually_map] at h
  obtain ⟨E, hE⟩ := h.exists
  obtain ⟨a, _, e⟩ := hE l i j
  exact Function.invFun_eq ⟨_, e⟩

lemma pull_bound {c} (k : M.Bound c) : M.pull.Bound c := by
  intro d hd
  filter_upwards [k d hd] with l t i j
  simpa only [← h.map_pull, norm_algebraMap, norm_one, mul_one] using t i j

end Ink.Blue


namespace Fountain.Clean

variable {f : Fountain p X Y} (h : f.Clean) {y : f.Space}
include h

lemma entry_bound (hy : y ∈ f.blue) : (f.entry y).pull.Bound f.cost := by
  apply (h.blue _ hy).pull_bound
  exact .of_eventually (h.bound.mono fun _ t => t _ (h.subset hy))

lemma entry_small (hy : y ∈ f.blue) : (f.entry y).pull.Small :=
  ⟨(h.blue _ hy).pull_fixed, _, h.entry_bound hy⟩

end Fountain.Clean

namespace Request

variable {S : StudyOf p} {U : Region p} {r : Request p}
  {δ : ℝ} {z : Ground p} {F : Twist p r.block r.block} {y : r.f.Space}

lemma cost_nonneg (h : r.f.Clean) : 0 ≤ r.cost :=
  add_nonneg (le_max_of_le_left (abs_nonneg _)) h.nonneg

lemma gain_nonneg (h : r.f.Clean) : 0 ≤ r.gain := by
  have := cost_nonneg h
  unfold gain
  positivity

lemma good_frame (h : r.f.Clean) (hy : y ∈ r.f.blue) : (r.frame y).Good :=
  Twist.good_frame (h.entry_small hy)

lemma bound_frame (h : r.f.Clean) (hy : y ∈ r.f.blue) : (r.frame y).Bound r.cost :=
  Twist.bound_frame _ _ h.nonneg (h.entry_bound hy)

lemma good_blur (h : r.f.Clean) (he : F ∈ r.blur δ z) : F.Good := by
  obtain ⟨_, hy, _, _, hP, rfl⟩ := he
  exact (Twist.good_refl.pair hP.good_widen).seq (good_frame h hy)

lemma bound_blur (h : r.f.Clean) (he : F ∈ r.blur δ z) : F.Bound r.blurCost := by
  obtain ⟨_, hy, _, _, hP, rfl⟩ := he
  have h₀ := gain_nonneg h
  exact ((Twist.bound_refl.mono h₀).pair (hP.bound_widen h₀)).seq (bound_frame h hy)

namespace Good

variable (h : r.Good S U)
include h

lemma blur_nonempty (hδ : 0 < δ) (hz : pt z ∈ U) : (r.blur δ z).Nonempty := by
  obtain ⟨y, hy, e⟩ := h.info.dense (h.info.valid hz) δ hδ
  exact ⟨_, y, hy, e, _, .zero hδ, rfl⟩

open scoped Topology

lemma blur_local (hδ : 0 < δ) (hz : pt z ∈ U) :
    ∀ᶠ w in 𝓝 z, r.blur δ w = r.blur δ z := by
  have one : ∀ a b, r.f.sep (r.f.obs a) (r.f.obs b) ≤ δ → r.blur δ a ⊆ r.blur δ b := by
    rintro a b e _ ⟨y, hy, t, g⟩
    exact ⟨y, hy, (h.info.triangle ..).trans (max_le t e), g⟩
  filter_upwards [h.info.continuous hz δ hδ] with w hw
  exact le_antisymm (one _ _ hw) (one _ _ ((h.info.symm ..).trans_le hw))

end Good

end Request

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
