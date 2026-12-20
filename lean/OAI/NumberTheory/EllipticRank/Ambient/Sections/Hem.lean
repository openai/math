module
public import OAI.NumberTheory.RankCircuits.Rectangle.SectionPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open HX NSA Growth
open Square.Params
open scoped Classical

namespace Hem
variable (z : Sheets true)

/-- Strip package: dimensions and zero heights, tracks with height shift,
radix join lower bound. Use full strip (0 through bar), not just `Width`. -/
class Bound : Prop where
  unit_nonneg : 0 ≤ z.unit
  bound (x) : (z.v x).dim ≤ z.unit * z.B
  dim {x} : (0 ≤ x ∧ x ≤ z.bar) → (z.v x).dim = z.unit * z.G.res x
  height (x) : z.height (z.v x) = 0
  track {x y A} :
    (0 ≤ x ∧ x ≤ z.bar) → (0 ≤ y ∧ y ≤ z.bar) → z.OK A →
    x + z.ht A ≤ₐ[z.sharp.v] y →
    (z.v x).image (z.track A) ≤ z.v y
  split {x y} {m : ℕˢ} :
    (0 ≤ x ∧ x ≤ z.bar) → (0 ≤ y ∧ y ≤ z.bar) →
    0 < m → z.logSize m =ₐ[z.sharp.v] x →
    (z.v x).dim + (z.v y).dim ≤
      (z.v x ⊔ (z.v y).image (z.track (z.natMat m))).dim

variable [Bound z] {x y w : ℝˢ} {A : z.mat} {m : ℕˢ}

lemma track_pass (h : z.Pass x y A) :
    (z.v x).image (z.track A) ≤ z.v y :=
  Bound.track (by trop [h.left]) (by trop [h.right]) h.ok h.covers

lemma dim_weld (hx : 0 ≤ x ∧ x ≤ z.bar) (hy : 0 ≤ y ∧ y ≤ z.bar)
    (hw : 0 ≤ w ∧ w ≤ z.bar) (d : x + y =ₐ[z.sharp.v] w) :
    (z.v w).dim = (z.v x).dim + (z.v y).dim := by
  rw [Bound.dim hw,Bound.dim hx,Bound.dim hy, ← mul_add]
  congr 1
  rtrop

/-- Radix join fills combined width, by dimension. -/
lemma weld (hx : 0 ≤ x ∧ x ≤ z.bar) (hy : 0 ≤ y ∧ y ≤ z.bar)
    (p : 0 < m) (e : z.logSize m =ₐ[z.sharp.v] x)
    (hw : 0 ≤ w ∧ w ≤ z.bar) (d : x + y =ₐ[z.sharp.v] w) :
    z.v x ⊔ (z.v y).image (z.track (z.natMat m)) = z.v w := by
  apply Zone.eq_of_le_of_dim_ge
  · apply sup_le _ (Bound.track hy hw (z.ok_natMat _) (by trop))
    intro s a h
    simpa [z.track_one] using (Bound.track hx hw z.ok_one (by trop))
      (Zone.act_mem_image _ h)
  rw [dim_weld z hx hy hw d]
  exact Bound.split hx hy p e

/-- Radix pair disjoint. -/
lemma apart (hx : 0 ≤ x ∧ x ≤ z.bar) (hy : 0 ≤ y ∧ y ≤ z.bar)
    (p : 0 < m) (e : z.logSize m =ₐ[z.sharp.v] x) :
    z.v x ⊓ (z.v y).image (z.track (z.natMat m)) = ⊥ := by
  rw [← Zone.dim_eq_zero]
  refine le_antisymm ?_ (Zone.dim_nonneg _)
  linarith only [Bound.split hx hy p e, (z.v y).dim_image_le (z.track (z.natMat m)),
    (z.v x).dim_inf_add_sup ((z.v y).image (z.track (z.natMat m)))]

/-- Radix multiplier via stepping. -/
@[internal] def pad (y : ℝˢ) : ℕˢ := z.q.nat ^ z.step z.q y

omit [Bound z] in
lemma pad_pos (y : ℝˢ) : 0 < pad z y := by
  have h := z.q.nat_pos
  standardize with h
  exact pow_pos h _

omit [Bound z] in
lemma pad_size (hy : 0 ≤ y) : z.logSize (pad z y) =ₐ[z.sharp.v] y := by
  rw [pad, z.logSize_power]
  exact z.step_sharp z.q_mem hy

/-- A legally chosen complement (through the full bar). -/
def tail (y : ℝˢ) : z.C.Zone z.w :=
  (z.v (z.bar-y)).image (z.track (z.natMat (pad z y)))

omit [Bound z] in
@[legal] theorem legal_tail : Legal (tail z) := by unfold tail; legal

/-- An internal envelope around Pass. -/
@[internal] def Ready (x y : ℝˢ) (A : z.mat) :=
  (0 ≤ x ∧ x ≤ z.bar) ∧ (0 ≤ y ∧ y ≤ z.bar) ∧ z.OK A ∧ x + z.ht A ≤ z.bar

omit [Bound z] in
lemma ready (h : z.Pass x y A) : Ready z x y A :=
  ⟨by trop [h.left],by trop [h.right],h.ok,by trop [h.covers,h.right]⟩

/-- On internal envelope can trim track image to target along known complementary tail. -/
lemma reserve (h : Ready z x y A) :
    z.v y ⊓ tail z y = ⊥ ∧ (z.v x).image (z.track A) ≤ z.v y ⊔ tail z y := by
  obtain ⟨hx,hy,k,n⟩ := h
  have hy' : 0 ≤ z.bar-y ∧ z.bar-y ≤ z.bar := by trop
  have b : 0 ≤ z.bar ∧ z.bar ≤ z.bar := by trop
  refine ⟨apart z hy hy' (pad_pos z y) (pad_size z hy.1), ?_⟩
  rw [tail,weld z hy hy' (pad_pos z y) (pad_size z hy.1) b (by trop)]
  exact Bound.track hx b k (.of_le n)
