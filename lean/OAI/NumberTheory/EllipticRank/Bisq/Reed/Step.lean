module
public import OAI.NumberTheory.EllipticRank.Bisq.Dust
public import OAI.NumberTheory.EllipticRank.Bisq.Sizes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

/-- (number of chips per trajectory, depth from root) -/
abbrev StageRow := HFin (breaths+1) ×ᵢ HFin (full+1)

namespace Bench

scoped instance : Testable Beat := by
  have : gS.Small Beat := Scale.small_hFin (by trop)
  infer_instance

theorem pipe_small (z : Archive) : z.main.G.Small Pipe := by
  apply Scale.small_hFin
  change z.main.G.Mod (Q 1200000)
  trop

scoped instance : Testable Pipe := by
  have : topS.Small Pipe := by
    apply Scale.small_hFin
    change topS.Mod (Q 1200000)
    trop
  infer_instance

scoped instance : Nonempty Pipe := by standardize; infer_instance

scoped instance : Testable StageRow := by
  have a : gS.Small (HFin (breaths+1)) := Scale.small_hFin (by rw [hnatCast_add,hnatCast_one]; trop)
  have b : gS.Small (HFin (full+1)) := Scale.small_hFin (by rw [hnatCast_add,hnatCast_one]; trop)
  infer_instance

end Bench

@[internal] def count (r : StageRow) : ℕˢ := hval (ifst r)

@[internal] def row (t k : ℕˢ) : StageRow :=
  ★[T:=breaths,D:=full]((⟨min t T,by omega⟩, ⟨min k D,by omega⟩))

@[internal] def jobRow (i : Beat) := row (hval i + 1)

theorem count_le (r) : count r ≤ breaths := by standardize; omega

theorem count_row (t k) (h : t ≤ breaths) : count (row t k) = t := by
  standardize with h; exact min_eq_left h

@[simp] theorem count_job (i k) : count (jobRow i k) = hval i + 1 :=
  count_row _ _ (by standardize; omega)

@[simp] theorem count_start (i : Beat) : count (row (hval i) 0) = hval i :=
  count_row _ _ (by standardize; omega)

theorem classify (r) : count r = 0 ∨
    ∃ i, r = jobRow i full ∨ ∃ k < full, r = jobRow i k := by
  standardize
  rcases r with ⟨⟨t,ht⟩,⟨k,hk⟩⟩
  cases t with
  | zero => left; rfl
  | succ i =>
    right; refine ⟨⟨i,by omega⟩,?_⟩
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with e | e
    · left; simp; omega
    · right; refine ⟨k,e,?_⟩; simp; omega

@[internal] def height (r : StageRow) : ℕˢ :=
  count r * (full+1) + (full - hval (isnd r))

theorem cellHeight (t k) (h : t ≤ breaths) (u : k ≤ full) :
    height (row t k) = t * (full+1) + (full - k) := by
  standardize with h u
  simp [min_eq_left h,min_eq_left u]

theorem before (i) : height (row (hval i) 0) < height (jobRow i full) := by
  unfold jobRow
  rw [cellHeight _ _ (by standardize; omega) (by standardize; omega),
    cellHeight _ _ (by standardize; omega) le_rfl]
  standardize; rw [add_mul]; omega

theorem ascend (i k) (l : k < full) :
    height (jobRow i (k+1)) < height (jobRow i k) := by
  standardize with l; dsimp; omega

theorem count_short (r) : gS.Mod (count r) := by
  have l : (count r : ℝˢ) ≤ breaths := by exact_mod_cast count_le r
  trop

theorem height_short (r) : gS.Mod (height r) := by
  have u : ((full - hval (isnd r):ℕˢ):ℝˢ) ≤ full := by
    standardize; exact_mod_cast Nat.sub_le ..
  rw [height,hnatCast_add,hnatCast_mul,hnatCast_add,hnatCast_one]
  trop [count_short r]

theorem lower_step {g : Scale} (h : gS ≤ g) {r s} (l : height r < height s) :
    g.res (height r) < g.res (height s) := by
  have a : (height r:ℝˢ) + 1 ≤ height s := by standardize with l; exact_mod_cast l
  rtrop [height_short r,height_short s]
