module

public import OAI.NumberTheory.Langlands.Fr.RibbonBasic
public import OAI.NumberTheory.Langlands.Fr.Bridge

/-!
Slice at depth D is compatible with sums and nonnegative lags (trimmed at D).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

open scoped Pointwise

lemma mem_lag {d : ℝ} {M : Mod} {x : ι → R} :
    x ∈ lag d M ↔ ∃ q : ℚ, d ≤ q * logP p ∧ x ∈ boxBracket p q • M := by
  let Q := {q : ℚ // d ≤ q * logP p}
  have : Nonempty Q := by
    obtain ⟨q, hq⟩ := exists_lt_depth (p := p) d
    exact ⟨q, hq.le⟩
  let F (q : Q) := boxBracket p q.val • M
  have h : Antitone F := by
    intro q s h
    simp only [F, ← lag_q]
    exact lag_anti (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr h) (logP_pos p).le)
  have dir : Directed (· ≤ ·) F := fun i j => ⟨_, h (min_le_left i j), h (min_le_right i j)⟩
  rw [show lag d M = ⨆ q, F q by rw [iSup_subtype]; rfl,
     Submodule.mem_iSup_of_directed F dir, Subtype.exists]
  simp [F]

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p])
local notation "G" => fiber p (DA p (Rel g b))
local notation "st" => Digit.std p (DA p (Rel g b))
variable {d D : ℝ}

variable {M N : Submodule (AinfC p) (ι → FrameC p)}

def slice (D : ℝ) (M : Mod) : Raw p (DA p (Rel g b)) :=
  shape g b (M ⊔ deep p ι D)

lemma slice_mono (h : M ≤ N) : slice g b D M ≤ slice g b D N :=
  shape_mono g b (sup_le_sup h le_rfl)

lemma slice_sup (h : M ≤ span D (rat g)) :
    slice g b D (M ⊔ N) = slice g b D M ⊔ slice g b D N := by
  unfold slice
  rw [← shape_sup g b (sup_le h deep_le_span) le_sup_right le_sup_right]
  simp only [sup_assoc, sup_left_comm (deep ..), sup_idem]

variable [ShapeAPI p]

lemma slice_between (h : 0 ≤ D) (M : Mod) : Between 0 D (slice g b D M) := by
  rw [between_std_iff, ← shape_deep g b h]
  exact ⟨shape_mono g b le_sup_right, shape_le_std ..⟩

lemma slice_valid (h : 0 ≤ D) (M : Mod) : (G).valid (slice g b D M) :=
  (slice_between g b h M).isLat

lemma slice_shorten (hd : 0 ≤ d) (hD : d ≤ D) (h : M ≤ span D (rat g)) :
    slice g b d M = slice g b D M ⊔ shift d st := by
  unfold slice
  rw [← shape_deep g b hd, ← shape_sup g b (sup_le h deep_le_span) le_sup_right
    (deep_anti hD), sup_assoc, sup_eq_right.mpr (deep_anti hD)]

lemma slice_lag (hD : 0 ≤ D) (hd : 0 ≤ d) (h : M ≤ span D (rat g)) :
    slice g b D (lag d M) = shift d (slice g b D M) ⊔ shift D st := by
  have pos (q : ℚ) (hq : d ≤ q * logP p) : 0 ≤ q :=
    Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans hq) (logP_pos p))
  refine le_antisymm ?_ (sup_le (shift_le_iff.mpr ?_) (slice_between g b hD _).1)
  · rw [← shape_deep g b hD]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, w, hw, e⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp ha)
    obtain ⟨q, hq, y, hy, rfl⟩ := mem_lag.mp hx
    change boxBracket p q • y + w = _ at e
    obtain ⟨_, ⟨c, rfl⟩, v, hv, hcv⟩ := Submodule.mem_sup.mp (h hy)
    subst y
    refine Submodule.mem_sup.mpr
      ⟨dp g b (boxBracket p q • c), ?_, _, ⟨a - boxBracket p q • c, ?_, rfl⟩, by
        rw [← map_add, add_sub_cancel]⟩
    · rw [map_smul, ← qmul_of_nonneg (pos q hq)]
      refine qshift_le_shift hq (qmul_mem_qshift.mpr ⟨_, ?_, rfl⟩)
      exact Submodule.mem_comap.mpr (Submodule.mem_sup.mpr ⟨_, hy, _, neg_mem hv, by simp⟩)
    · apply Submodule.mem_comap.mpr
      rw [map_sub, map_smul, ← e, smul_add, add_assoc, add_sub_cancel_left]
      exact add_mem ((deep ..).smul_mem _ hv) hw
  · rintro q hq _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [qmul_of_nonneg (pos q hq), ← map_smul]
    refine ⟨_, ?_, rfl⟩
    obtain ⟨x, hx, w, hw, e⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp ha)
    apply Submodule.mem_comap.mpr
    rw [map_smul, ← e, smul_add]
    exact Submodule.mem_sup.mpr
      ⟨_, bracket_le_lag hq ⟨_, hx, rfl⟩, _, (deep ..).smul_mem _ hw, rfl⟩

end OAI.NumberTheory.Langlands.Fr
