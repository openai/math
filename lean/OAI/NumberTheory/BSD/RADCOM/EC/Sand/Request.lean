module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Tensor
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Sandwich

/-!
# Mask cuts are Taylor tests
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open C04.Raster Jet

section
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {w : ι → KB} {U V : Submodule KB (ι → KB)}

/-- Annihilation of row space. -/
def Killed (w : ι → KB) (U : Submodule KB (ι → KB)) : Prop :=
  ∀ y ∈ U, y ⬝ᵥ w = 0

lemma killed_map {v : κ → KB} (M : Matrix ι κ KB) :
    Killed v (U.map M.vecMulLinear) ↔ Killed (M *ᵥ v) U := by
  simp [Killed, Submodule.mem_map, dotProduct_mulVec]


lemma killed_dual [DecidableEq ι] :
    Killed w U ↔ dotProductEquiv KB ι w ∈ U.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  simp [Killed, dotProduct_comm w]

lemma killed_iSup {J : Sort*} (F : J → Submodule KB (ι → KB)) :
    Killed w (⨆ j, F j) ↔ ∀ j, Killed w (F j) := by
  classical
  simp only [killed_dual, Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf]

lemma killed_span (S : Set (ι → KB)) :
    Killed w (Submodule.span KB S) ↔ ∀ y ∈ S, y ⬝ᵥ w = 0 := by
  classical
  rw [killed_dual, Submodule.mem_dualAnnihilator]
  change Submodule.span KB S ≤ LinearMap.ker _ ↔ _
  simp [Submodule.span_le, Set.subset_def, dotProduct_comm w]

lemma killed_le (h : ∀ w, Killed w V → Killed w U) : U ≤ V := by
  classical
  apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
  intro f
  obtain ⟨w,rfl⟩ := (dotProductEquiv KB ι).surjective f
  simpa only [←killed_dual] using h w

end

variable {E : Curve} {g : ℕ}

/-- Slice at a copy. Slot explicit to avoid inference issues. -/
def slice (s : Slot (Fin g)) (v : s.idx → KB) (b : Fin s.aux) : Ix s.deg → KB :=
  fun j => v (b,j)

def part (E : Curve) (s : Slot (Fin g)) (v : s.idx → KB) (b : Fin s.aux) :=
  make E s.deg (slice s v b)

lemma killed_mask (s : Slot (Fin g)) (v : s.idx → KB) (a : Mask g (Site E)) (t : ℝ) :
    Killed v (a.rows E.adapt s t) ↔
      ∀ b j, a.score (s.ages (b,j)) < t → stamp (slice s v b) a.label j = 0 := by
  rw [Mask.rows, Slot.row, killed_span, Set.forall_mem_image, Prod.forall]
  simp [dotProduct, Fintype.sum_prod_type, Slot.prod_apply, stamp, slice]

/-- Degree assigned by slot span at scale N, less a fixed offset M. -/
structure TracksAge (N M : ℕ) (s : Slot (Fin g)) : Prop where
  pos : 0 < N
  degree (i) : N * s.span i = s.deg i + (M : ℝ)

variable {N M : ℕ} {s : Slot (Fin g)} {v : s.idx → KB}
  {a : Mask g (Site E)} {t : ℝ}

def drag (g M : ℕ) : ℝ := g * ((M : ℝ)+1)

namespace TracksAge

lemma pos_error (h : TracksAge N M s) (i) (j : Fin (s.deg i)) (p : Site E) :
    |N * s.pos i j - skip p j| ≤ (M:ℝ)+1 := by
  have hd : (0 : ℝ) < s.deg i := by exact_mod_cast Fin.pos j
  have hj : (j.val : ℝ)+1 ≤ s.deg i := by exact_mod_cast j.isLt
  let w := ((j.val : ℝ)+1/2) / s.deg i
  have eq : N * s.pos i j = (j.val : ℝ)+1/2 + M*w := by
    rw [Slot.pos, Slot.mid, ←mul_div_assoc, ←mul_assoc, h.degree,
      add_mul, add_div, mul_div_cancel_left₀ _ hd.ne', mul_div_assoc]
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := (div_le_one hd).mpr (by linarith)
  have lo : (j.val : ℝ) ≤ skip p j := by exact_mod_cast le_skip p j
  have hi : (skip p j : ℝ) ≤ j.val + 1 := by exact_mod_cast skip_le p j
  rw [eq, abs_le]
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg M (α := ℝ)) hw]
  · linarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg M)]

lemma score_error (h : TracksAge N M s) (a : Mask g (Site E)) (b j) :
    |N * a.score (s.ages (b,j)) - mass a.active a.label j| ≤ drag g M := by
  rw [Mask.score, mass, Finset.mul_sum, Nat.cast_sum, ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun i _ => h.pos_error i (j i) (a.label i))).trans ?_)
  have hn : a.active.card ≤ g := by simpa using a.active.card_le_univ
  rw [Finset.sum_const, nsmul_eq_mul, drag]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

variable [JetDivision] [JetRowThm]

lemma clears (h : TracksAge N M s) (hv : Killed v (a.rows E.adapt s t)) (b) :
    Clears (part E s v b) a.active a.label (N*t - drag g M) := by
  rw [killed_mask] at hv
  refine clears_make fun j hj => ?_
  have hlo : t ≤ a.score (s.ages (b,j)) := le_of_not_gt fun he => hj (hv b j he)
  linarith [(abs_le.mp (h.score_error a b j)).2,
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg N)]

variable [CubeLaw] [Unary] [BandBasis]

lemma killed (h : TracksAge N M s)
    (hv : ∀ b, Clears (part E s v b) a.active a.label (N*t + drag g M)) :
    Killed v (a.rows E.adapt s t) := by
  rw [killed_mask]
  intro b j hj
  by_contra ne
  unfold part at hv
  linarith [(hv b).mass ne, (abs_le.mp (h.score_error a b j)).1,
    mul_lt_mul_of_pos_left hj (Nat.cast_pos.mpr h.pos)]

end TracksAge

lemma source_age {N R copies : ℕ} (h : 0 < N) :
    TracksAge N 0 (sourceSlot g R N copies) :=
  ⟨h, fun _ => by simp [sourceSlot]⟩

end OAI.NumberTheory.BSD.RADCOM.Sand
