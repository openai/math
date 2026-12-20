module
public import OAI.NumberTheory.EllipticRank.SAM.Keyboard
public import OAI.NumberTheory.EllipticRank.SAM.Walls
public import OAI.NumberTheory.EllipticRank.SAM.Fill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Keys
open scoped Clock
open Flag Mask

@[internal] def delay (c : Clock G) (i : ℕˢ) := c.M - (i+1)
theorem delay_bound (c : Clock G) (i) : delay c i ≤ c.M := by standardize; omega

variable (c : Clock G) (X : C.Obj) {k : ℕˢ} [G.Small (HFin k)]

@[internal] def note : HFin k ⟶ᵢ fixed ℕ := ★[m := c.M](fun j => m-(j.val+1))

omit [G.Small (HFin k)] in
@[simp] theorem note_eq (j : HFin k) : note c j = delay c (hval j) := by standardize; rfl
omit [G.Small (HFin k)] in
theorem note_bound (j : HFin k) : note c j ≤ c.M := by rw [note_eq]; exact delay_bound ..

def up : (Stage X k).Flag :=
  (board X).ink c.M (note c) (note_bound c) c.S (by rtrop) (by rtrop)
def down : (Stage X k).Flag :=
  (board X).ink c.M (note c) (note_bound c) (- (c.S:ℝˢ)) (by rtrop) (by rtrop)

theorem pitch : (board X).Paint (fun j : HFin k => (c.S:ℝˢ) * note c j) (up c X) :=
  (board X).paint_ink ..

theorem bass : (board X).Paint (fun j : HFin k => - (c.S:ℝˢ) * note c j) (down c X) :=
  (board X).paint_ink ..

theorem axis : Axis (up c X (k:=k)) (down c X) := (pitch c X).axis (bass c X) (by simp)

variable {X} (F : (Stage X k).Flag)

/-- Return on column axis, weights dropping by S per column
(for k < M). -/
def strum := ringBack (up c X) (down c X) F

@[legal] theorem legal_strum : Legal (strum (k:=k) (X:=X) c) := by unfold strum; legal

theorem improves (p) :
    F.moment ((board X).atSet p) ≤ (strum c F).moment ((board X).atSet p) := by
  rw [←pair_marker,←pair_marker]
  exact (pitch c X).improves (bass c X) (by simp) ((board X).paint_flag p) F

/-- Trace less initial moment on mask and returned moment on complement. -/
def cost (p) :=
  (strum c F).tr - (strum c F).moment ((board X).atSet (¬ₚp)) -
    F.moment ((board X).atSet p)

theorem cost_nonneg (p) : 0 ≤ cost c F p := by
  let s := board X (k:=k)
  have h := (strum c F).supermodular_moment (s.atSet p) (s.atSet (¬ₚp))
  rw [←s.cap (t:=IPred.emptyP) (by simp),s.empty,moment_bot,
      ←s.cup (t:=IPred.fullP) (by simp; grind),s.full,moment_top] at h
  unfold cost
  linarith only [h,improves c F p]

/-- Negligible cost on any prefix. Layer cake gives total prefix costs
controlled via the pairing rebate divided by S. -/
theorem cost_low (f : F.Within 0 1) (vol : (Stage X k).dim ≼ₐ[c.d] 1)
    (len : k < c.M) (j : Stop k) : cost c F (early j) ≤ₐ[c.d] 0 := by
  obtain ⟨t,et⟩ : ∃ t : HFin c.M, wall (note c) (hval t + 1) = early j := by
    standardize with len
    refine ⟨⟨capture-j.val-1, by omega⟩,?_⟩
    funext; exact propext (by dsimp; omega)
  have : G.Small (HFin c.M) := Scale.small_hFin (by trop)
  have s := Scale.single_le_sum (f:=fun t : HFin c.M => cost c F (wall (note c) (hval t+1)))
    (by unfold cost; legal) (fun t => cost_nonneg ..) t
  rw [et] at s
  have b : G.res c.S * cost c F (early j) ≤
      - F.pair (up c X) - (strum c F).pair (down c X) := by
    apply (mul_le_mul_of_nonneg_left s (by rtrop)).trans
    rw [(pitch c X).rise F _ _ (note_bound c) (by rtrop) (by rtrop),
      (bass c X).fall _ _ _ (note_bound c) (by rtrop) (by rtrop)]
    unfold cost
    focus_sum; intro; apply le_of_eq; ring
  have l : G.res c.S * cost c F (early j) ≤ (Stage X k).dim / 2 :=
    b.trans (by
      unfold strum
      linarith only [(axis c X).rebate F,norm_unit f,
        sq_nonneg (ringBack (up c X) (down c X) F).norm])
  rtrop only [l,vol]

/-- Modulo negligible, capture prefix moment difference by interval moment after return. -/
theorem finds (f : F.Within 0 1) (vol : (Stage X k).dim ≼ₐ[c.d] 1)
    (len : k < c.M) (i j : Stop k) :
    F.moment (left X i) - F.moment (left X j) ≤ₐ[c.d]
      (strum c F).moment (band X j i) := by
  have l : F.moment (left X i) - F.moment (left X j) ≤
      (strum c F).moment (band X j i) + cost c F (early j) := by
    have s := (strum c F).supermodular_moment (left X i) (right X j)
    have m : (strum c F).moment (left X i ⊔ right X j) ≤ (strum c F).moment ⊤ :=
      moment_mono ((axis c X).within f) le_top
    rw [moment_top] at m
    unfold cost band
    unfold left right at s m ⊢
    linarith only [s,m,improves c F (early i)]
  trop only [l,cost_low c F f vol len j]

end Keys
end OAI.NumberTheory.EllipticRank.SAM
