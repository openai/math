module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Rack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

namespace Notch

def chop (x : ℝˢ) : ℝˢ := min rawRad (max x (-rawRad))
@[legal] theorem legal_chop : Legal chop := by unfold chop; legal
@[scoped trop_trigger chop] theorem chop_bound (x) : |chop x| ≤ (rawRad : ℝˢ) := by
  unfold chop; xtrop +cash
theorem chop_short {x y} (h : x ≤ y) :
    chop x ≤ chop y ∧ chop y - chop x ≤ y - x := by unfold chop; trop

def run (x : ℝˢ) : ℝˢ :=
  max (hfloor x) ((hfloor x + 1 : ℝˢ) + skips * (x - (hfloor x + 1 : ℝˢ)))
@[legal] theorem legal_run : Legal run := by unfold run; legal

theorem pos (x : ℝˢ) : (hfloor x : ℝˢ) ≤ x ∧ x < (hfloor x : ℝˢ) + 1 := by
  standardize; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem range (x : ℝˢ) : (hfloor x : ℝˢ) ≤ run x ∧ run x ≤ x := by
  unfold run
  refine ⟨le_max_left .., max_le (pos x).1 ?_⟩
  have h : 0 ≤ ((skips:ℝˢ)-1) * ((hfloor x + 1 : ℝˢ)-x) := by trop [pos x]
  linarith only [h]

theorem slide {x y : ℝˢ} (h : x ≤ y) :
    run x ≤ run y ∧ run y - run x ≤ skips * (y-x) := by
  by_cases e : hfloor x = hfloor y
  · unfold run
    rw [e]
    have m : (0:ℝˢ) ≤ skips * (y-x) := by trop
    constructor
    · exact max_le_max le_rfl (by linarith only [m])
    rw [sub_le_iff_le_add,add_max]
    exact max_le_max (by linarith only [m]) (by linarith only)
  have g : (hfloor x + 1 : ℝˢ) ≤ hfloor y := by xtrop +cash [pos x,pos y]
  constructor
  · trop [pos x,range x,range y]
  apply le_trans (sub_le_sub_right (range y).2 _)
  have t : (hfloor x + 1 : ℝˢ) + skips * (x - (hfloor x + 1 : ℝˢ)) ≤ run x :=
    le_max_right ..
  have m : 0 ≤ ((skips:ℝˢ)-1) * (y - (hfloor x + 1 : ℝˢ)) := by trop [pos y]
  linarith only [t,m]

theorem step {x y : ℝˢ} (h : y = x + (skips:ℝˢ)⁻¹) : run x ≤ hfloor y := by
  by_cases e : hfloor x = hfloor y
  · subst y
    rw [← e,run,max_le_iff]
    refine ⟨le_rfl,?_⟩
    have t := (pos (x + (skips:ℝˢ)⁻¹)).2
    rw [← e] at t
    rw [← le_sub_iff_add_le', ← le_div_iff₀' (by trop), show (hfloor x : ℝˢ) - (hfloor x + 1 : ℝˢ) = -1 by ring, neg_div, one_div]
    trop
  xtrop +cash [pos x,pos y,range x]

/-- One jog-stride increase in hard quantizer covers hard/soft error. -/
theorem pay {x y : ℝˢ} (h : K*y = K*x + (skips:ℝˢ)⁻¹) :
    (chop (hfloor (K*x)) - chop (run (K*x)))^2 ≤
      chop (hfloor (K*y)) - chop (hfloor (K*x)) := by
  obtain ⟨l,b⟩ := chop_short (range (K*x)).1
  rw [← neg_sq, neg_sub, sq]
  apply le_trans (mul_le_of_le_one_left (sub_nonneg.mpr l) (by trop [pos (K*x),range (K*x)]))
  exact sub_le_sub_right (chop_short (step h)).1 _

variable (G : Scale) [Deep G]

def soft : Curve G where
  run x := chop (run (K*x))
  mono := by intro x y h; exact (chop_short (slide (by gcongr; trop)).1).1
  mod := by intros; xtrop +cash
  legal := by legal

def hard : Curve G where
  run x := chop (hfloor (K*x))
  mono := by
    intro x y h
    have a : K*x ≤ K*y := by gcongr; trop
    have b : (hfloor (K*x) : ℝˢ) ≤ hfloor (K*y) := by
      standardize with a; exact_mod_cast Int.floor_mono a
    exact (chop_short b).1
  mod := by intros; xtrop +cash
  legal := by legal

open Classical in
def pose (s : Bit) (f : Curve G) :=
  if s = plus then f else f.flip

omit [Deep G] in
@[legal] theorem legal_pose : Legal (pose G) := by unfold pose; legal

abbrev wind (s) := pose G s (soft G)
abbrev dial (s) := pose G s (hard G)
@[legal] theorem legal_dial : Legal (dial G) := by unfold dial; legal

theorem wind_flip (s) : (wind G s).flip = wind G (rev s) := by
  rcases signs s with rfl|rfl <;> simp [wind,pose]
  unfold Curve.flip; congr; funext; simp [soft]

theorem gentle : (soft G).Gentle (pearl G) (skips*K) := by
  constructor
  · intro x y h
    have d := slide (show K*x ≤ K*y by gcongr; trop)
    simpa [soft, mul_assoc,mul_sub] using (chop_short d.1).2.trans d.2
  · rtrop
  · unfold soft; dsimp; xrtrop +cash

theorem wind_gentle (s) : (wind G s).Gentle (pearl G) (skips*K) := by
  unfold wind pose; split; exact gentle G; exact (gentle G).flip

theorem dial_cell (s x) :
    ↑(hfloor (dial G s x)) = dial G s x ∧ |dial G s x| ≤ rawRad := by
  have t (n : ℤˢ) : (hfloor (chop n) : ℝˢ) = chop n ∧ (hfloor (-chop n) : ℝˢ) = -chop n := by
    unfold chop
    standardize
    rw [← Int.cast_neg,← Int.cast_max,← Int.cast_min]
    simp only [← Int.cast_neg,Int.floor_intCast]; exact ⟨by simp,by simp⟩
  unfold dial pose
  split
  · exact ⟨(t _).1,chop_bound _⟩
  · rw [Curve.flip_run,abs_neg]; exact ⟨(t _).2,chop_bound _⟩
