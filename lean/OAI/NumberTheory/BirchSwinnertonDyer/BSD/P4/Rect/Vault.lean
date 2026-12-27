module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SwitchZoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps

/-!
# Jumping between packets

`Leap n p q c d w` licenses a carrier with spoke w. Source cutoff
is c, target cutoff d.

* If roots agree, the carrier is cutoff increase. The spoke is zero.
* If roots differ, the carrier is transport across the spoke (from
  old to new root), and the two root leg cuts impose the spoke gate
  by thick contact.

No assumptions on c,d (but e.g. can choose above both tops). The
conditions are homogeneous: `Leap.zoom`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open P2 Real

def Slab.Stretches (n : ℕ) (I J : Slab) (w : Spoke) : Prop :=
  Leg.Thick w.seam I.bottom I.hi J.bottom J.hi n n

structure Leap (n : ℕ) (p q : Packet) (c d : ℝ) (w : Spoke) : Prop where
  valid : w.Valid
  same : p.root = q.root → w = 0 ∧ c ≤ d
  move : p.root ≠ q.root → w.CanSwitch c d ∧ p.slab.Stretches n q.slab w


variable (n : ℕ)

theorem Slab.exists_stretches (I J : Slab) :
    ∃ w : Spoke, w.Valid ∧ I.Stretches n J w := by
  obtain ⟨v,h,-⟩ := Window.exists_dominant (J.bottom - I.hi) (J.hi - I.bottom)
    zero_lt_one (2 * (n : ℝ) * exp I.hi)
  refine ⟨fun _ => v, Spoke.Valid.const v, ?_⟩
  rintro s ⟨l,r⟩ z ⟨l',r'⟩
  rw [Spoke.seam_toProfile,(Spoke.Valid.const _).apply]
  exact le_trans
    ((mul_le_mul_of_nonneg_right (show (n : ℝ) + n - 1 ≤ 2 * n by linarith)
      (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr r.le) (by positivity)))
    (h _ ⟨by linarith, by linarith⟩)


theorem Packet.leap (p q : Packet) (c D : ℝ) :
    ∃ (d : ℝ) (w : Spoke), D ≤ d ∧ Leap n p q c d w := by
  by_cases e : p.root = q.root
  · exact ⟨max D c,0,le_max_left .., Spoke.valid_zero,fun _ => ⟨rfl,le_max_right ..⟩,
      fun n => (n e).elim⟩
  obtain ⟨w,hw,r⟩ := p.slab.exists_stretches n q.slab
  obtain ⟨d,h,g⟩ := ((Filter.eventually_ge_atTop D).and (hw.switch_eventually c)).exists
  exact ⟨d,w,h,hw,fun h => (e h).elim,fun _ => ⟨g,r⟩⟩


variable {n}

namespace Slab

/-- Shift slab by log scale. -/
def plus (I : Slab) (z : ℝ) : Slab := ⟨I.lo + z,I.hi + z⟩

@[simp] theorem plus_lo (I : Slab) (z) : (I.plus z).lo = I.lo + z := rfl
@[simp] theorem plus_hi (I : Slab) (z) : (I.plus z).hi = I.hi + z := rfl
@[simp] theorem plus_bottom (I : Slab) (z) : (I.plus z).bottom = I.bottom + z := by
  simp [bottom,min_add_add_right]

theorem Stretches.plus {I J : Slab} {w w'} (h : I.Stretches n J w) {z}
    (s : Spoke.Zoom (exp z) w w') :
    (I.plus z).Stretches n (J.plus z) w' := by
  simp only [Stretches,plus_bottom,plus_hi]
  intro t ht x hx
  obtain ⟨u,rfl⟩ : ∃ u, t = u + z := ⟨t-z,(sub_add_cancel ..).symm⟩
  rw [add_right_comm] at hx
  rw [s.seam]
  simp only [Set.mem_Ico, add_le_add_iff_right, add_lt_add_iff_right] at ht hx
  rw [add_comm u z,exp_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h u ht x hx) (exp_pos _).le

end Slab

theorem Leap.zoom {p q p' q' : Packet} {c d w w'} (h : Leap n p q c d w) {z}
    (s : Spoke.Zoom (exp z) w w')
    (r : p'.root = p.root) (r' : q'.root = q.root)
    (l : p'.slab = p.slab.plus z) (l' : q'.slab = q.slab.plus z) :
    Leap n p' q' (c+z) (d+z) w' where
  valid := s.valid h.valid
  same e := by
    obtain ⟨a,b⟩ := h.same (r.symm.trans (e.trans r'))
    refine ⟨?_,add_le_add b le_rfl⟩
    ext; simp [s.apply,a]
  move n := by
    obtain ⟨a,b⟩ := h.move (by rwa [← r, ← r'])
    rw [l,l']
    exact ⟨s.check_canSwitch.mpr a,b.plus s⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
