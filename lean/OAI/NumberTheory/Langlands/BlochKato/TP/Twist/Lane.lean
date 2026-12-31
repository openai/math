module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Extra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Fit

/-!
# Bands of boxes for the extra marker
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

/-- Marking from the original markers paired with a band
(upper endpoint, negative lower endpoint) for the extra marker. -/
def lane (z : Stamp μ) (I : ℝ × ℝ) := mark (embed I z)

def bump (q : Base μ) (I : ℝ × ℝ) := tag (q.extend I)

lemma lane_post (q : Base μ) (I) : lane (post q) I = bump q I := by
  unfold lane embed; rw [show (post q).2 = 0 from rfl, map_zero]; rfl

lemma lane_mono (z : Stamp μ) : Monotone (lane z) := by
  intro _ _ h
  apply mark_le
  intro _ _ _ _ _ _ F u
  exact F.mono (add_le_add le_rfl (Base.extend_mono le_rfl h)) _

lemma lane_add (z z' : Stamp μ) (I J) :
    lane z I + lane z' J = lane (z + z') (I + J) := by
  unfold lane; rw [← map_add]
  exact congrArg mark (Prod.ext (Base.extend_add ..).symm (map_add _ _ _).symm)

lemma lane_bump (z : Stamp μ) (q : Base μ) (I J) :
    lane z I + bump q J = lane (z + post q) (I + J) := by rw [← lane_post, lane_add]

lemma bump_mono {q r : Base μ} {I J} (h : q ≤ r) (k : I ≤ J) :
    bump q I ≤ bump r J := tag_mono (Base.extend_mono h k)

lemma bump_add (q r : Base μ) (I J) :
    bump q I + bump r J = bump (q + r) (I + J) := by
  unfold bump; rw [← map_add, Base.extend_add]

lemma bump_zero : bump (μ := μ) 0 0 = 0 := by rw [bump, extend_zero, map_zero]

lemma lane_zero (I) : lane (μ := μ) 0 I = bump 0 I := lane_post 0 I

lemma lane_pad (z : Stamp μ) (I q) :
    lane (z + post q) I = lane z I + bump q 0 := by rw [lane_bump, add_zero]

lemma pad_mono (z : Stamp μ) {q r I J} (h : q ≤ r) (k : I ≤ J) :
    lane (z + post q) I ≤ lane (z + post r) J := by
  rw [lane_pad, lane_pad]
  exact add_le_add (lane_mono _ k) (bump_mono h le_rfl)

lemma lane_press (f : Poly μ) (r : ℚ) :
    lane (press f r) 0 = dye (over f) r := by
  simp [lane, press, embed, extend_zero, raise_atom, dye]

lemma lane_bound (z : Stamp μ) (I) :
    lane z I ≤ bump (z.1 + cost z.2) I := by
  rw [bump, extend_add, ← cost_raise]
  exact mark_bound ..

lemma point_none (r : ℝ) : point (none : Option μ) r = Base.extend 0 (r, -r) := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|i)
  · rw [point_same]; rfl
  · rw [point_ne (by simp)]; rfl

abbrev Z : Poly (Option μ) := MvPolynomial.X none

lemma dye_Z [Finite μ] {r : ℚ} (hr : 0 ≤ r) :
    dye (μ := Option μ) Z r = bump 0 (r, -(r : ℝ)) := by rw [dye_marker _ hr, point_none]; rfl

def stained (t : Tw μ) := mark (0, t)

namespace Frame

def slot (t : Tw (Option μ)) (p : Base μ) (I : ℝ × ℝ) :=
  F.box (p.extend I, t)

lemma at_lane (z : Stamp μ) (I) :
    F.atMark (lane z I) = F.slot (raise z.2) z.1 I := rfl

lemma at_bump (p I) :
    F.atMark (bump p I) = F.slot 0 p I := rfl

lemma at_stain (p I t) :
    F.atMark (bump p I + stained t) = F.slot t p I := by
  change F.box (_ + 0, 0 + t) = _
  rw [add_zero, zero_add]; rfl

lemma at_lane_dye (z I f r) :
    F.atMark (lane z I + dye f r) = F.slot (raise z.2 + atom f r) z.1 I := by
  change F.box (_ + 0, _) = _
  rw [add_zero]; rfl

lemma slot_mono (t) {p q : Base μ} {I J} (h : p ≤ q) (k : I ≤ J) :
    F.slot t p I ≤ F.slot t q J := F.mono (Base.extend_mono h k) _

lemma slot_inf (t p q I J) :
    F.slot t p I ⊓ F.slot t q J = F.slot t (p ⊓ q) (I ⊓ J) := by
  unfold slot; rw [Base.extend_inf, F.box_inf]

lemma slot_piece (p I) :
    F.slot 0 p I = g.piece (p.extend I).full := F.empty _

lemma piece_le_slot (c) : ∃ p I, g.piece c ≤ F.slot 0 p I := by
  suffices ∀ q : Base (Option μ), ∃ p I, q = Base.extend p I by
    obtain ⟨p, I, h⟩ := this c.base
    exact ⟨p, I, by rw [slot_piece, ← h]; exact g.piece_mono c.le_full⟩
  intro q
  exact ⟨⟨q.1, fun i => q.2 (some i)⟩, q.2 none, Prod.ext rfl (funext fun i => by cases i <;> rfl)⟩

lemma mem_slot (x : g.Space) : ∃ p I, x ∈ F.slot 0 p I := by
  obtain ⟨c, h⟩ := g.exists_incl x
  obtain ⟨p, I, k⟩ := F.piece_le_slot c
  exact ⟨p, I, k h⟩

/-- An actor bounded on all boxes, with no charge to the extra marker. -/
def level (x : g.Actor) := ∃ q, Fit F x (bump q 0)

end Frame

def extent (I : ℝ × ℝ) : ℝ := max (I.1 + I.2) 0

lemma extent_zero {I : ℝ × ℝ} (h : I.1 + I.2 ≤ 0) : extent I = 0 :=
  max_eq_right h

namespace Frame

variable [Finite μ]

lemma slot_rank (t p I) :
    (F.slot t p I).rank = extent I * vol (p.full (A := A)) := by
  rw [slot, F.rank, one_mul]
  exact vol_extend p.full I

lemma slot_cut_rank (t p I e) :
    (F.rect.cut e (F.slot t p I)).rank = extent I * vol (p.attach e) := by
  rw [slot, F.rank_cut, one_mul]
  exact vol_extend (p.attach e) I

lemma slot_defect (t p I e) :
    F.rect.defect e (F.slot t p I) = extent I * (vol (p.full (A := A)) - vol (p.attach e)) := by
  rw [Rect.defect, F.slot_rank, F.slot_cut_rank, mul_sub]

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
