module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Angular intervals for glider connectors

See `Glide.Face` and ADS rgeo. Here are elementary facts about
the four legs in meridian angle, viewed on the line with endpoints at
mouth centers. We give them in s units, then also in pocket units (`Y`).

* `Quarter`: good aperture placements (holds for regular annuli).
* Hinge clearances and endpoint bounds, `cover`, disjointness
  (`sep`, `unique`), `center_clear`.
* Reversing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Quay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc T.Glide Fly
open scoped ZoomCalc.Fast

variable [Zoom]

lemma pi_bounds : 3 ≤ K.pi ∧ K.pi ≤ 4 := by
  have h₁ := K.real_strictMono.monotone Real.pi_gt_three.le
  have h₂ := K.real_strictMono.monotone Real.pi_lt_four.le
  rw [map_ofNat] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma pi_sharp : 3.141 < K.pi ∧ K.pi < 3.142 := by
  have h₁ := K.real_strictMono (lt_trans (by norm_num : (3.141:ℝ) < 3.1415) Real.pi_gt_d4)
  have h₂ := K.real_strictMono (lt_trans Real.pi_lt_d4 (by norm_num : _ < (3.142:ℝ)))
  norm_num [map_ofNat] at h₁ h₂ ⊢
  exact ⟨h₁,h₂⟩

lemma turn_zero : Turn 0 := by simp [Turn]

lemma turn_two_pi : Turn (2*K.pi) := by simp [Turn, K.pi_ne_zero]

lemma turn_neg {v} (h : Turn v) : Turn (-v) := by
  unfold Turn; rw [neg_div]
  exact IntK.neg h

lemma turn_add {v w} (h : Turn v) (g : Turn w) : Turn (v+w) := by
  unfold Turn; rw [add_div]
  exact IntK.add h g

lemma turn_sub {v w} (h : Turn v) (g : Turn w) : Turn (v-w) := by
  unfold Turn; rw [sub_div]
  exact IntK.sub h g

lemma turn_le {v w} (h : Turn v) (g : Turn w) (l : v < w) : v + 2*K.pi ≤ w := by
  have p := mul_pos zero_lt_two K.pi_pos
  have := IntK.add_one_le h g ((div_lt_div_iff_of_pos_right p).mpr l)
  apply (div_le_div_iff_of_pos_right p).mp
  rwa [add_div, div_self p.ne']

lemma turn_cover (x : K) : ∃ v, Turn v ∧ v ≤ x ∧ x < v + 2*K.pi := by
  have p := mul_pos zero_lt_two K.pi_pos
  obtain ⟨n,hn,h,g⟩ := IntK.exists_floor (x / (2*K.pi))
  refine ⟨n * (2*K.pi), ?_, (le_div_iff₀ p).mp h, ?_⟩
  · unfold Turn; rwa [mul_div_cancel_right₀ _ p.ne']
  simpa [add_mul] using (div_lt_iff₀ p).mp g

/-! ## Endpoint arithmetic -/

variable (a : Ann K)

/-- The turn to add when reversing a leg. -/
def flipBy : Leg → K
  | .right => 0
  | _ => 2*K.pi

lemma turn_flipBy (l : Leg) : Turn (flipBy l) := by
  cases l <;> first | exact turn_zero | exact turn_two_pi

omit [Zoom] in
lemma rev_rev (l : Leg) : l.rev.rev = l := by cases l <;> rfl

lemma flipBy_rev (l : Leg) : flipBy l.rev = flipBy l := by cases l <;> rfl

lemma rev_hinge (l : Leg) : l.rev.hinge = -l.hinge + flipBy l := by
  cases l <;> simp only [Leg.rev, Leg.hinge, flipBy] <;> karith

lemma rev_lo (l : Leg) : l.rev.lo a = -l.hi a + flipBy l := by
  cases l <;> simp only [Leg.rev, Leg.lo, Leg.hi, flipBy] <;> karith

lemma rev_hi (l : Leg) : l.rev.hi a = -l.lo a + flipBy l := by
  cases l <;> simp only [Leg.rev, Leg.lo, Leg.hi, flipBy] <;> karith

lemma mouth_hi (l : Leg) : ∃ i, l.hi a = a.center i := by
  cases l
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

lemma mouth_hi' (l : Leg) : ∃ i v, Turn v ∧ l.hi a = a.center i + v := by
  obtain ⟨i,h⟩ := mouth_hi a l
  exact ⟨i,0,turn_zero,h.trans (add_zero _).symm⟩

lemma mouth_lo (l : Leg) : ∃ i v, Turn v ∧ l.lo a = a.center i + v := by
  cases l
  · refine ⟨3,_,turn_neg turn_two_pi,?_⟩
    change -a.offR = 2*K.pi - a.offR + _
    karith
  · exact ⟨0,0,turn_zero,(add_zero _).symm⟩
  · exact ⟨1,0,turn_zero,(add_zero _).symm⟩
  · exact ⟨2,0,turn_zero,(add_zero _).symm⟩

lemma hi_at (i : Fin 4) : ∃ l : Leg, a.center i = l.hi a := by
  fin_cases i
  · exact ⟨.right,rfl⟩
  · exact ⟨.north,rfl⟩
  · exact ⟨.left,rfl⟩
  · exact ⟨.south,rfl⟩

lemma lo_at (i : Fin 4) : ∃ (l : Leg) (v : K), Turn v ∧ a.center i = l.lo a + v := by
  fin_cases i
  · exact ⟨.north,0,turn_zero,(add_zero _).symm⟩
  · exact ⟨.left,0,turn_zero,(add_zero _).symm⟩
  · exact ⟨.south,0,turn_zero,(add_zero _).symm⟩
  · refine ⟨.right,_,turn_two_pi,?_⟩
    change 2*K.pi - a.offR = -a.offR + _
    karith

/-! ## A placement -/

structure Quarter : Prop where
  scale : 0 < a.a
  door : 0 < a.door
  right : 10 * a.door < a.offR ∧ a.offR < 1/100
  left : 10 * a.door < a.offL ∧ a.offL < 1/100

variable {a}

lemma quarter {w} (h : a.Regular w) : Quarter a :=
  ⟨h.a.pos, h.door.pos, h.offR, h.offL⟩

namespace Quarter
variable (h : Quarter a)
include h

lemma hinge_clear (l : Leg) :
    l.lo a + 10*a.door < l.hinge ∧ l.hinge + 10*a.door < l.hi a := by
  cases l <;> simp only [Leg.lo, Leg.hinge, Leg.hi] <;> constructor <;>
    karith [h.right.1, h.right.2, h.left.1, h.left.2, pi_bounds.1]

lemma width (l : Leg) : l.lo a + 20*a.door < l.hi a := by
  karith [(h.hinge_clear l).1,(h.hinge_clear l).2]

lemma offset (l : Leg) :
    l.hinge - l.lo a < K.pi/2 ∧ l.hi a - l.hinge < K.pi/2 := by
  cases l <;> simp only [Leg.lo, Leg.hinge, Leg.hi] <;> constructor <;>
    karith [h.right.1, h.right.2, h.left.1, h.left.2, pi_bounds.1, h.door]

lemma order :
    -a.offR < a.offR ∧ a.offR < K.pi - a.offL ∧ K.pi - a.offL < K.pi + a.offL ∧
    K.pi + a.offL < 2*K.pi - a.offR := by
  refine ⟨?_,?_,?_,?_⟩ <;> karith [h.right.1,h.right.2,h.left.1,h.left.2,h.door,pi_bounds.1]

lemma span (l : Leg) : -a.offR ≤ l.lo a ∧ l.hi a ≤ 2*K.pi - a.offR := by
  obtain ⟨p,q,r,s⟩ := h.order
  cases l
  · exact ⟨le_rfl, q.le.trans (r.le.trans s.le)⟩
  · exact ⟨p.le, r.le.trans s.le⟩
  · exact ⟨p.le.trans q.le, s.le⟩
  · exact ⟨p.le.trans (q.le.trans r.le), le_rfl⟩

omit h in
private lemma hinge_nonneg (l : Leg) : 0 ≤ l.hinge := by
  cases l <;> simp only [Leg.hinge] <;> karith [pi_bounds.1]

lemma bounds (l : Leg) :
    |l.lo a| ≤ 8 ∧ |l.hi a| ≤ 8 ∧ 0 ≤ l.hinge ∧ l.hinge ≤ 8 := by
  obtain ⟨g,k⟩ := h.hinge_clear l
  obtain ⟨s,t⟩ := h.span l
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,hinge_nonneg l,?_⟩ <;>
    karith [g,k,s,t,h.right.1,h.right.2,h.door,pi_bounds.2]

private lemma sep0 (l l' : Leg) : l = l' ∨ l.hi a ≤ l'.lo a ∨ l'.hi a ≤ l.lo a := by
  obtain ⟨-,q,r,-⟩ := h.order
  cases l <;> cases l'
  · exact .inl rfl
  · exact .inr (.inl le_rfl)
  · exact .inr (.inl q.le)
  · exact .inr (.inl (q.le.trans r.le))
  · exact .inr (.inr le_rfl)
  · exact .inl rfl
  · exact .inr (.inl le_rfl)
  · exact .inr (.inl r.le)
  · exact .inr (.inr q.le)
  · exact .inr (.inr le_rfl)
  · exact .inl rfl
  · exact .inr (.inl le_rfl)
  · exact .inr (.inr (q.le.trans r.le))
  · exact .inr (.inr r.le)
  · exact .inr (.inr le_rfl)
  · exact .inl rfl

lemma sep (l l' : Leg) {v} (hv : Turn v) :
    (l = l' ∧ v = 0) ∨ l.hi a ≤ l'.lo a + v ∨ l'.hi a + v ≤ l.lo a := by
  rcases lt_trichotomy v 0 with g | rfl | g
  · right; right
    karith [turn_le hv turn_zero g, (h.span l').2, (h.span l).1]
  · simp only [and_true, add_zero]
    exact h.sep0 l l'
  · right; left
    karith [turn_le turn_zero hv g, (h.span l').1, (h.span l).2]

lemma unique {l l' : Leg} {x v} (hv : Turn v)
    (hl : l.lo a < x ∧ x < l.hi a)
    (hl' : l'.lo a ≤ x-v ∧ x-v ≤ l'.hi a) : l = l' ∧ v = 0 := by
  rcases h.sep l l' hv with e | u | u
  · exact e
  · exact ((not_le_of_gt hl.2) (u.trans (le_sub_iff_add_le.mp hl'.1))).elim
  · exact ((not_le_of_gt hl.1) ((sub_le_iff_le_add.mp hl'.2).trans u)).elim

omit h in
lemma cover (a : Ann K) (x : K) : ∃ (l : Leg) (v : K), Turn v ∧ l.lo a ≤ x-v ∧ x-v ≤ l.hi a := by
  obtain ⟨v,hv,h₁,h₂⟩ := turn_cover (x + a.offR)
  rcases le_total (x-v) a.offR with g | g
  · exact ⟨.right,v,hv,show -a.offR ≤ _ by karith [h₁],g⟩
  rcases le_total (x-v) (K.pi - a.offL) with f | f
  · exact ⟨.north,v,hv,g,f⟩
  rcases le_total (x-v) (K.pi + a.offL) with p | p
  · exact ⟨.left,v,hv,f,p⟩
  · exact ⟨.south,v,hv,p,show x-v ≤ 2*K.pi-a.offR by karith [h₂]⟩

lemma center_clear (l : Leg) (i) {v} (hv : Turn v) :
    a.center i + v < l.lo a - 20*a.door ∨
    a.center i + v = l.lo a ∨
    a.center i + v = l.hi a ∨
    l.hi a + 20*a.door < a.center i + v := by
  obtain ⟨u,hu⟩ := hi_at a i
  rcases h.sep l u hv with ⟨rfl,rfl⟩ | g | g
  · exact .inr (.inr (.inl (by rw [hu, add_zero])))
  · right; right; right
    karith [hu, h.width u, g]
  · obtain ⟨z,w,hw,hz⟩ := lo_at a i
    rcases h.sep l z (turn_add hw hv) with ⟨rfl,k⟩ | q | q
    · right; left
      karith [hz,k]
    · exfalso
      karith [h.width l,h.door,hz,hu,g,q]
    · left
      karith [q,hz,h.width z]

/-! ## Pocket units -/

lemma hinge_clearY (l : Leg) :
    a.a*l.lo a + 10*(a.a*a.door) < a.a*l.hinge ∧
    a.a*l.hinge + 10*(a.a*a.door) < a.a*l.hi a := by
  obtain ⟨p,q⟩ := h.hinge_clear l
  have e : 10*(a.a*a.door) = a.a*(10*a.door) := by karith
  rw [e, ← mul_add, ← mul_add]
  exact ⟨mul_lt_mul_of_pos_left p h.scale, mul_lt_mul_of_pos_left q h.scale⟩

lemma sepY (l l' : Leg) {v} (hv : Turn v) :
    (l = l' ∧ v = 0) ∨
    a.a*l.hi a ≤ a.a*l'.lo a + a.a*v ∨ a.a*l'.hi a + a.a*v ≤ a.a*l.lo a := by
  simpa only [← mul_add, mul_le_mul_iff_right₀ h.scale] using h.sep l l' hv

lemma uniqueY {l l' : Leg} {x v} (hv : Turn v)
    (hl : a.a*l.lo a < x ∧ x < a.a*l.hi a)
    (hl' : a.a*l'.lo a ≤ x-a.a*v ∧ x-a.a*v ≤ a.a*l'.hi a) : l = l' ∧ v = 0 := by
  rcases h.sepY l l' hv with e | u | u
  · exact e
  · exact ((not_le_of_gt hl.2) (u.trans (le_sub_iff_add_le.mp hl'.1))).elim
  · exact ((not_le_of_gt hl.1) ((sub_le_iff_le_add.mp hl'.2).trans u)).elim

lemma coverY (x : K) : ∃ (l : Leg) (v : K), Turn v ∧
    a.a*l.lo a ≤ x - a.a*v ∧ x - a.a*v ≤ a.a*l.hi a := by
  obtain ⟨l,v,hv,p,q⟩ := cover a (x / a.a)
  refine ⟨l,v,hv,?_⟩
  rw [show x - a.a*v = a.a*(x/a.a-v) by rw [mul_sub, mul_div_cancel₀ _ h.scale.ne']]
  exact ⟨mul_le_mul_of_nonneg_left p h.scale.le, mul_le_mul_of_nonneg_left q h.scale.le⟩

lemma center_clearY (l : Leg) (i) {v} (hv : Turn v) :
    a.a*(a.center i + v) < a.a*l.lo a - 20*(a.a*a.door) ∨
    a.a*(a.center i + v) = a.a*l.lo a ∨
    a.a*(a.center i + v) = a.a*l.hi a ∨
    a.a*l.hi a + 20*(a.a*a.door) < a.a*(a.center i + v) := by
  rw [show 20*(a.a*a.door) = a.a*(20*a.door) by karith, ← mul_sub, ← mul_add]
  rcases h.center_clear l i hv with t|t|t|t
  · exact .inl (mul_lt_mul_of_pos_left t h.scale)
  · right; left; rw [t]
  · right; right; left; rw [t]
  · exact .inr (.inr (.inr (mul_lt_mul_of_pos_left t h.scale)))

end Quarter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Quay
