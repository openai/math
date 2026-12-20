module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cultivation
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Dispatch
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Rigging
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Lanes
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Wheel

private theorem erase_step {b h r g : ℝ} (hb : 0 < b) (hh : 0 < h) (hr : 0 < r)
    (grow : (b + h) * r ≤ b * (r * max (1 + h * g) 0)) :
    r * max (1 + (-b) * g) 0 = 0 := by
  have p : 0 < max (1 + h * g) 0 := pos_of_mul_pos_right
    (pos_of_mul_pos_right ((mul_pos (add_pos hb hh) hr).trans_le grow) hb.le) hr.le
  rw [max_eq_left ((lt_max_iff.mp p).resolve_right (lt_irrefl _)).le] at grow
  have : 1 + (-b) * g ≤ 0 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hr hh)).mp
    linarith only [grow]
  rw [max_eq_right this, mul_zero]

variable {T : Tower} {C : Sheet} {W : World T C}
variable [C.Tensor] [C.Length]
variable [C.Linear KB] [W.Good]
variable [HMat.RegionTheory]
variable [C.Rectangle] [C.ProductLength] [C.Ranked]
variable {s : Finset ℕ} {A B : HMat ℕ} {c : Carrier C}

private theorem erase (w : Wheel) (he : w.e ∈ s) (ha : W.Valid s A) (e : B = A + w.gap)
    (hc : c.Valid W s) {b} (hb : 0 < b)
    (hp : ∀ i, 0 < ((c.lane i).X W s ∅ A).rk)
    (grow : ∀ i, (b + w.H) * ((c.lane i).X W s ∅ A).rk ≤ b * ((c.lane i).X W s ∅ B).rk) :
    c.full W s ∅ (A - b • w.axis) = ⊥ := by
  subst B
  rw [Carrier.full_apply, ← Cut.len_eq_zero, Ob.len_full, ← Carrier.stack_total,
    Stack.rk_total]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨g, pg⟩ := lane_profile (hc.lane i) ha (hp i) (QMat.rows_unitCol he)
  have h := grow i
  rw [pg w.H (ha.add (w.gap_valid he)) rfl] at h
  rw [Carrier.stack_part, sub_eq_add_neg, ← neg_smul,
    pg _ (ha.add ((w.axis_valid he).real_smul (-b))) rfl]
  exact erase_step hb w.H_pos (hp i) h

private theorem Active.zero {w : Wheel} (h : w.Active W s c A B) :
    c.full W s ∅ (A - w.d • w.axis) = ⊥ := by
  refine w.erase h.mem h.valid h.width h.carrier w.d_pos h.positive fun i => ?_
  rw [show w.d + w.H = w.d * w.N by linarith only [w.d_mul], mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.growth i) w.d_pos.le

variable [T.Laws] [C.Ab] [C.Biexact] [C.Compatible KB] [Appending]

section
variable (w : Wheel) (he : w.e ∈ W.pool) (hne : w.e ∉ s) (ha : W.Valid s A)
include he hne ha

omit [HMat.RegionTheory] in
private theorem scale_len {u} (hu : Term W s c u) {t : ℝ} (ht : 0 < t) :
    len (u (insert w.e s) ∅ (A + t • w.axis)) = t * len (u s ∅ A) := by
  simpa [axis] using hu.spectator he hne ha Kinds.Pin.zero
    (show 0 < t + 0 by simpa)

omit [HMat.RegionTheory] in
private theorem scale_rk {l : Lane C} (hl : l.Valid W s) {t : ℝ} (ht : 0 < t) :
    (l.X W (insert w.e s) ∅ (A + t • w.axis)).rk = t * (l.X W s ∅ A).rk :=
  w.scale_len he hne ha hl.term ht

private theorem read_eq
    (hp : ∀ i, 0 < ((c.lane i).X W s ∅ A).rk)
    {b} (hb : 0 < b) (hd : b ≤ w.d) {U : Slots W c} (hu : Term W s c U.val) (k) :
    (w.read k U).val (insert w.e s) ∅ (A + b • w.axis) =
      U.val (insert w.e s) ∅ (A + b • w.axis) := by
  have above : W.Above s (insert w.e s) :=
    ⟨by simpa only [World.Has, Finset.coe_insert, Set.insert_subset_iff] using
      And.intro he hu.valid.has, Finset.subset_insert _ _⟩

  have m := Finset.mem_insert_self w.e s
  have v := (ha.mono above.sub).add ((w.axis_valid m).real_smul b)
  have e : A + (b + w.H) • w.axis = A + b • w.axis + w.gap := by
    rw [add_smul, gap, add_assoc]
  have e' : A + w.H • w.axis + b • w.axis = A + (b + w.H) • w.axis := by
    rw [e, gap, add_right_comm]
  have hu' := hu.mono above
  have pos := add_pos hb w.H_pos
  refine w.split m v e hb.le hd (w.erase m v e hu'.valid hb ?_ ?_) hu' e' ?_ k
  · intro i
    rw [w.scale_rk he hne ha (hu.valid.lane i) hb]
    exact mul_pos hb (hp i)
  · intro i
    rw [w.scale_rk he hne ha (hu.valid.lane i) hb,
      w.scale_rk he hne ha (hu.valid.lane i) pos, mul_left_comm]
  · rw [w.scale_len he hne ha hu pos, w.scale_len he hne ha hu hb,
      w.scale_len he hne ha hu w.H_pos, add_mul]

end

theorem kits (w : Wheel) : Nonempty (w.Kit W c) := ⟨{
  send := w.send
  read := w.read
  mono := w.mono
  term_send he := fun {_} => w.term_send he
  term_read k he := fun {_} => w.term_read he k
  send_len h := w.send_len h.mem h.valid h.width h.carrier h.zero
  send_le h := fun {_} => w.send_le h.mem h.valid h.width
  read_len h := w.read_len h.mem h.valid h.width h.carrier h.zero
  split he hne _ ha hp _ hb hd _ e _ hu k := by rw [e]; exact w.read_eq he hne ha hp hb hd hu k
}⟩

end Wheel

public theorem cultivation [HMat.RegionTheory] [Appending] [Variation] : Cultivation where
  good h := orchard_good h Wheel.kits

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
