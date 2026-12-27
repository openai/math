module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Temper


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}


-- Help instance search after expanding the shorthand X.sys.
scoped instance {R : Realization} {H : Horizon R} (X : Dawn H)
    {I : Type} {b : Budget I} {L : Plot X.A} {T : I → Subring X.A} {e} :
    (X.sys.QSense (L := L) (b := b) (S := T) e).Additive :=
  inferInstanceAs ((X.sys.sense (L := L) (b := b) (S := T)) ⋙ X.sys.Q e).Additive

namespace Job

variable (j)

abbrev Bobbin (D) := Rig (j.lim X) (j.pq (wire D))

omit [Finite I] [LinearOrder I] in
lemma up_eq : D + (iarch j.x j.H).val = j.up D := rfl

lemma pm_rear_H (d : j.Wide D) (s) :
    (j.pmark X C d s).LSM (j.pmark X C d.shift (s+j.H))
      (j.pq.hop (bar_tail j.up_eq rfl).first) :=
  j.pm_rear X C _ _ j.up_eq rfl

lemma zero_shift :
    j.pq.hop (mi j.x (j.le_up D) j.H) = 0 := by
  have h := pq_tail_zero (D := D) (s := j.H) j.up_eq rfl
  rwa [Trail.hop_hop] at h

omit [Finite I] [LinearOrder I] in
lemma early_before (d : j.Wide D) : j.Early (j.before D j.H) := by
  change j.Wide (D - j.π.val + j.π.val)
  rwa [sub_add_cancel]

omit [Finite I] [LinearOrder I] in
lemma early_before_add (d : j.Wide (j.before D s)) : j.Early (j.before D (s+j.H)) := by
  rw [before,iarch_add]
  change j.Early (D - (_ + _))
  rw [← sub_sub]
  exact j.early_before d

end Job

namespace Wing

variable {v : Sail j} (r : Suit v) (u : Wing v)

/-- Composite up a shift (available on the whole early range). -/
def move (d : j.Early D) : v.wq (wire D) ⟶ v.wq (wire (j.up D)) :=
  u.back d ≫ u.f d.ok

@[reassoc]
lemma nat_move (d : j.Early D) (e : j.Early E) (l : D ≤ E) :
    v.wq.hop (wi l) ≫ u.move e = u.move d ≫ v.wq.hop (wi (j.up_mono l)) := by
  unfold move
  rw [u.nat_back_assoc d e l, u.nat_f d.ok e.ok (j.up_mono l), Category.assoc]

def Turns (d : j.Early D) : Prop :=
  (r.ww X C d).Lift (r.ww X C d.ok.early) (u.move d)

def Good (d : j.Wide D) (z : j.Bobbin X D) : Prop :=
  z.LSM (r.ww X C d.early) (u.f d)

lemma shift_nat (d : j.Wide D) :
    (u.f d ≫ u.g d) ≫ u.f d.shift = u.f d ≫ v.wq.hop (wi (j.le_up D)) := by
  rw [u.fg]
  exact u.nat_f d d.shift (j.le_up _)

lemma ses (d : j.Wide D) :
    IsSES (u.f d ≫ u.g d) (j.pq.hop (rd j.x _ j.H)) := by
  rw [u.fg]
  exact d.pq_ses j.up_eq

variable {X C r u} {d : j.Wide D} {e : j.Wide E}
    {z : j.Bobbin X D} {w : j.Bobbin X E}

lemma Through.detect {d : j.Early D} (k : u.Through X C r t)
    (le : s ≤ t) (h : j.Detect (j.up D) s) :
    u.Turns X C r d := by
  obtain ⟨_,l,e⟩ := k.sends d le
  obtain ⟨_,_,lf,-,ef,-⟩ := k.both d.ok le
  exact (r.detect X C d.ok.early h).lift_of_comp
    ((((r.read X C d s).comp l).comp lf).congr
     (by rw [e,Category.assoc,ef]; exact (Category.assoc ..).symm))

lemma Turns.of_larger {d : j.Early D} {e : j.Early E}
    (l : D ≤ E) (k : u.Turns X C r e) : u.Turns X C r d :=
  (r.inc X C d.ok.early e.ok.early (j.up_mono l)).lift_of_comp
    (((r.inc X C d e l).lift.comp k).congr (u.nat_move d e l))

lemma Good.inc (hz : u.Good X C r d z) (hw : u.Good X C r e w)
    (l : D ≤ E) : z.LSM w (j.pq.hop (wi l)) := by
  refine Rig.LSM.of_comp' ?_ hw
  rw [u.nat_f d e l]
  exact Rig.LSM.comp hz (r.inc X C d.early e.early l)

lemma Good.same {p : j.Bobbin X D} (hz : u.Good X C r d z) (hp : u.Good X C r d p) :
    z.Same p :=
  ⟨by simpa using (hz.inc hp le_rfl).lift, by simpa using (hp.inc hz le_rfl).lift⟩

lemma Turns.lift (h : u.Turns X C r d.early) :
    (r.ww X C d.early).Lift (r.ww X C d.shift.early) (u.g d ≫ u.f d.shift) := by
  rw [Turns,move,u.back_eq d] at h
  exact h

lemma Turns.g (h : u.Turns X C r d.early) {p : j.Bobbin X (j.up D)}
    (hp : u.Good X C r d.shift p) :
    (r.ww X C d.early).Lift p (u.g d) :=
  Rig.LSM.lift_of_comp hp h.lift

lemma Through.tail (k : u.Through X C r t) (d : j.Wide D) (le : s + j.H ≤ t) :
    (r.ww X C d.early).Reads (j.pmark X C d s) (u.f d) (j.pq.hop (rd ..)) := by
  obtain ⟨_,_,_,lg,_,eg,_⟩ := k.both d le
  refine (((r.read X C d.early _).comp lg).congr eg).reads (u.f d) |>.recover
    (j.pm_rear_H X C d s) ?_
  rw [u.fg_assoc,Trail.hop_hop,Trail.hop_hop]

lemma Turns.project (h : u.Turns X C r d.early) (k : u.Through X C r t)
    (le : j.H + j.H ≤ t) : ∃ z, u.Good X C r d z :=
  let ⟨_,g,lf,_,ef,eg,q⟩ := k.both d (le_self_add.trans le)
  Rig.project h.lift (r.inc X C _ _ (j.le_up _)) (u.shift_nat d)
    (k.tail d le)
    (r.cut X C (j.early_before d) d.early (sub_add_cancel ..))
    lf ef g eg (q.trans j.zero_shift) (u.ses d)

lemma Good.read (hz : u.Good X C r d z) (k : u.Through X C r t) (le : s + j.H ≤ t) :
    z.Lift (j.pmark X C d s) (j.pq.hop (rd ..)) :=
  (k.tail d le).lift (Rig.LSM.lift hz)

lemma Good.lse (hz : u.Good X C r d z) (k : u.Through X C r t) (le : s + j.H ≤ t)
    (h : u.Turns X C r d.early) (w : j.Wide (j.before D s)) :
    z.LSE (j.pmark X C d s) (j.pq.hop (rd ..)) := by
  obtain ⟨_,g,lf,_,_,eg,q⟩ := k.both d le
  have := (j.pm_rear_H X C d s).split
  exact Rig.read_split hz h.lift (r.inc X C _ _ (j.le_up _)) (u.shift_nat d)
    (hz.read k le)
    (j.pm_less X C d (sub_add_cancel ..) le_self_add w)
    (r.cut X C (j.early_before_add w) d.early (sub_add_cancel ..))
    lf g eg _ (by infer_instance)
    (by rw [u.fg,Trail.hop_hop,Trail.hop_hop])
    (q.trans (Trail.hop_hop ..).symm)
    _ (Job.pq_tail_zero j.up_eq rfl)
    (by rw [Trail.hop_hop]; exact u.ses d)

end Wing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
