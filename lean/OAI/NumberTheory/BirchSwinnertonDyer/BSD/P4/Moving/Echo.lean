module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Spans
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi

/-!
# Moving legs: local rule

For a short leg, a **ring** is a phase where it has a frequency.
`echo` of a constant is that constant transported to each ring
in place readings (off rings we put value one).
We compare movement of normalized witnesses exactly on ringing days;
the echo comparison will compute the jet rows modulo the leg.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving

open P3 Common.Hodge Rigid Disk
open Bead (Spec)

variable {p : Nat.Primes} {n : ℕ} {J : Slope} {s t : Spec} {c d : ℝ}

def After (s : Spec) (c : ℝ) : Prop := s.hi ≤ c ∧ c ≤ s.lo + Real.log 2

lemma after_hi (s : Spec) : After s s.hi := ⟨le_rfl, s.short⟩

def Ringing (s : Spec) (q : Phase p) : Prop :=
  freq p s.lo q < freq p s.hi q

variable {q : Phase p}

lemma Ringing.after (r : Ringing s q) (h : After s c) :
    freq p c q = freq p s.lo q + 1 :=
  le_antisymm
    ((freq_mono _ (h.2.trans (add_le_add le_rfl (Day.log_two p)))).trans_eq (freq_add_period ..))
    ((Int.add_one_le_of_lt r).trans (freq_mono _ h.1))

lemma Ringing.mem (r : Ringing s q) :
    freq p s.lo q ∈ freqs p s.lo s.hi q :=
  Finset.mem_Ico.mpr ⟨le_rfl,r⟩

def xi (p : Nat.Primes) (n : ℕ) (s : Spec) : CA p n :=
  CA.simple (Leg.xiA p n s.leg)

lemma xi_apply (s : Spec) (q : Phase p) :
    xi p n s q = WInt.map p n (AInf.xiProd p (freq p s.lo q) (freq p s.hi q)) :=
  by rw [xi, CA.simple_apply]; exact congrArg (WInt.map p n) (Leg.xi_band q s.lt.le)

lemma xi_ring (r : Ringing s q) :
    xi p n s q = WInt.map p n (AInf.xi p (freq p s.lo q)) := by
  rw [xi_apply, r.after (after_hi _)]
  have e (x : ℤ) : Finset.Ico x (x+1) = {x} := by ext; simp; omega
  simp [AInf.xiProd,e]

lemma xi_quiet (r : ¬ Ringing s q) : xi p n s q = 1 := by
  rw [xi_apply,le_antisymm (freq_mono q s.lt.le) (not_lt.mp r)]
  simp [AInf.xiProd]

lemma xi_bound (s : Spec) :
    ∃ k : ℕ, ∀ q, xi p n s q ∣ WInt.z p n ^ k := by
  obtain ⟨k,h⟩ := Leg.xiA_cofinal p n s.leg_pos.le
  refine ⟨k, fun q => ?_⟩
  rw [xi,CA.simple_apply]
  simpa only [map_pow] using! map_dvd (MeasureTheory.SimpleFunc.evalRingHom q) h

lemma xi_dvd {x : CA p n}
    (h : ∀ q, Ringing s q → WInt.map p n (AInf.xi p (freq p s.lo q)) ∣ x q) :
    xi p n s ∣ x :=
  let ⟨k,m⟩ := xi_bound (p := p) (n := n) s
  (CA.dvd_iff k m x).mpr fun q => by
    by_cases r : Ringing s q
    · rw [xi_ring r]; exact h q r
    · rw [xi_quiet r]; exact one_dvd _

def echo (n : ℕ) (s : Spec) (x : AInf p) : CA p n :=
  caSimple n (((freq p s.lo).pair (freq p s.hi)).map fun v =>
    if v.1 < v.2 then (AInf.phi ^ v.1) x else 1)

lemma echo_ring (r : Ringing s q) (x : AInf p) :
    echo n s x q = ca n ((AInf.phi ^ (freq p s.lo q)) x) q := by
  rw [echo, caSimple_apply]
  unfold Ringing at r
  simp only [MeasureTheory.SimpleFunc.map_apply,MeasureTheory.SimpleFunc.pair_apply,ite_eq_left r]

variable {U V : Day p}

def Clear (U : Day p) (s : Spec) : Prop := U.Clear s.lo ∧ U.Clear s.hi

lemma Clear.ring_iff (u : Clear U s) (hq : q.time ∈ U.times) :
    Ringing s q ↔ U.Ringing s.lo s.hi := by rw [Ringing,u.1 q hq,u.2 q hq]; rfl

lemma echo_day (u : Clear U s) (r : U.Ringing s.lo s.hi) (x : AInf p) :
    U.light n * echo n s x = U.light n * ca n ((AInf.phi ^ U.index s.lo) x) :=
  U.light_mul_eq fun _ m => by rw [echo_ring ((u.ring_iff m).mpr r),u.1 _ m]

lemma light_quiet (u : Clear U s) (r : ¬ U.Ringing s.lo s.hi) :
    xi p n s ∣ U.light n :=
  xi_dvd fun q h => by
    rw [Day.light_apply,ite_eq_right (fun m => r ((u.ring_iff m).mp h))]
    exact dvd_zero _

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (a : Engine (CA p n) X)

/-- Congruence modulo ξ. -/
def Near (s : Spec) (x y : X) : Prop :=
  x - y ∈ (a (xi p n s)).range

variable {a} {x y : X}
namespace Near

lemma zero : Near a s x 0 ↔ x ∈ (a (xi p n s)).range := by simp [Near]

lemma sub : Near a s (x - y) 0 ↔ Near a s x y := zero

lemma sum {ι : Type*} [Fintype ι] {x y : ι → X} (h : ∀ i, Near a s (x i) (y i)) :
    Near a s (∑ i, x i) (∑ i, y i) := by
  rw [Near,← Finset.sum_sub_distrib]
  exact sum_mem fun i _ => h i

lemma of_dvd {d} (h : xi p n s ∣ d) (x : X) : Near a s (a d x) 0 := by
  obtain ⟨k,rfl⟩ := h
  rw [zero,map_mul]
  exact ⟨a k x,rfl⟩

lemma coeff {d d'} (h : xi p n s ∣ d - d') (x : X) :
    Near a s (a d x) (a d' x) := sub.mp (by simpa using! of_dvd (a := a) h x)

end Near

namespace Fits

variable {f : X →+ X}

lemma echo_shard (h : Fits J s t) (l : Lit a f J) (u : Clear U s) (v : Clear V t)
    (r : V.Ringing t.lo t.hi) (z : AInf p) (x : X) :
    shard a f U V (a (echo n s z) x) = a (echo n t z) (shard a f U V x) := by
  by_cases q : ∃ j, Day.Meets J U V j
  · obtain ⟨j,m⟩ := q
    have r' := m.rings u.1 u.2 v.1 v.2 h.1.le h.2.le r
    have e := (m.rung u.1 u.2 v.1 v.2 h.1.le h.2.le r s.short).1
    calc
      _ = shard a f U V (a (ca n ((AInf.phi ^ U.index s.lo) z)) x) := by
          change a (V.light n) (f ((a (U.light n) * a (echo n s z)) x)) =
            a (V.light n) (f ((a (U.light n) * a (ca n _)) x))
          rw [← map_mul,← map_mul,echo_day u r']
      _ = a (ca n ((AInf.phi ^ V.index t.lo) z)) (shard a f U V x) := by
          rw [l.on m, e, add_comm, zpow_add]
          rfl
      _ = _ := by
          let y := f (a (U.light n) x)
          change (a (ca n _) * a (V.light n)) y = (a (echo n t z) * a (V.light n)) y
          rw [← map_mul,← map_mul]
          rw [mul_comm _ (V.light n),← echo_day v r,mul_comm (V.light n)]
  · rw [l.off U V q,l.off U V q,map_zero]

lemma calendars (p : Nat.Primes) (s : Spec) (c : ℝ) :
    ∃ K : Calendar p, (∀ i, Clear (K.day i) s) ∧ K.Clear c := by
  obtain ⟨K,h⟩ := Calendar.exists_clear p {s.lo,s.hi,c}
  exact ⟨K, fun _ => ⟨h _ (by simp) _,h _ (by simp) _⟩, h _ (by simp)⟩

lemma echo_move (h : Fits J s t) (l : Lit a f J)
    (v : Clear V t) (r : V.Ringing t.lo t.hi) (z : AInf p) (x : X) :
    V.panel a (f (a (echo n s z) x)) = V.panel a (a (echo n t z) (f x)) := by
  obtain ⟨K,u,_⟩ := calendars p s 0
  have e (y) : ∑ i, shard a f (K.day i) V y = V.panel a (f y) := by
    simpa only [Finset.sum_apply] using! congrFun (K.shards a f V (fun _ : Unit => y)) ()
  rw [Day.panel_comm,← e,← e,map_sum]
  exact Finset.sum_congr rfl fun i _ => h.echo_shard l (u i) v r z x

open Spindle Spindle.BeamShift

variable {w : Spindle p n X Y} {sft : BeamShift w}
  {L : Letter} {e z z' : L.ι → X} {high : X →+ X}

/-- Normalized witnesses at single letters move exactly on ringing target days. -/
lemma witness (h : Fits J s t) (jc : After s c) (jd : After t d)
    (l : sft.Paired high f J)
    (ez : sft.Shown (L.rotation p n c) e z)
    (ez' : sft.Shown (L.rotation p n d) (batch high e) z') (v : Clear V t) (g : V.Clear d)
    (r : V.Ringing t.lo t.hi) (i) :
    V.panel w.a (z' i) = V.panel w.a (f (z i)) := by
  obtain ⟨K,u,m⟩ := calendars p s c
  refine congrFun (l.exact_day K (V := V) ?_ ez ez') i
  intro k b meet
  have ⟨us,us'⟩ := u k
  have ⟨vt,vt'⟩ := v
  have r' := meet.rings us us' vt vt' h.1.le h.2.le r
  refine L.supports_rotation_one (m k) g ?_
  rw [r.after jd.1 jd.2,r'.after jc.1 jc.2,(meet.rung us us' vt vt' h.1.le h.2.le r s.short).1]
  omega

end Fits

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {R : Rotation p n ι}

/-- Normalized coordinates. -/
def tuned (R : Rotation p n ι) (a : Engine (CA p n) X) (v : ι → X) : ι → X :=
  drive a R.twist.inv v

lemma tuned_drive (R : Rotation p n ι) (a : Engine (CA p n) X) (v : ι → X) :
    drive a R.twist.val (tuned R a v) = v := by
  rw [tuned,← drive_mul,MIso.val_inv,drive_one]

/-- A row represents a constant echo after adjusting by the rotation. -/
def Chimes (s : Spec) (R : Rotation p n ι) (k : ι → AInf p) (u : ι → CA p n) : Prop :=
  ∀ j, xi p n s ∣ (∑ i, u i * R.twist.val i j) - echo n s (k j)

variable {k : ι → AInf p} {u : ι → CA p n}

lemma Chimes.near (h : Chimes s R k u) (a : Engine (CA p n) X) (v : ι → X) :
    Near a s (∑ i, a (u i) (v i)) (∑ i, a (echo n s (k i)) (tuned R a v i)) := by
  let M : Matrix Unit ι (CA p n) := .of fun _ i => u i
  have e : drive a (M * R.twist.val) (tuned R a v) = drive a M v := by rw [drive_mul,tuned_drive]
  change Near a s (drive a M v ()) _
  rw [← e,drive_apply]
  exact Near.sum fun i => Near.coeff (h i) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
