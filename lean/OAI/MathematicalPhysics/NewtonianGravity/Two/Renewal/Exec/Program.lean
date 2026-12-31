module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Shifts
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Batch
import OAI.MathematicalPhysics.NewtonianGravity.Read

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Metric Set

variable {d : ℕ} {c : Config d}

@[expose] public def Wheel.jump (w : Wheel) (p : Bool) : ℕ := if p then w.J else w.H

theorem Wheel.jump_le (w : Wheel) (p : Bool) : w.jump p ≤ w.Q := by
  cases p
  · exact w.H_lt.le
  · exact w.J_lt.le

/-- Parameters of the fleet. We fix counts and patterns, assign registers, and
include all parameters for the job engine. -/
public structure Fleet (s : Setup c) where
  w : Wheel
  bound : w.Q ≤ resolution c.n ^ 500
  trucks : Bool → ℕ
  groups : ℕ
  transfer_eq (p) : w.jump p = trucks p * (s.size p * s.size p)
  weave_eq : w.Q = groups * (s.size false * s.size true)
  transfer_colors (p) : Pattern c.n s.k (univ : Set c.Low) (Fin (trucks p))
  weave_colors : Pattern c.n s.k (univ : Set c.Low) (Fin groups)
  registers : w.Role ⊕ w.Role ↪ c.Reg
  T : c.Tok → Template d
  B : ℕ
  W : ℕ
  modeled : c.Modeled B T
  basic : Job.Basics d
  ready : Job.Ready s.job c.lanes W c.n B c.radius T basic
  pos (p) : 0 < s.size p
  le (p) : s.size p ≤ W
  width : W * W ≤ c.lanes.w
  tokens : List c.Tok
  all (t) : t ∈ tokens
  nodup : tokens.Nodup

variable {s : Setup c} {M : Mission c} {e : Env c}

theorem flat_tail (w : Wheel) (a : ℕ) (f : FleetPos c w.Role) :
    reframe (w.tail a (.refl _)) f = f := by
  funext j i
  simp only [reframe, Wheel.tail, ite_self, Equiv.refl_trans]

namespace Fleet

variable (f : Fleet s)

theorem weave_eq' (p : Bool) : f.w.Q = f.groups * (s.size p * s.size (!p)) := by
  cases p
  · exact f.weave_eq
  · rw [mul_comm (s.size _)]
    exact f.weave_eq

theorem size_dvd (p) : s.size p ∣ f.w.Q :=
  (f.weave_eq' p).symm ▸ dvd_mul_of_dvd_right (dvd_mul_right ..) _

theorem size_dvd_jump (p) : s.size p ∣ f.w.jump p :=
  (f.transfer_eq p).symm ▸ dvd_mul_of_dvd_right (dvd_mul_right ..) _

@[expose] public def reg : f.w.Role ↪ c.Reg := .trans .inl f.registers

end Fleet

/-! ## Consecutive packets -/

variable {n k : ℕ}

/-- Packet start of a role. -/
@[expose] public def start (k : ℕ) (i : Fin n) : Fin n :=
  ⟨i.val - i.val % k, (Nat.sub_le ..).trans_lt i.isLt⟩

theorem start_val (k) (i : Fin n) : (start k i).val = i.val - i.val % k := rfl

theorem start_mul (k) (i : Fin n) : (start k i).val = k * (i.val / k) :=
  (Nat.sub_eq_iff_eq_add (Nat.mod_le ..)).mpr (Nat.div_add_mod ..).symm

theorem start_eq (hk : 0 < k) (i j : Fin n) :
    start k i = start k j ↔ i.val / k = j.val / k := by
  rw [Fin.ext_iff, start_mul, start_mul]
  exact Nat.mul_right_inj hk.ne'

theorem start_lt (hk : 0 < k) {a} (ha : k ∣ a) (i : Fin n) :
    (start k i).val < a ↔ i.val < a := by
  obtain ⟨b, rfl⟩ := ha
  rw [start_mul, Nat.mul_lt_mul_left hk, Nat.div_lt_iff_lt_mul hk, mul_comm]

def packets (h : k ∣ n) : Fin (n / k) × Fin k ≃ Fin n :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel h))

theorem packets_val (h : k ∣ n) (z) :
    (packets h z).val = k * z.1.val + z.2.val :=
  Nat.add_comm _ _

theorem packets_mod (h : k ∣ n) (z) :
    (packets h z).val % k = z.2.val := by
  rw [packets_val, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2.isLt]

theorem packets_start (h : k ∣ n) (a) (i j : Fin k) :
    start k (packets h (a, i)) = start k (packets h (a, j)) := by
  simp only [Fin.ext_iff, start_val, packets_mod]
  rw [packets_val, packets_val, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-! ## Alignment for cyclic moves -/

namespace Wheel

variable {w : Wheel}

theorem roll_mod (hd : k ∣ w.Q) {a} (ha : k ∣ a) (i : w.Role) :
    (w.roll a i).val % k = i.val % k := by
  rw [w.roll_eq_mod, Nat.mod_mod_of_dvd _ hd,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd ha), add_zero, Nat.mod_mod]

theorem start_roll (hk : 0 < k) (hd : k ∣ w.Q) {a} (ha : k ∣ a) (hle : a ≤ w.Q)
    (i : w.Role) : start k (w.roll a i) = w.roll a (start k i) := by
  rw [Fin.ext_iff, start_val, roll_mod hd ha, w.roll_val hle, w.roll_val hle]
  simp only [start_lt hk ha]
  rw [start_val]
  have := Nat.mod_le i.val k
  split <;> omega

end Wheel

/-! ## Basic placement -/

namespace Fleet

variable (f : Fleet s)

public theorem drawing {D : Set (PC d)} {F} (hF : Frame s D F) {p} (i : Fin (s.size p)) :
    Drawing s D (F.trans (f.basic.chart p i)) ∧
    ∀ x ∈ D, (s.L p).Close s.k c.N s.δ F i (F.trans (f.basic.chart p i)) x := by
  obtain ⟨he, h⟩ := f.ready.basic p i
  have both x hx := h F x (hF.bound _ hx) (mem_closedBall_zero_iff.mp (hF.maps hx))
  exact ⟨⟨hF.exact.trans he, fun x hx => (both x hx).1⟩, fun x hx => (both x hx).2⟩

theorem packet (p : Bool) {F} (hF : Frame s M.D F) :
    Packet s M (fun i : Fin (s.size p) => F.trans (f.basic.chart p i)) (fun _ => F) where
  drawing i := (f.drawing hF i).1
  balance _ _ := ⟨p, .refl _, F, hF.exact, hF.bound, fun i => ⟨rfl, (f.drawing hF i).2⟩⟩

/-! ## Sealed moves, in whole packets -/

/-- Fleet indexed from zero. Frame and address per packet, indexed by packet start. -/
@[expose] public def park (e : Env c) (p : Bool) (F : Fin n → Aut d)
    (X : c.Label → Fin n → c.Addr) : FleetPos c (Fin n) :=
  fun j i =>
    let a := start (s.size p) i
    ((F a).trans (f.basic.chart p (i.val % s.size p))).trans (e.home (X j a))

/-- Parallel composition of the voyages of individual packets, using
the basic drawing, moving from addresses `X` to addresses `Y`. -/
theorem move {os} {p} (dv : s.size p ∣ n)
    (he : e.Valid) (X Y : c.Label → Fin n → c.Addr)
    {F : Fin n → Aut d} (hF : ∀ i, Frame s M.D (F i))
    (path : ∀ j, e.token j = M.token → ∀ i, ∀ ⦃l r m⦄, e.Drives l os r m →
      e.Sealed l (e.home (X j i)) r (e.home (Y j i)) m) :
    Pays s e M os (f.park e p F X) (f.park e p F Y) 0 := by
  intro l r m hd
  refine Voyage.mono ?_ (Nat.le_mul_of_pos_left m (by decide))
  apply Voyage.sigma ((Equiv.sigmaEquivProd _ _).trans (packets dv))
  intro a
  let origin := start (s.size p) (packets dv (a, ⟨0, f.pos p⟩))
  refine (f.packet p (hF origin)).via_sealed he (fun j hj =>
    ⟨_, _, path j hj origin hd, .inl (he.placement _), fun i => ?_⟩)
  change _ = f.park e p F X j (packets dv (a, i)) ∧ _ = f.park e p F Y j (packets dv (a, i))
  have h : start (s.size p) (packets dv (a, i)) = origin := packets_start dv a i _
  simp only [park, h, packets_mod, and_self]

/-! ## Normal positions -/

@[expose] public def addr (e : Env c) (full : Bool) (j : c.Label) (a : f.w.Role) : c.Addr :=
  e.filled j full (f.reg a) 0

@[expose] public def normal (e : Env c) (full p : Bool) : FleetPos c f.w.Role :=
  f.park e p (fun _ => .refl _) (f.addr e full)

def framed (e : Env c) (full p : Bool) (a : ℕ) (F : Aut d) : FleetPos c f.w.Role :=
  reframe (f.w.tail a F) (f.normal e full p)

public theorem normal_eq (e : Env c) (full p : Bool) (j) (i) :
    f.normal e full p j i =
      (f.basic.chart p (i.val % s.size p)).trans
        (e.home (f.addr e full j (start (s.size p) i))) :=
  rfl

theorem framed_refl (e : Env c) (full p a) :
    f.framed e full p a (.refl _) = f.normal e full p :=
  flat_tail ..

theorem framed_eq (e : Env c) (full p a F) (dv : s.size p ∣ a) :
    f.framed e full p a F = f.park e p (f.w.tail a F) (f.addr e full) := by
  funext j i
  simp only [framed, reframe, normal_eq, park, Wheel.tail, start_lt (f.pos _) dv]
  rfl

theorem baseline (he : e.Valid) (full p) (i : f.w.Role) :
    Baseline c (fun j => f.normal e full p j i) := by
  have draw : Drawing s c.disk (f.basic.chart p (i.val % s.size p)) :=
    (f.drawing (Frame.refl subset_rfl) (p := p) ⟨_, Nat.mod_lt _ (f.pos p)⟩).1
  let X j := f.addr e full j (start (s.size p) i)
  have sub (j) : f.normal e full p j i '' c.disk ⊆ e.home (X j) '' c.room := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, draw.room hx, rfl⟩
  have ball : ball 0 c.radius ⊆ interior c.disk :=
    interior_maximal ball_subset_closedBall isOpen_ball
  exact {
    placement := fun j => draw.placement (he.placement (X j))
    inside := fun j _ hx => ball (he.room (X j) (draw.room hx))
    shrink := fun j _ hx => draw.shrink (he.tight (X j)) hx
    separate := fun j k hjk => (he.disjoint
      (show X j ≠ X k from fun h => hjk
        (congrArg (fun a : c.Addr => (a.1, a.2.1.low)) h))).mono (sub j) (sub k)
  }

/-- Cache fetch or unfetch. -/
theorem fetch (he : e.Valid) (full p : Bool) (a : ℕ) (F : Aut d) (dv : s.size p ∣ a)
    (hF : ∀ i, Frame s M.D (f.w.tail a F i)) :
    Pays s e M [.seal (.fetch full)] (f.framed e full p a F)
      (f.framed e (!full) p a F) 0 := by
  rw [f.framed_eq _ _ _ _ _ dv, f.framed_eq _ _ _ _ _ dv]
  exact f.move (f.size_dvd p) he _ _ hF
    (fun j _ i _ _ _ hd => hd.runs.2 _ _ (.fetch full j (f.reg i) 0))

end Fleet

/-! ## Register and bin routing -/

namespace Config

abbrev Loc (c : Config d) := c.Reg × c.Bin

def smallEquiv (c : Config d) : c.Small ≃ (c.Low × Option c.Tok) × c.Loc where
  toFun a := ((a.1.low, a.1.cache), a.1.reg, a.2)
  invFun a := (⟨a.1.1, a.1.2, a.2.1⟩, a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end Config

def route (σ : Equiv.Perm c.Loc) : Op c :=
  .seal (.route ((c.smallEquiv.trans (Equiv.prodCongr (.refl _) σ)).trans c.smallEquiv.symm))

def Env.atLoc (e : Env c) (j : c.Label) (full : Bool) (a : c.Loc) : Aut d :=
  e.home (e.filled j full a.1 a.2)

theorem sealed_route {σ : Equiv.Perm c.Loc} {i h n} (run : e.Runs i h n (route σ))
    (j) (full) {a b} (hb : σ a = b) :
    e.Sealed i (e.atLoc j full a) h (e.atLoc j full b) n := by
  subst b
  exact run _ _ (.route _ (e.filled j full a.1 a.2))

/-! ## Shift instruction pair -/

namespace Fleet
variable (f : Fleet s)

def seam (back : Bool) (a : ℕ) : Set c.Reg :=
  f.reg '' {i | if back then i.val < a else ¬i.val < a}

theorem spin_exists (a) :
    ∃ σ : Equiv.Perm c.Loc, ∀ i, σ (f.reg i, 0) = (f.reg (f.w.roll a i), 0) :=
  Equiv.Perm.exists_extending_pair _ _
    (fun _ _ h => f.reg.injective (Prod.mk.inj h).1)
    (fun _ _ h => (f.w.roll a).injective (f.reg.injective (Prod.mk.inj h).1))

def spin (a : ℕ) : Equiv.Perm c.Loc := (f.spin_exists a).choose

/-- Shift labels for seam-crossers, then rotate packet numbers. -/
def shift (back : Bool) (a : ℕ) : List (Op c) :=
  [.seal (.shift back (f.seam back a)), route (f.spin a)]

theorem across (e : Env c) (back : Bool) (a) (j) (i) :
    e.shifted back (f.seam back a) j (f.reg i) = f.w.advance e back a j i := by
  simp only [Env.shifted, seam, f.reg.injective.mem_set_image, mem_ofPred, Wheel.advance]
  cases back <;> simp only [Bool.false_eq_true, ↓reduceIte, orient_false, orient_true, ite_not]

/-- A shift by whole packets. `F` frames the suffix before shifting. -/
theorem shift_pays (he : e.Valid) (back p : Bool) (a : ℕ) (F : Aut d) (dv : s.size p ∣ a)
    (ha : a ≤ f.w.Q) (hF : ∀ i, Frame s M.D (f.w.tail a F i)) :
    Pays s e M (f.shift back a) (f.framed e false p a F)
      (reframe (f.w.tail a F) (f.w.dest e back a (f.normal e false p))) 0 := by
  let X := f.addr e false
  let Y j i := X (f.w.advance e back a j i) (f.w.roll a i)
  rw [f.framed_eq _ _ _ _ _ dv]
  refine (f.move (f.size_dvd p) he X Y hF ?_).endpoints (fun j _ i => ⟨rfl, ?_⟩)
  · intro j _ i x z n hd
    cases hd with
    | cons _ r₁ hd =>
      have first := r₁ _ _ (.shift back _ j none (f.reg i) 0)
      rw [f.across] at first
      have hr : f.spin a (f.reg i, 0) = (f.reg (f.w.roll a i), 0) :=
        (f.spin_exists a).choose_spec i
      exact first.append (sealed_route hd.runs.2 _ false hr)
  · simp only [park, Y, X, reframe, Wheel.dest, normal_eq, Wheel.advance, Wheel.tail,
      Wheel.roll_mod (f.size_dvd p) dv, Wheel.start_roll (f.pos p) (f.size_dvd p) dv ha,
      start_lt (f.pos p) dv]
    rfl

end Fleet
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Set

variable {d : ℕ} {c : Config d} {s : Setup c} {e : Env c} {M : Mission c}

/-- Stage: idle prefix of length `n`, then `m` jobs of `k` roles each,
transforming packet layout `p` into `q`. -/
structure Stage (f : Fleet s) (n m k : ℕ) (p q : Bool) : Prop where
  size : n + m * k = f.w.Q
  pos : 0 < k
  width : k ≤ c.lanes.w
  same : 0 < n → p = q
  in_dvd : s.size p ∣ k
  out_dvd : s.size q ∣ k

/-- Stage participants, indexed by job and within-job role (`Stage.active`).
Here `active` refers only to this stage; independent of "active" labels. -/
abbrev Crew (m k : ℕ) := Fin m × Fin k

namespace Fleet

variable (f : Fleet s) {k : ℕ}

/-- Basic job endpoint. -/
def stack (p : Bool) (F : Aut d) (i : Fin k) : Job.Stone c.lanes :=
  f.basic.stack s.job p F i

end Fleet

namespace Setup

def bin (s : Setup c) (p : Bool) {k : ℕ} (i : Fin k) : c.Bin :=
  Fin.ofNat _ (i.val / s.size p)

theorem bin_val {k : ℕ} (hk : k ≤ c.lanes.w) (p) (i : Fin k) :
    (s.bin p i).val = i.val / s.size p :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt (i.isLt.trans_le (Nat.le_succ_of_le hk)))

end Setup

namespace Fleet

variable (f : Fleet s) {k : ℕ} {p : Bool}
include f

theorem bin_eq (hk : k ≤ c.lanes.w) (i j : Fin k) :
    s.bin p i = s.bin p j ↔ start (s.size p) i = start (s.size p) j := by
  rw [Fin.ext_iff, Setup.bin_val hk, Setup.bin_val hk, start_eq (f.pos p)]

/-- Stacks are good job states independently of what happens in the job. -/
theorem good (dv : s.size p ∣ k) (hk : k ≤ c.lanes.w)
    {F} (hF : Frame s M.D F) :
    Job.Good s.job M.D M.track (f.stack (k := k) p F) := by
  let idx (i : Fin k) : Fin (s.size p) := ⟨i.val % s.size p, Nat.mod_lt _ (f.pos p)⟩
  constructor
  · intro i
    have d := (f.drawing hF (idx i)).1
    exact ⟨d.exact, d.bound, hF.exact, hF.bound⟩
  · rintro _ b ⟨i, (hi : s.bin p i = b)⟩
    let fiber := {j : Fin k // s.bin p j = b}
    have hj (j : fiber) : start (s.size p) j.val = start (s.size p) i :=
      (f.bin_eq hk _ _).mp (j.property.trans hi.symm)
    have bij : Function.Bijective (fun j : fiber => idx j.val) := by
      constructor
      · intro j l he
        have div := (start_eq (f.pos p) _ _).mp ((hj j).trans (hj l).symm)
        have rem : j.val.val % s.size p = l.val.val % s.size p := congrArg Fin.val he
        exact Subtype.ext (Fin.ext (by
          rw [← Nat.div_add_mod j.val.val (s.size p), div, rem, Nat.div_add_mod]))
      · intro a
        obtain ⟨⟨g, o⟩, he⟩ := (packets dv).surjective i
        refine ⟨⟨packets dv (g, a), ?_⟩, Fin.ext (packets_mod ..)⟩
        rw [← hi, f.bin_eq hk, ← he, packets_start dv g a o]
    exact ⟨p, F, Equiv.ofBijective _ bij, fun j => ⟨rfl, (f.drawing hF (idx j.val)).2⟩⟩

end Fleet

namespace Stage

variable {f : Fleet s} {n m k : ℕ} {p q : Bool} (st : Stage f n m k p q)

include st in
theorem idle_dvd {r} (dv : s.size r ∣ k) : s.size r ∣ n :=
  (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right dv m)).mpr (st.size.symm ▸ f.size_dvd r)

include st in
theorem count : m ≤ f.w.Q := by
  rw [← st.size]
  exact (Nat.le_mul_of_pos_right m st.pos).trans (Nat.le_add_left ..)

def reg : Fin m ↪ c.Reg :=
  ((Fin.castLEEmb st.count).trans .inr).trans f.registers

theorem ne (i) (j) : st.reg i ≠ f.reg j :=
  fun h => by cases f.registers.injective h

def split : Fin n ⊕ Crew m k ≃ f.w.Role :=
  ((Equiv.sumCongr (.refl _) finProdFinEquiv).trans finSumFinEquiv).trans (finCongr st.size)

def idle (i) := st.split (.inl i)

def active (z) := st.split (.inr z)

theorem active_val (z) :
    (st.active z).val = n + k * z.1.val + z.2.val := by
  rw [add_assoc, add_comm (k * _)]
  rfl

theorem idle_lt (i) : (st.idle i).val < n := i.isLt

theorem le_active (z) : n ≤ (st.active z).val := by
  rw [active_val, add_assoc]; exact Nat.le_add_right ..

variable {r : Bool}

theorem active_mod (dv : s.size r ∣ k) (z) :
    (st.active z).val % s.size r = z.2.val % s.size r := by
  have dvd := dvd_add (st.idle_dvd dv) (dvd_mul_of_dvd_left dv z.1.val)
  rw [active_val, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, zero_add, Nat.mod_mod]

theorem active_start (dv : s.size r ∣ k) (z) :
    start (s.size r) (st.active z) = st.active (z.1, start (s.size r) z.2) := by
  rw [Fin.ext_iff, start_val, st.active_mod dv, active_val, active_val]
  exact Nat.add_sub_assoc (Nat.mod_le ..) _

/-! ## Routing permutations -/

def idleLoc (i : Fin n) : c.Loc :=
  (f.reg (st.idle i), 0)

/-- Location of a participant in layout `r` (normal fleet coordinates). -/
def bay (r : Bool) (z : Crew m k) : c.Loc :=
  (f.reg (st.active (z.1, start (s.size r) z.2)), 0)

/-- ... in job coordinates. -/
def desk (r : Bool) (z : Crew m k) : c.Loc :=
  (st.reg z.1, s.bin r z.2)

theorem bay_iff (z w) :
    st.bay r z = st.bay r w ↔ st.desk r z = st.desk r w := by
  rw [bay, bay, Prod.mk.injEq, f.reg.injective.eq_iff,
      active, active, st.split.injective.eq_iff, Sum.inr.injEq, Prod.mk.injEq,
      desk, desk, Prod.mk.injEq, st.reg.injective.eq_iff, f.bin_eq st.width]
  exact and_iff_left rfl

theorem extend {A B : Type} [Finite A] (g h : A → B)
    (he : ∀ x y, g x = g y ↔ h x = h y) :
    ∃ σ : Equiv.Perm B, ∀ x, σ (g x) = h x := by
  let rep (b : range g) := b.property.choose
  have pre (b : range g) : g (rep b) = b.val := b.property.choose_spec
  have inj : Function.Injective (fun b => h (rep b)) := by
    intro x y eq
    exact Subtype.ext ((pre x).symm.trans (((he ..).mpr eq).trans (pre y)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨σ, fun x => ?_⟩
  let b : range g := ⟨_, mem_range_self x⟩
  exact (hσ b).trans ((he ..).mp (pre b))

/-- For layout `r`, leave idle packets fixed; send job packets from bay to desk. -/
theorem perm_exists (r : Bool) :
    ∃ σ : Equiv.Perm c.Loc,
      (∀ i, σ (st.idleLoc i) = st.idleLoc i) ∧
      (∀ z, σ (st.bay r z) = st.desk r z) := by
  let g := Sum.elim st.idleLoc (st.bay r)
  let h := Sum.elim st.idleLoc (st.desk r)
  have mixed i z : g (.inr z) = g (.inl i) ↔ h (.inr z) = h (.inl i) :=
    iff_of_false
      (fun he => by cases st.split.injective (f.reg.injective (congrArg Prod.fst he)))
      (fun he => st.ne _ _ (congrArg Prod.fst he))
  have eq : ∀ x y, g x = g y ↔ h x = h y
    | .inl _, .inl _ => .rfl
    | .inr _, .inr _ => st.bay_iff _ _
    | .inr _, .inl _ => mixed _ _
    | .inl _, .inr _ => eq_comm.trans ((mixed _ _).trans eq_comm)
  obtain ⟨σ, hσ⟩ := extend g h eq
  exact ⟨σ, fun i => hσ (.inl i), fun z => hσ (.inr z)⟩

def perm (r : Bool) : Equiv.Perm c.Loc := (st.perm_exists r).choose

theorem fix (r : Bool) (i) : st.perm r (st.idleLoc i) = st.idleLoc i :=
  (st.perm_exists r).choose_spec.1 i

theorem send (r : Bool) (z) : st.perm r (st.bay r z) = st.desk r z :=
  (st.perm_exists r).choose_spec.2 z

/-! ## Program -/

/-- Route to desk (layout `p`); run all handlers; route back (layout `q`). -/
def program (body : c.Tok → List (Op c)) : List (Op c) :=
  [route (st.perm p)] ++ (f.tokens.flatMap body) ++ [route (st.perm q).symm]

variable {body : c.Tok → List (Op c)}

theorem length_program {B : ℕ} (h : ∀ t, (body t).length ≤ B) :
    (st.program body).length ≤ 1 + f.tokens.length * B + 1 := by
  rw [program, List.length_append, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (flat_length _ _ (fun t _ => h t)))
    (Nat.le_refl _)

theorem split_tokens (f : Fleet s) (body : c.Tok → List (Op c)) (t : c.Tok) :
    ∃ l u : List c.Tok, f.tokens.flatMap body = l.flatMap body ++ body t ++ u.flatMap body ∧
      t ∉ l ∧ t ∉ u := by
  obtain ⟨l, u, h⟩ := List.append_of_mem (f.all t)
  have nd := f.nodup
  rw [h, List.nodup_append', List.nodup_cons] at nd
  exact ⟨l, u, by rw [h, List.flatMap_append, List.flatMap_cons, List.append_assoc],
    fun hl => nd.2.2 hl List.mem_cons_self, nd.2.1.1⟩

theorem mids_program (h : ∀ t, t ≠ c.air → mids (body t) = 0) :
    mids (st.program body) = mids (body c.air) := by
  have zero (l : List c.Tok) (hl : c.air ∉ l) : mids (l.flatMap body) = 0 := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.mem_cons, not_or] at hl
      rw [List.flatMap_cons, mids_append, h t (Ne.symm hl.1), ih hl.2]
  obtain ⟨l, u, eq, hl, hu⟩ := split_tokens f body c.air
  rw [program, eq, mids_append, mids_append, mids_append, mids_append, zero _ hl, zero _ hu]
  change 0 + (0 + mids (body c.air) + 0) + 0 = _
  simp only [zero_add, add_zero]

/-! ## Idle packets -/

variable {F G : Aut d}

theorem waits (quiet : ∀ t, Quiet e st.reg t (body t)) (j) (i) :
    Waits e (f.addr e true j (st.idle i)) (st.program body) := by
  refine Waits.append (Waits.append ?_ (Waits.flatMap (fun t _ => quiet t _ ?_))) ?_
  · exact fun _ _ _ hd => sealed_route hd.runs.2 j true (st.fix p i)
  · rintro ⟨_, g, hg⟩
    exact st.ne g (st.idle i) hg
  · exact fun _ _ _ hd => sealed_route hd.runs.2 j true
      ((st.perm q).symm_apply_eq.mpr (st.fix q i).symm)

theorem idle_pays (he : e.Valid) (hD : M.D ⊆ c.disk)
    (quiet : ∀ t, Quiet e st.reg t (body t)) :
    Pays s e M (st.program body)
      (fun j i => f.framed e true p n F j (st.idle i))
      (fun j i => f.framed e true q n G j (st.idle i)) 0 := by
  let X j i := f.addr e true j (st.idle i)
  refine (f.move (st.idle_dvd st.in_dvd) he X X (fun _ => Frame.refl hD)
    (fun j _ i => st.waits quiet j i)).endpoints ?_
  intro j _ i
  have eq (H) :
      f.park e p (fun _ => .refl _) X j i = f.framed e true p n H j (st.idle i) := by
    rw [Fleet.framed, reframe, Wheel.tail, ite_eq_left (st.idle_lt i)]
    rfl
  exact ⟨eq F, (eq G).trans (congrArg (fun r => f.framed e true r n G j (st.idle i))
    (st.same (Nat.zero_lt_of_lt i.isLt)))⟩

/-! ## Active packets -/

def lineup (e : Env c) (r : Bool) (F : Aut d) : FleetPos c (Crew m k) :=
  deploy e st.reg (f.stack r F)

/-- In layout `r`, using bay/desk locations of a bin recovers exactly
the normal framed / job lineup positions of those roles. -/
theorem positions (dv : s.size r ∣ k) (F : Aut d) (e : Env c) (j) (g)
    {z i : Fin k} (hz : (f.stack r F z).bin = (f.stack r F i).bin) :
    (f.stack r F z).draw.trans (e.atLoc j true (st.bay r (g, i))) =
        f.framed e true r n F j (st.active (g, z)) ∧
    (f.stack r F z).draw.trans (e.atLoc j true (st.desk r (g, i))) =
        st.lineup e r F j (g, z) := by
  have hd : st.desk r (g, z) = st.desk r (g, i) := Prod.ext rfl hz
  rw [← (st.bay_iff _ _).mpr hd, ← hd]
  refine ⟨?_, rfl⟩
  rw [Fleet.framed, reframe, Wheel.tail, ite_eq_right (st.le_active _).not_gt, Fleet.normal_eq,
      st.active_mod dv, st.active_start dv]
  rfl

theorem pre (he : e.Valid) (hF : Frame s M.D F) :
    Pays s e M [route (st.perm p)]
      (fun j z => f.framed e true p n F j (st.active z)) (st.lineup e p F) 0 := by
  intro _ _ u hd
  refine Voyage.mono ?_ (Nat.le_mul_of_pos_left u (by decide))
  refine Voyage.jobs_sealed he (f.good st.in_dvd st.width hF) ?_
  intro j _ g i
  exact ⟨_, _, sealed_route hd.runs.2 j true (st.send p (g, i)), .inl (he.placement _),
    fun _ hz => st.positions st.in_dvd F e j g hz⟩

theorem post (he : e.Valid) (hG : Frame s M.D G) :
    Pays s e M [route (st.perm q).symm]
      (st.lineup e q G) (fun j z => f.framed e true q n G j (st.active z)) 0 := by
  intro _ _ u hd
  refine Voyage.mono ?_ (Nat.le_mul_of_pos_left u (by decide))
  refine Voyage.jobs_sealed he (f.good st.out_dvd st.width hG) ?_
  intro j _ g i
  exact ⟨_, _, sealed_route hd.runs.2 j true
    ((st.perm q).symm_apply_eq.mpr (st.send q (g, i)).symm), .inl (he.placement _),
    fun _ hz => (st.positions st.out_dvd G e j g hz).symm⟩

theorem handlers (he : e.Valid)
    (hF : Frame s M.D F) (hG : Frame s M.D G)
    (quiet : ∀ t, Quiet e st.reg t (body t)) {pay : Bill e} {gap}
    (h : Pays s e M (body M.token) (st.lineup e p F) (st.lineup e q G) pay gap) :
    Pays s e M (f.tokens.flatMap body) (st.lineup e p F) (st.lineup e q G) pay gap := by
  have skip {l} (hl : M.token ∉ l) (j) (hj : e.token j = M.token) (g) (b) :
      Waits e (e.filled j true (st.reg g) b) (List.flatMap body l) :=
    Waits.flatMap fun t ht => quiet t _ (fun hx =>
      hl ((hj.symm.trans (Option.some.inj hx.1)).symm ▸ ht))
  obtain ⟨l, u, eq, hl, hu⟩ := split_tokens f body M.token
  rw [eq]
  have left := Pays.jobs_wait he (f.good st.in_dvd st.width hF) (skip hl)
  have right := Pays.jobs_wait he (f.good st.out_dvd st.width hG) (skip hu)
  exact ((left.seq h).seq' right).payoff (by rw [zero_add, add_zero])

/-- Voyage for a stage. `body` runs once per token; it should have the desired
effect on the staged jobs of that token (including payoff), and leave other
packets quiet. Then the whole program transports from `p`-packets to `q`-packets
in normal position, including change of framing on the active jobs. -/
theorem pays (he : e.Valid) (hD : M.D ⊆ c.disk)
    (hF : Frame s M.D F) (hG : Frame s M.D G)
    (quiet : ∀ t, Quiet e st.reg t (body t))
    {pay : Bill e} {gap : Set f.w.Role}
    (safe : ∀ i, st.idle i ∉ gap)
    (h : Pays s e M (body M.token) (st.lineup e p F) (st.lineup e q G) pay
      (st.active ⁻¹' gap)) :
    Pays s e M (st.program body)
      (f.framed e true p n F) (f.framed e true q n G) pay gap := by
  apply Pays.split st.split
  · rw [Set.eq_empty_of_forall_notMem (s := (fun i => st.split (.inl i)) ⁻¹' gap) safe]
    exact st.idle_pays he hD quiet
  · exact (((st.pre he hF).seq (st.handlers he hF hG quiet h)).seq'
      (st.post he hG)).payoff (by rw [zero_add, add_zero])

end Stage

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
namespace Fleet

open Set

variable {d : ℕ} {c : Config d} {s : Setup c} (f : Fleet s)

/-- Operation budget for a stage, with `t` tokens and script size bound `w`. -/
@[expose] public def stageCost (t w : ℕ) := 1 + t * (w + 1 + w) + 1

/-- Operation budget for the full program. -/
@[expose] public def totalCost (t w : ℕ) := 5 * stageCost t w + 8

def cap := stageCost f.tokens.length f.W

@[expose] public def cost := totalCost f.tokens.length f.W

theorem modeled' (t) : ∃ i, (f.T i).Fits c.n f.B (c.overlay t) :=
  ⟨t, f.modeled t⟩

/-! ## Regrouping -/

theorem weave (p : Bool) :
    ∃ os : List (Op c), os.length ≤ f.cap ∧ mids os = 0 ∧
      ∀ (e : Env c), Observation s e → ∀ M : Mission c, M.D ⊆ c.disk →
        Pays s e M os (f.normal e true p) (f.normal e true (!p)) 0 := by
  have st : Stage f 0 f.groups (s.size p * s.size (!p)) p (!p) := {
    size := (zero_add _).trans (f.weave_eq' p).symm
    pos := Nat.mul_pos (f.pos p) (f.pos _)
    width := (Nat.mul_le_mul (f.le p) (f.le _)).trans f.width
    same := fun h => (Nat.lt_irrefl _ h).elim
    in_dvd := dvd_mul_right ..
    out_dvd := dvd_mul_left ..
  }
  obtain ⟨script, short, played⟩ := f.ready.regroup p (!p)
  let b : Batch s (Fin f.groups) := ⟨st.reg, _, f.weave_colors⟩
  refine ⟨st.program (fun t => b.program t script), st.length_program (fun t => ?_), ?_, ?_⟩
  · rw [b.length_program]
    exact short.length.trans (Nat.le_add_left ..)
  · rw [st.mids_program (fun t _ => b.mids_program t _), b.mids_program]
  · intro e o M hD
    rw [← f.framed_refl _ _ _ 0, ← f.framed_refl e true (!p) 0]
    refine st.pays o.valid hD (.refl hD) (.refl hD) (fun t => b.quiet _ _) (fun _ => id) ?_
    refine (b.pays o (fun _ _ => trivial) short.legal
      (played.weaken hD (fun _ => trivial))).payoff ?_
    exact sub_eq_zero.mpr rfl

/-! ## Transfer -/

/-- Frame at the source (or, swapping directions, at destination). -/
def input (p : Bool) (G : Aut d) : Aut d :=
  if p then G else .refl _

theorem frame_input (s : Setup c) (p) (x : Scene c) : Frame s x.D (input p x.G) := by
  cases p
  · exact Frame.refl (x.sub_disk s)
  · exact x.frame s

theorem transfer_script (p : Bool) (t) :
    ∃ script, Job.Short s.job f.W script ∧ ∀ v ∈ c.overlay t,
      Job.Played (ρ := Fin (s.size p * s.size p)) s.job v.K True script
        (f.stack p (input p v.G)) (f.stack p (input (!p) v.G)) := by
  obtain ⟨fw, bw, hf, hb, h⟩ := f.ready.transfer p _ (f.modeled' t) (s.covers _)
  cases p
  · exact ⟨fw, hf, fun v hv => (h v hv).1⟩
  · exact ⟨bw, hb, fun v hv => (h v hv).2⟩

def Calibrated {e : Env c} (o : Observation s e) (n : ℕ) (fee : Fee e) : Prop :=
  ∀ j (Y : Samples e.machine), Y.Valid s.k → e.sharing.Shared Y → e.sharing.Fixed Y →
    fee j Y = n * o.meter.charge Y

/-- `p` false for forward, true for reverse. -/
theorem transfer (p : Bool) :
    ∃ os : List (Op c), os.length ≤ f.cap ∧ mids os = 0 ∧
      ∀ (e : Env c) (o : Observation s e),
        ∃ fee, Calibrated o (f.w.jump p) fee ∧
          ∀ x : Scene c, Pays s e x.mission os
            (f.framed e true p (f.w.Q - f.w.jump p) (input p x.G))
            (f.framed e true p (f.w.Q - f.w.jump p) (input (!p) x.G))
            (if p then -(scalePay fee x.G) else scalePay fee x.G) := by
  let k := s.size p * s.size p
  have st : Stage f (f.w.Q - f.w.jump p) (f.trucks p) k p p := {
    size := by rw [← f.transfer_eq p, Nat.sub_add_cancel (f.w.jump_le p)]
    pos := Nat.mul_pos (f.pos p) (f.pos p)
    width := (Nat.mul_le_mul (f.le p) (f.le p)).trans f.width
    same := fun _ => rfl
    in_dvd := dvd_mul_right ..
    out_dvd := dvd_mul_right ..
  }
  choose script short played using f.transfer_script p
  let b : Batch s (Fin (f.trucks p)) := ⟨st.reg, _, f.transfer_colors p⟩
  refine ⟨st.program (fun t => b.program t (script t)), st.length_program (fun t => ?_), ?_, ?_⟩
  · rw [b.length_program]
    exact (short t).length.trans (Nat.le_add_left ..)
  · rw [st.mids_program (fun t _ => b.mids_program t _), b.mids_program]
  intro e o
  refine ⟨b.charge o k, ?_, fun x => ?_⟩
  · intro j Y hY hs hf
    rw [b.charge_cal o k j hY hs hf, Fintype.card_fin, f.transfer_eq]
  · refine st.pays o.valid (x.sub_disk s) (frame_input s p x) (frame_input s _ x)
      (fun t => b.quiet _ _) (fun _ => id) ?_
    refine (b.pays o (fun _ _ => trivial) (short x.token).legal
      ((played x.token _ x.mem).weaken (x.sub_version s) (fun _ => trivial))).payoff ?_
    funext j Y
    have calcGauge (F) :=
      b.gauge_uniform o (u := f.stack (k := k) p F) (f := F) (fun _ => rfl) j Y
    rw [Pi.sub_apply, Pi.sub_apply, calcGauge, calcGauge, Fintype.card_fin, ← smul_sub]
    cases p <;> simp only [Bool.not_false, Bool.not_true, input, Bool.false_eq_true,
      ↓reduceIte, Pi.neg_apply, scalePay, scaleError, readField_refl, ← smul_neg, neg_sub, Scene.G]

/-! ## Gate stage -/

def release (x : Scene c) : Set (Crew 1 (s.size true)) :=
  {z | x.gap ∧ z.2.val + 1 = s.size true}

/-- The air handler: an opening and a closing script, with one interruption. -/
theorem air (reg : Fin 1 ↪ c.Reg) :
    ∃ os : List (Op c), os.length ≤ f.W + 1 + f.W ∧ mids os = 1 ∧
      ∀ (e : Env c), Quiet e reg c.air os ∧
        (Observation s e → ∀ x : Scene c, x.token = c.air →
          Pays s e x.mission os
            (deploy e reg (f.stack true (.refl _)))
            (deploy e reg (f.stack true (.refl _))) 0 (release (s := s) x)) := by
  obtain ⟨bins, depart, arrive, sd, sa, played⟩ :=
    f.ready.split true _ s.marks (f.modeled' c.air) (s.covers _) (fun i => (Scene.ghost i).mem)
  let b : Batch s (Fin 1) := ⟨reg, _, Pattern.single _ _ c.gate.2⟩
  -- Mark the addresses (one per door) of the single-role departures.
  let port : c.Port ↪ c.Addr :=
    ⟨fun i => c.addr c.gate (some c.air) (reg 0) (bins i),
      fun _ _ h => bins.injective (congrArg (fun z => z.2.2) h)⟩
  refine ⟨b.program c.air depart ++ [.mid port] ++ b.program c.air arrive, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, b.length_program, b.length_program]
    exact Nat.add_le_add (Nat.add_le_add sd.length le_rfl) sa.length
  · rw [mids_append, mids_append, b.mids_program, b.mids_program]; rfl
  intro e
  constructor
  · intro z hz
    have ne : z ∉ Set.range port := by
      rintro ⟨i, rfl⟩
      exact hz ⟨rfl, 0, rfl⟩
    exact ((b.quiet _ _ z hz).append (.mid ne)).append (b.quiet _ _ z hz)
  intro o x hx
  have hv : x.version ∈ c.overlay c.air := hx ▸ x.mem
  obtain ⟨mid, departs, arrives, bin, draw, -⟩ := played _ hv
  have ht : x.mission.track → x.version ∉ Set.range s.marks :=
    fun h he => h ((x.marked s hx).mp he)
  have only (j) (hj : e.token j = x.mission.token) : j = c.gate :=
    (o.valid.air j).mp (hj.trans hx)
  have domain (j) (hj : e.token j = x.mission.token) : j.2 ∈ b.domain :=
    congrArg Prod.snd (only j hj)
  have dep := departs.weaken (x.sub_version s) ht
  -- Two batch voyages; their gauge changes cancel.
  have out := b.pays o domain sd.legal dep
  have ret := b.pays o domain sa.legal (arrives.weaken (x.sub_version s) ht)
  have addr (j) (hj : e.token j = x.mission.token) (a : Fin 1) (i) :
      e.filled j true (reg a) (bins i) = port i := by
    rw [only j hj, Env.filled, (o.valid.air _).mpr rfl, Subsingleton.elim a 0]; rfl
  have release_eq : release (s := s) x = {z | (mid z.2).bin ∈ Set.range bins} := by
    ext z
    rw [release, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← x.marked s hx]
    constructor
    · rintro ⟨⟨i, h⟩, hi⟩
      exact ⟨i, ((bin _ _).mpr ⟨h.symm, hi⟩).symm⟩
    · rintro ⟨i, h⟩
      obtain ⟨hv, hz⟩ := (bin _ _).mp h.symm
      exact ⟨⟨i, hv.symm⟩, hz⟩
  -- In between: hardware excursion. A marked bin receives a role precisely
  -- for a ghost mission, namely the one to release, with identity drawing.
  have gap := Pays.jobs_mid o.valid dep.finish bins addr (fun a i h => by
    obtain rfl := x.ghost_of_mark s hx ((bin _ _).mp h).1
    exact ⟨rfl, rfl, draw a i h⟩)
  rw [release_eq, show c.air = x.mission.token from hx.symm]
  exact ((out.seq gap).seq' ret).payoff (by rw [add_zero, sub_add_sub_cancel, sub_self])

/-- Stage running the air handler on the last packet. All other handlers
empty. Positions unchanged, payoff zero, with interruption in the ghost cases. -/
theorem gate :
    ∃ os : List (Op c), os.length ≤ f.cap ∧ mids os = 1 ∧
      ∀ (e : Env c), Observation s e → ∀ x : Scene c, Pays s e x.mission os
        (f.normal e true true) (f.normal e true true) 0 (f.w.gaps x) := by
  classical
  have pos := f.pos true
  have le := Nat.le_of_dvd f.w.pos (f.size_dvd true)
  let n := f.w.Q - s.size true
  have eq : n + s.size true = f.w.Q := Nat.sub_add_cancel le
  have st : Stage f n 1 (s.size true) true true := {
    size := by rw [one_mul, eq]
    pos := pos
    width := (f.le true).trans
      ((Nat.le_mul_of_pos_left _ (pos.trans_le (f.le true))).trans f.width)
    same := fun _ => rfl
    in_dvd := dvd_refl _
    out_dvd := dvd_refl _
  }
  obtain ⟨air_prog, hlen, one, run⟩ := f.air st.reg
  let body t := if t = c.air then air_prog else []
  refine ⟨st.program body, st.length_program (fun t => ?_), ?_, ?_⟩
  · unfold body
    split
    · exact hlen
    · exact Nat.zero_le _
  · rw [st.mids_program]
    · simpa only [body, ↓reduceIte] using one
    · intro t ht
      rw [show body t = [] from ite_eq_right ht]; rfl
  intro e o x
  have hD := x.sub_disk s
  rw [← f.framed_refl e true true n]
  refine st.pays o.valid hD (.refl hD) (.refl hD) ?_ ?_ ?_
  · intro t
    unfold body
    split
    · rename_i ht; subst t; exact (run e).1
    · exact fun _ _ => Waits.nil
  · rintro i ⟨-, hi⟩
    have := st.idle_lt i
    omega
  · have gap_eq : st.active ⁻¹' f.w.gaps x = release x := by
      ext z
      change (x.gap ∧ (st.active z).val + 1 = f.w.Q) ↔ (x.gap ∧ z.2.val + 1 = s.size true)
      rw [st.active_val, Fin.val_eq_zero, mul_zero, add_zero]
      rw [add_assoc]
      rw [← eq, Nat.add_right_inj]
    rw [gap_eq]
    unfold body
    split
    · rename_i ht; exact (run e).2 o x ht
    · rename_i ht
      have rem : release (s := s) x = ∅ :=
        eq_empty_of_forall_notMem (fun _ h => ht (x.air_of_gap h.1))
      rw [rem]
      exact Pays.nil

/-! ## The two blocks -/

theorem settle {e : Env c} {o : Observation s e} {F R}
    (hf : Calibrated o f.w.H F) (hr : Calibrated o f.w.J R) (j) (Y : Samples e.machine)
    (hY : Y.Valid s.k) (hs : e.sharing.Shared Y) (hx : e.sharing.Fixed Y) :
    F j Y - R j Y = o.meter.charge Y := by
  rw [hf _ _ hY hs hx, hr _ _ hY hs hx, Wheel.H, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, add_sub_cancel_left]

/-- Execute from cut to turn, through all stages involving versions. -/
theorem front :
    ∃ A : List (Op c), A.length ≤ 4 * f.cap + 4 ∧ mids A = 1 ∧
      ∀ (e : Env c) (o : Observation s e),
        ∃ fee : Fee e,
          (∀ Y : Samples e.machine, Y.Valid s.k → e.sharing.Shared Y →
            e.sharing.Fixed Y → ∀ j, fee j Y = o.meter.charge Y) ∧
          ∀ x : Scene c, Pays s e x.mission A
            (f.framed e false true (f.w.Q - f.w.J) x.G)
            (reframe (f.w.tail f.w.pivot x.G)
              (f.w.dest e false f.w.pivot (f.normal e false false)))
            (scalePay fee x.G) (f.w.gaps x) := by
  obtain ⟨r, lr, mr, rev⟩ := f.transfer true
  obtain ⟨g, lg, mg, gate⟩ := f.gate
  obtain ⟨w, lw, mw, weave⟩ := f.weave true
  obtain ⟨t, lt', mt, fwd⟩ := f.transfer false
  refine ⟨[.seal (.fetch false)] ++ r ++ g ++ w ++ t ++ [.seal (.fetch true)] ++
    f.shift false f.w.pivot, ?_, ?_, fun e o => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, shift]
    omega
  · simp only [mids_append, mr, mg, mw, mt]; rfl
  obtain ⟨R, hr, hrev⟩ := rev e o
  obtain ⟨F, hf, hfwd⟩ := fwd e o
  refine ⟨F - R, fun Y hY hs hx j => f.settle hf hr j Y hY hs hx, fun x => ?_⟩
  have rev' := hrev x
  have fwd' := hfwd x
  simp only [input, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, framed_refl]
    at rev' fwd'
  have frame (a) (i) : Frame s x.mission.D (f.w.tail a x.G i) :=
    f.w.tail_frame s x a i
  have dvd p := Nat.dvd_sub (f.size_dvd p) (f.size_dvd_jump p)
  have s₁ := (f.fetch o.valid false true _ _ (dvd _) (frame _)).seq rev'
  have s₂ := (s₁.seq (gate e o x)).seq' (weave e o x.mission (x.sub_disk s))
  have s₃ := (s₂.seq' fwd').seq' (f.fetch o.valid true false _ _ (dvd _) (frame _))
  refine (s₃.seq' (f.shift_pays o.valid false false _ _ (dvd _) (Nat.sub_le ..)
    (frame _))).payoff ?_
  simp only [zero_add, add_zero]
  funext j Y
  simp only [scalePay, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  rw [sub_smul, add_comm, sub_eq_add_neg]

/-- Return from turn to cut, transporting data unchanged. -/
theorem rear :
    ∃ B : List (Op c), B.length ≤ f.cap + 4 ∧ mids B = 0 ∧
      ∀ (e : Env c), Observation s e → ∀ t, Pays s e (.full c t) B
        (f.normal e false false) (f.w.dest e true f.w.J (f.normal e false true)) 0 := by
  obtain ⟨w, lw, mw, weave⟩ := f.weave false
  refine ⟨[.seal (.fetch false)] ++ w ++ [.seal (.fetch true)] ++
    f.shift true f.w.J, ?_, ?_, fun e o t => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, shift]
    omega
  · simp only [mids_append, mw]; rfl
  have frame (a) (i) : Frame s (Mission.full c t).D (f.w.tail a (.refl _) i) := by
    rw [Wheel.tail, ite_self]; exact Frame.refl subset_rfl
  have get (ft p) := f.fetch o.valid ft p 0 _ (dvd_zero _) (frame _)
  have back := f.shift_pays o.valid true true f.w.J _ (f.size_dvd_jump true)
    f.w.J_lt.le (frame _)
  simp only [framed_refl, flat_tail] at get back
  have s₁ := (get false false).seq (weave e o (.full c t) subset_rfl)
  exact ((s₁.seq (get true true)).seq back).payoff (by simp only [add_zero])

/-! ## Running the schedule -/

/-- The duration bound gives room for all the symbolic tolerances. -/
theorem budget {n : ℕ} (hn : n ≤ resolution c.n ^ 10000) :
    ((8 * (f.w.Q * n) : ℕ) : ℝ) ≤ c.M := by
  have two : 2 ≤ resolution c.n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    exact s.roomy.two_le_N
  have eight : 8 ≤ resolution c.n ^ 3 := Nat.pow_le_pow_left two 3
  have le := Nat.mul_le_mul eight (Nat.mul_le_mul f.bound hn)
  rw [← pow_add, ← pow_add] at le
  refine ((Nat.cast_le (α := ℝ)).mpr le).trans ?_
  rw [Nat.cast_pow]
  exact s.pow_le_M (by decide)

/-- Running the schedule yields the two-shift paths and ledger. -/
public theorem execute (cost : f.cost ≤ c.n) (prog : Programmable c) :
    ∃ e, ∃ S : Shifts s e f.w, S.cutPos = f.normal e false true := by
  obtain ⟨A, la, ma, ha⟩ := f.front
  obtain ⟨B, lb, mb, hb⟩ := f.rear
  have len : (A ++ B).length ≤ c.n := by
    rw [List.length_append]
    change 5 * f.cap + 8 ≤ c.n at cost
    omega
  obtain ⟨e, he, hn, run⟩ := prog _ len (by rw [mids_append, ma, mb])
  have pos : 0 < Nat.card c.Label := by
    let : Finite c.Label := he.enlarges.finite
    let : Nonempty c.Label := ⟨c.gate⟩
    exact Nat.card_pos
  obtain ⟨q, nA, nB, period, ra, rb⟩ := run.split
  obtain ⟨o⟩ := s.observation he
  obtain ⟨fee, cal, front⟩ := ha e o
  rw [period] at pos hn
  exact ⟨e, {
    valid := he
    turn := q
    nA := nA
    nB := nB
    pos := pos
    duration := period
    budget := f.budget hn
    cutPos := f.normal e false true
    turnPos := f.normal e false false
    base := f.baseline he _ _ _
    place := fun j i => (f.baseline he _ _ i).placement j
    meter := o.meter
    fee := fee
    exact_fee := cal
    front := fun x => front x ra
    back := fun t => hb e o t rb
  }, rfl⟩

end Fleet
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
