module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Score
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine.Ends
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine.Scan
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

variable {L : Layout} {r : Run L}

/-- Tape stack. -/
def stack (A B C D : Band r) :=
  A.right (B.right (C.right (D.right 0)))

/-- Home position at a slot: far left, default gain. -/
def home (A B C D : Band r) (x : Plane) :=
  r.atSlot x 0 0 0 (stack A B C D)

/-- Goal: mixed blocks, one per lane, with a common beacon. For each
valid demand we must exhibit the tape for executing all these blocks,
restored on exit from each block.

(We construct mixed blocks for all lanes, to be used in the final
assembly only for lanes corresponding to actual mixed commands.) -/
def Mixed.Goal (L : Layout) : Contract (Run L) L.Lane L.Lane :=
  fun r x y =>
    ∃ b : Beacon, b.Good r.env ∧
      ∀ d : Demand, d.Valid r.s →
      ∃ A B C D : Band r, ∀ i : L.Lane,
        MixedBlock r.env b d (L.axis i) (L.time i)
          (home A B C D (x i)) (home A B C D (y i))

namespace Mixed

/-! ## Bands for the bursts -/

section

variable (r)

/-- ROM for the inner band. -/
def pulseROM : Src L → ℕ
  | .ahead _ => r.s.m - 1
  | .back _ => r.s.M - r.s.m
  | .one => 1
  | _ => 0

lemma pulseROM_ready : Counter.Ready none r.s.M r.s.m (pulseROM r) :=
  ⟨r.m_pos, r.m_lt, rfl, rfl, rfl⟩

def inner (ct : ℕ) := bank r (pulseROM r) ct 0

def gap := Band.filled r {}

/-- Number of marked cells. -/
def slow := 100 * r.s.w

lemma slow_le : slow r ≤ r.s.b := by
  have := r.wide
  unfold slow
  omega

def scale : Band r where
  data := List.replicate (slow r) { slow := true } ++
    List.replicate (r.s.b - slow r) {}
  len := by
    rw [List.length_append, List.length_replicate, List.length_replicate]
    exact Nat.add_sub_of_le (slow_le r)

/-- Scale increment: normally H; one less at each marked cell. -/
def boost (a : Data L) := bif a.slow then L.H - 1 else L.H

lemma boost_nonneg (a : Data L) : 0 ≤ boost a := by
  have := L.H_pos
  unfold boost
  cases a.slow <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

lemma boost_sum :
    ((scale r).data.map boost).sum = r.T - 100 * r.s.w := by
  simp only [scale, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, nsmul_eq_mul, boost, Bool.cond_true, Bool.cond_false]
  rw [Int.ofNat_sub (slow_le r)]
  rw [slow, Run.T, Int.natCast_mul]
  ring

lemma gain (neg : Bool) :
    (⟨neg, 0⟩ : Gain).bump ((scale r).data.map boost).sum = r.high neg := by
  rw [boost_sum, Gain.bump]
  dsimp only
  rw [zero_add]
  rfl

/-- Stack from the gap to the right. -/
def gapTail (ct : ℕ) := (gap r).right ((inner r ct).right 0)

/-- Stack from scale band on, in its initial configuration. -/
def tail := (scale r).right (gapTail r 0)

/-- Home with these bands. -/
def base (A : Band r) := home A (scale r) (gap r) (inner r 0)

end

/-! ## The inner routine -/

open Counter (again leave before after)

section

variable (r) (neg : Bool) (a : Stack)

/-- Display frame: between scale and gap during inner routine. `a` is
the inaccessible part to the left of the scale band. -/
def display (ct : ℕ) (x : Plane) :=
  r.atSlot x (r.high neg) (r.depth 2) ((scale r).left a) (gapTail r ct)

/-- Invariant for all wires of the inner routine. -/
def bright := Exposed r.s neg |r.uy (r.depth 2)|

def gapScene (ct : ℕ) : Scene r where
  cut := ⟨2, (scale r).left a, (inner r ct).right 0⟩
  gain := r.high neg
  P := bright r neg
  zone := r.high_zone neg (r.depth 2)

def innerScene : Scene r where
  cut := ⟨3, (gap r).left ((scale r).left a), 0⟩
  gain := r.high neg
  P := bright r neg
  zone := (gapScene r neg a 0).zone_right

/-! ### Beacon -/

/-- Template center as a function of the stack beyond the gap. -/
def spot (u : Plane) (t : Stack) :=
  u + vec 0 ((scale r).left 0).val 0 ((gap r).right t).val

/-- The template at slot `u`. At pulse start the counter has
already been advanced by the junction leading into this pulse:
thus for pulse j we use here the value for entry to junction j+1. -/
def beacon (u : Plane) : Beacon where
  base := spot r u 0
  pt j := spot r u ((inner r (before r.s.M (j + 1))).right 0)

lemma spot_close (u : Plane) (s t : Stack) :
    dist (spot r u s) (spot r u t) ≤ r.s.tiny := by
  have h (v : ℝ) : |v - v| ≤ r.s.tiny := by
    rw [sub_self, abs_zero]
    exact r.tiny_pos.le
  rw [spot, spot, dist_add_left, dist_eq_norm]
  exact plane_norm_le (h _) (h _) (h _) ((gap r).right_close s t)

lemma shift_y (u : Plane) (y y' q : ℝ) :
    u + vec 0 y 0 q = u + vec 0 y' 0 q + pos 1 (y - y') := by
  rw [add_assoc]
  exact congrArg (u + ·)
    (vec_ext (add_zero _).symm (add_sub_cancel ..).symm (add_zero _).symm (add_zero _).symm)

lemma here (u : Plane) (j : ℕ) :
    (beacon r u).Here r.s j
      (display r neg a (before r.s.M (j + 1)) u) :=
  ⟨_, (scale r).left_close a 0, shift_y u _ _ _⟩

end

/-! ### Pulse loop

The junction includes a round trip through the gap (to run the
counter). So with a body of duration `2b+1`, a trip around the loop
takes one beat (`8b+1`). Each pulse begins at the body entry; it includes
the body and the *next* junction, so we have an initial junction before
the pulses.
-/

/-- Junction. -/
def Junction (L : Layout) : Contract (Run L) Bool Bool :=
  fun r x y =>
    ∀ neg a j, j ≤ r.s.m →
      Wire r.env r.env.mask (bright r neg) (6 * r.s.b)
        (display r neg a (before r.s.M j) (x (again j)))
        (display r neg a (after r.s.M r.s.m j) (y (leave r.s.m j)))

lemma junction (L : Layout) : Build Run.gates (Junction L) := by
  have cp := Traverse.copy L
  refine (Build.each (fun _ => cp.1)).seq ?_
  refine (Counter.build none).seq ?_
  refine (Build.each (fun _ => cp.2)).post ?_
  intro r _ y back _ count x go neg a j hj
  have p := go (again j) (gapScene r neg a (before r.s.M j)) (gap r)
  have q := count (innerScene r neg a) _ _ (pulseROM_ready r) 0 j hj
  have t := back (leave r.s.m j) (gapScene r neg a (after r.s.M r.s.m j)) (gap r)
  exact ((p.fwd.trans q).trans t.rev).length (by omega)

/-- Train with its initial junction, restoring counter at end. -/
def Train (r : Run L) (b : Beacon) (x y : Plane) : Prop :=
  ∀ neg a, ∃ start,
    Plain r.env (6 * r.s.b) (display r neg a 0 x) start ∧
    Series r.s.m (Pulse r.env b neg) start (display r neg a 0 y)

lemma train {x y : Plane} {u v : Unit → Plane}
    (hj : Junction L r (pair x (v ())) (pair (u ()) y))
    (hb : Pad.Task L .left (fun s => 2 * s.b + 1) r u v) :
    Train r (beacon r (u ())) x y := by
  intro neg a
  -- The states delimiting the pulses: just after each junction.
  let post j := display r neg a (after r.s.M r.s.m j)
    (pair (u ()) y (leave r.s.m j))
  refine ⟨post 0, (hj neg a 0 (Nat.zero_le _)).plain, post, rfl, ?_, ?_⟩
  · unfold post
    rw [Counter.after_last, Counter.leave_last]
    rfl
  intro j h
  unfold post
  rw [Counter.after_more _ h, Counter.leave_more h]
  have wait := hb (gapScene r neg a (before r.s.M (j + 1))) (gap r)
  exact ⟨here r neg a (u ()) j, (wait.trans (hj neg a (j + 1) h)).length (by
    dsimp only [Run.env, Setting.beat]
    omega)⟩

def Inside (L : Layout) : Contract (Run L) Unit Unit :=
  fun r x y =>
    ∃ b : Beacon, b.Good r.env ∧ Train r b (x ()) (y ())

lemma inside (L : Layout) : Build Run.gates (Inside L) := by
  refine (Build.loop (fun _ => junction L) (Pad.build L .left 0 1)).post ?_
  rintro r x y ⟨u, v, hj, hb⟩
  have run := train (hj ()) hb
  refine ⟨beacon r (u ()), ⟨fun _ _ => spot_close r _ _ _, ?_⟩, run⟩
  -- Extract samples; no actual callers needed.
  obtain ⟨_, _, _, _, _, pulses⟩ := run false 0
  exact fun j h => ⟨_, _, _, pulses j h⟩

/-! ## Bursts

One approach to get there and one in reverse to get back.
Approach + initial junction: one beat.
After train: padding + return: also one beat.

Calls all share this same inner machine (in particular the beacon).
-/

/-- Scene for the outer band; allow label and sign. -/
def outerScene (r : Run L) (s : Stack) (neg : Bool) : Scene r where
  cut := ⟨0, s, tail r⟩
  gain := ⟨neg, 0⟩
  P := fun _ => True
  zone := (r.goodZero neg).zone _

/-- Travel from home to display. -/
def Approach (L : Layout) (dir : Dir) : Contract (Run L) L.Caller Unit :=
  fun r x y =>
    ∀ (A : Band r) (c : L.Caller),
      Travel dir r.env r.env.mask (fun _ => True) (1 + 2 * r.s.b)
        (base r A (x c))
        (display r (L.negative c) (A.left (Parking.label c)) 0 (y ()))

lemma approach (L : Layout) : BiBuild Run.gates (Approach L) := by
  have mag := Traverse.build (L := L) boost (.inl boost_nonneg)
  refine ((Parking.build L).link ((Traverse.copy L).link mag)).post ?_
  rintro dir r x y ⟨_, park, _, copy, zoom⟩ A c
  let s := Parking.label c
  let neg := L.negative c
  have p := park c (A.right (tail r))
  have q := copy (outerScene r s neg) A
  have t := zoom ⟨1, A.left s, gapTail r 0⟩ (scale r)
    (r.goodZero neg) (r.high_good neg) (gain r neg)
  rw [two_mul]
  exact p.link (q.link t)

def Bursts (L : Layout) : Contract (Run L) L.Caller L.Caller :=
  fun r x y =>
    ∃ b : Beacon, b.Good r.env ∧
      ∀ (A : Band r) (c : L.Caller),
        Burst r.env b (L.negative c) (base r A (x c)) (base r A (y c))

lemma bursts (L : Layout) : Build Run.gates (Bursts L) := by
  refine (approach L).1.seq ?_
  refine (inside L).seq ?_
  refine (Pad.build L .left 2 0).seq ?_
  refine (approach L).2.post ?_
  rintro r _ y back _ wait _ ⟨b, good, run⟩ x go
  refine ⟨b, good, fun A c => ?_⟩
  let neg := L.negative c
  let a := A.left (Parking.label c)
  obtain ⟨_, initial, train⟩ := run neg a
  have finish := (wait (gapScene r neg a 0) (gap r)).plain
  refine ⟨_, _, ((go A c).fwd.trans initial).length ?_, train,
    (finish.trans (back A c).rev).length ?_⟩ <;>
    dsimp only [Run.env, Setting.beat] <;> omega

/-! ## The outer loop -/

section

variable (r) (d : Demand)

def total (i : L.Lane) := d.count (L.axis i) (L.time i)

/-- Contents for all lanes' arithmetic. -/
def outerROM : Src L → ℕ
  | .one => 1
  | .dither => d.add
  | .ahead (some i) => total d i - 1
  | .back (some i) => r.s.M - total d i
  | .reset i => Dither.correction r.s d.add (total d i)
  | _ => 0

lemma outerROM_ready (hd : d.Valid r.s) (i : L.Lane) :
    Counter.Ready (some i) r.s.M (total d i) (outerROM r d) :=
  ⟨hd.pos _ _, hd.lt _ _, rfl, rfl, rfl⟩

/-- Outer band, with accumulator after k additions. -/
def outer (ct k : ℕ) :=
  bank r (outerROM r d) ct (Dither.val r.s d.add k)

/-- At home. -/
def outFrame (ct k : ℕ) :=
  base r (outer r d ct k)

/-- Default scene for outer band. -/
def outside := outerScene r 0 false

end

/-! ### Body

Eight bursts, then one step of the accumulator with its delay.
-/

def Body (L : Layout) : Contract (Run L) L.Lane L.Lane :=
  fun r u v =>
    ∃ b : Beacon, b.Good r.env ∧
      ∀ d : Demand, d.Valid r.s →
      ∀ (i : L.Lane) (ct k : ℕ),
      ∃ z,
        Series 8 (fun j => Burst r.env b (burstSign (L.axis i) (L.time i) j))
          (outFrame r d ct k (u i)) z ∧
        Plain r.env (Dither.duration r.s d.add k) z (outFrame r d ct (k + 1) (v i))

lemma body (L : Layout) : Build Run.gates (Body L) := by
  refine ((bursts L).thread (Build.each (fun _ => Dither.build L))).post ?_
  rintro r u v ⟨f, rfl, ⟨b, good, burst⟩, delay⟩
  refine ⟨b, good, fun d hd i ct k => ?_⟩
  let pt j := outFrame r d ct k (f j i)
  exact ⟨pt 8,
    ⟨pt, rfl, rfl, fun j hj => burst (outer r d ct k) (i, ⟨j, hj⟩)⟩,
    delay i (outside r) (outerROM r d) ct d.add rfl hd.add k⟩

/-! ### Loop

Body + next junction makes one octet, just as body + next
junction made one pulse in the inner loop.
-/

def Loop (L : Layout) : Contract (Run L) L.Lane L.Lane :=
  fun r x y =>
    ∃ b : Beacon, b.Good r.env ∧
      ∀ d : Demand, d.Valid r.s →
      ∀ i : L.Lane, ∃ start,
        Plain r.env (4 * r.s.b) (outFrame r d 0 0 (x i)) start ∧
        Series (total d i) (Octet r.env b d (L.axis i) (L.time i))
          start (outFrame r d 0 (total d i) (y i))

lemma loop (L : Layout) : Build Run.gates (Loop L) := by
  refine (Build.loop (fun i => Counter.build (some i)) (body L)).post ?_
  rintro r x y ⟨u, v, junction, b, good, runBody⟩
  refine ⟨b, good, fun d hd i => ?_⟩
  let n := total d i
  -- Before and after each junction. It is the 'after' states that
  -- will delimit the octets.
  let pre k := outFrame r d (before r.s.M k) k (pair (x i) (v i) (again k))
  let post k := outFrame r d (after r.s.M n k) k (pair (u i) (y i) (leave n k))
  have count (k : ℕ) (hk : k ≤ n) : Plain r.env (4 * r.s.b) (pre k) (post k) :=
    junction i (outside r) n _ (outerROM_ready r d hd i) (Dither.val r.s d.add k) k hk
  refine ⟨post 0, count 0 (Nat.zero_le _), post, rfl, ?_, ?_⟩
  · unfold post
    rw [Counter.after_last, Counter.leave_last]
    rfl
  intro k hk
  unfold post
  rw [Counter.after_more _ hk, Counter.leave_more hk]
  obtain ⟨z, bursts, delay⟩ := runBody d hd i (before r.s.M (k + 1)) k
  exact ⟨z, bursts, (delay.trans (count (k + 1) hk)).length (Dither.fits ..)⟩

/-! ## Completion of mixed blocks

After loop, reset accumulator. Include pads at both ends:
initial pad + initial junction takes two beats;
reset + final pad takes two beats.
-/

/-- Machine for shared-burst mixed blocks. -/
theorem build (L : Layout) : Build Run.gates (Goal L) := by
  refine (Build.each (fun _ => Pad.build L .left 5 2)).seq ?_
  refine (loop L).seq ?_
  refine (Build.each Dither.reset).seq ?_
  refine (Build.each (fun _ => Pad.build L .left 6 2)).post ?_
  rintro r w y finish v reset u ⟨b, good, run⟩ x start
  refine ⟨b, good, fun d hd => ⟨outer r d 0 0, scale r, gap r, inner r 0, fun i => ?_⟩⟩
  have resetPath : Plain r.env (2 * r.s.b)
      (outFrame r d 0 (total d i) (v i)) (outFrame r d 0 0 (w i)) := by
    unfold outFrame outer
    rw [Dither.val_zero]
    exact reset i (outside r) (outerROM r d) d.add (total d i) rfl
  have p := start i (outside r) (outer r d 0 0)
  have q := finish i (outside r) (outer r d 0 0)
  obtain ⟨_, initial, octets⟩ := run d hd i
  refine ⟨_, _, (p.trans initial).length ?_, octets, (resetPath.trans q).length ?_⟩ <;>
    dsimp only [Run.env, Setting.beat] <;> omega

end Mixed

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force

namespace Machine.Planar

/-! ## Allowability

Each shear `step` at dyadic time is allowable. For `xq` we need a
word for the mixed position/momentum shear; all others are single kicks.
-/

lemma smul_pos (a : ℝ) (i : Fin 2) (d : ℝ) :
    a • pos i d = pos i (a * d) := by
  unfold pos
  rw [Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul]

lemma smul_mom (a : ℝ) (i : Fin 2) (d : ℝ) :
    a • mom i d = mom i (a * d) := by
  unfold mom
  rw [Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul]

lemma smul_eQ (a : ℝ) (i : Fin 2) : a • eQ i = pos i a := by
  change a • pos i 1 = _
  rw [smul_pos, mul_one]

lemma smul_eP (a : ℝ) (i : Fin 2) : a • eP i = mom i a := by
  change a • mom i 1 = _
  rw [smul_mom, mul_one]

lemma one_kick {g : Shear} {t : ℝ} (ht : IsDyad t)
    (k : Gen 2) (h : ∀ z, k.X z = g.X z) :
    Allowable (g.step t) := by
  refine ⟨[(k, t)], Word.dyadic_nil.cons ht, ?_⟩
  funext z
  change z + t • k.X z = z + t • g.X z
  rw [h]

lemma allowed (g : Shear) {t : ℝ} (ht : IsDyad t) :
    Allowable (g.step t) := by
  cases g with
  | x => exact one_kick ht (.q 0) (fun _ => rfl)
  | p => exact one_kick ht (.p 0) (fun _ => rfl)
  | xx => exact one_kick ht (.qs 0) (fun _ => congrArg Neg.neg (smul_eP ..))
  | pp => exact one_kick ht (.ps 0) (fun _ => smul_eQ ..)
  | xxx => exact one_kick ht (.qc 0) (fun _ => congrArg Neg.neg (smul_eP ..))
  | xy =>
    refine one_kick ht (.mix 0 1) (fun z => ?_)
    simp only [Gen.X, Shear.X, smul_eP, neg_add_rev, sub_eq_add_neg]
  | xq =>
    refine ⟨Word.mixQP 0 1 t, Word.dyadic_mixQP _ _ ht, ?_⟩
    funext z
    rw [Word.act_mixQP (by decide : (0 : Fin 2) ≠ 1),
      Shear.step, Shear.X, smul_sub, smul_pos, smul_mom,
      pos, mom, Prod.mk_sub_mk, sub_zero, zero_sub, sub_eq_add_neg]
    rfl

/-! ## Calibration

Requirements on gains, depth and stacks for executing a shear.
-/

variable {L : Layout} {r : Run L}

def Cal (r : Run L) (k : Gain) (d : ℕ) (s t : Stack) : Shear → Prop
  | .x   => r.up k = 1
  | .p   => r.ux k = 1
  | .xx | .pp => r.ux k = r.up k
  | .xxx => r.ux k ^ 2 = r.up k
  | .xy  => s.val = 0 ∧ r.ux k = r.uq d ∧ r.uy d = r.up k
  | .xq  => t.val = 0 ∧ r.ux k = r.uy d ∧ r.uq d = r.up k

lemma diag_pos (a : Plane) (i : Fin 2) (v : ℝ) :
    a * pos i v = pos i (a.1 i * v) :=
  Prod.ext (Pi.single_mul_right _).symm (mul_zero _)

lemma diag_mom (a : Plane) (i : Fin 2) (v : ℝ) :
    a * mom i v = mom i (a.2 i * v) :=
  Prod.ext (mul_zero _) (Pi.single_mul_right _).symm

lemma calibrated_X {k : Gain} {d : ℕ} {s t : Stack} {g : Shear}
    (h : Cal r k d s t g) (z : Plane) :
    g.X ((r.tape k d s t).put z) = (r.tape k d s t).diag * g.X z := by
  rw [r.put]
  cases g <;> simp only [Cal] at h <;>
    simp only [Run.tape, Shear.X, mul_neg, mul_sub, diag_pos, diag_mom,
      vec_x, vec_y, vec_p, vec_q, Run.Y, Run.Qval, mul_pow, h, zero_add, mul_one]

lemma calibrated_step {k : Gain} {d : ℕ} {s t : Stack} {g : Shear}
    (h : Cal r k d s t g) (u : ℝ) (z : Plane) :
    g.step u ((r.tape k d s t).put z) = (r.tape k d s t).put (g.step u z) := by
  rw [Shear.step, Shear.step, calibrated_X h]
  rw [Frame.put, Frame.put, mul_add, mul_smul_comm, add_assoc]

/-- One gate for the exact shear in slots, provided we arrange to
be at a calibration with good bounds. -/
lemma shear (L : Layout) (g : Shear) {u : ℝ} (hu : IsDyad u) :
    Build Run.gates (fun (r : Run L) x y =>
      ∀ {k d s t}, r.Good k → d ≤ r.depth 4 → Cal r k d s t g →
        Hop r.env r.env.mask (g.step u)
          (r.atSlot (x ()) k d s t) (r.atSlot (y ()) k d s t)) := by
  refine (Build.single _ ((tapeBox L).legal (allowed g hu))).post ?_
  intro r x y hg k d s t hk hd h
  exact place_hop hg (hk.maps hd s t) (calibrated_step h u)

/-! ## Building planar blocks -/

/-- Planar blocks should work for any four bands. -/
def Task (L : Layout) (g : Shear) (u : ℝ) : Contract (Run L) Unit Unit :=
  fun r x y => ∀ A B C D : Band r,
    PlanarBlock r.env g u (home A B C D (x ())) (home A B C D (y ()))

/-- Scene to use at home. -/
def start (B C D : Band r) : Scene r where
  cut := ⟨0, 0, B.right (C.right (D.right 0))⟩
  gain := 0
  P := fun _ => True
  zone := (r.goodZero false).zone _

variable {g : Shear} {u : ℝ}

/-- If calibrated with left stack empty, can do it at home. -/
lemma left (hu : IsDyad u) (cal : ∀ (r : Run L) t, Cal r 0 0 0 t g) :
    Build Run.gates (Task L g u) := by
  refine (Pad.build L .left 3 1).seq ?_
  refine (shear L g hu).seq ?_
  refine (Pad.build L .left 3 0).post ?_
  intro r _ _ close _ step _ pad A B C D
  have h := step (r.goodZero false) (Nat.zero_le _) (cal r (stack A B C D))
  refine ⟨_, _, _, _, ?_, pad (start B C D) A, h, close (start B C D) A⟩
  dsimp only [Run.env, Setting.beat]
  omega

/-- Gain after changing at rate `i` for one band. -/
def gain (r : Run L) (i : ℤ) : Gain := ⟨false, i * r.s.b⟩

lemma good (r : Run L) {i : ℤ} (h : -L.H ≤ i ∧ i ≤ L.H) : r.Good (gain r i) := by
  change -(L.H * r.s.b) ≤ i * r.s.b ∧ i * r.s.b ≤ L.H * r.s.b
  have hb : 0 ≤ (r.s.b : ℤ) := Int.natCast_nonneg _
  rw [← neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hb, mul_le_mul_of_nonneg_right h.2 hb⟩

def far (A B C D : Band r) := D.left (C.left (B.left (A.left 0)))

/-- Going across to right end, changing gain during first band. -/
def Across (L : Layout) (i : ℤ) (dir : Dir) : Contract (Run L) Unit Unit :=
  fun r x y =>
    ∀ A B C D : Band r, r.Good (gain r i) →
      Travel dir r.env r.env.mask (fun _ => True) (4 * r.s.b)
        (home A B C D (x ()))
        (r.atSlot (y ()) (gain r i) (r.depth 4) (far A B C D) 0)

lemma across (L : Layout) (i : ℤ) : BiBuild Run.gates (Across L i) := by
  have cp := Traverse.constant L 0
  refine ((Traverse.constant L i).link (cp.link (cp.link cp))).post ?_
  rintro dir r x y ⟨_, a, _, b, _, c, d⟩ A B C D hg
  have e : (⟨false, 0⟩ : Gain).bump (i * r.s.b) = gain r i :=
    congrArg (Gain.mk false) (zero_add _)
  have f : (gain r i).bump (0 * r.s.b) = gain r i := by rw [zero_mul, Gain.bump_zero]
  have p := a (start B C D).cut A (r.goodZero false) hg e
  have q := b ⟨1, A.left 0, C.right (D.right 0)⟩ B hg hg f
  have t := c ⟨2, B.left (A.left 0), D.right 0⟩ C hg hg f
  have v := d ⟨3, C.left (B.left (A.left 0)), 0⟩ D hg hg f
  exact (p.link (q.link (t.link v))).resize (by omega)

/-- Execute at the right end with changed gain. -/
lemma right (hu : IsDyad u) (i : ℤ) (h : -L.H ≤ i ∧ i ≤ L.H)
    (cal : ∀ (r : Run L) s, Cal r (gain r i) (r.depth 4) s 0 g) :
    Build Run.gates (Task L g u) := by
  refine (Pad.build L .left 3 1).seq ?_
  refine (across L i).1.seq ?_
  refine (shear L g hu).seq ?_
  refine (across L i).2.post ?_
  intro r _ _ back _ step _ go _ pad A B C D
  have hg := good r h
  have p := (pad (start B C D) A).trans (go A B C D hg).fwd
  refine ⟨_, _, _, _, ?_, p, step hg le_rfl (cal r (far A B C D)), (back A B C D hg).rev⟩
  dsimp only [Run.env, Setting.beat]
  omega

/-! ### Choosing calibrations -/

section

variable (r)

lemma ux_gain (i : ℤ) : r.ux (gain r i) = pow2 (-r.T + i * r.s.b) := one_mul _
lemma up_gain (i : ℤ) : r.up (gain r i) = pow2 (-r.T - i * r.s.b) := one_mul _

lemma cal_x : r.up (gain r (-L.H)) = 1 := by
  rw [up_gain, Run.T, neg_mul, sub_self, pow2.zero]

lemma cal_p : r.ux (gain r L.H) = 1 := by
  rw [ux_gain, Run.T, neg_add_cancel, pow2.zero]

/-- The cubic: position unit squared is momentum unit. -/
lemma cal_xxx :
    r.ux (gain r (16 * L.h)) ^ 2 = r.up (gain r (16 * L.h)) := by
  rw [ux_gain, up_gain, pow2.sq, Run.T, Layout.H, mul_assoc 16, mul_assoc 48]
  exact congrArg pow2 (by omega)

/-- For xq we want empty right stack and x unit contracted to match y unit. -/
lemma cal_xq (s : Stack) : Cal r (gain r (-(4 * L.β))) (r.depth 4) s 0 .xq := by
  have e : -(4 * L.β) * r.s.b = -(L.β * r.depth 4) := by
    rw [Run.depth, Int.natCast_mul, neg_mul, mul_assoc, mul_comm 4, mul_assoc]
    rfl
  refine ⟨rfl, ?_, ?_⟩
  · rw [ux_gain, e]
    rfl
  · rw [up_gain, e, sub_neg_eq_add]
    rfl

end

lemma build (L : Layout) (g : Shear) (hu : IsDyad u) :
    Build Run.gates (Task L g u) := by
  have h : -L.H ≤ L.H := by have := L.H_pos; omega
  cases g with
  | x => exact right hu (-L.H) ⟨le_rfl, h⟩ (fun r _ => cal_x r)
  | p => exact right hu L.H ⟨h, le_rfl⟩ (fun r _ => cal_p r)
  | xx | pp =>
    exact left hu fun r _ => r.ux_zero.trans r.up_zero.symm
  | xy =>
    exact left hu fun r _ =>
      ⟨rfl, r.ux_zero.trans r.uq_zero.symm, r.uy_zero.trans r.up_zero.symm⟩
  | xxx =>
    refine right hu (16 * L.h) ?_ (fun r _ => cal_xxx r)
    unfold Layout.H
    have := L.h_large
    omega
  | xq =>
    refine right hu (-(4 * L.β)) ?_ cal_xq
    have := L.H_room
    have := L.one_le_β
    omega

end Machine.Planar

namespace Machine

/-! ## Assembly

We built mixed blocks on all lanes (the burst caller set included
all lanes). Also build planar blocks on all lanes. Now just use the
appropriate machine's ports for each lane. The lemma `Ends.assemble`
takes care of sequencing and ends.
-/

def planar : Cmd → Shear
  | .planar g => g
  | _ => .x

variable (L : Layout)

def pick (i : L.Lane) : L.Lane ⊕ L.Lane :=
  match (L.script.get i).1 with
  | .mixed _ => .inl i
  | .planar _ => .inr i

lemma pick_injective : Function.Injective (pick L) := by
  apply Function.LeftInverse.injective (g := Sum.elim id id)
  intro i
  unfold pick
  cases (L.script.get i).1 <;> rfl

lemma dyad (i : L.Lane) : IsDyad (L.time i) :=
  L.valid _ _ (L.script.get_mem i)

lemma middle : Build Run.gates (Middle L) := by
  have pl := Build.each fun i =>
    Planar.build L (planar (L.script.get i).1) (dyad L i)
  refine ((Mixed.build L).both pl).select _ (pick_injective L) ?_
  rintro r x y ⟨⟨b, good, mixed⟩, plain⟩
  refine ⟨b, good, fun d hd => ?_⟩
  obtain ⟨A, B, C, D, hm⟩ := mixed d hd
  refine ⟨stack A B C D, fun i => ?_⟩
  have m := hm i
  have p := plain i A B C D
  unfold Layout.axis at m
  rw [Block, Function.comp_apply, Function.comp_apply]
  unfold pick
  generalize (L.script.get i).1 = cmd at m p
  cases cmd with
  | planar => exact p
  | mixed => exact m

end Machine

/-- There is a finite forcing program realizing the prescribed score. -/
public theorem scoreSpec : ScoreSpec :=
  Machine.Ends.assemble Machine.middle

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force
