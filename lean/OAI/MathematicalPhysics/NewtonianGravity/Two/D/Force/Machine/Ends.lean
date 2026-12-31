module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine.Tape
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

open Set Function

/-- Contract required of the still-to-be-constructed machine
for performing all the commands. We give ports for each command
rather than requesting one long execution, to also handle the empty
script (can't get from input to output slot in zero time!). -/
@[expose] public def Middle (L : Layout) : Contract (Run L) L.Lane L.Lane :=
  fun r x y =>
    ∃ b : Beacon, b.Good r.env ∧
      ∀ d : Demand, d.Valid r.s →
      ∃ t : Stack, ∀ i : L.Lane, Block r.env b d (L.script.get i)
        (r.atSlot (x i) 0 0 0 t) (r.atSlot (y i) 0 0 0 t)

namespace Ends

/-! ## Gate plan -/

def base : Dir → ℝ
  | .fwd => 100
  | .rev => 102

def mask (dir : Dir) : Set Plane := endMask (base dir)

def full : Range := .radius 300 (by est)

def rootBox (dir : Dir) : Box :=
  ⟨.interval (base dir - 1 / 4) (base dir + 100 + 1 / 4) (by est), full, full, full⟩

/-- Gate used to seal at the root. This stays out of
the reserved holes in the program. -/
def boundary (dir : Dir) : Gate := ⟨(rootBox dir).dom, id⟩

lemma legal (dir : Dir) : Legal (boundary dir) := (rootBox dir).legal Allowable.id

private lemma ball_x {z : Plane} {x : ℝ}
    (h : z ∈ Metric.closedBall (pos 0 x) (1 / 2)) :
    |z.1 0 - x| ≤ 1 / 2 :=
  (abs_xCoord_sub_le z (pos 0 x)).trans ((dist_eq_norm z (pos 0 x)) ▸ Metric.mem_closedBall.mp h)

lemma send : Disjoint (boundary .fwd).dom sendHole := by
  rw [disjoint_left]
  intro z hz h
  have : z.1 0 ≤ 100 + 100 + 1 / 4 := hz.1.2
  est [this, ball_x h]

lemma recv : Disjoint (boundary .rev).target recvHole := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  change z ∈ recvHole at h
  have : 102 - 1 / 4 ≤ z.1 0 := hz.1.1
  est [this, ball_x h]

/-- This installed gate is supplied by `seal`. -/
def Ready (dir : Dir) (gates : Set Gate) (x : Plane) : Prop :=
  match dir with
  | .fwd => place (boundary .fwd) 0 x ∈ gates
  | .rev => place (boundary .rev) x 0 ∈ gates

lemma start {dir : Dir} {E : Env} {x : Plane} {u : Frame}
    (h : Ready dir E.gates x) (hu : u.Valid E.σ)
    (hm : MapsTo u.put (mask dir) (rootBox dir).dom) :
    Travel dir E (mask dir) (fun _ => True) 1 u (u.shift x) := by
  suffices Travel dir E (mask dir) (fun _ => True) 1 (u.shift 0) (u.shift x) by
    rwa [Frame.shift_zero] at this
  cases dir <;>
    exact (place_hop (f := id) h hm (fun _ => rfl)).wire (hu.shift _) (hu.shift _) trivial trivial

/-!
Three internal edges:
1. entering squeeze;
2. loop squeeze (same map, different restriction on x);
3. leaving loop by shifting q back by one.
-/

inductive Edge
  | enter
  | loop
  | leave

instance : Fintype Edge where
  elems := ⟨[Edge.enter, .loop, .leave], by simp⟩
  complete a := by cases a <;> simp

open Edge

def src : Edge → Unit ⊕ Unit
  | enter => .inl ()
  | loop | leave => .inr ()

def dst : Edge → Unit ⊕ Unit
  | enter | loop => .inr ()
  | leave => .inl ()

variable (L : Layout)

def step : ℤ := 3 * L.h

def outer : Range := .interval 99 300 (by est)
def inner : Range := .radius 1 zero_le_one

def squeeze (X : Range) : Arc :=
  let f := (Factor.pow (step L)).inv
  Box.affine ⟨X, full, full, small⟩ f f 0 DyadPoint.zero

def exitArc : Arc :=
  Box.affine ⟨full, full, full, .interval (1 / 2) 2 (by est)⟩
    .one .one (vec 0 0 0 (-1))
    (vec_dyad .zero .zero .zero IsDyad.one.neg)

def arc : Edge → Arc
  | enter => squeeze L outer
  | loop => squeeze L inner
  | leave => exitArc

private lemma conflict_q {z : Plane}
    (h : z ∈ (arc L loop).g.dom) (h' : z ∈ exitArc.g.dom) : False := by
  have h₁ : |z.2 1| ≤ 1 / 8 := h.2.2.2
  have h₂ : 1 / 2 ≤ z.2 1 := h'.2.2.2.1
  est [h₁, h₂]

private lemma inputs : Separate src (fun e => (arc L e).g.dom) := by
  intro i j e z hz hz'
  cases i <;> cases j <;> cases e <;> try rfl
  · exact (conflict_q L hz hz').elim
  · exact (conflict_q L hz' hz).elim

private lemma conflict_x {z : Plane}
    (h : z ∈ (arc L enter).g.target) (h' : z ∈ (arc L loop).g.target) : False := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨u, hu, he⟩ := h'
  obtain rfl : u = w := (arc L loop).undo.injective he
  have ha : 99 ≤ u.1 0 := hw.1.1
  have hb : |u.1 0| ≤ 1 := hu.1
  est [ha, hb]

private lemma outputs : Separate dst (fun e => (arc L e).g.target) := by
  intro i j e z hz hz'
  cases i <;> cases j <;> cases e <;> try rfl
  · exact (conflict_x L hz hz').elim
  · exact (conflict_x L hz' hz).elim

/-! ## Squeeze parameters

Through the `count` squeezes, position units A go 1 → σ;
momentum units P go σ² → σ, while the q center C is
proportional to B going σ → 1.
-/

def count {L : Layout} (r : Run L) := 16 * r.s.b

def A (i : ℕ) := pow2 (-(step L * i))

variable {L} (r : Run L)

def B (i : ℕ) := pow2 (-r.T + step L * i)

def P (i : ℕ) := B r i * pow2 (-r.T)

def C (i : ℕ) (t : Stack) := B r i * (1 + t.val)

def mark (t : Stack) := r.env.σ * (1 + t.val)

/-- Local frame after `i` squeezes. -/
def fr (i : ℕ) (t : Stack) : Frame :=
  ⟨mom 1 (C r i t), ((fun _ => A L i), (fun _ => P r i))⟩

lemma count_pos : 0 < count r := Nat.mul_pos (by decide) r.b_pos

lemma steps_total : step L * count r = r.T := by
  rw [step, count, Run.T, Layout.H, Int.natCast_mul]
  ring

lemma step_large (L : Layout) : 10 ≤ step L := by unfold step; have := L.h_large; omega

lemma step_nonneg (L : Layout) : 0 ≤ step L := by have := step_large L; omega

lemma A_pos (L : Layout) (i : ℕ) : 0 < A L i := pow2.pos _
lemma B_pos (i : ℕ) : 0 < B r i := pow2.pos _

lemma A_zero (L : Layout) : A L 0 = 1 := by rw [A, Int.natCast_zero, mul_zero, neg_zero, pow2.zero]
lemma B_zero : B r 0 = pow2 (-r.T) := by rw [B, Int.natCast_zero, mul_zero, add_zero]

lemma fr_zero (t : Stack) : fr r 0 t = rootFrame r.env.σ (mark r t) := by
  rw [fr, A_zero, C, P, B_zero, rootFrame, pow_two]
  rfl

lemma A_end : A L (count r) = pow2 (-r.T) := by rw [A, steps_total]
lemma B_end : B r (count r) = 1 := by rw [B, steps_total, neg_add_cancel, pow2.zero]

lemma A_succ (L : Layout) (i : ℕ) : A L (i + 1) = pow2 (-step L) * A L i := by
  unfold A
  rw [pow2.mul, Int.natCast_add, Int.natCast_one, mul_add, mul_one]
  exact congrArg pow2 (by omega)

lemma B_succ (i : ℕ) : B r (i + 1) = pow2 (step L) * B r i := by
  unfold B
  rw [pow2.mul, Int.natCast_add, Int.natCast_one, mul_add, mul_one]
  exact congrArg pow2 (by omega)

lemma A_le (L : Layout) (i : ℕ) : A L i ≤ 1 :=
  pow2.le_one (neg_nonpos.mpr (mul_nonneg (step_nonneg _) (Int.natCast_nonneg _)))

private lemma small_step (L : Layout) : pow2 (-step L) ≤ 1 / 1024 :=
  (pow2.mono (neg_le_neg (step_large L))).trans (by norm_num [pow2])

lemma A_small (L : Layout) {i : ℕ} (hi : 0 < i) : A L i ≤ 1 / 1024 := by
  have h : 1 ≤ (i : ℤ) := by omega
  exact (pow2.mono (neg_le_neg (le_mul_of_one_le_right (step_nonneg _) h))).trans (small_step L)

lemma B_mono : Monotone (B r) := by
  intro i j h
  exact pow2.mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (step_nonneg _)))

lemma mark_bound (t : Stack) : |mark r t| ≤ 2 * r.env.σ := by
  have : 0 < r.env.σ := pow2.pos _
  unfold mark
  est [this, t.bound]

variable {r} {i : ℕ}

lemma B_le (hi : i ≤ count r) : B r i ≤ 1 := (B_mono r hi).trans_eq (B_end r)

lemma B_small (hi : i < count r) : B r i ≤ 1 / 1024 := by
  have h : step L * ((i : ℤ) + 1) ≤ r.T :=
    (mul_le_mul_of_nonneg_left (by omega) (step_nonneg L)).trans_eq (steps_total r)
  rw [mul_add, mul_one] at h
  exact le_trans (pow2.mono (by omega)) (small_step L)

lemma P_pos (r : Run L) (i : ℕ) : 0 < P r i := mul_pos (B_pos ..) (pow2.pos _)

lemma P_le (hi : i ≤ count r) : P r i ≤ 1 :=
  (mul_le_of_le_one_left (pow2.pos _).le (B_le hi)).trans (r.sigma_le.trans r.tiny_le)

lemma valid (hi : i ≤ count r) (t : Stack) : (fr r i t).Valid r.env.σ := by
  constructor
  · exact plane_norm_le_iff.mpr
      ⟨fun _ => (abs_of_pos (A_pos ..)).le.trans (A_le ..),
       fun _ => (abs_of_pos (P_pos ..)).le.trans (P_le hi)⟩
  · intro j
    change A L i * P r i = pow2 (-r.T) ^ 2
    rw [A, P, B, pow2.mul, pow2.mul, pow2.sq]
    exact congrArg pow2 (by omega)

/-! ## Local action and availability -/

variable (r)

lemma put (i : ℕ) (t : Stack) (z : Plane) :
    (fr r i t).put z =
      vec (A L i * z.1 0) (A L i * z.1 1)
        (P r i * z.2 0) (B r i * (1 + r.Qval 0 t (z.2 1))) := by
  refine vec_ext (zero_add _) (zero_add _) (zero_add _) ?_
  change C r i t + P r i * z.2 1 = B r i * _
  rw [Run.Qval, r.uq_zero, ← add_assoc, mul_add, ← mul_assoc]
  rfl

private lemma mul_step (x y z : ℝ) : 0 + x * (y * z) = x * y * z := by
  rw [zero_add, mul_assoc]

private lemma squeeze_put (X : Range) (i : ℕ) (t : Stack) (z : Plane) :
    (squeeze L X).g.go ((fr r i t).put z) = (fr r (i + 1) t).put z := by
  have ps : P r (i + 1) = pow2 (step L) * P r i := by rw [P, P, B_succ, mul_assoc]
  rw [put, put, A_succ, ps, B_succ]
  apply vec_ext <;> exact mul_step _ _ _

private lemma one_id (x : ℝ) : 0 + 1 * x = x := by rw [zero_add, one_mul]

private lemma exit_put (t : Stack) (z : Plane) :
    exitArc.g.go ((fr r (count r) t).put z) = (r.tape 0 0 0 t).put z := by
  rw [put, A_end, P, B_end, one_mul, one_mul, r.put, r.ux_zero, r.up_zero,
    Run.Y, r.uy_zero, show (0 : Stack).val = 0 from rfl, zero_add]
  refine vec_ext (one_id _) (one_id _) (one_id _) ?_
  change -(1 : ℝ) + 1 * (1 + _) = _
  rw [one_mul, neg_add_cancel_left]
  rfl

private lemma mul_bound {a x : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hx : |x| ≤ 300) :
    |a * x| ≤ 300 := by est [ha, ha', hx]

variable {r} {dir : Dir} {z : Plane}

private lemma pos_bound (L : Layout) (hz : z ∈ mask dir) (i : ℕ) (j : Fin 2) :
    |A L i * z.1 j| ≤ 300 :=
  mul_bound (A_pos ..) (A_le ..) ((abs_pos_le ..).trans hz.1)

private lemma p_bound (hz : z ∈ mask dir) (hi : i ≤ count r) :
    |P r i * z.2 0| ≤ 300 :=
  mul_bound (P_pos ..) (P_le hi) ((abs_mom_le ..).trans hz.1)

private lemma q_end (r : Run L) (hz : z ∈ mask dir) (t : Stack) :
    1 + r.Qval 0 t (z.2 1) ∈ Icc (1 / 2) 2 := by
  have h := r.Q_le (z := z) (hz.1.trans L.large) (Nat.zero_le _) t
  constructor <;> est [h]

private lemma q_small (hz : z ∈ mask dir) (hi : i < count r) (t : Stack) :
    |B r i * (1 + r.Qval 0 t (z.2 1))| ≤ 1 / 8 := by
  obtain ⟨h₁, h₂⟩ := q_end r hz t
  est [h₁, h₂, B_small hi, B_pos r i]

private lemma first_x (L : Layout) (hz : z ∈ mask dir) :
    A L 0 * z.1 0 ∈ (rootBox dir).x.dom := by
  rw [A_zero, one_mul]
  exact hz.2

private lemma outer_x (L : Layout) (hz : z ∈ mask dir) :
    A L 0 * z.1 0 ∈ outer.dom := by
  obtain ⟨lo, hi⟩ := first_x L hz
  exact ⟨le_trans (by cases dir <;> norm_num [base]) lo,
    hi.trans (by cases dir <;> norm_num [base])⟩

private lemma inner_x (L : Layout) (hz : z ∈ mask dir) (hi : 0 < i) :
    A L i * z.1 0 ∈ inner.dom := by
  change |A L i * z.1 0| ≤ 1
  est [(abs_pos_le z 0).trans hz.1, A_small L hi, A_pos L i]

private lemma root_dom (r : Run L) (t : Stack) :
    MapsTo (fr r 0 t).put (mask dir) (rootBox dir).dom := by
  intro z hz
  rw [put]
  exact ⟨first_x L hz, pos_bound L hz 0 1, p_bound hz (count_pos r).le,
    (q_small hz (count_pos r) t).trans (by est)⟩

private lemma enter_dom (r : Run L) (t : Stack) :
    MapsTo (fr r 0 t).put (mask dir) (arc L enter).g.dom := by
  intro z hz
  rw [put]
  exact ⟨outer_x L hz, pos_bound L hz 0 1, p_bound hz (count_pos r).le,
    q_small hz (count_pos r) t⟩

private lemma loop_dom (hi : 0 < i) (hi' : i < count r) (t : Stack) :
    MapsTo (fr r i t).put (mask dir) (arc L loop).g.dom := by
  intro z hz
  rw [put]
  exact ⟨inner_x L hz hi, pos_bound L hz i 1, p_bound hz hi'.le,
    q_small hz hi' t⟩

private lemma exit_dom (r : Run L) (t : Stack) :
    MapsTo (fr r (count r) t).put (mask dir) exitArc.g.dom := by
  intro z hz
  rw [put, B_end, one_mul]
  exact ⟨pos_bound L hz _ 0, pos_bound L hz _ 1, p_bound hz le_rfl, q_end r hz t⟩

/-! ## Opening/closing -/

/-- Travel from the root frame to a tape frame (or back), including
the designated gate at the root. -/
def task (L : Layout) (dir : Dir) : Contract (Run L) Unit Unit :=
  fun r x y => Ready dir r.gates (x ()) → ∀ t : Stack,
    Travel dir r.env (mask dir) (fun _ => True) (2 * r.s.beat)
      (rootFrame r.env.σ (mark r t))
      (r.atSlot (y ()) 0 0 0 t)

theorem build (L : Layout) : BiBuild Run.gates (task L) := by
  refine BiBuild.of_arcs src dst (arc L) (inputs L) (outputs L) ?_
  intro dir r x y z has ready t
  have h₀ := count_pos r
  have run (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ count r) :
      Travel dir r.env (mask dir) (fun _ => True) i
        ((fr r 0 t).shift (x ())) ((fr r i t).shift (z ())) := by
    induction i, hi using Nat.le_induction with
    | base =>
      exact (has enter).travel (enter_dom r t) (squeeze_put r outer 0 t)
        (valid h₀.le t) (valid hi' t) trivial trivial
    | succ i hi ih =>
      have hi₁ := Nat.le_of_succ_le hi'
      exact (ih hi₁).link ((has loop).travel (loop_dom hi hi' t)
        (squeeze_put r inner i t)
        (valid hi₁ t) (valid hi' t) trivial trivial)
  rw [← fr_zero]
  have begin := start (E := r.env) ready (valid h₀.le t) (root_dom r t)
  refine ((begin.link (run _ h₀ le_rfl)).link (m := 1) ?_).resize ?_
  · exact (has leave).travel (exit_dom r t) (exit_put r t)
      (valid le_rfl t) ((r.goodZero false).tape_valid (Nat.zero_le _) ..) trivial trivial
  · rw [count, Setting.beat]
    omega

/-! ## Reduction -/

private lemma threadOne {W O : Type} {g : W → Set Gate} {n : ℕ}
    {C : Contract W (Fin n) (Fin n)} {T : Contract W Unit O}
    (hc : Build g C) (ht : Build g T) :
    Build g (fun w x y => ∃ f : ℕ → Unit → Plane, f 0 = x ∧
      C w (fun i => f i.val ()) (fun i => f (i.val + 1) ()) ∧ T w (f n) y) := by
  let p (i : Fin n) := ((), i)
  have ip : Injective p := fun _ _ e => (Prod.mk.inj e).2
  have hc' : Build g (fun w x y => C w (x ∘ p) (y ∘ p)) :=
    hc.ports p p ip ip (fun _ _ _ h => h)
  exact hc'.thread ht

/-- Add the ends to the middle machine. -/
private lemma attach (hm : Build Run.gates (Middle L)) :
    Build Run.gates (fun (r : Run L) x y =>
      Ready .fwd r.gates (x ()) → Ready .rev r.gates (y ()) →
        ∃ b : Beacon, b.Good r.env ∧
          ∀ d : Demand, d.Valid r.s → Performance r.env b d L.script) := by
  have h := build L
  refine h.1.seq ?_
  refine (threadOne hm h.2).post ?_
  rintro r u y ⟨f, rfl, body, close⟩ x start hf hr
  obtain ⟨b, good, works⟩ := body
  refine ⟨b, good, fun d valid => ?_⟩
  obtain ⟨t, commands⟩ := works d valid
  have blocks := Blocks.of_points L.script (fun i => r.atSlot (f i ()) 0 0 0 t) commands
  exact ⟨mark r t, _, _, mark_bound r t, (start hf t).fwd, blocks, (close hr t).rev⟩

private lemma env_eq (r : Run L) (p : Program)
    (hg : p.gates = r.gates) (he : p.exp = L.H.toNat) (hr : p.radius = L.R) :
    p.env r.s = r.env := by
  have hs : p.sigma r.s = pow2 (-r.T) := by
    rw [Program.sigma, he, ← pow2.nat, pow2.neg, Int.natCast_mul,
      Int.toNat_of_nonneg L.H_pos.le]
    rfl
  rw [Program.env, hg, hr, hs]
  rfl

/-- Reduction of the compiler theorem to the middle machine. -/
public theorem assemble (middle : ∀ L, Build Run.gates (Middle L)) : ScoreSpec := by
  intro l hl R hR
  let L : Layout := ⟨l, hl, R, hR⟩
  have body := attach (middle L)
  obtain ⟨p, x, y, pv, pe, pr, hf, hr, main⟩ := body.seal
    (legal .fwd) (legal .rev) send recv
    (show 0 < L.H.toNat by have := L.H_pos; omega) L.R_pos
  obtain ⟨w, hw⟩ := pow2.large L.R
  refine ⟨p, pv, pr, w + 1, fun s hs hb => ?_⟩
  let r : Run L :=
    ⟨p.gates, s, by omega, hs.lo, hw.trans (pow2.mono (by omega))⟩
  have E : p.env s = r.env := env_eq r p rfl pe pr
  rw [E]
  exact main r rfl hf hr

end Ends

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine
