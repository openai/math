module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys.Move

namespace OAI.MathematicalPhysics.NewtonianGravity

local infixr:70 " ⇢ " => OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Graph.seq

noncomputable section

namespace Three.CB.Phys

variable {d k w : ℕ}

open Firmware
open Dig (len)

/-! ### Parameters and buffers -/

@[expose] public section

def gain (k : ℕ) := r k * 3

theorem aspect_pos_width (k : ℕ) (hw : 0 < w) :
    aspect k w = gain k * w := by
  rw [aspect, Dig.len_eq hw, gain, Nat.mul_assoc]

def coeff (k : ℕ) := gain k + 6

theorem two_le_coeff (k : ℕ) : 2 ≤ coeff k :=
  (by decide : 2 ≤ 6).trans (Nat.le_add_left ..)

def fmt (A : Alphabet d) (k w : ℕ) : Format := ⟨w, coeff k * w, A.bands⟩

def cutoff (k : ℕ) := 2 * coeff k

structure Wide (k w : ℕ) : Prop where
  pos : 0 < w
  sq : w ^ 2 < 2 ^ w
  enough : 2 * (coeff k * w) ≤ w ^ 2

namespace Wide
private theorem sq_lt {n : ℕ} (h : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.pow_succ 2, add_sq]
    have H : 5 * n ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hn
    omega

theorem cutoff_ge (k : ℕ) : 5 ≤ cutoff k := by
  unfold cutoff coeff; omega

theorem of_ge (h : cutoff k ≤ w) : Wide k w := by
  have hw := (cutoff_ge k).trans h
  refine ⟨by omega, sq_lt hw, ?_⟩
  rw [← Nat.mul_assoc, Nat.pow_two]
  exact Nat.mul_le_mul_right _ h

variable (A : Alphabet d)

theorem gap (h : Wide k w) : aspect k w + 6 ≤ (fmt A k w).shift := by
  rw [aspect_pos_width k h.pos]
  change _ ≤ (gain k + 6) * w
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h.pos) _

theorem exp_le (h : Wide k w) : aspect k w ≤ (fmt A k w).shift :=
  (Nat.le_add_right ..).trans (h.gap A)

theorem mul_eps (h : Wide k w) :
    (2 : ℝ) ^ aspect k w * (fmt A k w).eps ≤ 1 / 16 := by
  rw [Format.eps, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos zero_lt_two _) (by norm_num), one_mul]
  have hh := pow_le_pow_right₀ (one_le_two (α := ℝ)) (h.gap A)
  rw [pow_add] at hh
  exact (mul_le_mul_of_nonneg_left (by norm_num : (16 : ℝ) ≤ 2 ^ 6)
    (pow_pos zero_lt_two _).le).trans hh

theorem eps_le (h : Wide k w) : (fmt A k w).eps ≤ 1 / 16 :=
  (le_mul_of_one_le_left ((fmt A k w).eps_pos.le)
    (one_le_pow₀ one_le_two)).trans (h.mul_eps A)

end Wide

def box (A : Alphabet d) : ℝ := A.bands + 200

theorem box_ge (A : Alphabet d) : 200 ≤ box A :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem box_one (A : Alphabet d) : 1 ≤ box A :=
  (by norm_num : (1 : ℝ) ≤ 200).trans (box_ge A)

def scene (A : Alphabet d) (z : Pairs d ℂ) (cue : ℕ) : Scene d :=
  ⟨cue, z, box A, box_one A⟩

theorem Wide.room {A : Alphabet d} (h : Wide k w)
    {z : Pairs d ℂ} (hz : ‖z‖ ≤ (fmt A k w).eps) (i) :
    Room (box A) k (len w) i z where
  bound := hz.trans ((fmt A k w).eps_le_one.trans (box_one A))
  q := (norm_le_pi_norm _ _).trans (hz.trans (h.eps_le A))
  p := (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans hz)
    (D_pos k (len w)).le).trans (h.mul_eps A)

end

variable {A : Alphabet d}

/-! ### Passing pulses through frames -/

private theorem commute_diag_shape (s : Shape d) (t : ℂ) (m : Fin d → ℤ)
    (h : ∀ x ∈ s.drivers, m x.pair = 0) :
    Commute (s.lift t) (diag m) := by
  unfold Commute SemiconjBy
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, diag,
    Shape.lift_conj (a := 1) _ _ t, one_pow, mul_one]
  intro x hx z
  change (diag m).f z x = _
  have he := h x hx
  cases x <;> rw [Axis.pair] at he <;> simp [he]

private theorem commute_frame_shape (S : Stack d k) (s : Shape d) (t : ℂ)
    (h : ∀ x ∈ s.drivers, S.Clear x.pair) :
    Commute (s.lift t) S.frame :=
  (s.lift_commute_translate t (fun x hx => S.clear_offset _ (h x hx))).mul_right
    (commute_diag_shape s t _ (fun x hx => by simp [Stack.depth, (h x hx).1]))

public theorem commute_frame_qtrans (S : Stack d k) (i : Fin d) (c : ℝ)
    (h : S.Clear i) :
    Commute (qtrans (Pi.single i c)) S.frame := by
  rw [qtrans_single]
  refine commute_frame_shape _ _ _ ?_
  simp [Shape.drivers, h]

private theorem commute_frame_turn (S : Stack d k) (i : Fin d) (h : S.Clear i) :
    Commute (Lift.linear (Sp.turn i)) S.frame := by
  rw [Sp.turn, Sp.rotate, map_mul, map_mul]
  refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_ <;>
    rw [Root.linear_sp] <;> apply commute_frame_shape <;>
    simp [Root.shape, Shape.drivers, h]

private theorem commute_frame_double (S : Stack d k) (i : Fin d) (h : S.Clear i) :
    Commute (Lift.linear (Sp.squeeze i twoU)) S.frame := by
  rw [← diag_single_one]
  refine (S.commute_diag _ (fun j => ?_)).symm
  by_cases e : j = i
  · subst j; exact .inr h
  · exact .inl (Pi.single_eq_of_ne e _)

/-- Magnify one axis (and in exchange shrink its mate). -/
private def focus : Axis d → Fin d → ℤ
  | .inl i => Pi.single i 1
  | .inr i => Pi.single i (-1)

private theorem focus_off (x : Axis d) (i) (ne : i ≠ x.pair) : focus x i = 0 := by
  cases x <;> exact Pi.single_eq_of_ne ne _

private theorem scale_focus (x : Axis d) (n : ℕ) (z : Pairs d ℂ) :
    (scale (focus x) n).f z x = 2 ^ n * z x := by
  cases x <;> simp [scale_f, slope, focus]

private theorem scale_move (f : Format) (i : Fin d) :
    scale (focus (.inl i)) (2 * f.shift) * qtrans (Pi.single i f.unit) =
    qtrans (Pi.single i 1) * scale (focus (.inl i)) (2 * f.shift) := by
  rw [scale, diag_mul_qtrans]
  refine congrArg (fun v => qtrans v * diag _) (funext fun j => ?_)
  by_cases h : j = i
  · subst j
    rw [focus, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, zpow_natCast,
      Pi.single_eq_same, Pi.single_eq_same, Format.unit, mul_inv_cancel₀]
    exact pow_ne_zero _ (NeZero.ne _)
  · simp [h]

/-- The mixed pulse uses aspect compensation. -/
private theorem mix_balanced [Space d] (i j : Fin d) (h : i ≠ j)
    (u : Fin w → Ink k) :
    Commute ((Shape.mix (.inr i) (.inr j)).lift 1)
      ((store i u).frame * scale (focus (.inl j)) (aspect k w)) := by
  rw [store_frame, place, scale, mul_assoc, ← diag_add]
  refine Commute.mul_right ?_ ?_
  · apply Shape.lift_commute_translate
    simp [Shape.drivers, h]
  · let n := aspect k w
    let m : Fin d → ℤ :=
      (fun a => -((Pi.single i n : Fin d → ℕ) a : ℤ)) + n • focus (.inl j)
    have hi (z) : (diag m).f z (.inr i) = 2 ^ n * z (.inr i) := by
      simp [m, focus, h]
    have hj (z) : (diag m).f z (.inr j) = (2 ^ n)⁻¹ * z (.inr j) := by
      simp [m, focus, Ne.symm h]
    simp only [diag, Lift.f_linear] at hi hj
    unfold Commute SemiconjBy
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, diag]
    have H := Shape.mix_conj hi hj h h 1
    rw [mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne _)), mul_one] at H
    exact H

private theorem focus_room (x : Axis d) (n : ℕ) (z : Pairs d ℂ)
    {B : ℝ} {N : ℕ} {i : Fin d}
    (ne : i ≠ x.pair)
    (h : Room B k N i z)
    (hz : 2 ^ n * ‖z x‖ ≤ B) :
    Room B k N i ((scale (focus x) n).f z) := by
  refine h.scale (focus_off x i ne) ?_
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h.bound)).mpr
  intro y
  by_cases e : y = x
  · subst y
    rwa [scale_focus, norm_mul, norm_pow, Complex.norm_ofNat]
  refine (scale_shrink ?_).trans ((norm_le_pi_norm z y).trans h.bound)
  by_cases p : y.pair = x.pair
  · rcases y with (j | j) <;> cases x <;>
      simp only [Axis.pair_inl, Axis.pair_inr] at p <;> subst j
    · exact (e rfl).elim
    · simp [slope, focus]
    · simp [slope, focus]
    · exact (e rfl).elim
  · have he := focus_off x y.pair p
    cases y <;> rw [Axis.pair] at he <;> simp [slope, he]

variable [Space d]

private def garage : Pulse d → Fin d
  | .turn i | .double i | .square i | .cubic i | .move i => spare i
  | .mix i _ => i

private def lever : Pulse d → Fin d → ℤ
  | .move i => focus (.inl i)
  | .mix i j => if i = j then 0 else focus (.inl j)
  | .turn _ | .double _ | .square _ | .cubic _ => 0

private theorem lever_garage (p : Pulse d) : lever p (garage p) = 0 := by
  cases p with
  | move i => exact focus_off (.inl i) _ (spare_ne i)
  | mix =>
    rw [lever]
    split
    · rfl
    · exact focus_off _ _ (by rwa [garage, Axis.pair])
  | _ => rfl

-- Pulses prescribed directly as stencils use a base unit, not a small
-- translation length depending on the width.
private def base : Format := ⟨0, 0, 0⟩

private theorem base_unit : base.unit = 1 := by simp [Format.unit, base]

private theorem link_pos (u : Fin w → Ink k) (p : Pulse d) (f : Format) :
    SemiconjBy
      ((store (garage p) u).frame *
        scale (lever p) (pulseCount f (aspect k w) p))
      (p.pos f) (p.pos base) := by
  have spare_clear (i : Fin d) : (store (spare i) u).Clear i :=
    Stack.clear_single _ _ _ (Ne.symm (spare_ne i))
  cases p with
  | turn i =>
    rw [lever, zero_scale, mul_one, garage]
    exact (commute_frame_turn _ i (spare_clear i)).symm
  | double i =>
    rw [lever, zero_scale, mul_one, garage]
    exact (commute_frame_double _ i (spare_clear i)).symm
  | square i | cubic i =>
    rw [lever, zero_scale, mul_one, garage, Pulse.pos, Pulse.pos]
    apply Commute.symm
    apply commute_frame_shape
    simpa [Shape.drivers] using spare_clear i
  | move i =>
    rw [lever, garage, pulseCount, Pulse.pos, Pulse.pos, base_unit,
      ← qtrans_single, ← qtrans_single]
    exact SemiconjBy.mul_left (commute_frame_qtrans _ i 1 (spare_clear i)).symm (scale_move f i)
  | mix i j =>
    rw [lever, garage, pulseCount, Pulse.pos, Pulse.pos]
    split
    · subst j
      rw [Shape.lift_mix_zero rfl]
      exact Commute.one_right _
    · rename_i h
      exact (mix_balanced i j h u).symm

private theorem link (u : Fin w → Ink k) (p : Pulse d) (f : Format) (rev : Bool) :
    SemiconjBy
      ((store (garage p) u).frame *
        scale (lever p) (pulseCount f (aspect k w) p))
      (p.act f rev) (p.act base rev) := by
  cases rev
  · exact link_pos ..
  · exact (link_pos u p f).inv_right

private theorem pulse_room (hw : Wide k w) (p : Pulse d) {z}
    (h : ‖z‖ ≤ (fmt A k w).eps)
    (hs : p.Small (fmt A k w) z) :
    Room (box A) k (len w) (garage p)
      ((scale (lever p) (pulseCount (fmt A k w) (aspect k w) p)).f z) := by
  cases p with
  | move i =>
    rw [lever, garage, pulseCount]
    refine focus_room _ _ _ (spare_ne i) (hw.room h _) ?_
    rw [Pulse.Small] at hs
    apply (mul_le_mul_of_nonneg_left hs (pow_pos zero_lt_two _).le).trans
    rw [Format.unit, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne _)), mul_one]
    exact (by norm_num : (100 : ℝ) ≤ 200).trans (box_ge A)
  | mix i j =>
    rw [lever, garage, pulseCount]
    split
    · rw [zero_scale]
      exact hw.room h _
    · rename_i he
      refine focus_room _ _ _ he (hw.room h _) ?_
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans h)
        (pow_pos zero_lt_two _).le).trans ((hw.mul_eps A).trans
          ((by norm_num : (1 : ℝ) / 16 ≤ 1).trans (box_one A)))
  | _ =>
    rw [lever, zero_scale]
    exact hw.room h _

/-! ### Button -/

public theorem exec_button {I O : Type} {g : Prog d k I O} {x y}
    {r : Scene d} {i} {u : Fin w → Ink k} {f f' : Lift d ℂ}
    (a : Stencil d k) (hp : g.Path x y [a]) (hb : a.button = true)
    (hf : Room r.B k (len w) i (f.f r.z)) (hf' : Room r.B k (len w) i (f'.f r.z))
    (litL : a.left.Lit r.cue (store i u))
    (litR : a.right.Lit r.cue (store i u))
    (peel : a.left.peel (store i u) = a.right.peel (store i u))
    (bandL : r.point ⟨store i u, f⟩ ∈ a.left.band)
    (bandR : r.point ⟨store i u, f'⟩ ∈ a.right.band)
    (he : (store i u).frame * f' = a.act * ((store i u).frame * f)) :
    Exec r g x ⟨store i u, f⟩ y ⟨store i u, f'⟩ 1 0 1 := by
  have e : a.button.toNat = 1 := by rw [hb]; rfl
  have h : Local r a ⟨store i u, f⟩ ⟨store i u, f'⟩ := by
    refine ⟨litL, litR, peel, ?_, ?_, r.store_bound _ _ _ hf, r.store_bound _ _ _ hf', bandL, bandR⟩
    · dsimp only [Stencil.virt]
      rw [mul_assoc, mul_assoc, ← he, inv_mul_cancel_left]
    · rw [hb]; intro h; cases h
  have k := Exec.singleton hp h (a.charge_false (a.weightless hb))
  rw [e] at k
  exact k

@[expose] public def free (a : Lift d ℂ) (ha : Kickable a) : Stencil d k where
  left := .blank
  right := .blank
  act := a
  button := true
  wt := 0
  balance := rfl
  kick := ha
  weightless _ := rfl
  aff := by nofun
  shape := .inl ⟨rfl, rfl⟩

private def simple (a : Lift d ℂ) (ha : Kickable a) (toggle : Bool) :
    Prog d k Bool Bool :=
  Graph.atom id (fun b => b ^^ toggle) (fun _ => free a ha)
    (fun _ _ ne e => (ne e).elim)
    (fun _ _ ne e => (ne (by cases toggle <;> simpa using e)).elim)

private def inspect (x : Axis d) (n : ℕ) : Stencil d k where
  left := .expose x n
  right := .expose x n
  act := 1
  button := true
  wt := 0
  balance := rfl
  kick := .one
  weightless _ := rfl
  aff := by nofun
  shape := by
    let z : Pairs d ℂ := fun _ => n
    have hz : RealVec z := fun _ => Complex.natCast_im _
    have h : z ∈ (Mark.expose (k := k) x n).band := Mark.mem_expose (by
      dsimp [z]; rw [sub_self, norm_zero]; norm_num)
    exact .inr ⟨.one, z, h, h, hz, hz⟩

private def scanner (x : Axis d) (bands bit : ℕ) : Prog d k Bool Bool :=
  Graph.atom (Prod.fst (β := Fin bands))
    (fun e => e.1 ^^ (e.2.val.testBit bit))
    (fun e => inspect x e.2.val)
    (fun _ _ ne h => Mark.Apart.expose (fun e => ne (Prod.ext h (Fin.ext e))))
    (by
      intro e e' ne h
      refine Mark.Apart.expose (fun g => ne (Prod.ext ?_ (Fin.ext g)))
      rw [g] at h
      simpa using h)

-- Each piece uses one keystroke (button): direct pulse, toggle the flag,
-- test an exposure band into the flag, or just idle.
private def key : Piece A → Prog d k Bool Bool
  | .idle => simple 1 .one false
  | .flip => simple 1 .one true
  | .pulse p rev => simple (p.act base rev) (p.kickable_act base rev) false
  | .read x b => scanner x A.bands b

private structure Tap (g : Prog d k Bool Bool) (r : Scene d) (i : Fin d)
    (u : Fin w → Ink k) (f f' : Lift d ℂ) (toggle : Bool) : Prop where
  pre : Room r.B k (len w) i (f.f r.z)
  post : Room r.B k (len w) i (f'.f r.z)
  exec (b : Bool) : Exec r g b ⟨store i u, f⟩ (b ^^ toggle) ⟨store i u, f'⟩ 1 0 1

private theorem simple_tap (a : Lift d ℂ) (ha : Kickable a) (toggle : Bool)
    (r : Scene d) (i : Fin d) (u : Fin w → Ink k) (f raw : Lift d ℂ)
    (hf : Room r.B k (len w) i (f.f r.z))
    (hf' : Room r.B k (len w) i (f.f (raw.f r.z)))
    (he : SemiconjBy ((store i u).frame * f) raw a) :
    Tap (simple a ha toggle) r i u f (f * raw) toggle where
  pre := hf
  post := hf'
  exec b := by
    refine exec_button (free a ha) (Graph.path_atom b) rfl hf hf'
      trivial trivial rfl trivial trivial ?_
    rw [← mul_assoc]
    exact he

private theorem scanner_tap {z : Pairs d ℂ} {n : ℕ}
    (hw : Wide k w) (hz : ‖z‖ ≤ (fmt A k w).eps) (u : Fin w → Ink k)
    (x : Axis d) (j bit : ℕ) (hn : n < A.bands)
    (h : ‖2 ^ j * z x - n‖ ≤ 1 / 4) :
    Tap (scanner x A.bands bit) (scene A z n) (spare x.pair) u
      (scale (focus x) j) (scale (focus x) j) (n.testBit bit) := by
  let i := spare x.pair
  let f := scale (focus x) j
  have hr : Room (box A) k (len w) i (f.f z) := by
    refine focus_room _ _ _ (spare_ne _) (hw.room hz _) ?_
    have he := norm_add_le (n : ℂ) (2 ^ j * z x - n)
    rw [add_sub_cancel, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast] at he
    exact he.trans (add_le_add (Nat.cast_le.mpr hn.le)
      (h.trans (by norm_num : (1 : ℝ) / 4 ≤ 200)))
  have band : (scene A z n).point ⟨store i u, f⟩ ∈ (Mark.expose (k := k) x n).band := by
    rw [Scene.point_mk]
    apply Mark.mem_expose
    rw [store_off _ (spare_ne x.pair).symm, scale_focus]
    exact h
  refine ⟨hr, hr, fun b => ?_⟩
  refine exec_button (inspect x n) (Graph.path_atom (b, (⟨n, hn⟩ : Fin A.bands)))
    rfl hr hr rfl rfl rfl band band ?_
  exact (one_mul _).symm

-- Tape pair and scaling plan for the piece. The panel tells us how
-- many scale steps; see `pulseCount`.
private def keep : Piece A → Fin d
  | .idle | .flip => home
  | .pulse p _ => garage p
  | .read x _ => spare x.pair

private def tune : Piece A → Fin d → ℤ
  | .idle | .flip => 0
  | .pulse p _ => lever p
  | .read x _ => focus x

private theorem tune_keep (c : Piece A) : tune c (keep c) = 0 := by
  cases c with
  | idle | flip => rfl
  | pulse => exact lever_garage _
  | read x => exact focus_off x _ (spare_ne _)

private theorem tap (c : Piece A) (hw : Wide k w)
    (u : Fin w → Ink k) (j : ℕ) (z : Pairs d ℂ) (wit : ℕ)
    (hz : ‖z‖ ≤ (fmt A k w).eps)
    (ho : ‖(c.act (fmt A k w)).f z‖ ≤ (fmt A k w).eps)
    (h : c.Request (fmt A k w) (aspect k w) j wit z) :
    Tap (key c) (scene A z wit) (keep c) u
      (scale (tune c) j) (scale (tune c) j * c.act (fmt A k w)) (c.toggle wit) := by
  cases c with
  | idle | flip =>
    rw [tune, zero_scale, key]
    exact simple_tap _ _ _ _ _ _ _ 1 (hw.room hz _) (hw.room hz _) (Commute.one_right _)
  | pulse p rev =>
    rw [tune, keep, key, Piece.act, h.1]
    rw [Piece.act] at ho
    exact simple_tap _ _ _ _ _ _ _ _ (pulse_room hw p hz h.2.1) (pulse_room hw p ho h.2.2)
      (link u p _ rev)
  | read x bit =>
    change Tap _ _ _ _ _ (_ * 1) _
    rw [mul_one]
    exact scanner_tap hw hz u x j bit h.1 h.2

/-! ### Body -/

variable {M : NC.Machine} {P : Kit A M k}

@[expose] public def bodyTime (w : ℕ) :=
  2 * routeTime w + 3 * driveTime w + 1

@[expose] public def budget (w : ℕ) := 6 * w ^ 2

/-- Body for an ordinary token: two transfers and three drives. -/
public def body (P : Kit A M k) (c : Piece A) : Prog d k Bool Bool :=
  let i := keep c
  let m := tune c
  carry Bool (drive P .first home 0 ⇢ route home i ⇢ drive P .middle i m)
    ⇢ key c
    ⇢ carry Bool (drive P .last i (-m) ⇢ route i home)

public theorem exec_body (c : Piece A) (hw : Wide k w)
    {u : Fin w → Ink k} {j} (stock : P.Stock u (0, j, j)) (hj : j ≤ w ^ 2)
    {z : Pairs d ℂ} {wit}
    (hz : ‖z‖ ≤ (fmt A k w).eps)
    (ho : ‖(c.act (fmt A k w)).f z‖ ≤ (fmt A k w).eps)
    (h : c.Request (fmt A k w) (aspect k w) j wit z)
    (b : Bool) :
    Exec (scene A z wit) (body P c)
      b ⟨store home u, 1⟩
      (b ^^ c.toggle wit) ⟨store home u, c.act (fmt A k w)⟩
      (bodyTime w) (budget w) 1 := by
  let i := keep c
  let m := tune c
  let L := scale m j
  let G := c.act (fmt A k w)
  let r := scene A z wit
  have keyOK := tap c hw u j z wit hz ho h
  have h₁ := hw.room hz
  have h₂ := hw.room ho
  have d0 := exec_drive (r := r) stock hw.sq .first (Nat.zero_le _) home 0 rfl
    1 1 (by rw [zero_scale, one_mul]) (h₁ _) (h₁ _)
  have t1 := exec_route (r := r) home i u 1 h₁
  have d1 := exec_drive (r := r) stock hw.sq .middle hj i m (tune_keep c)
    1 L (mul_one _) (h₁ _) keyOK.pre
  have d2 := exec_drive (r := r) stock hw.sq .last hj i (-m)
    (by change -(tune c (keep c)) = 0; rw [tune_keep, neg_zero]) (L * G) G
    (by rw [neg_scale]; exact inv_mul_cancel_left L G)
    keyOK.post (h₂ _)
  have t2 := exec_route (r := r) i home u G h₂
  unfold body
  exact (((d0.seq (t1.seq d1)).carry b).seq ((keyOK.exec b).seq ((d2.seq t2).carry _))).adjust
    (by unfold bodyTime; omega) (by unfold budget; omega)

end Three.CB.Phys

namespace Three.CB.Phys

open Firmware
open Dig (len)

variable {d k w : ℕ} {A : Alphabet d}

/-! ### Scale plan -/

@[expose] public def splitAt (i : Fin d) (x y : ℕ) : Fin d → ℕ :=
  fun j => if j = i then x else y

private def here (i : Fin d) : Fin d → ℤ :=
  fun j => if j = i then -1 else 0

private def there (i : Fin d) : Fin d → ℤ :=
  fun j => if j = i then 0 else -1

private theorem scale_here (i : Fin d) (t) :
    scale (here i) t = place 0 (splitAt i t 0) := by
  rw [scale, place, qtrans_zero, one_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [here, splitAt, h]

private theorem scale_there (i : Fin d) (t) :
    scale (there i) t = place 0 (splitAt i 0 t) := by
  rw [scale, place, qtrans_zero, one_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [there, splitAt, h]

private theorem second (i : Fin d) (x y) :
    scale (there i) y * place 0 (splitAt i x 0) = place 0 (splitAt i x y) := by
  rw [scale_there, place_mul]
  congr 1
  · funext j; simp
  · funext j
    by_cases h : j = i <;> simp [splitAt, h]

private def shove (i : Fin d) (b : Bool) : Fin d → ℝ :=
  Pi.single i b.toNat

private theorem norm_shove (i : Fin d) (b : Bool) (j) : ‖shove i b j‖ ≤ 1 := by
  by_cases h : j = i <;> cases b <;> simp [shove, h]

variable [Space d]

@[expose] public section

def rail (A : Alphabet d) (l : A.Label) : Fin d := (A.slide l).getD home

/-- Port storage pair, different from the slide pair. -/
def dock (A : Alphabet d) (l : A.Label) : Fin d := spare (rail A l)

/-- Port placement excluding tape and absolute positions. -/
def sail (aspect : ℕ) (g : Gateway A) (m : ℕ) :=
  place (g.shift m) (splitAt (dock A g.label) (g.mag - aspect) g.mag)

end

private theorem rail_ne (A : Alphabet d) (l : A.Label) : rail A l ≠ dock A l :=
  (spare_ne _).symm

@[expose] public def flag (g : Gateway A) (m : ℕ) := slideBit (A := A) g.label m

private theorem shift_eq (g : Gateway A) (m j) :
    g.shift m j = (2 ^ g.slide)⁻¹ * shove (rail A g.label) (flag g m) j := by
  rw [Gateway.shift, rail, flag, slideBit]
  cases A.slide g.label with
  | none => simp [shove]
  | some i =>
    cases m.testBit 1
    · simp [shove]
    by_cases h : j = i
    · simp [shove, h]
    · simp [shove, h, Ne.symm h]

private theorem shift_dock (g : Gateway A) (m) : g.shift m (dock A g.label) = 0 := by
  rw [shift_eq, shove, Pi.single_eq_of_ne (rail_ne A _).symm, mul_zero]

private theorem third (g : Gateway A) (h : g.slide ≤ g.mag) (m n) :
    scale (there (dock A g.label)) g.slide *
      place (shove (rail A g.label) (flag g m))
        (splitAt (dock A g.label) (g.mag - n) (g.mag - g.slide)) =
    sail n g m := by
  rw [scale_there, place_mul, sail, zero_add]
  congr 1
  · funext j
    rw [shift_eq, splitAt]
    split
    · subst j
      simp [shove, (rail_ne A _).symm]
    · rfl
  · funext j
    simp only [Pi.add_apply, splitAt]
    split
    · exact Nat.zero_add _
    · exact Nat.add_sub_of_le h

public theorem frame_sail (g : Gateway A) (m) (u : Fin w → Ink k)
    (h : aspect k w ≤ g.mag) :
    (store (dock A g.label) u).frame * sail (aspect k w) g m =
    place (Pi.single (dock A g.label) (center (tape (dock A g.label) u)) + g.shift m)
      (fun _ => g.mag) := by
  rw [sail, store_frame, place_mul]
  refine congrArg₂ place (congrArg (_ + ·) (funext fun j => ?_)) (funext fun j => ?_)
  · by_cases e : j = dock A g.label
    · subst j; rw [shift_dock, mul_zero]
    · rw [Pi.single_eq_of_ne e, pow_zero, inv_one, one_mul]
  · by_cases e : j = dock A g.label
    · simpa [splitAt, e] using Nat.add_sub_of_le h
    · simp [splitAt, e]

/-! ### Scale margins -/

omit [Space d] in
private theorem norm_small (t : ℕ) (x : ℂ) :
    ‖(2 ^ t)⁻¹ * x‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))

omit [Space d] in
private theorem room (hw : Wide k w) {g : Gateway A} {z : Pairs d ℂ}
    (hz : g.Valid (fmt A k w) z)
    {v : Fin d → ℝ} {n : Fin d → ℕ}
    (hv : ∀ j, ‖v j‖ ≤ 1)
    (hn : ∀ j, n j ≤ g.mag)
    (i) (hv' : v i = 0) (hn' : aspect k w + n i ≤ g.mag) :
    Room (box A) k (len w) i ((place v n).f z) := by
  have hq j := (norm_small (n j) (z (.inl j))).trans
    ((norm_le_pi_norm _ _).trans (hz.small.trans (hw.eps_le A)))
  have hp j t (ht : t ≤ g.mag) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ht)
      (norm_nonneg (z (.inr j)))).trans (hz.momentum j)
  constructor
  · apply le_trans _ (box_ge A)
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    rintro (j | j)
    · rw [place_f_q]
      apply (norm_add_le _ _).trans
      rw [Complex.norm_real]
      exact (add_le_add (hq j) (hv j)).trans (by norm_num)
    · rw [place_f_p, norm_mul, norm_pow, Complex.norm_ofNat]
      exact (hp _ _ (hn j)).trans (by norm_num)
  · rw [place_f_q, hv', Complex.ofReal_zero, add_zero]
    exact hq _
  · rw [place_f_p, norm_mul, norm_pow, Complex.norm_ofNat, D, ← mul_assoc, ← pow_add]
    exact (hp _ _ hn').trans (by norm_num)

/-! ### Port button -/

private def slider (i : Fin d) (b : Bool) : Stencil d k where
  left := .blank
  right := .expose (.inl i) b.toNat
  act := qtrans (shove i b)
  button := true
  wt := 0
  balance := rfl
  kick := .qtrans_single _ (.natCast _)
  weightless _ := rfl
  aff := by nofun
  shape := by
    refine .inr ⟨.qtrans _, 0, trivial, Mark.mem_expose ?_, fun _ => rfl, ?_⟩
    · simp [shove]
    · rw [qtrans_f, zero_add]
      rintro (j | j)
      · exact Complex.ofReal_im _
      · rfl

private def fuse (i : Fin d) : Prog d k Bool Unit :=
  Graph.atom id (fun _ => ()) (slider i)
    (fun _ _ ne h => (ne h).elim)
    (fun b b' ne _ => Mark.Apart.expose (by cases b <;> cases b' <;> simp_all))

private theorem exec_fuse (hw : Wide k w) {z : Pairs d ℂ}
    (hz : ‖z‖ ≤ (fmt A k w).eps)
    (u : Fin w → Ink k) {i j : Fin d} (ne : i ≠ j)
    (n : Fin d → ℕ) (b : Bool)
    (h : Room (box A) k (len w) j ((place 0 n).f z))
    (h' : Room (box A) k (len w) j ((place (shove i b) n).f z)) :
    Exec (scene A z b.toNat) (fuse i)
      b ⟨store j u, place 0 n⟩
      () ⟨store j u, place (shove i b) n⟩ 1 0 1 := by
  refine exec_button (slider i b) (Graph.path_atom b) rfl h h'
    trivial rfl rfl trivial (Mark.mem_expose ?_) ?_
  · rw [Scene.point_mk, store_off (x := .inl i) _ ne, place_f_q, shove, Pi.single_eq_same,
      Complex.ofReal_natCast, add_sub_cancel_right]
    exact (norm_small (n i) (z (.inl i))).trans ((norm_le_pi_norm _ _).trans
      (hz.trans ((hw.eps_le A).trans (by norm_num))))
  · have e : Commute (qtrans (shove i b)) (store j u).frame :=
      commute_frame_qtrans _ _ _ (Stack.clear_single _ _ _ ne)
    dsimp only [slider]
    rw [place, place, qtrans_zero, one_mul, e.left_comm]

/-! ### Assembling the port body -/

variable {M : NC.Machine} {P : Kit A M k}

/-- Rescale the docking pair first, then transfer the tape there, giving
that pair its full magnification (including stack aspect). Next rescale
all other pairs, in two steps: after turning the middle knob, pack the
slide bit (fusing both paths); then turning the last knob squeezes the
packed position displacement to the desired size. -/
public def portBody (P : Kit A M k) (l : A.Label) : Prog d k Bool Unit :=
  let i := rail A l
  let j := dock A l
  carry Bool
    (route home i ⇢ drive P .first i (here j) ⇢ route i j ⇢ drive P .middle j (there j))
    ⇢ fuse i ⇢ drive P .last j (there j)

public theorem exec_portBody (hw : Wide k w)
    {g : Gateway A} (m : ℕ)
    (hg : g.Fits (fmt A k w)) {z : Pairs d ℂ}
    (hz : g.Valid (fmt A k w) z)
    {u : Fin w → Ink k} (stock : P.Stock u (gateSetting (aspect k w) g)) :
    Exec (scene A z (flag g m).toNat) (portBody P g.label)
      (flag g m) ⟨store home u, 1⟩
      () ⟨store (dock A g.label) u, sail (aspect k w) g m⟩
      (bodyTime w) (budget w) 1 := by
  obtain ⟨hs, hm, _, hd⟩ := hg
  let n := aspect k w
  let x := g.mag - n
  let y := g.mag - g.slide
  let i := rail A g.label
  let j := dock A g.label
  have ne : i ≠ j := rail_ne _ _
  have hn : n ≤ g.mag := (hw.exp_le A).trans hs
  have hx : x ≤ g.mag := Nat.sub_le ..
  have hy : y ≤ g.mag := Nat.sub_le ..
  have hnx : n + x ≤ g.mag := (Nat.add_sub_of_le hn).le
  let b := flag g m
  let r := scene A z b.toNat
  let p := place 0 (splitAt j x 0)
  let q := place 0 (splitAt j x y)
  let q' := place (shove i b) (splitAt j x y)
  -- margins
  have r0 := hw.room hz.small
  have hv0 : ∀ _ : Fin d, ‖(0 : ℝ)‖ ≤ 1 := fun _ => by simp
  have split_le {a} (ha : a ≤ g.mag) (l) : splitAt j x a l ≤ g.mag :=
    by rw [splitAt]; split <;> assumption
  have plus_self (a) : n + splitAt j x a j ≤ g.mag := by
    rw [splitAt, ite_eq_left rfl]
    exact hnx
  have rp (l) : Room (box A) k (len w) l (p.f z) := by
    refine room hw hz hv0 (split_le (Nat.zero_le _)) l rfl ?_
    rw [splitAt]
    split
    · exact hnx
    · exact hn
  have rq : Room (box A) k (len w) j (q.f z) :=
    room hw hz hv0 (split_le hy) j rfl (plus_self _)
  have rq' : Room (box A) k (len w) j (q'.f z) :=
    room hw hz (norm_shove i b) (split_le hy) j
      (Pi.single_eq_of_ne (Ne.symm ne) _) (plus_self _)
  have rs : Room (box A) k (len w) j ((sail n g m).f z) := by
    refine room hw hz (n := splitAt j x g.mag) (v := g.shift m) ?_
      (split_le le_rfl) j (shift_dock g m) (plus_self _)
    intro l
    rw [Gateway.shift]
    split
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos zero_lt_two _).le)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    · simp
  have there_zero : there j j = 0 := ite_eq_left rfl
  -- executions
  have t1 := exec_route (r := r) home i u 1 r0
  have d0 := exec_drive (r := r) stock hw.sq .first (hx.trans hm) i (here j)
    (ite_eq_right ne) 1 p ((mul_one _).trans (scale_here j x)) (r0 _) (rp _)
  have t2 := exec_route (r := r) i j u p rp
  have d1 := exec_drive (r := r) stock hw.sq .middle (hy.trans hm) j (there j)
    there_zero p q (second j x y) (rp _) rq
  have f := exec_fuse hw hz.small u ne _ b rq rq'
  have d2 := exec_drive (r := r) stock hw.sq .last (hd.trans hm) j (there j)
    there_zero q' (sail n g m) (third g hd m n) rq' rs
  unfold portBody
  exact (((t1.seq (d0.seq (t2.seq d1))).carry b).seq (f.seq d2)).adjust
    (by unfold bodyTime; omega) (by unfold budget; omega)

/-! ### Whole-program endpoints

There is a main input and a main output, to be placed together at
the origin. And each label has an extra input and output. Only one
of these will actually be used as a port (according to direction);
they will be at separate places.
-/

@[expose] public section

abbrev End (A : Alphabet d) := Unit ⊕ A.Label
abbrev Whole (A : Alphabet d) (k) := Prog d k (End A) (End A)

def duration (A : Alphabet d) (M : NC.Machine) (w : ℕ) :=
  2 * (work A M w + 1) + bodyTime w

omit [Space d] in
theorem duration_pos (A : Alphabet d) (M : NC.Machine) (w : ℕ) :
    0 < duration A M w := by unfold duration; omega

def cue (s : Step A) :=
  s.op.elim (fun _ => s.wit) (fun g => (flag g s.mem).toNat)

/-- Cells installed at a port. The memory argument used here will
already have its displacement bit erased (if applicable). -/
def portCells (k : ℕ) (b : Boot) (c : Clock) (g : Gateway A) (m : ℕ) :=
  stage k b c (gateway (aspect k b.width) g) m

def clip (w : ℕ) (g : Gateway A) : Gateway A :=
  ⟨g.label, min g.mag (w ^ 2), min g.slide (w ^ 2)⟩

omit [Space d] in
theorem clip_eq {g : Gateway A} (h : g.Fits (fmt A k w)) : clip w g = g := by
  rw [clip, min_eq_left (show g.mag ≤ w ^ 2 from h.2.1),
    min_eq_left (show g.slide ≤ w ^ 2 from h.2.2.2.trans h.2.1)]

def quay (k : ℕ) (b : Boot) (c : Clock) (g : Gateway A) (m : ℕ) : State d k where
  stack := store (dock A g.label) (portCells k b c g (g.erase m))
  pose := sail (aspect k b.width) (clip b.width g) m

def cabin (k : ℕ) (b : Boot) (c : Clock) (m : ℕ) (f : Lift d ℂ) : State d k :=
  ⟨store home (head k b c m), f⟩

def src (k : ℕ) (s : Step A) : End A × State d k :=
  let h := (Sum.inl (), cabin k s.boot s.clock s.mem 1)
  match s.op with
  | .inl _ => h
  | .inr g =>
    bif A.out g.label then h else (.inr g.label, quay k s.boot s.clock g s.mem)

def dst (k : ℕ) (s : Step A) : End A × State d k :=
  match s.op with
  | .inl t =>
    let m := t.next s.mem s.wit
    (.inl (), cabin k s.boot (s.clock.next s.w m) m (t.act (fmt A k s.w) s.mem))
  | .inr g =>
    bif A.out g.label then (.inr g.label, quay k s.boot s.clock g s.mem)
    else (.inl (), cabin k s.boot (s.clock.next s.w s.mem) s.mem 1)

theorem size_src (k : ℕ) (s : Step A) : (src k s).2.stack.size = len s.w := by
  unfold src
  cases s.op with
  | inl => exact size_store ..
  | inr g =>
    dsimp only
    cases A.out g.label <;> exact size_store ..

def decodes (M : NC.Machine) (k : ℕ) (b : Boot) (c : Clock) (op : Op A) : Prop :=
  Decodes M b c (panel (fmt A k b.width) (aspect k b.width) op)

def Works (M : NC.Machine) (g : Whole A k) : Prop :=
  ∀ (s : Step A) (z : Pairs d ℂ),
    Wide k s.w → s.boot.Fits → s.clock.idx < 2 ^ s.w → s.mem.size ≤ s.w →
    s.op.Fits (fmt A k s.w) → decodes M k s.boot s.clock s.op →
    s.op.Valid (fmt A k s.w) s.mem s.wit z →
    Exec (scene A z (cue s)) g
      (src k s).1 (src k s).2
      (dst k s).1 (dst k s).2
      (duration A M s.w) (budget s.w) 1
end

/-! ### Wiring

Three channels in parallel for ordinary pieces, departure and arrival.
For a departure, we start on the main side, so we dispatch normally.
There won't be a digital return from the port; instead use a wait of
the appropriate length before the port body. Arrival is dual.
-/

private abbrev Stage (A : Alphabet d) := Dispatch A ⊕ A.Label

-- Normalize into three channels.
private def wireIn (A : Alphabet d) :
    Stage A ↪ ((Piece A × Bool) ⊕ (A.Label × Bool)) ⊕ (A.Label × Unit) where
  toFun
    | .inl (.inl p, b) => .inl (.inl (p, b))
    | .inl (.inr l, b) => .inl (.inr (l, b))
    | .inr l => .inr (l, ())
  inj' := by
    rintro (⟨_ | _, _⟩ | _) (⟨_ | _, _⟩ | _) h <;> cases h <;> rfl

private def wireOut (A : Alphabet d) :
    Stage A ↪ ((Piece A × Bool) ⊕ (A.Label × Unit)) ⊕ (A.Label × Bool) where
  toFun
    | .inl (.inl p, b) => .inl (.inl (p, b))
    | .inl (.inr l, b) => .inr (l, b)
    | .inr l => .inl (.inr (l, ()))
  inj' := by
    rintro (⟨_ | _, _⟩ | _) (⟨_ | _, _⟩ | _) h <;> cases h <;> rfl

section
variable (P)

private def front : Prog d k (End A) (Stage A) :=
  (idle Unit ⇢ atHome P.launch).sum (idle _)

private def rear : Prog d k (Stage A) (End A) :=
  (atHome P.finish ⇢ idle Unit).sum (idle _)

private def departure : Prog d k (A.Label × Bool) (A.Label × Unit) :=
  fan (fun l => carry Bool (atHome P.wait) ⇢ portBody P l)

private def middle : Prog d k (Stage A) (Stage A) :=
  (((fan (body P)).sum (departure P)).sum (reverse (departure P))).trim
    (wireIn A) (wireOut A)

private def whole : Whole A k :=
  front P ⇢ middle P ⇢ rear P

end

variable {b : Boot} {c : Clock} {p : Panel A} {m : ℕ} {r : Scene d}

private theorem enter (h : P.Service b c p m)
    (hr : ∀ i, Room r.B k (len b.width) i r.z) :
    Exec r (front P)
      (.inl ()) (cabin k b c m 1)
      (.inl (p.dispatch m)) ⟨store home (stage k b c p (p.erase m)), 1⟩
      (1 + work A M b.width) 0 0 := by
  have h' := exec_atHome (r := r) h.launch 1 hr
  exact ((exec_idle () h'.bound_start).seq h').inl _

private theorem leave (h : P.Service b c p m)
    (f : Lift d ℂ) (hr : ∀ i, Room r.B k (len b.width) i (f.f r.z)) :
    Exec r (rear P)
      (.inl (p.dispatch m)) ⟨store home (stage k b c p (p.erase m)), f⟩
      (.inl ()) (cabin k b (c.next b.width m) m f)
      (work A M b.width + 1) 0 0 := by
  have h' := exec_atHome h.finish f hr
  exact (h'.seq (exec_idle () h'.bound_stop)).inl _

private theorem via_body {piece : Piece A} {flag flag' : Bool} {s t n q presses}
    (h : Exec r (body P piece) flag s flag' t n q presses) :
    Exec r (middle P)
      (.inl (.inl piece, flag)) s
      (.inl (.inl piece, flag')) t n q presses :=
  exec_trim (wireIn A) (wireOut A)
    (((exec_fan (body P) piece h).inl _).inl _)

private theorem ordinary_path (hw : Wide k b.width)
    {t : Token d} {wit z piece j}
    (hj : j ≤ b.width ^ 2)
    (hm : Matches p (fmt A k b.width) (aspect k b.width) t m wit z piece j)
    (hz : t.Valid (fmt A k b.width) m wit z)
    (he : P.Service b c p m)
    (he' : P.Service b c p (t.next m wit)) :
    let n := t.next m wit
    Exec (scene A z wit) (whole P)
      (.inl ()) (cabin k b c m 1)
      (.inl ()) (cabin k b (c.next b.width n) n (t.act (fmt A k b.width) m))
      (duration A M b.width) (budget b.width) 1 := by
  let r := scene A z wit
  have hf := enter (r := r) he (hw.room hz.small)
  have hr := leave (r := r) he' (t.act _ m) (hw.room hz.small_out)
  rw [Panel.dispatch, hm.pre] at hf
  rw [Panel.dispatch, hm.post, hm.flag, hm.erase] at hr
  have stock := he.stock
  rw [hm.setting] at stock
  have ha := hz.small_out
  rw [hm.act] at ha
  have hb := via_body (exec_body piece hw stock hj hz.small ha hm.request (p.flag m))
  rw [← hm.act] at hb
  exact (hf.seq (hb.seq hr)).adjust (by unfold duration; omega) (by omega)

-- Actually both paths (main to label output, label input to main)
-- are possible. In use we reserve a hole on just one side and commit
-- to one direction via `A.out`.
private theorem gateway_paths (hw : Wide k b.width)
    {g : Gateway A} (hg : g.Fits (fmt A k b.width))
    {z : Pairs d ℂ} (hz : g.Valid (fmt A k b.width) z)
    (he : P.Service b c (gateway (aspect k b.width) g) m) :
    let r := scene A z (flag g m).toNat
    let s := quay k b c g m
    Exec r (whole P)
      (.inl ()) (cabin k b c m 1)
      (.inr g.label) s (duration A M b.width) (budget b.width) 1 ∧
    Exec r (whole P)
      (.inr g.label) s
      (.inl ()) (cabin k b (c.next b.width m) m 1)
      (duration A M b.width) (budget b.width) 1 := by
  intro r s
  let l := g.label
  let u := portCells k b c g (g.erase m)
  let start : State d k := ⟨store home u, 1⟩
  have stock : P.Stock u (gateSetting (aspect k b.width) g) := by
    have h := he.stock
    rw [gateway_erase] at h
    exact h
  have hp : Exec r (departure P) (l, flag g m) start (l, ()) s
      (work A M b.width + bodyTime b.width) (budget b.width) 1 := by
    have wait := exec_atHome (r := r) stock.wait 1 (hw.room hz.small)
    have port := exec_portBody hw m hg hz stock
    unfold s quay
    rw [clip_eq hg]
    unfold departure
    refine exec_fan _ l (((wait.carry _).seq port).adjust rfl (by omega))
  constructor
  · have hf := enter (r := r) he (hw.room hz.small)
    rw [gateway_dispatch, gateway_erase] at hf
    have hc : Exec r (middle P) (.inl (.inr l, flag g m)) start (.inr l) s
        (work A M b.width + bodyTime b.width) (budget b.width) 1 :=
      exec_trim _ _ ((hp.inr _).inl _)
    have hr : Exec r (rear P) (.inr l) s (.inr l) s 1 0 0 :=
      (exec_idle l hp.bound_stop).inr _
    exact (hf.seq (hc.seq hr)).adjust (by unfold duration; omega) (by omega)
  · have hf : Exec r (front P) (.inr l) s (.inr l) s 1 0 0 :=
      (exec_idle l hp.bound_stop).inr _
    have hc : Exec r (middle P) (.inr l) s (.inl (.inr l, flag g m)) start
        (work A M b.width + bodyTime b.width) (budget b.width) 1 :=
      exec_trim _ _ (hp.reverse.inr _)
    have hr := leave (r := r) he 1 (hw.room hz.small)
    rw [gateway_dispatch, gateway_erase] at hr
    exact (hf.seq (hc.seq hr)).adjust (by unfold duration; omega) (by omega)

private theorem works (h : P.Spec) : Works M (whole P) := by
  rintro ⟨b, c, op, m, wit⟩ z
  dsimp only [Step.w]
  intro hw hb hc hm hf hd hz
  have hservice (m' : ℕ) (h' : m'.size ≤ b.width) :
      P.Service b c (panel (fmt A k b.width) (aspect k b.width) op) m' :=
    h ⟨hw.pos, hb, hc, h', hd⟩
  cases op with
  | inl t =>
    have hs : 2 * (fmt A k b.width).shift ≤ b.width ^ 2 := hw.enough
    have ha := hw.exp_le A
    obtain ⟨j, hj, piece, hp⟩ :=
      ordinary_matches (A := A) (t := t) (aspect := aspect k b.width)
        (f := fmt A k b.width) rfl hs (ha.trans (by change _ ≤ b.width ^ 2; omega)) hf hz
    have hn := Token.Fits.size_next (t := t) (f := fmt A k b.width) hf hm wit
    exact ordinary_path hw hj hp hz (hservice _ hm) (hservice _ hn)
  | inr g =>
    obtain ⟨ho, hi⟩ := gateway_paths (g := g) hw hf hz (hservice m hm)
    dsimp only [src, dst]
    cases A.out g.label
    · exact hi
    · exact ho

open Filter in
public theorem exists_whole (A : Alphabet d) (M : NC.Machine) :
    ∀ᶠ k in atTop, ∃ g : Whole A k, Works M g :=
  (exists_kit A M).mono fun _ ⟨P, h⟩ => ⟨whole P, works h⟩

end Three.CB.Phys

end

end OAI.MathematicalPhysics.NewtonianGravity
