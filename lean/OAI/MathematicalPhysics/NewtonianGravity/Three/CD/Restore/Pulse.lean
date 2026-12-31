module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.World
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Chip
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post.Payload
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Restore

open CB NC Macro World Filter

variable {d : ℕ} {G : Alphabet d} {E : Engine G} {K : Knobs}
variable {α β γ : Type} {W : World α β}

/-- Available static tools. -/
structure Tools (E : Engine G) (K : Knobs) : Prop where
  budget : Budget K
  ready : Ready E K
  reader : Nonempty (Reader E K)
  mint (R : ℕ) : Nonempty (CC.Mint d R)

/-- Storage height. -/
structure Height (W : World α β) where
  val : α → ℕ
  runs : Runs .nc W.C val
  le : ∀ᶠ a in W.C.l, val a ≤ W.C.n a

namespace Height

variable (H : Height W)

def height (i : β) := H.val (W.p i)

lemma leD : ∀ᶠ i in W.D.l, H.height i ≤ W.n i := W.ext.tendsto.eventually H.le

/-- Domain kept throughout. -/
def dom (K : Knobs) (i : β) : Set (Pairs d ℂ) :=
  {z | ‖z‖ ≤ room K (W.n i) (H.height i) / 4}

def over {l} (h : W.C.Small l) : Height (W.over h) where
  val i := H.val i.1
  runs := H.runs.lift (W.extC h)
  le := (W.extC h).tendsto.eventually H.le

end Height

structure Page (K : Knobs) (H : Height W) (d : ℕ) where
  lens : α → Lens d
  runs : Runs .nc W.C lens
  le : ∀ᶠ j in W.C.l, ∀ a, lens j a ≤ H.val j
  /-- Constraint at each axis. -/
  accepts : β → Axis d → ℕ → Prop

variable {H : Height W}

namespace Page

variable (P : Page K H d)

def depth (i : β) : Lens d := P.lens (W.p i)

lemma leD : ∀ᶠ i in W.D.l, ∀ a, P.depth i a ≤ H.height i :=
  W.ext.tendsto.eventually P.le

lemma runsD : Runs .nc W.D P.depth := P.runs.lift W.ext

lemma poly (a : Axis d) : W.D.Poly (fun i => P.depth i a) :=
  W.large.poly.mono ((P.leD.and H.leD).mono fun _ h => (h.1 a).trans h.2)

/-- Access to public data plus stacks fulfilling the constraints. -/
structure Read (C : Ctx γ) (i : γ → β) : Prop where
  view : W.View C i
  words : ∃ s : γ → Stacks d, Runs .nc C s ∧ ∀ᶠ j in C.l, ∀ a, P.accepts (i j) a (s j a)

/-- Recovering all private data. -/
def Full : Prop := ∀ {γ : Type} {C : Ctx γ} {i}, P.Read C i → Ext W.D C i

/-- Recovering an amount, at the slower (operand) rate. -/
def Knows (x : β → ℝ) : Prop :=
  ∀ {γ : Type} {C : Ctx γ} {i}, P.Read C i → RunsR (slow K) C (fun j => x (i j))

def KnowsBit (b : β → Bool) : Prop :=
  ∀ {γ : Type} {C : Ctx γ} {i}, P.Read C i → Runs (slow K) C (fun j => b (i j))

structure Entry (i : β) (a : Axis d) (t : ℝ) (w : ℕ) : Prop where
  accept : P.accepts i a w
  size : w.size ≤ b * P.depth i a
  near : |t - K.tablet (W.n i) * center (P.depth i a) w| ≤
    3 / 4 * room K (W.n i) (P.depth i a)

/-- Enough proximity on this axis. -/
def At (i : β) (a : Axis d) (t : ℝ) : Prop := ∃ w, P.Entry i a t w

def Holds (i : β) (x : Pairs d ℝ) : Prop := ∀ a, P.At i a (x a)

def over {l} (h : W.C.Small l) : Page K (H.over h) d where
  lens i := P.lens i.1
  runs := P.runs.lift (W.extC h)
  le := (W.extC h).tendsto.eventually P.le
  accepts i := P.accepts i.1

variable {P}

lemma Read.parent {l} {h : W.C.Small l} {C : Ctx γ} {i}
    (r : (P.over h).Read C i) : P.Read C (fun j => (i j).1) :=
  ⟨r.view.parent, r.words⟩

lemma Full.knows (full : P.Full) {x} (hx : RunsR (slow K) W.D x) :
    P.Knows x :=
  fun r => hx.lift (full r)

lemma Holds.over {l} {h : W.C.Small l} {i : β × ℕ} {x}
    (hx : P.Holds i.1 x) : (P.over h).Holds i x :=
  fun a => (hx a).imp fun _ e => ⟨e.accept, e.size, e.near⟩

private lemma scale {n h} {x : ℝ} {w}
    (near : |x - K.tablet n * center h w| ≤ 3 / 4 * room K n h) :
    dist (x * 2 ^ (K.tabBits n)) (center h w) ≤ 1 / (8 * radix ^ h) := by
  rw [Real.dist_eq]
  unfold room Knobs.tablet at near
  est [near, one_le_radix_pow h, pow_pos (show (0 : ℝ) < 2 from zero_lt_two) (K.tabBits n)]

/-- Decode the words, for prediction in the private context. -/
private lemma recover {x} (hx : RunsR (slow K) W.D x)
    (ok : ∀ᶠ i in W.D.l, P.Holds i (x i)) :
    ∃ s : β → Stacks d, Runs (slow K) W.D s ∧
      ∀ᶠ i in W.D.l, ∀ a, P.Entry i a (x i a) (s i a) := by
  let s i a := Classical.epsilon (P.Entry i a (x i a))
  have hs : ∀ᶠ i in W.D.l, ∀ a, P.Entry i a (x i a) (s i a) :=
    ok.mono fun _ hi a => Classical.epsilon_spec (hi a)
  refine ⟨s, .pi fun a => ?_, hs⟩
  have hf : RunsQ (slow K) W.D (fun i => 2 ^ (K.tabBits (W.n i))) := by nc [W.large]
  exact (Post.readback_center (word := fun i => s i a) ((hx.apply a).real_mul hf.runsR)
      (P.runsD.eval a).up (P.poly a)
      (hs.mono fun _ hi => ⟨le_rfl, scale (hi a).near⟩)).congr
    (hs.mono fun _ hi => cut_eq (hi a).size)

end Page

/-! ## Directions of motion -/

def centered (x : Pairs d ℝ) : Lift d ℂ :=
  Lift.center (fun a => (x a : ℂ))

def base (x : Pairs d ℝ) : State d := ⟨0, centered x⟩

/-- A central pulse or a translation on a single axis. -/
inductive Dir (d : ℕ)
  | central
  | axis (a : Axis d)

namespace Dir

def action : Dir d → ℝ → Lift d ℂ
  | central, t => Lift.central t
  | axis a, t => Lift.center (Pi.single a (t : ℂ))

def move : Dir d → Pairs d ℝ → ℝ → Pairs d ℝ
  | central, x, _ => x
  | axis a, x, t => x + Pi.single a t

private def shape : Dir d → Shape d
  | central => .ct
  | axis a => .lin a.swap

private def flipped : Dir d → Bool
  | central => false
  | axis a => a.isRight

variable (m : Dir d)

def pose (x : Pairs d ℝ) (t : ℝ) : Lift d ℂ := m.action t * centered x

private lemma pose_apply (x t z a) :
    (m.pose x t).f z a = z a + (m.move x t a : ℂ) := by
  cases m with
  | central => rfl
  | axis r =>
    change z a + (x a : ℂ) + (Pi.single r (t : ℂ) : Pairs d ℂ) a =
      z a + ((x a + (Pi.single r t : Pairs d ℝ) a : ℝ) : ℂ)
    rw [add_assoc, Complex.ofReal_add, Pi.single_apply, Pi.single_apply]
    split <;> rfl

private lemma action_shape (t) :
    m.action t = m.shape.lift (if m.flipped then -(t : ℂ) else t) := by
  cases m with
  | central => exact (Shape.lift_ct _).symm
  | axis a => exact (Shape.lift_lin_swap a (t : ℂ)).symm

lemma pose_zero (x) : m.pose x 0 = centered x := by
  rw [pose, action_shape, Complex.ofReal_zero, neg_zero, ite_self, Shape.lift_zero, one_mul]

private lemma pose_add (x s t) :
    m.pose x (s + t) = m.action t * m.pose x s := by
  rw [pose, pose, ← mul_assoc, action_shape, action_shape, action_shape, ← Shape.lift_add,
    add_comm s t, Complex.ofReal_add]
  split
  · rw [neg_add]
  · rfl

private def sign (neg : Bool) : Bool := m.flipped ^^ neg

private lemma coin_sign (neg : Bool) (k : ℕ) :
    (CC.coin (m.sign neg) k : ℂ) =
      if m.flipped then -(CC.coin neg k : ℂ) else CC.coin neg k := by
  unfold sign
  cases m.flipped
  · rw [Bool.false_xor]; rfl
  · cases neg <;> simp only [CC.coin, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.cond_true,
      Bool.cond_false, Complex.ofReal_neg, ↓reduceIte, neg_neg]

private lemma pose_coin (x t bit neg k) :
    m.pose x (t + (if bit = true then CC.coin neg k else 0)) =
      m.shape.lift (if bit then (CC.coin (m.sign neg) k : ℂ) else 0) * m.pose x t := by
  rw [pose_add, action_shape, coin_sign]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, neg_zero, ite_self]
  · rfl

private lemma runs_pose {c : Mode} {C : Ctx α} {x t}
    (hx : RunsR c C x) (ht : RunsR c C t) :
    RunsLift c C (fun i => m.pose (x i) (t i)) := by
  cases m <;> simp only [pose, action, centered] <;> nc

private lemma runs_move {c : Mode} {C : Ctx α} {x t}
    (hx : RunsR c C x) (ht : RunsR c C t) :
    RunsR c C (fun i => m.move (x i) (t i)) := by
  cases m <;> simp only [move] <;> nc

end Dir

/-! ## A conditional coin -/

section Coin

variable (T : Tools E K) {P : Page K H d} (m : Dir d)

private lemma cancel (A B : Lift d ℂ) (z) :
    A.f ((A⁻¹ * B).f z) = B.f z :=
  congrArg (fun C : Lift d ℂ => C.f z) (mul_inv_cancel_left A B)

private lemma maps_query {i s x t}
    (hs : ∀ a, P.Entry i a (m.move x t a) (s a))
    (hh : ∀ a, P.depth i a ≤ H.height i) :
    Set.MapsTo ((place K (W.n i) (P.depth i) s)⁻¹ * m.pose x t).f
      (H.dom K i) (box K (W.n i) (P.depth i)) := by
  intro z hz a
  have hz' := (norm_le_pi_norm z a).trans hz
  have eq := congrFun (cancel (place K (W.n i) (P.depth i) s) (m.pose x t) z) a
  rw [place_f, Dir.pose_apply] at eq
  rw [(eq_sub_iff_add_eq).mpr eq, add_sub_assoc, ← Complex.ofReal_sub]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have near : |m.move x t a - anchors K (W.n i) (P.depth i) s a| ≤ _ := (hs a).near
  est [hz', near, room_anti K (W.n i) (hh a)]

def flag (b : Bool) : ℕ := Rev.toggle 0 1 b

private lemma read_flag (b : Bool) : (Rev.Wire.bit 1).read (flag b) = b := by
  cases b <;> rfl

private lemma size_flag (b : Bool) : (flag b).size ≤ 2 := by
  cases b <;> decide

variable {x : β → Pairs d ℝ} {t t' : β → ℝ} {bit : β → Bool}

include T

-- Query in a shifted frame. Also records a bound on that pose for minting.
private lemma query (hx : RunsR (slow K) W.D x) (ht : RunsR (slow K) W.D t)
    (ok : ∀ᶠ i in W.D.l, P.Holds i (m.move (x i) (t i)))
    (easy : P.KnowsBit bit) :
    W.Can E K (H.dom K)
      (fun i => ⟨0, m.pose (x i) (t i)⟩)
      (fun i => ⟨flag (bit i), m.pose (x i) (t i)⟩) ∧
    (∀ᶠ i in W.D.l, Set.MapsTo (m.pose (x i) (t i)).f
      (H.dom K i) {z | ‖z‖ ≤ (fmt E K (W.n i)).unit ^ 3}) := by
  obtain ⟨s, rs, hs⟩ := Page.recover (m.runs_move hx ht) ok
  have maps := (hs.and P.leD).mono fun _ h => maps_query m h.1 h.2
  constructor
  · have rf := ((runs_place K W.large.runs W.large.poly P.runsD.up P.poly rs).inv.mul
      (m.runs_pose hx ht)).mono T.budget.below
    refine ((Can.query (bit := bit) T.budget T.reader.some (.const 1) P.runs (.const 0) rs ?_ ?_).frame
      rf maps).congr (.of_forall fun _ =>
        ⟨congrArg (State.mk _) (mul_inv_cancel_left ..),
         congrArg (State.mk _) (mul_inv_cancel_left ..)⟩)
    · have big := W.large.eventually ((tendsto_cap K).eventually (eventually_ge_atTop 2))
      filter_upwards [hs, P.leD, H.leD, big] with i h hp hh hb
      exact ⟨hb, fun a => (hp a).trans hh, Nat.zero_le _, fun a => (h a).size⟩
    · intro _ _ _ v _ h
      exact easy ⟨v, _, h, (v.tendsto.eventually hs).mono fun _ g a => (g a).accept⟩
  · filter_upwards [maps, W.large.eventually (T.ready.tablet 1)] with i h hp
    intro z hz
    rw [← cancel (place K (W.n i) (P.depth i) (s i))]
    rw [one_mul] at hp
    exact (place_le _ _ _ _ (h hz)).trans hp

lemma query_base (hx : RunsR (slow K) W.D x)
    (ok : ∀ᶠ i in W.D.l, P.Holds i (x i)) (easy : P.KnowsBit bit) :
    W.Can E K (H.dom K) (fun i => base (x i))
      (fun i => ⟨flag (bit i), centered (x i)⟩) := by
  simpa only [Dir.pose_zero, base] using
    (query T .central hx (t := fun _ => 0) (by nc) ok easy).1

lemma stay (hx : RunsR (slow K) W.D x)
    (ok : ∀ᶠ i in W.D.l, P.Holds i (x i)) :
    W.Can E K (H.dom K) (fun i => base (x i)) (fun i => base (x i)) :=
  query_base T hx ok (bit := fun _ => false) (fun _ => .const false)

/-- One transition. After applying the coin we can query again (run
backwards) to clear the controlling bit. -/
private lemma coin (hx : RunsR (slow K) W.D x)
    (ht : RunsR (slow K) W.D t) (ht' : RunsR (slow K) W.D t')
    (ok : ∀ᶠ i in W.D.l, P.Holds i (m.move (x i) (t i)))
    (ok' : ∀ᶠ i in W.D.l, P.Holds i (m.move (x i) (t' i)))
    (hb : Runs (slow K) W.D bit) (easy : P.KnowsBit bit)
    {neg k} (hn : Runs .nc W.C neg) (hk : Runs .nc W.C k)
    (B : ℕ) (step : ∀ᶠ i in W.D.l,
      k (W.p i) ≤ B * W.n i ∧
      (bit i = true → K.tabBits (W.n i) ≤ k (W.p i)) ∧
      t' i = t i + (if bit i then CC.coin (neg (W.p i)) (k (W.p i)) else 0)) :
    W.Can E K (H.dom K)
      (fun i => ⟨0, m.pose (x i) (t i)⟩)
      (fun i => ⟨0, m.pose (x i) (t' i)⟩) := by
  obtain ⟨q, maps⟩ := query T m hx ht ok easy
  have q' := (query T m hx ht' ok' easy).1
  refine q.trans (Can.trans ?_ q'.rev)
  obtain ⟨R, hr⟩ := T.ready.multiple B
  have cost := T.budget.below
  refine ((Can.mint T.ready (T.mint R).some (.const m.shape) (hn.finite m.sign) hk
    (.const (.bit 1)) (cost.runs (hb.finite flag)) ?_).frame
    ((m.runs_pose hx ht).mono cost) maps).congr ?_
  · filter_upwards [step, W.large.eventually (T.ready.tabBits 0),
      W.large.eventually (K.tendsto_width.eventually (eventually_ge_atTop 2))]
      with i h ht hw
    exact ⟨hw, (size_flag _).trans hw, h.1.trans (hr _),
      fun b _ => ht.trans (h.2.1 ((read_flag _).symm.trans b))⟩
  · refine step.mono fun i h => ⟨congrArg (State.mk _) (one_mul _), congrArg (State.mk _) ?_⟩
    rw [h.2.2, Dir.pose_coin, read_flag]

end Coin

/-! ## Whole pulse -/

structure Amount (K : Knobs) (B n : ℕ) (r : ℝ) : Prop where
  dyad : Two.DyadAt (B * n) r
  le : |r| ≤ K.tablet n

lemma Amount.full {B n r} (h : Amount K B n r) :
    Chip.part (B * n) r (2 * (B * n + 1)) = r :=
  Chip.part_full h.dyad (h.le.trans (K.tablet_le_one n))

section

variable (T : Tools E K) {P : Page K H d} (m : Dir d) (B : ℕ)
  {x : β → Pairs d ℝ} {r : β → ℝ}

include T

private lemma coin_part (hx : RunsR (slow K) W.D x)
    (hr : RunsR (slow K) W.D r) (easy : P.Knows r)
    (good : ∀ᶠ i in W.D.l, Amount K B (W.n i) (r i) ∧
      ∀ j, P.Holds i (m.move (x i) (Chip.part (B * W.n i) (r i) j)))
    {j : α → ℕ} (hj : Runs .nc W.C j)
    (lt : ∀ᶠ i in W.D.l, j (W.p i) < 2 * (B * W.n i + 1)) :
    W.Can E K (H.dom K)
      (fun i => ⟨0, m.pose (x i) (Chip.part (B * W.n i) (r i) (j (W.p i)))⟩)
      (fun i => ⟨0, m.pose (x i) (Chip.part (B * W.n i) (r i) (j (W.p i) + 1))⟩) := by
  have pn := (IsPoly.const B).mul W.large.poly
  have hn := (Runs.const B).mul (W.large.runs (m := slow K))
  have dy := good.mono fun _ h => h.1.dyad
  have q := runsQ_of_dyadAt hr pn dy
  have hj' := (hj.lift W.ext).up (m := slow K)
  refine coin T (P := P) m hx
    (Chip.runsR_part hn pn q hj') (Chip.runsR_part hn pn q hj'.succ)
    (good.mono fun _ h => h.2 _) (good.mono fun _ h => h.2 _)
    (Chip.runs_onBit hn pn q hj') ?_
    (Chip.runs_parity hj) (((Runs.const B).mul Runs.n).sub (hj.div (.const 2))) B ?_
  · intro _ _ _ hr
    -- For a query we have access to stack data but not necessarily
    -- all private input. Recover the amount again.
    have pn := (IsPoly.const B).mul hr.view.large.poly
    exact Chip.runs_onBit ((Runs.const B).mul hr.view.large.runs) pn
      (runsQ_of_dyadAt (easy hr) pn (hr.view.tendsto.eventually dy))
      (hj.lift hr.view.ext).up
  · exact (good.and lt).mono fun _ ⟨⟨amt, _⟩, lt⟩ =>
      ⟨Nat.sub_le .., Chip.onBit_depth amt.dyad amt.le, Chip.part_coin _ _ _ lt⟩

/-- Ride a long pulse in one direction. All the needed coin controls are
obtainable as long as (1) at each partial position there are readable words
accepted by page `P`, and (2) from such words we can recover the amount. -/
lemma ride (hx : RunsR (slow K) W.D x)
    (hr : RunsR (slow K) W.D r) (easy : P.Knows r)
    (good : ∀ᶠ i in W.D.l, Amount K B (W.n i) (r i) ∧
      ∀ j, P.Holds i (m.move (x i) (Chip.part (B * W.n i) (r i) j))) :
    W.Can E K (H.dom K) (fun i => base (x i))
      (fun i => ⟨0, m.pose (x i) (r i)⟩) := by
  let l a := 2 * (B * W.C.n a + 1)
  have hl : Runs .nc W.C l := by unfold l; nc
  have pl : W.C.Poly l := by unfold l; nc
  have e := W.extD hl.small
  refine (Can.loop hl pl (.of_forall fun _ => Nat.mul_pos (by decide) (Nat.succ_pos _))
    (fun i j => ⟨0, m.pose (x i) (Chip.part (B * W.n i) (r i) j)⟩)
    (coin_part T (P := P.over hl.small) m B (hx.lift e) (hr.lift e)
      (fun h => easy h.parent)
      ((e.tendsto.eventually good).mono fun _ h => ⟨h.1, fun j => (h.2 j).over⟩)
      (W.runs_i hl.small) (W.ltD hl.small))).congr ?_
  refine good.mono fun i h => ⟨?_, congrArg (fun t => State.mk 0 (m.pose (x i) t)) h.1.full⟩
  rw [Chip.part_zero, Dir.pose_zero, base]

end

/-! ## Multi-axis travel -/

namespace Page

/-- Geometry for a motion on one axis. -/
structure Route (P : Page K H d) (B : ℕ) (i : β) (a : Axis d) (x y : ℝ) : Prop where
  dx : Two.DyadAt (B * W.n i) x
  dy : Two.DyadAt (B * W.n i) y
  start : P.At i a x
  stop : P.At i a y
  along (j) : P.At i a (x + Chip.part (B * W.n i) (y - x) j)

variable {P : Page K H d} {B : ℕ} {i : β} {a : Axis d} {x y : ℝ}

/-- In particular one may be reading a fixed word throughout, since
the motion is on a segment. -/
lemma Route.constant (dx : Two.DyadAt (B * W.n i) x) (dy : Two.DyadAt (B * W.n i) y)
    {w} (hx : P.Entry i a x w) (hy : P.Entry i a y w) :
    P.Route B i a x y := by
  refine ⟨dx, dy, ⟨_, hx⟩, ⟨_, hy⟩, fun j => ⟨w, hx.accept, hx.size, ?_⟩⟩
  obtain ⟨t, ⟨ht, ht'⟩, e⟩ := Chip.part_segment (dy.sub dx) j
  rw [e]
  est [hx.near, hy.near, ht, ht']

private lemma At.le (hx : P.At i a x) : |x| ≤ K.tablet (W.n i) / 2 := by
  obtain ⟨w, h⟩ := hx
  est [h.near, room_le K (W.n i) (P.depth i a), K.tablet_pos (W.n i),
    center_nonneg (P.depth i a) w, center_le (P.depth i a) w]

private lemma Route.amount (h : P.Route B i a x y) :
    Amount K B (W.n i) (y - x) :=
  ⟨h.dy.sub h.dx, by est [h.start.le, h.stop.le]⟩

end Page

/-! ### Carrying a fee -/

private def fee (a : Axis d) (z : Pairs d ℝ) (t : ℝ) : ℝ :=
  -(if a.isRight then t * z a.swap else 0)

private def cash (t : ℝ) : Lift d ℂ := Lift.central t

private lemma cash_pose (a : Axis d) (z : Pairs d ℝ) (t : ℝ) :
    (Dir.axis a).pose z t = centered ((Dir.axis a).move z t) * cash (fee a z t) := by
  let z' : Pairs d ℂ := fun a => z a
  have hv : (fun i => ((Dir.axis a).move z t i : ℂ)) = z' + Pi.single a (t : ℂ) := by
    funext i
    simp only [Dir.move, Pi.add_apply, Complex.ofReal_add, Pi.single_apply]
    split <;> rfl
  rw [Dir.pose, Dir.action, centered, centered, hv, Lift.center_mul_center, Pairs.pq_single, fee,
    cash, Complex.ofReal_neg, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]

private lemma fee_amount {B n} (a : Axis d) (z : Pairs d ℝ)
    (hz : Two.DyadAt (B * n) (z a.swap))
    (sz : |z a.swap| ≤ K.tablet n / 2)
    {t} (ht : Amount K B n t) :
    Amount K (B + B) n (fee a z t) := by
  constructor
  · rw [add_mul, fee]
    apply Two.DyadAt.neg
    split
    · exact ht.dyad.mul hz
    · exact .zero
  · rw [fee, abs_neg]
    split
    · est [ht.le, sz, K.tablet_le_one n]
    · rw [abs_zero]; exact (K.tablet_pos n).le

variable {P Q : Page K H d}

/-- Having a plan ending at y, we can follow it even if we start with a fee:
carry that as a central shift, then erase it at y from recovered data. -/
private lemma carry (T : Tools E K)
    {y : β → Pairs d ℝ} (hy : RunsR (slow K) W.D y)
    (recover : Q.Full) (holds : ∀ᶠ i in W.D.l, Q.Holds i (y i))
    {s} (can : W.Can E K (H.dom K) s (fun i => base (y i)))
    {B g} (hg : RunsR (slow K) W.D g)
    (amt : ∀ᶠ i in W.D.l, Amount K B (W.n i) (g i)) :
    W.Can E K (H.dom K) (fun i => (s i).frame (cash (g i))) (fun i => base (y i)) := by
  have frame : RunsLift (slow K) W.D (fun i => (cash (g i) : Lift d ℂ)) := by
    unfold cash
    nc
  refine (can.frame (frame.mono T.budget.below) (.of_forall fun _ _ hz => hz)).trans ?_
  exact (ride T .central B hy hg (recover.knows hg)
      ((amt.and holds).mono fun _ h => ⟨h.1, fun _ => h.2⟩)).rev.src
    (.of_forall fun i => congrArg (State.mk 0)
      (Lift.central_commute (g i : ℂ) (centered (y i))).eq)

/-! ### Criterion for travel -/

variable (T : Tools E K) {x y : β → Pairs d ℝ} {B : ℕ}

include T

/-- Move one axis at a time; compensate all fees at the destination.
`P` governs what we can know during the moves; `Q` lets us recover
everything at the destination. -/
lemma travel (hx : RunsR (slow K) W.D x) (hy : RunsR (slow K) W.D y)
    (know : ∀ a, P.Knows (fun i => y i a - x i a))
    (routes : ∀ᶠ i in W.D.l, ∀ a, P.Route B i a (x i a) (y i a))
    (recover : Q.Full) (holds : ∀ᶠ i in W.D.l, Q.Holds i (y i)) :
    W.Can E K (H.dom K) (fun i => base (x i)) (fun i => base (y i)) := by
  -- u is the set of axes still to move.
  let pos (u : Finset (Axis d)) (i : β) : Pairs d ℝ :=
    fun a => if a ∈ u then x i a else y i a
  suffices ∀ u, W.Can E K (H.dom K) (fun i => base (pos u i)) (fun i => base (y i)) by
    simpa only [pos, Finset.mem_univ, ↓reduceIte] using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    simp only [pos, Finset.notMem_empty, ↓reduceIte]
    exact stay T hy holds
  | @insert a u ha tail =>
    let z := pos (insert a u)
    let t i := y i a - x i a
    have za (i) : z i a = x i a := ite_eq_left (Finset.mem_insert_self ..)
    have dest (i) : (Dir.axis a).move (z i) (t i) = pos u i := by
      funext b
      simp only [Dir.move, z, t, pos, Finset.mem_insert, Pi.add_apply, Pi.single_apply]
      by_cases e : b = a
      · subst b
        rw [ite_eq_left (.inl rfl), ite_eq_left rfl, add_sub_cancel, ite_eq_right ha]
      · simp only [or_iff_right e, ite_eq_right e, add_zero]
    have rz : RunsR (slow K) W.D z := by
      apply RunsR.pi
      intro b
      by_cases h : b ∈ insert a u
      · simpa only [ite_eq_left h] using hx.apply b
      · simpa only [ite_eq_right h] using hy.apply b
    have rt : RunsR (slow K) W.D t := by unfold t; nc
    have rf : RunsR (slow K) W.D (fun i => fee a (z i) (t i)) := by
      unfold fee
      cases a.isRight <;> dsimp <;> nc
    have fields : ∀ᶠ i in W.D.l, ∀ b,
        P.At i b (z i b) ∧ Two.DyadAt (B * W.n i) (z i b) := by
      unfold z pos
      refine routes.mono fun _ h b => ?_
      split
      · exact ⟨(h b).start, (h b).dx⟩
      · exact ⟨(h b).stop, (h b).dy⟩
    -- First pulse on axis a, then the tail followed with a fee.
    refine (ride T (.axis a) B rz rt (know a) ?_).trans
      ((carry T hy recover holds tail (B := B + B) rf ?_).src
        (.of_forall fun i => congrArg (State.mk 0) ?_))
    · refine (routes.and fields).mono fun i ⟨h, g⟩ => ⟨(h a).amount, fun j b => ?_⟩
      rw [Dir.move, Pi.add_apply, Pi.single_apply]
      split
      · subst b; rw [za]; exact (h a).along j
      · rw [add_zero]; exact (g b).1
    · exact (routes.and fields).mono fun i ⟨h, g⟩ =>
        fee_amount _ _ (g _).2 (g _).1.le (h a).amount
    · rw [cash_pose, dest]; rfl

lemma travel_full (hx : RunsR (slow K) W.D x) (hy : RunsR (slow K) W.D y)
    (full : P.Full)
    (routes : ∀ᶠ i in W.D.l, ∀ a, P.Route B i a (x i a) (y i a)) :
    W.Can E K (H.dom K) (fun i => base (x i)) (fun i => base (y i)) :=
  travel T hx hy (fun a => full.knows ((hy.apply a).sub (hx.apply a))) routes full
    (routes.mono fun _ h a => (h a).stop)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Restore
