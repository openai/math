module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Pulse


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Memory codec

A shift register with through-gains. Measured round-trip factors are
units in sharp norm, and the memory has fixed depth. Can normalize
with cumulative products down the rows.
-/

namespace StableCascade.ControllerOperation.Register

open Analysis.AsymptoticField RegularStages ResponseSwitch
open scoped FastCol

/-! ### Tape coding -/

variable {d : ℕ}

namespace Raw

variable {m : Dim}

abbrev Row (m : Dim) := (m.Y → ℝ) × (m.U → ℝ)

def wrap (s : m.d = d) (f : Fin (d + 1) → Row m) (j : m.Cell) : ℝ :=
  let r := f (Fin.cast (congrArg Nat.succ s) j.1)
  Sum.elim r.1 r.2 j.2

def lines (s : m.d = d) (f : m.Cell → ℝ) (k : Fin (d + 1)) : Row m :=
  let j := Fin.cast (congrArg Nat.succ s.symm) k
  (fun r => f (j, .inl r), fun r => f (j, .inr r))

end Raw

variable [Scale] {b : ℕ → Dim} (s : ∀ i, (b i).d = d)

abbrev Row (b : ℕ → Dim) := (Y b).X × (U b).X
abbrev Lines (b : ℕ → Dim) (d : ℕ) := Fin (d + 1) → Row b
fast_pair 𝓡 (Lines b d)
fast_instances (Lines b d) [TopologicalSpace, AddCommMonoid, Module 𝓡 := NormedSpace.toModule]

def wrap : Lines b d →L[𝓡] (Tape b).X :=
  cLin _ _ fun i => Raw.wrap (s i)

def lines : (Tape b).X →L[𝓡] Lines b d :=
  cLin _ _ fun i => Raw.lines (s i)

lemma wrap_desc : LinDesc (wrap s) (fun i => Raw.wrap (s i)) := by
  apply LinDesc.contract
  · exact fun _ _ _ => funext (by rintro ⟨k, r | r⟩ <;> rfl)
  · exact fun _ _ _ => funext (by rintro ⟨k, r | r⟩ <;> rfl)
  intro i f
  apply (pi_norm_le_iff_of_nonempty _).mpr
  rintro ⟨k, r⟩
  let j := Fin.cast (congrArg Nat.succ (s i)) k
  refine le_trans ?_ (norm_le_pi_norm f j)
  cases r with
  | inl r => exact (norm_le_pi_norm (f j).1 r).trans (le_max_left _ _)
  | inr r => exact (norm_le_pi_norm (f j).2 r).trans (le_max_right _ _)

lemma lines_desc : LinDesc (lines s) (fun i => Raw.lines (s i)) := by
  apply LinDesc.contract
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  intro i f
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro k
  exact max_le ((pi_norm_le_iff_of_nonempty _).mpr fun _ => norm_le_pi_norm f _)
    ((pi_norm_le_iff_of_nonempty _).mpr fun _ => norm_le_pi_norm f _)

lemma wrap_lines (t) : wrap s (lines s t) = t :=
  ((wrap_desc s).rep ((lines_desc s).rep (represents_reprSeq t))).eq_of_eq (represents_reprSeq t)
    (holds_of_all fun _ => funext (by rintro ⟨k, r | r⟩ <;> rfl))

lemma lines_wrap (t) : lines s (wrap s t) = t :=
  ((lines_desc s).rep ((wrap_desc s).rep (represents_reprSeq t))).eq (represents_reprSeq t)

open Boot.Queue (push)

omit [Scale] in
private lemma push_raw {m : Dim} (s : m.d = d) (y : m.Y → ℝ) (u : m.U → ℝ) (t) :
    Raw.lines s (m.shift y u t) = push (y, u) (Raw.lines s t) := by
  subst d
  funext k
  cases k using Fin.cases <;> rfl

omit [Scale] in
private lemma head_raw {m : Dim} (s : m.d = d) (y : m.Y → ℝ) (t) :
    Raw.lines s (m.head y t) = Boot.Queue.head y (Raw.lines s t) := by
  subst d
  funext k
  cases k using Fin.cases <;> rfl

lemma lines_shift (y u q) : lines s (shift b (y, u, q)) = push (y, u) (lines s q) := by
  have through := (lines_desc s).rep ((shift_desc b).rep ((represents_reprSeq y).prod
    ((represents_reprSeq u).prod (represents_reprSeq q))))
  simp only [push_raw] at through
  refine through.eq ?_
  intro k
  cases k using Fin.cases with
  | zero => exact (represents_reprSeq y).prod (represents_reprSeq u)
  | succ j => exact (lines_desc s).rep (represents_reprSeq q) j.castSucc

lemma lines_head (y q) : lines s (head b (y, q)) = Boot.Queue.head y (lines s q) := by
  have through := (lines_desc s).rep
    ((head_desc b).rep ((represents_reprSeq y).prod (represents_reprSeq q)))
  simp only [head_raw] at through
  refine through.eq ?_
  have r := (lines_desc s).rep (represents_reprSeq q)
  intro k
  cases k using Fin.cases with
  | zero => exact (represents_reprSeq y).prod (r 0).snd
  | succ j => exact (r j.castSucc).fst.prod (r j.succ).snd

/-! ### Gain tables -/

/-- Shift a tape of gains: insert the all-ones row. -/
def prior (x : (Tape b).X) := shift b (cones, cones, x)

/-- Assemble head gains, inserting ones on the current reading. -/
def eye (x : (Tape b).X) := head b (cones, x)

lemma lines_ext {x y} (h : ∀ k, lines s x k = lines s y k) : x = y :=
  Function.LeftInverse.injective (wrap_lines s) (funext h)

def rowMul (r t : Row b) : Row b := (chad r.1 t.1, chad r.2 t.2)

abbrev diag (x : (Tape b).X) : (Tape b).X →L[𝓡] (Tape b).X := chad x

lemma lines_diag (x y k) : lines s (diag x y) k = rowMul (lines s x k) (lines s y k) :=
  have u := (lines_desc s).rep (represents_reprSeq x) k
  have v := (lines_desc s).rep (represents_reprSeq y) k
  ((lines_desc s).rep ((represents_reprSeq x).chad (represents_reprSeq y)) k).eq
    ((u.fst.chad v.fst).prod (u.snd.chad v.snd))

include s in
lemma prior_shift (v y u x) :
    diag (prior v) (shift b (y, u, x)) = shift b (y, u, diag v x) := by
  refine lines_ext s fun k => ?_
  rw [lines_diag, prior, lines_shift, lines_shift, lines_shift]
  cases k using Fin.cases with
  | zero => exact Prod.ext (cones_chad _) (cones_chad _)
  | succ k => exact (lines_diag s _ _ k.castSucc).symm

include s in
lemma eye_head (v y x) :
    diag (eye v) (head b (y, x)) = head b (y, diag v x) := by
  refine lines_ext s fun k => ?_
  rw [lines_diag, eye, lines_head, lines_head, lines_head]
  have sensor k := congrArg Prod.fst (lines_diag s v x k).symm
  have control k := congrArg Prod.snd (lines_diag s v x k).symm
  refine Prod.ext ?_ (control k)
  cases k using Fin.cases with
  | zero => exact cones_chad _
  | succ k => exact sensor k.castSucc

lemma prior_unit {x : (Tape b).X} (hx : LaneUnit x) : LaneUnit (prior x) := by
  intro k
  have v := represents_reprSeq x
  let read i := (b i).shift (fun _ => 1) (fun _ => 1) (reprSeq x i)
  have packed : Represents read (prior x) :=
    (shift_desc b).rep (represents_cones.prod (represents_cones.prod v))
  have source (i) (k : (b i).Cell) :
      ∃ j, read i k = 1 ∨ read i k = reprSeq x i j := by
    obtain ⟨k, r⟩ := k
    cases k using Fin.cases with
    | zero => exact ⟨(0, r), .inl (by cases r <;> rfl)⟩
    | succ j => exact ⟨(j.castSucc, r), .inr rfl⟩
  choose j e using fun i => source i (reprSeq k i)
  have out := packed.cget (represents_reprSeq k)
  rcases holds_or.mp (holds_of_all e) with h | h
  · rw [out.eq_of_eq Represents.one h, norm_one]
  · rw [out.eq_of_eq (v.cget (Ultra.represents_mk j)) h]
    exact hx _

include s in
/-- Cumulative inverse through-gains: on each row, inverse of the product of
through-gains up to and including that row. -/
lemma correction {g : (Tape b).X} (hg : LaneUnit g) :
    ∃ v, LaneUnit v ∧ diag v g = prior v := by
  let step v := diag (laneInv g) (prior v)
  have line v k : lines s (step v) k =
      rowMul (lines s (laneInv g) k) (push (cones, cones) (lines s v) k) := by
    rw [← lines_shift]; exact lines_diag ..
  -- Solve for successively more rows; delay depth is standard.
  have rows (n) :
      ∃ v, LaneUnit v ∧ ∀ k : Fin (d + 1), k.val < n → lines s v k = lines s (step v) k := by
    induction n with
    | zero => exact ⟨cones, LaneUnit.ones, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨v, hv, h⟩ := ih
      refine ⟨step v, hg.inv.prod (prior_unit hv), fun k t => ?_⟩
      rw [line, line]
      refine congrArg (rowMul _) ?_
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact h k.castSucc (Nat.lt_of_succ_lt_succ t)
  obtain ⟨v, hv, e⟩ := rows (d + 1)
  have fix : v = step v := lines_ext s fun k => e k k.isLt
  refine ⟨v, hv, ?_⟩
  rw [chad_comm]
  nth_rw 1 [fix]
  exact hg.cancel_inv _

lemma norm_diag {x : (Tape b).X} (h : ‖x‖ ≤ 1) : ‖diag x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ =>
    (chad_desc.bound ..).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-! ### The implementation -/

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace 𝓡 Q]

section
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  {f : X →L[𝓡] Q} {g : Q →L[𝓡] Z} {C : ℝ}

lemma pinch (h : ‖g‖ ≤ C) (k : ‖f‖ ≤ 1) : ‖g ∘L f‖ ≤ C :=
  (g.opNorm_comp_le f).trans ((mul_le_of_le_one_right (norm_nonneg _) k).trans h)

lemma pinch' (h : ‖g‖ ≤ 1) : ‖g ∘L f‖ ≤ ‖f‖ :=
  (g.opNorm_comp_le f).trans (mul_le_of_le_one_left (norm_nonneg _) h)

end

include s in
/-- Codec for a round trip (write at current slot, read at next).
In the command, `openHead` lets us precompose before programming
the matrix: it corrects for the cumulative gains.
-/
theorem implement (take : Q →L[𝓡] (Tape b).X) (send : (Tape b).X →L[𝓡] Q)
    (g) (hg : LaneUnit g) (he : ∀ x, take (send x) = diag g x) :
    ∃ (slots : Boot.Queue 𝓡 (Y b).X (U b).X Q d)
      (openHead : (Tape b).X →L[𝓡] Lines b d),
      ‖slots.read‖ ≤ ‖take‖ ∧ ‖slots.write‖ ≤ ‖send‖ ∧
      ‖openHead‖ ≤ 1 ∧ NearlyInternal openHead ∧
      (∀ y q, openHead (head b (y, take q)) = Boot.Queue.head y (slots.read q)) ∧
      (∀ y u q, send (shift b (y, u, take q)) = slots.next (y, u) q) := by
  obtain ⟨v, hv, h⟩ := correction s hg
  have p := prior_unit hv
  let read := (lines s ∘L diag v) ∘L take
  let write := send ∘L (diag (laneInv (prior v)) ∘L wrap s)
  let see := lines s ∘L diag (eye v)
  refine ⟨⟨read, write, ?_⟩, see, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change lines s (diag v (take (send (diag _ (wrap s x))))) = x
    rw [he, ← chad_assoc, h, p.cancel_inv, lines_wrap]
  · exact pinch' (pinch (lines_desc s).norm (norm_diag hv.norm.le))
  · exact pinch le_rfl (pinch (norm_diag p.inv.norm.le) (wrap_desc s).norm)
  · have hf : ‖eye v‖ ≤ 1 :=
      ((head_desc b).bound _).trans (max_le LaneUnit.ones.norm.le hv.norm.le)
    exact pinch (lines_desc s).norm (norm_diag hf)
  · exact (lines_desc s).ni.comp (ni_chad.comp
      ((NearlyInternalOn.const (eye v)).prod NearlyInternalOn.id)
        (fun _ _ => trivial)) (fun _ _ => trivial)
  · intro y q
    exact (congrArg (lines s) (eye_head s v y (take q))).trans (lines_head ..)
  · intro y u q
    change _ = send (diag _ (wrap s (push (y, u) (lines s (diag v (take q))))))
    rw [← lines_shift, wrap_lines, ← prior_shift s, p.inv_cancel]

end StableCascade.ControllerOperation.Register

/-!
## Programming the memory law

At a film meeting the conditions of `queue_unit`, we have the
round-trip gain: how much signal on the issued queue pilot would be
read back after arrival (if coming into the same film). Even allowing
interventions, it's a unit, by the hall credit rule.

So given any law in budget we can choose target Lit coefficients.
If these coefficients are hit and the queue pilot and reading map
are unchanged, the new film is programmed with that law.
-/

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport Width Budget
open scoped FastCol DelayedFeedback.FastGL

/-- Divide by a global gain, keeping the result strictly inside the unit ball. -/
lemma prescale [Scale] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {x : X} {k : 𝓡} (h : ‖x‖ < ‖k‖) : ∃ y : X, ‖y‖ < 1 ∧ k • y = x := by
  have p := (norm_nonneg x).trans_lt h
  refine ⟨k⁻¹ • x, ?_, smul_inv_smul₀ (norm_pos_iff.mp p) _⟩
  rwa [norm_smul, norm_inv, inv_mul_lt_iff₀ p, mul_one]

section
wvariable Gates

lemma aboard [Credit] {a k s x y} (h : (Gates.mint a k s).At x y)
    (g : Gloss x.val) : Seat a k s y.val :=
  h.val ▸ Credit.mint h.ok g

lemma landing {leg} {m : Method leg} {a k} {s : Signs k} (f : Fare m)
    {x y} (h : (m.ride k).At x y)
    (g : Seat a k s x.val.2) :
    Seat a k s y.val :=
  h.val ▸ g.ride f ((f.ok ..).mp h.ok).1

wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps Express Fleet
  WakeConstruction.Palette Activation.Engine PortObservation.Op Gates

lemma polish {m f} (h : Valid m f) (v : Velvet f.fog.l.val) :
    Gloss f.mintIn.val :=
  ⟨v, _, h.exit.ok, congrArg (fun z : (Fax ×ₚ Batch .send .sign).X => z.1) h.exit.val⟩

variable [Credit]

lemma analog_unit [ExpressLaw] {m f} (h : Valid m f) (v : Velvet f.fog.l.val) :
    LaneUnit f.analog.val := by
  have seat := aboard h.mintA (polish h v)
  have arr := landing ExpressLaw.thru (shipM_at.mp h.land2).analog seat
  have vol := Credit.read h.analog.ok (by decide) arr
  rw [← h.analog.val]
  exact fun j => (vol j).2

lemma queue_seat [FleetLaw] {m f} (h : Valid m f) (v : Velvet f.fog.l.val) :
    Seat .late .queue (blank _) f.issue.r.val :=
  landing FleetLaw.i (ship2_at.mp h.issue).queue
    (landing FleetLaw.s (ship1_at.mp h.pass).queue
      (aboard h.mintQ (polish h v)))

lemma queue_unit [FleetLaw] [Bid] {m f} (h : Valid m f) (v : Velvet f.fog.l.val) :
    LaneUnit (unzip f f.issue.r.val) := by
  have arr := Seat.ride (l := .arrive) (queue_seat h v) FleetLaw.a
    ((dispatch0.ok _).mp h.land.ok).1
  obtain ⟨m, e, b, -⟩ := Bid.read.mp h.micRead.ok
  have ok : (Gates.read .late .queue).Ok
      (f.fog.val, f.enter.val, f.flash.val, Pulse.load f f.issue.r.val) :=
    Bid.read.mpr ⟨m, e, b, arr.cap⟩
  exact fun j => (Credit.read ok (by decide) arr j).2

end

variable [p : Params]

wvariable Activation.Screens FleetLaw CapsuleExposure.Regular

open RegularStages.Arrow in
private lemma take [Separated p] {f} (e : Pulse.Empty f) :
    ∃ m : Store.X →L[𝓡] (Tape panel).X, ‖m‖ ≤ fee 940 ∧ ∀ x, unzip f x = m x := by
  let R : Store ⇝ Batch .accept .queue :=
    (Fleet.a.ride .queue).comp ((const f.air0.val).prod Arrow.id)
  let S : Batch .accept .queue ⇝ Tape panel :=
    (Gates.read .late .queue).comp <|
      (const f.fog.val).prod <| (const f.enter.val).prod <|
        (const f.flash.val).prod Arrow.id
  have A : R.Reg (fee 929.35) :=
    (FleetLaw.a.reg _).pre1 ((reg_const _).prod reg_id)
  have B : S.Reg (fee 929.34) :=
    (Regular.read ..).reg.pre1 <| (reg_const _).prod <| (reg_const _).prod <|
      (reg_const _).prod reg_id
  have bill : (S.comp R).Reg (fee 940) := (B.comp A).mono (by trop [])
  have call x : (S.comp R).At (0, x) (0, unzip f x) := by
    have a : R.At (0, x) (0, Pulse.load f x) :=
      (e.arrival 0 x).comp ⟨⟨trivial, trivial⟩, rfl⟩
    have b : S.At (0, Pulse.load f x) (0, unzip f x) :=
      (e.reading 0 0 0 x).comp ⟨⟨trivial, trivial, trivial, trivial⟩, rfl⟩
    exact b.comp a
  obtain ⟨m, h, b⟩ := bill.slope (call 0).ok
  exact ⟨m, b, fun x => (call x).vel.symm.trans (congrFun h x)⟩

wvariable Width.Poly

/-- If this bank is achieved in any film with the same
round-trip data, the law is programmed there. -/
structure Target (L : MemoryLaw) (f : Film) (m : (Bank panel).X) : Prop where
  within : Within m
  hit (g : Film) : ctrl panel g.lit.val = m →
    unzip g = unzip f → g.issue.r.val = f.issue.r.val →
    Programmed g L

open Register

wvariable Express Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
  WakeConstruction.Palette Activation.Engine PortObservation.Op
  Bid Legacy Credit Width.Delayed HookRating

/-- Pay the controller. This includes realizing the CLM on *all* inputs
by actual multiplication at internal entries, using NI of the law. -/
lemma target [Separated p] {m f} (h : Valid m f) (v : Velvet f.fog.l.val)
    {L : MemoryLaw} (l : DelayedFeedback.Allowed glp L) :
    ∃ bank, Target L f bank := by
  have e := Pulse.empty h
  obtain ⟨t, nt, ht⟩ := take e
  let w : (Tape panel).X →L[𝓡] Store.X := (send .queue).flip f.issue.r.val
  have wv : ‖w‖ ≤ fee 940 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x =>
      (send_le (k := .queue) x f.issue.r.val).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right e.issue (norm_nonneg _)
  -- Transport from the issued packets through the next arrival, evaluated here
  -- on the same-slot exterior. This will be the right return map at a station.
  have see (x) : t (w x) = chad (unzip f f.issue.r.val) x :=
    (ht _).symm.trans ((e.send ..).trans (chad_comm ..))
  obtain ⟨slots, openHead, read_fee, write_fee, norm, open_ni, face, tail⟩ :=
    implement Delayed.delay t w _ (queue_unit h v) see
  -- On packed entries, the matrix for this law needs to undo gain scaling first.
  let raw : (Tape panel).X →L[𝓡] (U panel).X := L ∘L openHead
  have ni : NearlyInternal raw := l.2.comp open_ni (fun _ _ => trivial)
  obtain ⟨a, ha, b⟩ := exists_cmat HookRating.tape
    (I := fun i => (panel i).U) raw ni
  have small : ‖a‖ < ‖controlGain‖ := by
    refine (b.trans (pinch l.1 norm)).trans_lt ?_
    rw [controlGain, norm_cpowN, Real.exp_lt_exp]
    change 100 * (vp 931 + vp 938.5) < _
    separate
  -- Pay this table after dividing by the fixed high-gain factor.
  obtain ⟨d, bounded, rfl⟩ := prescale small
  refine ⟨d, within_of_small bounded, ?_⟩
  intro g m read issue
  refine ⟨slots, read_fee.trans nt, write_fee.trans wv, ?_, ?_⟩
  · intro y x
    simp only [read, ht, command, m]
    erw [← face]
    simp only [map_smul] at ha
    exact DFunLike.congr_fun ha _
  · intro y u x
    simp only [issue, read, ht]
    exact tail y u x

end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes
