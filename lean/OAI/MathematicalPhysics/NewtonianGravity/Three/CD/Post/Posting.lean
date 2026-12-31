module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post.Station

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post
open NC Filter Two Final
open Lab (pick)

variable {α : Type} {C : Ctx α} {m : NC.Mode}

/-- Posting data for both sides. `count` specifies the final momentum
(relative to a fine grid). -/
structure Posting (d : ℕ) where
  bit : Bool
  pay : Bool → Words d
  parts : Bool → Parts d
  count : Bool → Fin d → ℤ

namespace Posting

variable {d : ℕ} {x : α → Posting d}

def tuple (x : Posting d) := (x.bit, x.pay, x.parts, x.count)

instance : Encode (Posting d) := .via tuple

@[nc] lemma runs_mk {b p f count}
    (hb : Runs m C b) (hp : Runs m C p) (hf : Runs m C f) (hc : Runs m C count) :
    Runs m C (fun a => mk (d := d) (b a) (p a) (f a) (count a)) :=
  hb.pair (hp.pair (hf.pair hc))

private lemma runs_tuple (h : Runs m C x) : Runs m C (fun a => (x a).tuple) := h

@[nc] lemma runs_bit (hx : Runs m C x) :
    Runs m C (fun a => bit (x a)) :=
  (runs_tuple hx).fst

@[nc] lemma runs_pay (hx : Runs m C x) :
    Runs m C (fun a => pay (x a)) :=
  (runs_tuple hx).snd.fst

@[nc] lemma runs_parts (hx : Runs m C x) :
    Runs m C (fun a => parts (x a)) :=
  (runs_tuple hx).snd.snd.fst

@[nc] lemma runs_count (hx : Runs m C x) :
    Runs m C (fun a => count (x a)) :=
  (runs_tuple hx).snd.snd.snd

end Posting

namespace Station

/-- Use a non-sliding axis for records. -/
def record (D : Dim) {A : CB.Alphabet D.d} {E : CB.Engine A} (l : Lab E) : Fin D.d :=
  if l.axis.val = 0 then ⟨1, D.two_le⟩ else ⟨0, NeZero.pos _⟩

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E} {K : Knobs}

lemma record_ne : record D l ≠ l.axis := by
  intro eq
  have : (record D l).val = l.axis.val := congrArg _ eq
  unfold record at this
  split at this <;> dsimp only at this <;> omega

def grid (K : Knobs) := ⌈K.hi 29500 + 1⌉₊

variable (t : Station D l K)

/-- Bit included in the provisional solve. -/
def tag (bit : Bool) : Bool := bit && !tiny K t.n t.step

def pos (s : Setting D) (x : Posting D.d) (side : Bool) : Words D.d :=
  post (record D l) (span K t.n) (t.base s side) (t.tag x.bit) (x.parts side)

/-- Provisional point. Takes a tag. -/
def rough (s : Setting D) (tag : Bool) : Lab.Cross D.d :=
  t.point s tag (t.base s)

/-- Momentum in units of P. -/
def mom (x : Posting D.d) (side : Bool) : Rn D.d :=
  fun i => x.count side i / (2 ^ (grid K * t.n))

def finalPoint (s : Setting D) (x : Posting D.d) : Lab.Cross D.d :=
  t.point s x.bit (t.pos s x)

/-- Final centers (position and momentum, in W units). -/
def centers (s : Setting D) (x : Posting D.d) : CE.Centers D.d where
  wide := t.pair x.bit (t.pos s x)
  narrow := (P K t.n t.step • t.mom x true, P K t.n t.step • t.mom x false)

lemma pick_narrow (s x side) :
    pick side (t.centers s x).narrow = P K t.n t.step • t.mom x side := by
  cases side <;> rfl

structure Good (s : Setting D) (x : Posting D.d) : Prop extends t.Safe s where
  split (side) : Split (80 * span K t.n) (t.reply side (t.rough s (t.tag x.bit)))
    (x.pay side) (x.parts side)
  accuracy (side) :
    dist (t.mom x side) (t.reply side (t.finalPoint s x)) ≤ scaleL t.n ^ (-(K.hi 29500 + 1))

structure Duo (s : Setting D) (x : Bool → Posting D.d) : Prop where
  good (b) : t.Good s (x b)
  bit (b) : (x b).bit = b
  parts : tiny K t.n t.step = true → (x true).parts = (x false).parts

namespace Good

variable {t} {s : Setting D} {x : Posting D.d} (g : t.Good s x)
include g

lemma prefix_pos (side) :
    first (79 * span K t.n) (t.pos s x side) = t.base s side :=
  basic_post _ (g.short side)

lemma short_pos (side) : Short (87 * span K t.n) (t.pos s x side) :=
  (g.split side).short_post (by have := D.hd; omega) g.size.span_size.1 (g.short side) _ _

lemma share (side) : ‖shareVec (80 * span K t.n) (x.parts side)‖ ≤ 1 / 32 :=
  (g.split side).norm_share (g.reply_small _ (g.mem _ _))

lemma complete :
    dist (t.centers s x).narrow (t.narrow (t.finalPoint s x)) ≤ scaleL t.n ^ (-K.hi 29500) := by
  refine dist_pc fun side => ?_
  rw [pick_narrow, ← reply_scale, dist_smul₀]
  pb g.size [g.accuracy side]

lemma momentum : ‖(t.centers s x).narrow‖ ≤ scaleL t.n ^ (-K.b / 3) := by
  have mem : t.finalPoint s x ∈ l.cross t.call := g.mem _ _
  refine (norm_le_norm_add_norm_sub (t.narrow (t.finalPoint s x)) _).trans ?_
  rw [← dist_eq_norm, dist_comm]
  pb g.size [g.small mem, g.complete] [] [K.one_le_hi 29500]

private lemma posted (b) :
    dist (t.pair b (t.pos s x)) (t.pair b (t.base s)) ≤ scaleL t.n ^ (-0.85 * K.A) := by
  refine dist_pc fun side => ?_
  rw [pick_pair, pick_pair, dist_write, pos]
  refine (mul_le_mul_of_nonneg_left (dist_post _ (g.short side)) Q_pos.le).trans ?_
  pb g.size [] [g.size.radix_lower 85]

private lemma tag_dist (b u) :
    dist (t.pair b u) (t.pair (t.tag b) u) ≤ scaleL t.n ^ (-0.825 * K.A) := by
  unfold tag
  cases eq : tiny K t.n t.step
  · simpa only [Bool.not_false, Bool.and_true, dist_self] using (g.size.pow.rpow_pos (-0.825 * K.A)).le
  simp only [Bool.not_true, Bool.and_false]
  refine dist_pc fun side => ?_
  rw [pick_pair, pick_pair, write, write, dist_add_right, dist_add_left,
    shift_false, dist_zero_right]
  exact (t.shift_small ..).trans (g.size.tiny_pitch eq)

private lemma move :
    dist (t.finalPoint s x) (t.rough s (t.tag x.bit)) ≤ scaleL t.n ^ (-0.82 * K.A) := by
  unfold finalPoint rough point
  rw [Prod.dist_eq]
  dsimp only
  refine max_le ?_ ((dist_triangle _ (t.pair x.bit (t.base s)) _).trans ?_)
  · rw [dist_self]
    exact (g.size.pow.rpow_pos _).le
  pb g.size [g.posted x.bit, g.tag_dist x.bit (t.base s)]

lemma err (side) :
    dist (t.mom x side)
        (value (80 * span K t.n) (x.pay side) + shareVec (80 * span K t.n) (x.parts side)) ≤
      1 / (32 * radix ^ (80 * span K t.n)) := by
  have mem : t.rough s (t.tag x.bit) ∈ l.cross t.call := g.mem _ _
  have lip := g.reply_lip side mem (g.move.trans (by pb g.size))
  have delta : dist (t.mom x side) (t.reply side (t.rough s (t.tag x.bit))) ≤
      1 / (1024 * radix ^ (80 * span K t.n)) := by
    refine (dist_triangle _ (t.reply side (t.finalPoint s x)) _).trans ?_
    pb g.size [g.accuracy side, lip, g.move, g.size.radix_upper 80 (by decide)]
      [] [K.one_le_hi 29500]
  refine (dist_triangle _ _ _).trans ((add_le_add delta (g.split side).err).trans ?_)
  est [one_le_radix_pow (80 * span K t.n)]

end Good

private lemma pair_step (slide : t.call = Lab.slider) (u) :
    t.pair true u - t.pair false u = (Pi.single l.axis (CE.pitch t.step), 0) := by
  simp [pair, write, shift, slide]

lemma Duo.toggle {t : Station D l K} {s} {x} (h : t.Duo s x) (slide : t.call = Lab.slider) :
    dist ((t.centers s (x true)).wide - (t.centers s (x false)).wide)
        (Pi.single l.axis (CE.pitch t.step), 0) ≤ scaleL t.n ^ (-0.01 * K.A) * CE.pitch t.step := by
  simp only [centers, h.bit]
  rw [← pair_step t slide (t.pos s (x false)), dist_sub_right]
  have size := (h.good true).size
  cases eq : tiny K t.n t.step
  · refine (dist_triangle _ (t.pair true (t.base s)) _).trans ?_
    rw [dist_comm (t.pair true (t.base s))]
    pb size [(h.good true).posted true, (h.good false).posted true] [size.not_tiny_pitch eq]
  · have same : t.pos s (x true) = t.pos s (x false) := by
      funext side
      simp [pos, tag, eq, h.parts eq]
    rw [same, dist_self]
    unfold CE.pitch scaleL
    positivity

/-! ## Choosing posting and computing centers -/

private lemma round {n : α → ℕ} {d : ℕ} {x : α → Rn d}
    (K : Knobs) (hn : Large C n) (hx : RunsR m C x) :
    ∃ z : α → Fin d → ℤ, Runs m C z ∧
      ∀ᶠ a in C.l, dist (fun i => z a i / (2 ^ (grid K * n a) : ℝ)) (x a) ≤
        scaleL (n a) ^ (-(K.hi 29500 + 1)) := by
  have pow : RunsR m C (fun a => (2 : ℝ) ^ (grid K * n a)) := by
    apply RunsQ.runsR; nc
  have hv (i : Fin d) : RunsR m C (fun a => x a i * 2 ^ (grid K * n a)) := by nc
  choose z hz eq using fun i => (hv i).intNear
  refine ⟨fun a i => z i a, .pi hz, ?_⟩
  filter_upwards [eventually_all.mpr eq] with a ha
  let w := (2 : ℝ) ^ (grid K * n a)
  have hw : 0 < w := pow_pos (by est) _
  have one : 1 ≤ scaleL (n a) := one_le_pow₀ one_le_two
  refine le_trans (b := w⁻¹) ?_ ?_
  · rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hw.le)).mpr fun i => ?_
    have e : |z i a - x a i * w| ≤ 0.51 := ha i
    change |(z i a : ℝ) / w - x a i| ≤ _
    est [e, hw]
  rw [Real.rpow_neg (zero_le_one.trans one)]
  apply inv_anti₀ (Real.rpow_pos_of_pos (one_pos.trans_le one) _)
  unfold w
  rw [mul_comm, pow_mul, ← Real.rpow_natCast _ (grid K)]
  exact Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil _)

namespace Easy

variable {t : α → Station D l K} {s : α → Setting D} {x : α → Posting D.d} {b : α → Bool}
variable (e : Easy C t)
include e

@[nc] lemma runs_tag (hb : Runs m C b) :
    Runs m C (fun a => tag (t a) (b a)) := by
  unfold tag
  nc

@[nc] lemma runs_pos (hs : Runs m C s) (hx : Runs m C x) :
    Runs m C (fun a => pos (t a) (s a) (x a)) := by
  unfold pos
  nc

@[nc] lemma runsR_rough (hs : Runs m C s) (hb : Runs m C b) :
    RunsR m C (fun a => rough (t a) (s a) (b a)) := by
  unfold rough
  nc

@[nc] lemma runsR_finalPoint (hs : Runs m C s) (hx : Runs m C x) :
    RunsR m C (fun a => finalPoint (t a) (s a) (x a)) := by
  unfold finalPoint
  nc

@[nc] lemma runsR_mom (hx : Runs m C x) (side) :
    RunsR m C (fun a => (t a).mom (x a) side) := by
  unfold mom
  refine RunsR.pi fun i => RunsQ.runsR ?_
  nc

lemma centers_runs (hs : Runs m C s) (hx : Runs m C x) :
    RunsR m C (fun a => ((t a).centers (s a) (x a)).wide) ∧
    RunsR m C (fun a => ((t a).centers (s a) (x a)).narrow) := by
  simp only [centers]
  constructor <;> nc

private lemma prepare_side (hs : Runs .nc C s) (safe : ∀ᶠ a in C.l, (t a).Safe (s a))
    (b side : Bool) :
    ∃ pay parts, Runs .nc C pay ∧ Runs .nc C parts ∧
      ∀ᶠ a in C.l, Split (80 * span K (t a).n)
        ((t a).reply side ((t a).rough (s a) b)) (pay a) (parts a) := by
  have mem : ∀ᶠ a in C.l, (t a).rough (s a) b ∈ l.cross (t a).call :=
    safe.mono fun _ h => h.mem _ _
  refine divide (e.reply_runs side (by nc) mem) (by nc) (by nc) ?_
  filter_upwards [safe, mem] with a h ha
  exact (h.reply_small side ha).trans (by est)

/-- Both alternatives are cheaply available. -/
lemma prepare (hs : Runs .nc C s) (safe : ∀ᶠ a in C.l, (t a).Safe (s a)) :
    ∃ x, Runs .nc C x ∧ ∀ᶠ a in C.l, (t a).Duo (s a) (x a) := by
  choose p f rp rf split using e.prepare_side hs safe
  let pay a b side := p b side a
  let parts a b side := f b side a
  have hp : Runs .nc C pay := .pi fun b => .pi (rp b)
  have hf : Runs .nc C parts := .pi fun b => .pi (rf b)
  let x a b : Posting D.d :=
    ⟨b, pay a ((t a).tag b), parts a ((t a).tag b), 0⟩
  have hx : Runs .nc C x := by unfold x; nc only [e, hp, hf]

  have new (b side) :
      RunsR .nc C (fun a => (t a).reply side ((t a).finalPoint (s a) (x a b))) :=
    e.reply_runs side (by nc) (safe.mono fun _ h => h.mem _ _)
  choose z rz eq using fun b side => round K e.large (new b side)
  let count a b side := z b side a
  have rc : Runs .nc C count := .pi fun b => .pi (rz b)

  refine ⟨fun a b => {x a b with count := count a b}, by nc only [hx, rc], ?_⟩
  filter_upwards [safe, eventually_all.mpr fun b => eventually_all.mpr (split b),
    eventually_all.mpr fun b => eventually_all.mpr (eq b)] with a h hsplit heq
  refine ⟨fun b => ⟨h, hsplit _, heq b⟩, fun _ => rfl, ?_⟩
  intro ht
  simp [x, tag, ht]

end Easy

/-! ## Reading between the sides

To recover from a split (j blocks of the far stripe and the payload
suffix after j blocks), we need both kinds of queries to the dynamics.

* Estimate mass. Use provisional position **exactly** on the near
  side, approximate by the available prefix on the far side. Use
  the crossed solve to predict the near momentum, hence read the missing
  payload prefix.
* With the whole payload, use the direct map to predict the far
  position. Read one more block than was available.

A small position channel and large momentum channel ensure the first
prediction is sufficiently accurate in the presence of losses in the
dynamics. Redundant, early encoding of mass ensures we can gain a
whole block on the second prediction.

Crucially we work with the **provisional** match throughout this
argument. We have its sliding tag in the near record; we can thus
form positions up to just the error of truncation of the far stripe.
We also have the high-bit parts on the near side; reading doesn't need
to reproduce the choice of those parts from an approximate match, and
the record bits themselves don't interfere with the provisional match.
-/

section
variable (s : Setting D) (x : Posting D.d) (side : Bool) (j : ℕ)

def farPrefix := first (j * span K t.n) (t.base s (!side))

private def guess : Param :=
  (l.j, estimate K D t.n (gainDigits K t.n t.step) side (t.base s side) (t.farPrefix s side j))

private def stripes (p : Bool) : Words D.d :=
  if p = side then t.base s side else t.farPrefix s side j

private def across : Lab.Cross D.d :=
  (t.guess s side j, t.pair (t.tag x.bit) (t.stripes s side j))

private def along : Loc D.d :=
  (t.guess s side j, t.write side (t.tag x.bit) (t.base s side),
    P K t.n t.step •
      (value (80 * span K t.n) (x.pay side) + shareVec (80 * span K t.n) (x.parts side)))

private def predictPay :=
  t.reply side (t.across s x side j) - shareVec (80 * span K t.n) (x.parts side)

private def fromWide (p bit : Bool) (q : Rn D.d) :=
  (Q K t.n t.step)⁻¹ • (q - (pick p t.origin + t.shift p bit))

private def predictFar :=
  t.fromWide (!side) (t.tag x.bit) (t.direct side (t.along s x side j))

private lemma from_write (b u) :
    t.fromWide side b (t.write side b u) = value (87 * span K t.n) u := by
  rw [fromWide, write, add_sub_cancel_left]
  exact inv_smul_smul₀ Q_pos.ne' _

end

namespace Good

variable {t} {s : Setting D} {x : Posting D.d} (g : t.Good s x)
variable (side : Bool) {j : ℕ}
include g

private lemma guess_err (hj : j ≤ 79) :
    dist (t.guess s side j) (t.param s) ≤ scaleL t.n ^ (-(0.01 * j + 0.014) * K.A) := by
  rw [guess, param, Prod.dist_eq]
  dsimp only
  rw [dist_self, max_eq_right dist_nonneg]
  refine (estimate_basic K g.room g.size.gainDigits_le g.fits side).trans ?_
  pb g.size [] [g.size.mass_lower j hj]

private lemma across_err (hj : j ≤ 79) :
    dist (t.across s x side j) (t.rough s (t.tag x.bit)) ≤
      scaleL t.n ^ (-(0.01 * j + 0.00001) * K.A) := by
  rw [across, rough, point, Prod.dist_eq]
  dsimp only
  refine max_le ((g.guess_err side hj).trans (by pb g.size)) (dist_pc fun p => ?_)
  rw [pick_pair, pick_pair, dist_write]
  have eq : first (j * span K t.n) (t.stripes s side j p) = first (j * span K t.n) (t.base s p) := by
    unfold stripes
    split
    · rename_i e; rw [e]
    · rename_i ne
      rw [farPrefix, first_first le_rfl, show (!side) = p from by
        cases side <;> cases p <;> first | rfl | contradiction]
  refine (mul_le_mul_of_nonneg_left (dist_value ?_ _ _ eq) Q_pos.le).trans ?_
  · exact Nat.mul_le_mul_right _ (by omega)
  pb g.size [] [g.size.radix_lower j]

private lemma predict_pay (hj : j ≤ 79) :
    t.across s x side j ∈ l.cross t.call ∧
      dist (t.predictPay s x side j) (value (80 * span K t.n) (x.pay side)) ≤
        1 / (8 * radix ^ (j * span K t.n)) := by
  have err := g.across_err side hj
  have small : dist _ _ ≤ scaleL t.n ^ (-0.000001 * K.A) := err.trans (by pb g.size)
  refine ⟨g.near small, ?_⟩
  have lip := g.reply_lip side (z := t.rough s (t.tag x.bit)) (g.mem ..) small
  rw [predictPay, ← dist_add_right _ _ (shareVec (80 * span K t.n) (x.parts side)), sub_add_cancel]
  refine (dist_triangle _ (t.reply side (t.rough s (t.tag x.bit))) _).trans ?_
  pb g.size [lip, err, (g.split side).err, g.size.radix_upper j (by omega)]
    [g.size.radix_lower 80] [show (j : ℝ) ≤ 79 from by exact_mod_cast hj]

private lemma along_err (hj : j ≤ 78) :
    dist (t.along s x side j) (t.loc side (t.rough s (t.tag x.bit))) ≤
      scaleL t.n ^ (-(0.01 * j + 0.014) * K.A) := by
  rw [along, loc, Prod.dist_eq]
  dsimp only
  refine max_le (g.guess_err side (by omega)) ?_
  rw [Prod.dist_eq]
  dsimp only
  refine max_le ?_ ?_
  · rw [rough, point, pick_pair, dist_self]
    exact (g.size.pow.rpow_pos _).le
  rw [dist_comm, ← reply_scale, dist_smul₀]
  pb g.size [(g.split side).err] [g.size.radix_lower 80] [show (j : ℝ) ≤ 78 from by exact_mod_cast hj]

private lemma predict_far (hj : j ≤ 78) :
    t.along s x side j ∈ t.domain side ∧
      dist (t.predictFar s x side j) (value (87 * span K t.n) (t.base s (!side))) ≤
        1 / (8 * radix ^ ((j + 1) * span K t.n)) := by
  have mem : t.rough s (t.tag x.bit) ∈ l.cross t.call := g.mem _ _
  have err := g.along_err side hj
  have small : dist _ _ ≤ scaleL t.n ^ (-0.000001 * K.A) := err.trans (by pb g.size)
  refine ⟨g.reaches side mem small, ?_⟩
  have lip := g.direct_lip side mem small
  rw [predictFar, ← t.from_write (!side) (t.tag x.bit), fromWide, fromWide, dist_smul₀, dist_sub_right]
  rw [show t.write (!side) (t.tag x.bit) (t.base s (!side)) =
    pick (!side) (t.rough s (t.tag x.bit)).2 from (pick_pair ..).symm]
  pb g.size [lip, err, g.size.radix_upper (j + 1) (by omega)] []
    [show (↑(j + 1) : ℝ) = j + 1 from Nat.cast_add_one j]

end Good

namespace Easy

variable {t : α → Station D l K} {s : α → Setting D} {x : α → Posting D.d}
variable (e : Easy C t) (g : ∀ᶠ a in C.l, (t a).Good (s a) (x a)) (side : Bool)
include e g

lemma read
    (r : Runs .nc C (fun a => (t a).pos (s a) (x a) side (record D l))) :
    Runs .nc C (fun a => (t a).tag (x a).bit) ∧ Runs .nc C (fun a => (x a).parts side) := by
  unfold pos at r
  exact recover_post _ (by nc) r (g.mono fun _ h => h.short side)

section
variable (near : Runs .nc C (fun a => (t a).base (s a) side))
variable (bit : Runs .nc C (fun a => (t a).tag (x a).bit))
variable (parts : Runs .nc C (fun a => (x a).parts side))
variable {j : ℕ} (far : Runs .nc C (fun a => (t a).farPrefix (s a) side j))
include near far

omit g in
private lemma guess_runs :
    RunsR .nc C (fun a => (t a).guess (s a) side j) := by
  unfold guess
  exact RunsR.pair e.spin (by nc)

include bit parts

private lemma get_pay (hj : j ≤ 79)
    (tail : Runs .nc C (fun a => rest (j * span K (t a).n) ((x a).pay side))) :
    Runs .nc C (fun a => (x a).pay side) := by
  have query : RunsR .nc C (fun a => (t a).across (s a) (x a) side j) := by
    unfold across stripes
    nc [e.guess_runs side near far]
  have obs := e.reply_runs side query (g.mono fun _ h => (h.predict_pay side hj).1)
  have pred : RunsR .nc C (fun a => (t a).predictPay (s a) (x a) side j) := by
    unfold predictPay
    nc
  refine Post.runs_join (by nc) (by nc) ?_ tail
  exact readback pred (by nc) (by nc) (g.mono fun _ h =>
    ⟨Nat.mul_le_mul_right _ (by omega), (h.predict_pay side hj).2⟩)

private lemma gain (hj : j ≤ 78) (pay : Runs .nc C (fun a => (x a).pay side)) :
    Runs .nc C (fun a => (t a).farPrefix (s a) side (j + 1)) := by
  have query : RunsR .nc C (fun a => (t a).along (s a) (x a) side j) := by
    unfold along
    nc [e.guess_runs side near far]
  have obs := e.direct_runs side query (g.mono fun _ h => (h.predict_far side hj).1)
  have pred : RunsR .nc C (fun a => (t a).predictFar (s a) (x a) side j) := by
    unfold predictFar fromWide
    exact RunsR.smul (RunsQ.runsR (by nc)) (by nc)
  unfold farPrefix
  exact readback pred (by nc) (by nc) (g.mono fun _ h =>
    ⟨Nat.mul_le_mul_right _ (by omega), (h.predict_far side hj).2⟩)

end

variable (head : Runs .nc C (fun a => (s a).head))
include head

lemma both
    (near : Runs .nc C (fun a => (t a).base (s a) side))
    (far : Runs .nc C (fun a => (t a).base (s a) (!side))) :
    Runs .nc C s := by
  have pair : Runs .nc C (fun a => (t a).base (s a)) := by
    refine Runs.pi fun p => ?_
    cases side <;> cases p
    · exact near
    · exact far
    · exact far
    · exact near
  have got : Runs .nc C (fun a => unpack K (t a).n (gainDigits K (t a).n (t a).step)
      (s a).head ((t a).base (s a))) := by nc
  exact got.congr (g.mono fun _ h => unpack_basic K h.room _ h.fits)

lemma recover {j : ℕ} (hj : j ≤ 79)
    (near : Runs .nc C (fun a => (t a).pos (s a) (x a) side))
    (far : Runs .nc C (fun a => (t a).farPrefix (s a) side j))
    (tail : Runs .nc C (fun a => rest (j * span K (t a).n) ((x a).pay side))) :
    Runs .nc C s := by
  obtain ⟨bit, parts⟩ := e.read g side (near.eval _)
  have stripe : Runs .nc C (fun a => (t a).base (s a) side) :=
    (runs_first (n := fun a => 79 * span K (t a).n) (by nc) near).congr
      (g.mono fun _ h => h.prefix_pos side)
  have pay := e.get_pay g side stripe bit parts far hj tail
  have progress (i : ℕ) (lo : j ≤ i) (hi : i ≤ 79) :
      Runs .nc C (fun a => (t a).farPrefix (s a) side i) := by
    induction i, lo using Nat.le_induction with
    | base => exact far
    | succ i _ ih => exact e.gain g side stripe bit parts (ih (by omega)) (by omega) pay
  exact e.both g side head stripe
    ((progress 79 hj le_rfl).congr (g.mono fun _ h => (h.short (!side)).first))

end Easy
end Station
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post
