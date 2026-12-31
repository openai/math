module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Join
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

/-!
# Terminal wing

The wing is built from

* precision steers;
* dial blocks, using a passage followed by its reverse with a dial in
  between;
* spacers (windings joining neighboring pieces).

For design we have a simple calculus. Move between centers, transporting
frames and adding dial responses by linear algebra. At the end we realize
the model accurately (in the leg calculus, not yet requiring genuine
trajectories): in particular the terminal frame is attained to high
precision with all dials at their nominal values.

We use a shared spacer parameter; at design time it's zero, and at the
end we give all spacers the same winding, chosen to reach the target
for total attenuation cost.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal

open Ul Leg
open scoped Gauge Pair Close UProd FastNormed

/-! ## Allocating the attenuation -/

def steerCost : ℚ := 25.5 * prec

/-- Total cost at a trial spacer exponent `a`. Zero or more dial blocks,
alternating with steering (starting and ending with steering). There are
two spacers per dial. -/
def budget (a : ℚ) : ℕ → ℚ
  | 0 => steerCost
  | n+1 => steerCost + (2.5 * ell n + budget a n + 2.5 * a) + 2.5 * a

def spacer : ℚ := (cost - budget 0 m) / (2 * m * 2.5)

lemma spacer_gt : prec < spacer := by decide +kernel

lemma budget_eq : budget spacer m = cost := by decide +kernel

/-! ## Paths -/

variable [World]

/-- Parameters: ((dials, spin), spacer). -/
abbrev Params := (Dials × ℝ) × Pair

abbrev Point := Ul (Params × Dock)

abbrev Mat := Ul Pair.End

abbrev Vec := Ul Pair

abbrev Responses := Fin m → Vec

def axis (i : Fin m) : Point :=
  pair (pair (pair (basis i) 0) 0) 0

def spin (p : Ul Params) := p.fst.snd

lemma axis_bound (i : Fin m) : un (axis i) ≼⟦⊥⟧ 1 := by
  unfold axis
  trop [norm_basis i]

structure Config extends Clock where
  T : Setup
  good : T.Good
  detect : T.Detect
  steer : Frame.CanSteer T
  u : Ul ℝ
  near : u - 1 ≺⟦⊥⟧ 1

namespace Config

variable (c : Config)

structure Loaded (p : Ul Params) : Prop where
  dials : Filled c.toClock p.fst.fst
  mesh : UMesh p.snd
  size : p.snd.fst * p.snd.snd ≍⟦c.g⟧ c.s (2.5 * spacer)

def here (x : Vec) : Point :=
  atZero (pair (pair (nominal c.toClock) c.u) 0) x

variable {E : Type*} [NormedAddCommGroup E]

/-- Fine accuracy. -/
abbrev Fine (a b : Ul E) := un (a - b) ≼⟦c.g⟧ c.s prec

/-- Model the output at `a`:
endpoint and matrices with fine accuracy,
dial responses with infinitesimal accuracy.
Also keep track of attenuation cost after setting all the dial
and spacer parameters to mesh points. -/
structure Realizes (a : Point) (y : Vec) (M N : Mat) (V : Responses)
    (q : ℚ) (L : Leg Params) : Prop where
  valid : L.Valid c.l a
  center : c.Fine (L.center a) y
  east : c.Fine (L.east a) M
  north : c.Fine (L.north a) N
  response (i : Fin m) : ud L.center a (axis i) ≈⟦⊥⟧ V i
  wet {b} : b ≈⟦c.l⟧ a → c.Loaded b.fst →
    L.Wet c.T (spin b.fst) b ∧ L.q b ≍⟦c.g⟧ c.s q

/-- The model path from x to y is realizable. -/
def Route (x y : Vec) (M N : Mat) (V : Responses) (q : ℚ) : Prop :=
  ∃ L, c.Realizes (c.here x) y M N V q L

variable {x y z : Vec} {M N M' N' : Mat} {V V' : Responses}
    {q q' : ℚ} {L R J : Leg Params}

lemma fine_small : c.s prec ≺⟦c.g⟧ 1 := c.s_small.lt_one prec_pos

variable {c}

lemma Fine.close {a b : Ul E} (h : c.Fine a b) : a ≈⟦c.l⟧ b :=
  (h.trans_lt c.fine_small).mono c.lg

lemma Realizes.shift {a b : Point} (h : c.Realizes a y M N V q L)
    (hb : c.Fine b a) : c.Realizes b y M N V q L := by
  refine ⟨h.valid.shift hb.close, ?_, ?_, ?_, ?_,
    fun hd => h.wet (hd.ntrans hb.close)⟩
  · exact (hb.nmap (h.valid.center_good.gauge c.lg) c.fine_small).ntrans h.center
  · exact (hb.nmap (h.valid.east_good.gauge c.lg) c.fine_small).ntrans h.east
  · exact (hb.nmap (h.valid.north_good.gauge c.lg) c.fine_small).ntrans h.north
  · intro i
    have k := hb.close.nmap (h.valid.center_good.vgood ((axis_bound i).mono bot_le))
    exact (k.mono bot_le).ntrans (h.response i)

/-! ## Joining paths -/

lemma fine_mul {A B A' B' : Mat} (a : c.Fine A A') (b : c.Fine B B')
    (ha : un A ≼⟦c.l⟧ 1) (hb : un B ≼⟦c.l⟧ 1) :
    c.Fine (A * B) (A' * B') := by
  unfold Fine at *
  vgrade c.tiny [a.nsymm, b.nsymm, ha.mono c.lg, hb.mono c.lg]

lemma response_sum {A A' : Mat} {v v' w w' : Vec} (a : c.Fine A A')
    (b : v ≈⟦⊥⟧ v') (d : w ≈⟦⊥⟧ w') (ha : un A' ≼⟦⊥⟧ 1)
    (hw : un w ≼⟦c.l⟧ 1) :
    v + uclm A w ≈⟦⊥⟧ v' + uclm A' w' := by
  have e : uclm A w ≈⟦c.l⟧ uclm A' w := by vgrade [a.close, hw]
  vgrade [e.mono bot_le, b, d, ha]

lemma left_at (p : Ul Params) (x : Vec) :
    left (atZero p x) 0 = atZero p x := by
  simp [left, atZero]

lemma here_left : left (c.here x) 0 = c.here x := left_at _ _

lemma here_plane : (c.here x).snd.fst.snd = 0 := by simp [here, atZero]

lemma right_at {p : Ul Params} (hn : (L.f (atZero p x)).fst.snd = 0) :
    L.right (atZero p x) 0 = atZero p (L.center (atZero p x)) := by
  let a := atZero p x
  have hz : (L.f a).fst = pair (L.center a) 0 := by
    rw [← hn]
    exact (pair_fst_snd _).symm
  rw [right, left_at, rightOf, hz]
  simp [a, atZero]

lemma join_derivative
    (hl : L.Valid c.l (c.here x))
    (hr : R.Valid c.l (L.right (c.here x) 0))
    (j : Joined c.T c.l (c.here x) spin Ul.snd L R J) (i : Fin m) :
    ud J.center (c.here x) (axis i) =
      ud R.center (L.right (c.here x) 0) (axis i) +
      uclm (R.east (L.right (c.here x) 0)) (ud L.center (c.here x) (axis i)) := by
  have hz : (c.here x).fst.snd = 0 := by simp [here, atZero]
  have hd : ud Ul.snd (c.here x).fst (axis i).fst = 0 := by
    udiff
    simp [axis]
  have ha : left (axis i) 0 = axis i := by simp [left, axis]
  have hv (v : Ul Dock) :
      rightOf (axis i) 0 v = axis i + pair 0 (pair v.fst 0) := by
    simp [axis, rightOf, ← upair_add]
  have hp : (L.right (c.here x) 0).snd.fst.snd = 0 := by
    simp only [right, here_left, rightOf, snd_pair, fst_pair]
    exact hl.planar .nrefl here_plane
  rw [j.tangent .nrefl hz, hd, ufst_zero, zero_mul, here_left, ha, hv, ud_add_input,
    hl.ud_center, ← hr.ud_east c.small_l hp, ← hr.ud_center]

/-- Composition rule. At nominal dials and zero spacer, responses
compose as for the zero-spacer chaining (see `join_derivative`).
And `Realizes.shift` means we don't require exact endpoint matching. -/
lemma Route.join (l : c.Route x y M N V q) (r : c.Route y z M' N' V' q')
    (hM : un M' ≼⟦⊥⟧ 1) :
    c.Route x z (M' * M) (N' * N) (fun i => V' i + uclm M' (V i))
      (q + q' + 2.5 * spacer) := by
  obtain ⟨L, hl⟩ := l
  obtain ⟨R, r⟩ := r
  have e : L.right (c.here x) 0 = c.here (L.center (c.here x)) :=
    right_at (hl.valid.planar .nrefl here_plane)
  have close : c.Fine (L.right (c.here x) 0) (c.here y) := by
    rw [e]
    exact .npair .nrefl (.npair (hl.center.npair .nrefl) .nrefl)
  have hr := r.shift close
  have hz : (c.here x).fst.snd = 0 := by simp [here, atZero]
  have hp := Good.id (k := ⊤) hl.valid.bound.vfst
  obtain ⟨J, j⟩ := Leg.join (spin := spin) (η := Ul.snd) (c.here x) c.good c.small_l
    hl.valid.bound (by rw [here_left]; exact hl.valid)
    hr.valid hp.fst.snd hp.snd (by rw [hz]; trop)
  refine ⟨J, j.valid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [j.center .nrefl hz]
    exact hr.center
  · rw [j.east .nrefl hz here_plane, here_left]
    exact fine_mul hr.east hl.east hr.valid.east_good.val hl.valid.east_good.val
  · rw [j.north .nrefl hz here_plane, here_left]
    exact fine_mul hr.north hl.north hr.valid.north_good.val hl.valid.north_good.val
  · intro i
    rw [join_derivative hl.valid hr.valid j]
    exact response_sum hr.east (hr.response i) (hl.response i) hM
      (hl.valid.center_good.vbound ((axis_bound i).mono bot_le))
  · intro b hb hf
    obtain ⟨t, h₁, h₂, hq, hw⟩ := j.law hb
    rw [here_left] at h₁
    have e₁ : (left b t).fst = b.fst := fst_pair ..
    have e₂ : (L.right b t).fst = b.fst := fst_pair ..
    obtain ⟨w₁, q₁⟩ := hl.wet h₁ (by rwa [e₁])
    obtain ⟨w₂, q₂⟩ := hr.wet h₂ (by rwa [e₂])
    rw [e₁] at w₁
    rw [e₂] at w₂
    refine ⟨hw hf.mesh w₁ w₂, (hq.mono c.lg).trans ?_⟩
    rw [c.s.add, c.s.add]
    exact ⟨(q₁.1.mul q₂.1).mul hf.size.1, (q₁.2.mul q₂.2).mul hf.size.2⟩

/-! ## Adding parameters

For the elementary paths we will use legs that depend originally only
on spin. Here we add the dial and spacer parameters.
-/

def project (a : Point) : Ul (ℝ × Dock) :=
  pair (spin a.fst) a.snd

structure Lifted (c : Config) (g : Gauge (Ul ℝ))
    (a : Point) (b : Ul (ℝ × Dock)) (weight : Ul ℝ)
    (A : Leg ℝ) (L : Leg Params) : Prop where
  valid : L.Valid g a
  center : L.center a = A.center b
  east : L.east a = A.east b
  north : L.north a = A.north b
  tangent (v : Point) : ud L.f a v = ud A.f b (project v)
  velocity (v : Point) : ud L.center a v = ud A.center b (project v)
  wet {d} : d ≈⟦g⟧ a → L.Wet c.T (spin d.fst) d ∧ L.q d ≍⟦c.g⟧ weight

lemma lift {g : Gauge (Ul ℝ)} (a : Point) {b weight} {A : Leg ℝ}
    (h : A.Valid g b) (e : project a = b) (ha : un a ≼⟦g⟧ 1)
    (hw : ∀ d, d ≈⟦g⟧ b → A.Wet c.T d.fst d ∧ A.q d ≍⟦c.g⟧ weight) :
    ∃ L, c.Lifted g a b weight A L := by
  subst b
  have p := h.pull (p := spin) a ((Good.id ha.vfst).fst.snd) ha
  have ft (v : Point) :
      ud (A.pull spin).f a v = ud A.f (project a) (project v) := by
    change ud (fun y => A.f (project y)) a v = _
    unfold project spin at h ⊢
    udiff [h.good]
    rfl
  refine ⟨_, p.valid, p.center .nrefl, p.east .nrefl, p.north .nrefl, ft, ?_, ?_⟩
  · intro v
    rw [p.valid.ud_center, h.ud_center, ft]
  · intro d hd
    obtain ⟨hw', hq⟩ := hw _ (p.near hd)
    rw [fst_pair] at hw'
    rw [p.q hd]
    exact ⟨p.wet hd hw', hq⟩

/-! ## Frames -/

structure FrameOK (M : Mat) : Prop where
  det : udet M = 1
  bounded : un M ≼⟦⊥⟧ 1

lemma FrameOK.one : FrameOK 1 :=
  ⟨udet_one, by vgrade []⟩

lemma FrameOK.mul (h : FrameOK M) (k : FrameOK N) : FrameOK (M * N) :=
  ⟨by rw [udet_mul, h.det, k.det, mul_one], by vgrade [h.bounded, k.bounded]⟩

lemma FrameOK.inv (h : FrameOK M) : FrameOK (uadj M) :=
  ⟨by rw [udet_adj, h.det], by vgrade [h.bounded] unfolding [uadj]⟩

lemma frame_detect (hx : un x ≍⟦⊥⟧ 1) :
    ∃ B, FrameOK B ∧ (uclm B x).fst ≍⟦⊥⟧ 1 := by
  by_cases h : x.fst ≍⟦⊥⟧ 1
  · exact ⟨1, .one, by rwa [uone_apply]⟩
  have k : x.snd ≍⟦⊥⟧ 1 := by trop [un_prod x, hx, h]
  let A := ucols (pair 0 (-1)) (pair 1 0)
  have hA : FrameOK A := by
    unfold A
    constructor
    · simp [udet_cols, uarea_apply]
    · vgrade [] unfolding [ucols]
  refine ⟨A, hA, ?_⟩
  simpa [A, ucols_apply] using k

/-! ## Steering paths -/

lemma here_bound (hx : un x ≤ std c.T.r) : un (c.here x) ≼⟦⊥⟧ 1 := by
  unfold here atZero
  trop [hx, nominal_small c.toClock, c.near]

lemma steering (hx : un x ≤ std c.T.r) (hy : un y ≤ std c.T.r)
    (hM : FrameOK M) (hN : FrameOK N) :
    c.Route x y M N (fun _ => 0) steerCost := by
  let h := c.K * std (prec : ℝ)
  have hp : 0 < std (prec : ℝ) := by transfer; exact_mod_cast prec_pos
  have hi : 1 ≺⟦⊥⟧ h := by unfold h; trop [hp, c.inf]
  have hb : h ≼⟦⊥⟧ c.K := by unfold h; trop
  obtain ⟨A, r⟩ := Leg.steer c.toClock c.steer (mul_pos c.pos hp)
    hi hb c.near hx hy hM.det hN.det hM.bounded hN.bounded
  have ew : Gauge.Scale.ofHeight h 25.5 = c.s steerCost := by
    rw [Clock.s, Gauge.Scale.ofHeight_apply, Gauge.Scale.ofHeight_apply]
    unfold h steerCost
    rw [Rat.cast_mul]
    transfer
    rw [neg_mul, mul_assoc, mul_comm (prec : ℝ), ← neg_mul]
  have ea : c.s prec = exp (-h) := by rw [Clock.s, Gauge.Scale.ofHeight_apply, neg_mul]
  obtain ⟨L, l⟩ := c.lift (c.here x) r.valid (by simp [project, here, spin, atZero])
    ((here_bound hx).mono bot_le) (fun d hd => ⟨r.wet hd, r.cost hd⟩)
  refine ⟨L, l.valid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l.center, Fine, ea]
    exact r.center.mono bot_le
  · rw [l.east, Fine, ea]
    exact r.east.mono bot_le
  · rw [l.north, Fine, ea]
    exact r.north.mono bot_le
  · intro i
    have ez : project (axis i) = 0 := by simp [project, axis, spin]
    rw [l.velocity, ez, ud_zero_input]
    exact .nrefl
  · intro d hd _
    rw [← ew]
    exact l.wet hd

/-! ## Dial block

Join a probe pair with winding controlled by one of the dials.
At the reference point with unit relative spin and dials zero,
this gives a response of unit size to that dial and none to any
other dial. -/

def refPt (x : Vec) : Point := atZero (pair (pair 0 1) 0) x

def knob (i : Fin m) (p : Ul Params) := dial i p.fst.fst

lemma knob_zero (i : Fin m) : knob i (refPt x).fst = 0 := by
  simp only [knob, refPt, atZero, fst_pair]
  transfer
  rfl

lemma dial_eq (i : Fin m) : dial i = uclm (std (ContinuousLinearMap.proj i)) := by
  funext d
  transfer
  rfl

lemma knob_good (i : Fin m) {p} (hp : un p ≼⟦⊥⟧ 1) : Good ⊥ ⊤ (knob i) p 1 := by
  unfold knob
  rw [dial_eq]
  ujet!
  · trop
  · exact hp

lemma knob_axis (i j : Fin m) (p : Ul Params) :
    (ud (knob i) p (axis j).fst).fst = if i = j then 1 else 0 := by
  unfold knob
  rw [dial_eq]
  udiff
  rw [← dial_eq, show uclm 0 p.fst.fst = (0 : Vec) by transfer; rfl, zero_add]
  simp only [axis, fst_pair]
  split
  · subst j
    rw [dial_basis_same]
    transfer
    rfl
  · rename_i h
    rw [dial_basis_ne h, ufst_zero]

lemma ref_left : left (refPt x) 0 = refPt x := left_at _ _

lemma here_ref : c.here x ≈⟦⊥⟧ refPt x := by
  have h : nominal c.toClock ≈⟦⊥⟧ 0 := by
    rw [sub_zero]
    exact (nominal_small c.toClock).mono bot_le
  unfold here refPt atZero
  exact .npair (.npair (h.npair c.near.vnorm) .nrefl) .nrefl

lemma fixed {A : Leg ℝ} (h : Fixed c.T x y A) :
    ∃ L, c.Lifted ⊥ (refPt x) (atZero 1 x) 1 A L := by
  have hx : un x ≼⟦⊥⟧ 1 := by
    simpa only [atZero, snd_pair, fst_pair] using h.valid.bound.vsnd.vfst.vfst
  exact c.lift _ h.valid (by simp [project, spin, refPt, atZero])
    (by unfold refPt atZero; trop [hx])
    (fun d hd => ⟨h.wet hd, (h.cost hd).mono bot_le⟩)

/-- Response at the reference point. -/
lemma probe_derivative {A B : Leg ℝ} {i : Fin m} (p : Probe c.T x y A B)
    (l : c.Lifted ⊥ (refPt x) (atZero 1 x) 1 A L)
    (r : c.Lifted ⊥ (refPt 0) (atZero 1 0) 1 B R)
    (e : L.right (refPt x) 0 = refPt 0)
    (h : Joined c.T ⊥ (refPt x) spin (knob i) L R J) :
    un (ud J.center (refPt x) (axis i)) ≍⟦⊥⟧ 1 ∧
    ∀ j, i ≠ j → ud J.center (refPt x) (axis j) = 0 := by
  have d₁ (j) (b) : project (left (axis j) b) = pair 0 (pair 0 (pair 0 b)) := by
    simp [project, spin, left, axis]
  have d₂ (j) (b) (z) :
      project (rightOf (axis j) b z) = pair 0 (pair z.fst (pair b 0)) := by
    simp [project, spin, rightOf, axis]
  constructor
  · rw [h.tangent .nrefl (knob_zero i), knob_axis, ite_eq_left rfl, one_mul, ref_left, e,
      l.tangent, r.velocity, d₁, d₂]
    exact p.response
  · intro j ne
    rw [h.tangent .nrefl (knob_zero i), knob_axis, ite_eq_right ne, zero_mul, ref_left, e,
      l.tangent, r.velocity, d₁, d₂]
    simp [ud_zero_input]

lemma inside {b : Pair} (hb : un (std b) < std c.T.r) (hx : x ≈⟦⊥⟧ std b) :
    un x ≤ std c.T.r := by
  have h : std c.T.r - un (std b) = std (c.T.r - ‖b‖) := by transfer; rfl
  have lt : un (x - std b) < std c.T.r - un (std b) := by
    trop [sub_pos.mpr hb, hx, h]
  have le := un_add_le (x - std b) (std b)
  rw [sub_add_cancel] at le
  exact le.trans (le_of_lt (lt_sub_iff_add_lt.mp lt))

lemma dial_weight {b : Point} (hf : c.Loaded b.fst) (i : Fin m) :
    (knob i b.fst).fst * (knob i b.fst).snd ≍⟦c.g⟧ c.s (2.5 * ell i) := by
  have h := hf.dials.fst i
  have k := hf.dials.snd i
  rw [show 2.5 * ell i = ell i + 1.5 * ell i by ring, c.s.add]
  exact ⟨h.1.mul k.1, h.2.mul k.2⟩

lemma block (c : Config) (i : Fin m) :
    ∃ x y M N V,
      un x ≤ std c.T.r ∧ un y ≤ std c.T.r ∧ FrameOK M ∧ FrameOK N ∧
      un (V i) ≍⟦⊥⟧ 1 ∧ (∀ j, i ≠ j → V j = 0) ∧
      c.Route x y M N V (2.5 * ell i) := by
  obtain ⟨x, y, A, B, p⟩ := Leg.probe c.small_bot c.good c.detect
  obtain ⟨L, l⟩ := c.fixed p.forward.toFixed
  obtain ⟨R, r⟩ := c.fixed p.reverse
  -- Join at the reference point.
  have e : L.right (refPt (std x)) 0 = refPt 0 := by
    have hz := l.valid.planar .nrefl (by simp [refPt, atZero])
    have h : L.right (refPt (std x)) 0 = refPt (L.center (refPt (std x))) := right_at hz
    rw [h, l.center, p.forward.center]
  have bound := l.valid.bound
  obtain ⟨J, j⟩ := Leg.join (spin := spin) (L := L) (R := R) _
    c.good c.small_bot bound (by rw [ref_left]; exact l.valid)
    (by rw [e]; exact r.valid)
    (Good.id bound.vfst).fst.snd (knob_good i bound.vfst)
    (by rw [knob_zero]; trop)
  obtain ⟨active, silent⟩ := probe_derivative p l r e j
  -- Now read at actual spin and nominal dials, modeling the responses
  -- by the ones at the reference point.
  have near : c.here (std x) ≈⟦⊥⟧ refPt (std x) := here_ref
  have valid := j.valid.shift near
  refine ⟨std x, J.center (c.here (std x)), J.east (c.here (std x)),
    J.north (c.here (std x)), fun k => ud J.center (refPt (std x)) (axis k),
    p.forward.inside.le, ?_, ⟨valid.det_east c.small_bot here_plane, valid.east_good.val⟩,
    ⟨valid.det_north c.small_bot here_plane, valid.north_good.val⟩,
    active, silent, J, valid.gauge bot_le, .nrefl, .nrefl, .nrefl, ?_, ?_⟩
  · have h := near.nmap j.valid.center_good
    rw [j.center .nrefl (knob_zero i), e, r.center, p.reverse.center] at h
    exact inside p.inside h
  · intro k
    exact j.valid.center_good.vdiff (axis_bound k) near .nrefl
  · intro b hb hf
    obtain ⟨t, h₁, h₂, hq, hw⟩ := j.law ((hb.mono bot_le).ntrans near)
    rw [ref_left] at h₁
    rw [e] at h₂
    obtain ⟨w₁, q₁⟩ := l.wet h₁
    obtain ⟨w₂, q₂⟩ := r.wet h₂
    rw [show (left b t).fst = b.fst from fst_pair ..] at w₁
    rw [show (L.right b t).fst = b.fst from fst_pair ..] at w₂
    refine ⟨hw (hf.dials.mesh i) w₁ w₂, (hq.mono bot_le).trans ?_⟩
    trop [q₁, q₂, dial_weight hf i]

/-! ## Designing the route -/

/-- Prepend a steer to get desired starting point and total frame. -/
lemma Route.prepend (r : c.Route y z M' N' V q)
    (hM' : FrameOK M') (hN' : FrameOK N')
    (hx : un x ≤ std c.T.r) (hy : un y ≤ std c.T.r)
    (hM : FrameOK M) (hN : FrameOK N) :
    c.Route x z M N V (steerCost + q + 2.5 * spacer) := by
  have s := steering hx hy (hM'.inv.mul hM) (hN'.inv.mul hN)
  simpa only [← mul_assoc, umul_adj_cancel hM'.det, umul_adj_cancel hN'.det,
    one_mul, uclm_zero_input, add_zero] using s.join r hM'.bounded

/-- Route with n working dials (model response unit on the first
center coordinate), ending at zero, with specified frame transport. -/
lemma design (n : ℕ) (hn : n ≤ m) (hx : un x ≤ std c.T.r)
    (hM : FrameOK M) (hN : FrameOK N) :
    ∃ V, c.Route x 0 M N V (budget spacer n) ∧
      (∀ j : Fin m, j.val < n → (V j).fst ≍⟦⊥⟧ 1) ∧
      (∀ j : Fin m, n ≤ j.val → V j = 0) := by
  induction n generalizing x M N with
  | zero =>
    have hz : un (0 : Vec) ≤ std c.T.r := by
      rw [un_zero]; transfer; exact c.good.r_pos.le
    rw [budget]
    exact ⟨_, steering hx hz hM hN, by simp, by simp⟩
  | succ n ih =>
    let i : Fin m := ⟨n, hn⟩
    have hi : i.val = n := rfl
    obtain ⟨y, z, E, F, V, hy, hz, hE, hF, active, silent, b⟩ := c.block i
    -- Use the i-th block. Ask that the suffix after this block
    -- transport its response into a detectable direction.
    obtain ⟨B, hB, detect⟩ := frame_detect active
    obtain ⟨V', r, on', off⟩ := ih (Nat.le_of_succ_le hn) hz hB .one
    have t := (b.join r hB.bounded).prepend (hB.mul hE) (FrameOK.one.mul hF) hx hy hM hN
    rw [budget]
    refine ⟨fun j => V' j + uclm B (V j), t, ?_, ?_⟩
    · intro j hj
      by_cases h : i = j
      · subst j
        simpa only [off i (le_refl n), zero_add] using detect
      · have k : j.val < n := by omega
        simpa only [silent j h, uclm_zero_input, add_zero] using on' j k
    · intro j hj
      have h : i ≠ j := by omega
      simp only [silent j h, uclm_zero_input, add_zero, off j (by omega)]

/-! ## Realizing the wing -/

lemma pick_spacer (c : Config) :
    ∃ η, c.Fine η 0 ∧ UMesh η ∧
      η.fst * η.snd ≍⟦c.g⟧ c.s (2.5 * spacer) := by
  obtain ⟨η, h, b, h₁, h₂⟩ := c.mesh (prec_pos.trans spacer_gt)
  refine ⟨η, ?_, h, ?_⟩
  · rw [Fine, sub_zero]
    exact b.trans (c.s_small.le spacer_gt.le)
  · rw [show 2.5 * spacer = spacer + 1.5 * spacer by ring, c.s.add]
    exact ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩

/-- Use the full design. Pull back to a fixed spacer setting;
it's small enough for `Realizes.shift`. -/
lemma wing (hx : un x ≤ std c.T.r) (hM : FrameOK M) (hN : FrameOK N) :
    ∃ W, Wing c.T c.toClock c.u x M N W := by
  obtain ⟨V, ⟨L, r⟩, active, -⟩ := design m le_rfl hx hM hN
  rw [budget_eq] at r
  obtain ⟨η, fine, mesh, weight⟩ := c.pick_spacer
  let f (p : Ul (Dials × ℝ)) := pair p η
  let a := base c.toClock c.u x
  have ha : un a ≼⟦c.l⟧ 1 := by
    unfold a base atZero
    trop [nominal_small c.toClock, c.lg, hx, c.near]
  have hs : c.Fine (pair (f a.fst) a.snd) (c.here x) := by
    simp only [a, base, here, atZero, f, fst_pair, snd_pair]
    exact .npair (.npair .nrefl fine) .nrefl
  have h := r.shift hs
  have hf : Good c.l ⊤ f a.fst 1 := by
    unfold f
    ujet!
    · exact ha.vfst
    · exact fine.close.nbound (by trop)
  have p := h.valid.pull a hf ha
  refine ⟨L.pull f, p.valid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p.center .nrefl]
    simpa only [Fine, sub_zero] using h.center
  · rw [p.east .nrefl]
    exact h.east
  · rw [p.north .nrefl]
    exact h.north
  · intro i
    have good := h.valid.center_good
    have d : ud (L.pull f).center a (pair (pair (basis i) 0) 0) =
        ud L.center (pair (f a.fst) a.snd) (axis i) := by
      change ud (fun y => L.center (pair (f y.fst) y.snd)) _ _ = _
      unfold f at good ⊢
      udiff [good]
      simp [axis]
    rw [d]
    trop [(h.response i).nfst, active i i.isLt]
  · intro b hb filled
    have setup : c.Loaded (pair (f b.fst) b.snd).fst := by
      rw [fst_pair]
      constructor <;> simpa only [f, fst_pair, snd_pair]
    obtain ⟨hw, hq⟩ := h.wet (p.near hb) setup
    simp only [spin, f, fst_pair] at hw
    rw [p.q hb]
    exact ⟨p.wet hb hw, hq⟩

end Config

public theorem canAim (T : Setup) (good : T.Good) (detect : T.Detect)
    (steer : Frame.CanSteer T) (c : Clock) : CanAim T c := by
  intro u x M N near hx dM dN hM hN
  let s : Config := ⟨c, T, good, detect, steer, u, near⟩
  exact s.wing hx.le ⟨dM, hM⟩ ⟨dN, hN⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal
