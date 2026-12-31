module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Panel
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Join

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UMonad
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul Board Bank
open scoped Gauge Pair Close UProd FastNormed

variable [World]

/-! ## Transmission -/

namespace Edge

/-- Initial signal: zero center variation, unit phase variation. -/
structure Trigger (E : Edge) (c : Clock) (d : Pair) : Prop where
  kernel : (ud E.f (origin c) (leafDir (std d))).fst = 0
  phase : (ud E.f (origin c) (leafDir (std d))).snd.snd ≍⟦c.p⟧ 1

/-- Detect the transmitted phase where the center variation is very
small. Allow varying binding at opposite end. -/
def Signal (E : Edge) (c : Clock) (y : Ul Board) (d : Pair) (w : Ul ℝ) : Prop :=
  ∀ v, v ≈⟦c.p⟧ leafDir (std d) → FixedKnobs v → (ud E.f y v).snd.fst = 0 →
    un (ud E.f y v).fst ≼⟦c.g⟧ c.s 1 →
    (ud E.f y v).snd.snd ≍⟦c.g⟧ w

variable {E : Edge} {c : Clock} {y : Ul Board} {d : Pair} {s : Bank} {w sign : Ul ℝ}

lemma Signal.sends (h : E.Signal c y d w)
    (hE : E.Valid c.p y s sign) (hy : bud y = 0) :
    E.Sends c y d w := by
  intro u hu he
  refine h (leafDir u) (leafDir_close hu) (leaf_fixed u)
    (by rw [hE.ud_clasp c.small_p, clasp_leaf]) ?_
  rw [hE.ud_east] at he
  rw [← pair_fst_snd (ud E.f y _).fst, (hE.normal .nrefl hy).push,
    show bud (leafDir u) = 0 from bud_plant .., uclm_zero_input]
  exact he.vpair (by trop)

end Edge

/-! ## Reversal

Swap endpoints and reverse port coordinates; in east coordinates
this flips the first component, in north the second. Keep board
coordinates, so if the right endpoint was on the exit bank it's
now on the entrance bank.
-/

namespace Bank

def eFlip : Pair.End := Pair.mat (-1) 0 0 1
def nFlip : Pair.End := Pair.mat 1 0 0 (-1)

section
omit [World]

lemma eFlip_apply (x : Pair) : eFlip x = (-x.1, x.2) := by simp [eFlip, Pair.mat_apply]

lemma nFlip_apply (x : Pair) : nFlip x = (x.1, -x.2) := by simp [nFlip, Pair.mat_apply]

lemma norm_eFlip (x : Pair) : ‖eFlip x‖ = ‖x‖ := by
  rw [eFlip_apply, Prod.norm_def, Prod.norm_def]
  simp

lemma norm_nFlip (x : Pair) : ‖nFlip x‖ = ‖x‖ := by
  rw [nFlip_apply, Prod.norm_def, Prod.norm_def]
  simp

end

lemma ueFlip (x : Ul Pair) : uclm (std eFlip) x = pair (-x.fst) x.snd := by
  transfer
  exact eFlip_apply _

lemma unFlip (x : Ul Pair) : uclm (std nFlip) x = pair x.fst (-x.snd) := by
  transfer
  exact nFlip_apply _

lemma udet_eFlip : udet (std eFlip) = -1 := by
  transfer
  simp [eFlip, Pair.det_mat]

lemma udet_nFlip : udet (std nFlip) = -1 := by
  transfer
  simp [nFlip, Pair.det_mat]

lemma nFlip_sq : std nFlip * std nFlip = (1 : Ul Pair.End) := by
  transfer
  rw [Pair.one_eq_mat, nFlip, Pair.mat_mul]
  norm_num

variable (x y : Ul Dock)

lemma back_east : (uback x).fst.fst = uclm (std eFlip) x.fst.fst := by
  rw [uback_apply, fst_pair, fst_pair, ueFlip]

lemma back_north : (uback x).fst.snd = uclm (std nFlip) x.fst.snd := by
  rw [uback_apply, fst_pair, snd_pair, unFlip]

lemma back_snd : (uback x).snd = uclm (std nFlip) x.snd := by
  rw [uback_apply, snd_pair, unFlip]

lemma back_binding : (uback x).snd.fst = x.snd.fst := by rw [back_snd, unFlip, fst_pair]

lemma back_phase : (uback x).snd.snd = -x.snd.snd := by rw [back_snd, unFlip, snd_pair]

lemma un_back : un (uback x).fst = un x.fst := by
  rw [un_prod, un_prod x.fst, back_east, back_north]
  transfer
  rw [norm_eFlip, norm_nFlip]

lemma port_back : uport (uback x) (uback y) = -uport x y := by
  rw [uport_apply, uport_apply, ucenter_apply, ucenter_apply,
    back_east, back_east, back_north, back_north, back_snd, back_snd,
    uarea_map, uarea_map, uarea_map, udet_eFlip, udet_nFlip]
  ring

end Bank

namespace Edge

def back (E : Edge) : Edge where
  f x := uback (E.f x)
  mat x := std nFlip * E.mat x

lemma back_f (E : Edge) (x : Ul Board) : E.back.f x = uback (E.f x) := rfl

lemma back_mat (E : Edge) (x : Ul Board) : E.back.mat x = std nFlip * E.mat x := rfl

lemma back_east (E : Edge) (x : Ul Board) :
    E.back.east x = uclm (std eFlip) (E.east x) :=
  Bank.back_east _

variable {g : Gauge (Ul ℝ)} {E : Edge} {x : Ul Board} {s : Bank} {sign : Ul ℝ}
  (h : E.Valid g x s sign)

namespace Valid

include h

lemma back_ud (v : Ul Board) : ud E.back.f x v = uback (ud E.f x v) :=
  ud_fixed_mul (std backDock) h.good.oneCont v

lemma back : E.back.Valid g x s (-sign) where
  good := h.good.fixed_mul _
  mat := ((Good.const (std nFlip)).end_mul h.mat).mono (by trop)
  clasp hy := by rw [back_f, back_binding]; exact h.clasp hy
  normal hy hb := by
    have hn := h.normal hy hb
    constructor
    · rw [back_f, back_north, hn.plane, uclm_zero_input]
    · intro v
      rw [(h.shift hy).back_ud, back_north, hn.push, back_mat, umul_apply]
  det hy hb := by
    rw [back_mat, udet_mul, udet_nFlip, h.det hy hb, neg_one_mul]

lemma back_ud_mat (v : Ul Board) :
    ud E.back.mat x v = std nFlip * ud E.mat x v := by
  simp only [Edge.back]
  rw [ud_end_mul (UCont.const _) h.mat.oneCont, ud_const, zero_mul, zero_add]

lemma back_ud_east (v : Ul Board) :
    ud E.back.east x v = uclm (std eFlip) (ud E.east x v) := by
  rw [h.back.ud_east, h.back_ud, Bank.back_east, h.ud_east]

lemma back_along : E.back.along x = uclm (std eFlip) (E.along x) := h.back_ud_east _

lemma back_across : E.back.across x = uclm (std eFlip) (E.across x) := h.back_ud_east _

lemma back_tilt : E.back.tilt x = E.tilt x := by
  rw [Edge.tilt, h.back_along, ueFlip, snd_pair, Edge.tilt]

lemma back_jac : E.back.jac x = -E.jac x := by
  rw [Edge.jac, h.back_along, h.back_across, uarea_map, udet_eFlip, neg_one_mul, Edge.jac]

lemma back_ud_tilt (hg : SmallGauge g) (v : Ul Board) :
    ud E.back.tilt x v = ud E.tilt x v :=
  ud_eq_of_monad hg h.back.tilt.internal h.tilt.internal (fun _ hy => (h.shift hy).back_tilt) _

lemma back_ud_jac (hg : SmallGauge g) (v : Ul Board) :
    ud E.back.jac x v = -ud E.jac x v :=
  (ud_eq_of_monad hg h.back.jac.internal h.jac.neg.internal
    (fun _ hy => (h.shift hy).back_jac) _).trans (ud_neg h.jac.oneCont _)

end Valid

variable {c : Clock} {d : Pair} {w : Ul ℝ}

lemma Trigger.back (ht : E.Trigger c d) (h : E.Valid g (origin c) s sign) :
    E.back.Trigger c d where
  kernel := by
    rw [h.back_ud, ← pair_fst_snd (uback _).fst,
      Bank.back_east, back_north, ht.kernel, ufst_zero, usnd_zero,
      uclm_zero_input, uclm_zero_input, upair_zero]
  phase := by
    rw [h.back_ud, back_phase]
    trop [ht.phase]

lemma Signal.back (ht : E.Signal c x d w) (h : E.Valid g x s sign) :
    E.back.Signal c x d w := by
  intro v hv hf
  rw [h.back_ud, back_binding, un_back, back_phase]
  intro hb hc
  trop [ht v hv hf hb hc]

end Edge

namespace Panel

def back (P : Panel) : Panel := ⟨P.right.back, P.left.back, P.fee⟩

lemma back_left (P : Panel) : P.back.left = P.right.back := rfl
lemma back_right (P : Panel) : P.back.right = P.left.back := rfl

variable {P : Panel} {g : Gauge (Ul ℝ)} {s : Bank} {T : Setup} {y : Ul Board}

lemma Valid.back (h : P.Valid g y s) : P.back.Valid g y s.opposite where
  bound := h.bound
  left := by rw [back_left, sign_opposite, opposite_opposite]; exact h.right.back
  right := by rw [back_right, sign_opposite]; exact h.left.back
  area hy hv hw := by
    simp only [back_left, back_right, (h.right.shift hy).back_ud,
      (h.left.shift hy).back_ud, port_back, h.area hy hv hw]

lemma Wet.back (h : P.Wet T y) (hT : T.Good) : P.back.Wet T y :=
  ⟨h.wet.reverse hT, h.cont⟩

end Panel

/-! ## Writing into a binding -/

namespace Bank

def putBoth : Bank → Ul Board → Ul ℝ → Ul Pair
  | .entrance, x, t => pair t (bindings x).snd
  | .exit, x, t => pair (bindings x).fst t

/-- Put the specified binding on that bank. -/
def put (s : Bank) (x : Ul Board) (t : Ul ℝ) : Ul Board :=
  pair x.fst (pair (rsp x) (pair x.snd.snd.fst (putBoth s x t)))

variable (s : Bank) (x : Ul Board) (t : Ul ℝ)

@[scoped simp] lemma fst_put : (s.put x t).fst = x.fst := fst_pair ..

@[scoped simp] lemma rsp_put : rsp (s.put x t) = rsp x := by simp [put, rsp]

@[scoped simp] lemma bud_put : bud (s.put x t) = bud x := by simp [put, bud]

@[scoped simp] lemma clasp_put : s.clasp (s.put x t) = t := by
  cases s <;> simp [put, clasp, bindings, putBoth]

lemma opposite_put : s.opposite.clasp (s.put x t) = s.opposite.clasp x := by
  cases s <;> simp [put, opposite, clasp, bindings, putBoth]

lemma put_eq {y t} (h : s.clasp y = t) : s.put y t = y := by
  subst t
  cases s <;> simp [put, putBoth, clasp, bindings, rsp]

@[scoped simp] lemma put_origin (c : Clock) : s.put (origin c) 0 = origin c :=
  s.put_eq (s.clasp_origin c)

@[scoped simp] lemma put_leaf (v : Ul Pair) : s.put (leafDir v) 0 = leafDir v :=
  s.put_eq (s.clasp_leaf v)

lemma put_fixed {v} (hv : FixedKnobs v) : FixedKnobs (s.put v t) :=
  ⟨(s.fst_put ..).trans hv.knobs, (s.rsp_put ..).trans hv.rsp⟩

variable {g : Gauge (Ul ℝ)}

lemma put_good {z} (hz : un z ≼⟦g⟧ 1) :
    Good g ⊤ (fun p : Ul (Board × ℝ) => s.put p.fst p.snd) z 1 := by
  cases s <;> simp only [put, putBoth, rsp, bindings] <;> ujet <;> exact hz

lemma ud_put (z v : Ul (Board × ℝ)) :
    ud (fun p : Ul (Board × ℝ) => s.put p.fst p.snd) z v = s.put v.fst v.snd := by
  cases s <;> simp only [put, putBoth, rsp, bindings] <;> udiff <;> rfl

end Bank

/-! ## Attaching at the right -/

variable {V : Type}

/-- Wirings in a wing attachment: the internal binding, and
coordinates on panel and wing. -/
structure Wiring (V : Type) where
  bind : Ul Board → Ul ℝ
  core : Ul Board → Ul Board
  wing : Ul Board → Ul (V × Dock)

namespace Wiring

variable (s : Bank) (P : Panel) (k : Ul Board → Ul V)

/-- Base point for an attachment. -/
def base (c : Clock) : Ul (V × Dock) :=
  Leg.atZero (k (origin c)) (P.right.east (origin c))

/-- Wing argument with the internal binding still an independent variable. -/
def setup (z : Ul (Board × ℝ)) :=
  pair (k z.fst) (pair (P.right.f (s.put z.fst z.snd)).fst (pair z.snd (s.clasp z.fst)))

/-- Gap for the implicit equation. -/
def gap (L : Leg V) (z : Ul (Board × ℝ)) : Ul ℝ :=
  (L.src (setup s P k z)).snd.snd - (P.right.f (s.put z.fst z.snd)).snd.snd

end Wiring

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Wing parameters are some projections, held fixed for fixed-knob
variations. -/
structure Controls (c : Clock) (k : Ul Board → Ul V) : Prop where
  good : Good c.p ⊤ k (origin c) 1
  diff (x v) : ud k x v = k v
  fixed {v} : FixedKnobs v → k v = 0

open Wiring

/-- Attaching `L` to the right of `P` gives `Q`. Equations for
the wiring, endpoints, matrices and fee. -/
structure Attachment (T : Setup) (c : Clock) (s : Bank) (P : Panel) (k : Ul Board → Ul V)
    (L : Leg V) (r : Wiring V) (Q : Panel) : Prop where
  good : T.Good
  pre : P.Valid c.p (origin c) s
  controls : Controls c k
  valid : L.Valid c.p (base P k c)
  knot : Knot c.p T.par (origin c) (gap s P k L) s.slot r.bind
  core : r.core = fun x => s.put x (r.bind x)
  wing : r.wing = fun x =>
    pair (k x) (pair (P.right.f (r.core x)).fst (pair (r.bind x) (s.clasp x)))
  left : Q.left.f = fun x => P.left.f (r.core x)
  left_mat : Q.left.mat = fun x => P.left.mat (r.core x)
  right : Q.right.f = fun x => L.dst (r.wing x)
  right_mat : Q.right.mat = fun x => L.north (r.wing x) * P.right.mat (r.core x)
  fee : Q.fee = fun x =>
    P.fee (r.core x) + std (windFee T) (pair (rsp x) (P.right.f (r.core x))) + L.fee (r.wing x)

namespace Attachment

variable {T : Setup} {c : Clock} {s : Bank} {P : Panel} {k : Ul Board → Ul V} {L : Leg V}

/-! ### Construction -/

private lemma gap_good (hP : P.Valid c.p (origin c) s) (hk : Controls c k)
    (hL : L.Valid c.p (base P k c)) :
    Good c.p ⊤ (gap s P k L) (pair (origin c) 0) 1 := by
  have hx := origin_bound (g := c.p) c
  have hz : un (pair (origin c) (0 : Ul ℝ)) ≼⟦c.p⟧ 1 := hx.vpair (by trop)
  have hput := s.put_good hz
  have hg := hput.post (d := P.right.f) (by simpa using hP.right.good) le_top
  have hw : Good c.p ⊤ (setup s P k) (pair (origin c) 0) 1 := by
    unfold setup
    ujet [hg, hk.good, s.clasp_good hx]
    · exact hz
    · rw [fst_pair]; exact .nrefl
  have e : setup s P k (pair (origin c) 0) = base P k c := by
    simp only [setup, base, Leg.atZero, Edge.east, fst_pair, snd_pair,
      put_origin, clasp_origin, upair_zero]
    rw [← pair_fst_snd (P.right.f _).fst, fst_pair,
      (hP.right.normal .nrefl (origin_bud _)).plane]
  rw [← e] at hL
  exact (hw.post hL.src_good le_top).snd.snd.sub hg.snd.snd

/-- Attach a wing to a panel. -/
lemma attach (hT : T.Good) (hP : P.Valid c.p (origin c) s) (hk : Controls c k)
    (hL : L.Valid c.p (base P k c)) :
    ∃ r Q, Attachment T c s P k L r Q := by
  obtain ⟨b, hb⟩ := tie c.small_p hT.par_pos (origin_bound c) (gap_good hP hk hL)
    (s.slot_good (origin_bound c)) (by rw [slot_origin]; trop)
  let a x := s.put x (b x)
  let w x := pair (k x) (pair (P.right.f (a x)).fst (pair (b x) (s.clasp x)))
  let Q : Panel :=
    { left := ⟨P.left.f ∘ a, P.left.mat ∘ a⟩
      right := ⟨L.dst ∘ w, fun x => L.north (w x) * P.right.mat (a x)⟩
      fee := fun x =>
        P.fee (a x) + std (windFee T) (pair (rsp x) (P.right.f (a x))) + L.fee (w x) }
  exact ⟨⟨b, a, w⟩, Q, hT, hP, hk, hL, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {r : Wiring V} {Q : Panel} (h : Attachment T c s P k L r Q)
  {x v w : Ul Board}

include h

/-! ### Regularity of wiring -/

lemma bind_origin : r.bind (origin c) = 0 := (h.knot.zero .nrefl (s.slot_origin c)).1

lemma core_bud (x) : bud (r.core x) = bud x := by simp [h.core]

lemma core_rsp (x) : rsp (r.core x) = rsp x := by simp [h.core]

lemma core_knobs (x) : (r.core x).fst = x.fst := by simp [h.core]

lemma core_origin : r.core (origin c) = origin c := by simp [h.core, h.bind_origin]

lemma core_good : Good c.p ⊤ r.core (origin c) 1 := by
  have hf := (Good.id (origin_bound c)).pair h.knot.good
  have hp := hf.post (s.put_good hf.val) le_top
  simpa only [h.core, fst_pair, snd_pair] using hp

lemma core_near (hx : x ≈⟦c.p⟧ origin c) : r.core x ≈⟦c.p⟧ origin c := by
  simpa only [h.core_origin] using h.core_good.vcont hx

lemma wing_good : Good c.p ⊤ r.wing (origin c) 1 := by
  rw [h.wing]
  ujet [h.controls.good, h.pre.right.good, h.core_good, h.knot.good,
    s.clasp_good (g := c.p) (origin_bound c)]
  exact h.core_near .nrefl

lemma wing_fst (x) : (r.wing x).fst = k x := by simp [h.wing]

lemma wing_plane (hx : x ≈⟦c.p⟧ origin c) (hb : bud x = 0) :
    (r.wing x).snd.fst.snd = 0 := by
  rw [h.wing, snd_pair, fst_pair]
  exact (h.pre.right.normal (h.core_near hx) ((h.core_bud x).trans hb)).plane

lemma wing_origin : r.wing (origin c) = base P k c := by
  simp only [h.wing]
  rw [h.bind_origin, h.core_origin, clasp_origin, upair_zero,
    base, Leg.atZero, Edge.east, ← pair_fst_snd (P.right.f _).fst,
    (h.pre.right.normal .nrefl (origin_bud c)).plane, fst_pair]

lemma wing_near (hx : x ≈⟦c.p⟧ origin c) : r.wing x ≈⟦c.p⟧ base P k c := by
  rw [← h.wing_origin]
  exact h.wing_good.vcont hx

lemma leg (hx : x ≈⟦c.p⟧ origin c) : L.Valid c.p (r.wing x) :=
  h.valid.shift (h.wing_near hx)

/-! ### Wiring variations -/

lemma ud_core (hx : x ≈⟦c.p⟧ origin c) (v) :
    ud r.core x v = s.put v (ud r.bind x v) := by
  have hf := (Good.id (hx.nbound (origin_bound _))).pair (h.knot.good.shift hx)
  have e := ud_post hf.oneCont (s.put_good hf.val).oneCont v
  rw [ud_put, ud_pair UCont.id (h.knot.good.shift hx).oneCont, ud_id] at e
  simpa only [h.core, fst_pair, snd_pair] using e

lemma ud_core_fixed (hx : x ≈⟦c.p⟧ origin c) (hv : FixedKnobs v) :
    FixedKnobs (ud r.core x v) := by rw [h.ud_core hx]; exact s.put_fixed _ hv

lemma ud_core_bud (hx : x ≈⟦c.p⟧ origin c) (v) :
    bud (ud r.core x v) = bud v := by rw [h.ud_core hx, bud_put]

lemma ud_wing (hx : x ≈⟦c.p⟧ origin c) (v) :
    ud r.wing x v =
      pair (k v) (pair (ud P.right.f (r.core x) (ud r.core x v)).fst
        (pair (ud r.bind x v) (s.clasp v))) := by
  rw [h.wing]
  udiff [h.controls.good.shift hx, h.pre.right.good.shift (h.core_near hx),
    h.core_good.shift hx, h.knot.good.shift hx,
    s.clasp_good (hx.nbound (origin_bound _))]
  rw [h.controls.diff, ud_clasp]

lemma ud_wing_fixed (hx : x ≈⟦c.p⟧ origin c) (hv : FixedKnobs v) :
    (ud r.wing x v).fst = 0 := by rw [h.ud_wing hx, fst_pair, h.controls.fixed hv]

lemma ud_left (hx : x ≈⟦c.p⟧ origin c) (v) :
    ud Q.left.f x v = ud P.left.f (r.core x) (ud r.core x v) := by
  rw [h.left]
  exact ud_post (h.core_good.shift hx).oneCont (h.pre.left.good.shift (h.core_near hx)).oneCont _

lemma ud_right (hx : x ≈⟦c.p⟧ origin c) (v) :
    ud Q.right.f x v = ud L.dst (r.wing x) (ud r.wing x v) := by
  rw [h.right]
  exact ud_post (h.wing_good.shift hx).oneCont (h.leg hx).dst_good.oneCont _

/-! ### Lock on phase variations -/

lemma gap_eq (x) :
    gap s P k L (pair x (r.bind x)) =
      (L.src (r.wing x)).snd.snd - (P.right.f (r.core x)).snd.snd := by
  simp only [gap, setup, h.wing, h.core, fst_pair, snd_pair]

/-- Binding variation at fixed parameters is proportional
to the phase gap variation. Hence preservation of area through
the wind; also the wind factor in transmission. -/
lemma variation (hx : x ≈⟦c.p⟧ origin c) :
    ∃ j, j ≍⟦c.p⟧ (s.slot x).fst * (s.slot x).snd ∧
      ∀ v, FixedKnobs v → ud r.bind x v =
        j * ((ud L.src (r.wing x) (ud r.wing x v)).snd.snd -
          (ud P.right.f (r.core x) (ud r.core x v)).snd.snd) := by
  obtain ⟨j, hj, he⟩ := h.knot.variation hx
  refine ⟨j, hj, fun v hv => ?_⟩
  rw [he v (by rw [ud_slot]; exact s.slot_fixed hv)]
  simp only [h.gap_eq]
  udiff [(h.leg hx).src_good, h.wing_good.shift hx, h.pre.right.good.shift (h.core_near hx),
    h.core_good.shift hx]
  rfl

private lemma link_form (hx : x ≈⟦c.p⟧ origin c)
    (hv : FixedKnobs v) (hw : FixedKnobs w) :
    uport (ud P.right.f (r.core x) (ud r.core x v)) (ud P.right.f (r.core x) (ud r.core x w)) =
    uport (ud L.src (r.wing x) (ud r.wing x v)) (ud L.src (r.wing x) (ud r.wing x w)) := by
  obtain ⟨j, -, hj⟩ := h.variation hx
  have m (u) : (ud P.right.f (r.core x) (ud r.core x u)).snd.fst = ud r.bind x u := by
    rw [(h.pre.right.shift (h.core_near hx)).ud_clasp c.small_p, h.ud_core hx, clasp_put]
  refine uport_link j ?_ ?_ ?_ ?_
    ((m v).trans (hj v hv)) ((m w).trans (hj w hw)) <;>
      simp only [m, (h.leg hx).ud_src, h.ud_wing hx, fst_pair, snd_pair]

lemma area (hx : x ≈⟦c.p⟧ origin c)
    (hv : FixedKnobs v) (hw : FixedKnobs w) :
    uport (ud Q.left.f x v) (ud Q.left.f x w) =
      uport (ud Q.right.f x v) (ud Q.right.f x w) := by
  rw [h.ud_left hx, h.ud_left hx, h.ud_right hx, h.ud_right hx,
    h.pre.area (h.core_near hx) (h.ud_core_fixed hx hv) (h.ud_core_fixed hx hw),
    h.link_form hx hv hw, ← pair_fst_snd (ud _ _ v), ← pair_fst_snd (ud _ _ w),
    h.ud_wing_fixed hx hv, h.ud_wing_fixed hx hw]
  exact ((h.leg hx).symp_at ..).symm

/-! ### Validity -/

private lemma left_valid : Q.left.Valid c.p (origin c) s.opposite s.sign where
  clasp hx := by
    simp only [h.left]
    rw [h.pre.left.clasp (h.core_near hx), h.core]
    exact opposite_put ..
  good := by
    rw [h.left]
    exact h.core_good.post (h.pre.left.good.shift (h.core_near .nrefl)) le_top
  mat := by
    rw [h.left_mat]
    exact h.core_good.post (h.pre.left.mat.shift (h.core_near .nrefl)) le_top
  normal hx hb := by
    have n := h.pre.left.normal (h.core_near hx) ((h.core_bud _).trans hb)
    constructor
    · simpa only [h.left] using n.plane
    · intro v
      rw [h.ud_left hx, n.push, h.ud_core_bud hx, h.left_mat]
  det hx hb := by
    rw [h.left_mat]
    exact h.pre.left.det (h.core_near hx) ((h.core_bud _).trans hb)

private lemma right_valid : Q.right.Valid c.p (origin c) s s.sign where
  clasp _ := by simp only [h.right, Leg.dst, h.wing, snd_pair, fst_pair]
  good := by
    rw [h.right]
    exact h.wing_good.post (h.leg .nrefl).dst_good le_top
  mat := by
    rw [h.right_mat]
    exact ((h.wing_good.post (h.leg .nrefl).north_good le_top).end_mul
      (h.core_good.post (h.pre.right.mat.shift (h.core_near .nrefl)) le_top)).mono (by trop)
  normal hx hb := by
    have hw := h.wing_plane hx hb
    constructor
    · simpa only [h.right, Leg.dst, fst_pair] using (h.leg hx).planar .nrefl hw
    · intro v
      have n := h.pre.right.normal (h.core_near hx) ((h.core_bud _).trans hb)
      simp only [h.right_mat]
      rw [h.ud_right hx, (h.leg hx).ud_dst, fst_pair,
        (h.leg hx).ud_north c.small_p hw,
        h.ud_wing hx, snd_pair, fst_pair, n.push, h.ud_core_bud hx, umul_apply]
  det hx hb := by
    simp only [h.right_mat]
    rw [udet_mul, (h.leg hx).det_north c.small_p (h.wing_plane hx hb), one_mul]
    exact h.pre.right.det (h.core_near hx) ((h.core_bud _).trans hb)

private lemma fee_arg :
    Good c.p ⊤ (fun x => pair (rsp x) (P.right.f (r.core x))) (origin c) 1 :=
  (Good.id (origin_bound c)).snd.fst.pair
    (h.core_good.post (h.pre.right.good.shift (h.core_near .nrefl)) le_top)

lemma sound : Q.Valid c.p (origin c) s where
  bound := origin_bound c
  left := h.left_valid
  right := h.right_valid
  area hx := h.area hx

lemma wet (hx : x ≈⟦c.p⟧ origin c) (hm : UMesh (s.slot x))
    (hc : P.Wet T (r.core x)) (hw : L.Wet T (rsp x) (r.wing x)) :
    Q.Wet T x := by
  have e : (P.right.f (r.core x)).snd.fst = r.bind x := by
    rw [h.pre.right.clasp (h.core_near hx), h.core]
    exact clasp_put ..
  have a := hc.wet
  rw [h.core_rsp] at a
  have safe := h.knot.safe hx
  have eqn := h.knot.eqn hx
  rw [h.gap_eq] at safe eqn
  obtain ⟨b, f⟩ := a.link hw.wet h.good hm safe
    (by simp only [Leg.src, h.wing, fst_pair, snd_pair])
    (by simp only [e, Leg.src, h.wing, fst_pair, snd_pair]) (e.trans eqn)
  constructor
  · rw [h.left, h.right, h.fee]
    exact b
  · have hd := f.comp (f := fun x => pair (rsp x) (P.right.f (r.core x))) (h.fee_arg.shift hx).cts
    rw [h.fee]
    exact ((hc.cont.comp (h.core_good.shift hx).cts).add hd).add
      (hw.cont.comp (h.wing_good.shift hx).cts)

/-! ### Zero tie -/

lemma bind_zero (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) :
    r.bind x = 0 := (h.knot.zero hx hz).1

lemma core_zero (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) :
    r.core x = s.put x 0 := by simp only [h.core, h.bind_zero hx hz]

lemma ud_bind_zero (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) (hv : s.slot v = 0) :
    ud r.bind x v = 0 := by
  rw [(h.knot.zero hx hz).2 v, ud_slot, hv, ufst_zero, zero_mul]

lemma ud_core_zero (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) (hv : s.slot v = 0) :
    ud r.core x v = s.put v 0 := by rw [h.ud_core hx, h.ud_bind_zero hx hz hv]

lemma ud_core_leaf (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) (v : Ul Pair) :
    ud r.core x (leafDir v) = leafDir v := by
  rw [h.ud_core_zero hx hz (s.slot_fixed (leaf_fixed v)), put_leaf]

lemma ud_core_origin_leaf (v : Ul Pair) :
    ud r.core (origin c) (leafDir v) = leafDir v :=
  h.ud_core_leaf .nrefl (slot_origin ..) _

/-! ### Signals -/

variable {d : Pair} {u : Ul ℝ}

lemma left_trigger (ht : P.left.Trigger c d) : Q.left.Trigger c d := by
  constructor
  · rw [h.ud_left .nrefl, h.core_origin, h.ud_core_origin_leaf, ht.kernel]
  · rw [h.ud_left .nrefl, h.core_origin, h.ud_core_origin_leaf]
    exact ht.phase

lemma ud_core_near (hx : x ≈⟦c.p⟧ origin c) (hv : v ≈⟦c.p⟧ leafDir (std d)) :
    ud r.core x v ≈⟦c.p⟧ leafDir (std d) := by
  have a := h.core_good.vdiff (leafDir_bound (by trop)) hx hv
  rwa [h.ud_core_origin_leaf] at a

/-- Preserve a signal on the left. -/
lemma left_signal (hx : x ≈⟦c.p⟧ origin c) (hs : P.left.Signal c (r.core x) d u) :
    Q.left.Signal c x d u := by
  intro v hv hf
  rw [h.ud_left hx]
  exact hs _ (h.ud_core_near hx hv) (h.ud_core_fixed hx hf)

private lemma wing_kernel (ht : P.right.Trigger c d) :
    ud r.wing (origin c) (leafDir (std d)) = 0 := by
  have hf := leaf_fixed (std d)
  rw [h.ud_wing .nrefl, h.controls.fixed hf, h.core_origin, h.ud_core_origin_leaf, ht.kernel,
    h.ud_bind_zero .nrefl (slot_origin ..) (s.slot_fixed hf), clasp_leaf,
    upair_zero, upair_zero, upair_zero]

private lemma bind_signal (ht : P.right.Trigger c d)
    (hx : x ≈⟦c.p⟧ origin c) (hv : v ≈⟦c.p⟧ leafDir (std d)) (hf : FixedKnobs v) :
    ud r.bind x v ≍⟦c.p⟧ (s.slot x).fst * (s.slot x).snd := by
  have hd : un (leafDir (std d)) ≼⟦c.p⟧ 1 := leafDir_bound (by trop)
  have old := (h.pre.right.good.vdiff hd (h.core_near hx)
    (h.ud_core_near hx hv)).nsnd.nsnd.nreal
  have nw := h.wing_good.vdiff hd hx hv
  rw [h.wing_kernel ht, sub_zero] at nw
  have tiny : un (ud L.src (r.wing x) (ud r.wing x v)) ≺⟦c.p⟧ 1 := by
    trop [(h.leg hx).src_good.ud_le le_top (ud r.wing x v), nw]
  obtain ⟨j, hj, he⟩ := h.variation hx
  rw [he v hf]
  trop [old, tiny.vsnd.vsnd.nreal, ht.phase, hj]

omit h in
private lemma transmit {z d : Ul (V × Dock)} (hz : L.Valid c.p z) (hd : d.fst = 0)
    (hb : (ud L.dst z d).snd.fst = 0) (hc : un (ud L.dst z d).fst ≼⟦c.g⟧ c.s 1) :
    (ud L.dst z d).snd.snd - -d.snd.snd.fst * L.q z ≼⟦c.g⟧ c.s 1 := by
  simp only [hz.ud_dst, fst_pair, snd_pair] at hb hc ⊢
  have e := hz.variation _ hb
  rw [show pair 0 d.snd = d from by rw [← hd, pair_fst_snd]] at e
  rw [e, sub_sub_cancel_left]
  have hw := hz.good.vbound (a := pair 0 (pair 0 (pair 0 1))) (by trop)
  unfold ucenter
  vgrade c.tiny [hc, hw.vfst.mono c.pg]

/-- From a trigger at the previous right edge, get a signal at
the new one with strength given by the tie and leg costs. -/
lemma right_signal (hx : x ≈⟦c.p⟧ origin c) (ht : P.right.Trigger c d)
    (hu : c.s 1 ≺⟦c.g⟧ u)
    (rate : (s.slot x).fst * (s.slot x).snd * L.q (r.wing x) ≍⟦c.g⟧ u) :
    Q.right.Signal c x d u := by
  intro v hv hf
  rw [h.ud_right hx]
  intro hb hc
  have e := transmit (h.leg hx) (h.ud_wing_fixed hx hf) hb hc
  have a : (ud r.wing x v).snd.snd.fst = ud r.bind x v := by
    rw [h.ud_wing hx, snd_pair, snd_pair, fst_pair]
  rw [a] at e
  trop [e, hu, rate, (h.bind_signal ht hx hv hf).mono c.pg]

end Attachment

/-! ## Behavior on zero-slot slices

At zero tie the old board just has the binding at that bank
erased; leaf variations are unchanged. The fresh east leaf
tangents come from applying the leg's east matrix, and hence
the Jacobian is just the old one. Differentiate these formulas
along the slice at the origin.
-/

open Filter in
open scoped Topology in
lemma ud_congr_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Gauge (Ul ℝ)} {x v : Ul E}
    {f h : Ul E → Ul F}
    (hg : SmallGauge g) (hf : UCont 1 f x) (hh : UCont 1 h x)
    (he : ∀ t : Ul ℝ, x + t • v ≈⟦g⟧ x → f (x + t • v) = h (x + t • v)) :
    ud f x v = ud h x v := by
  have heq : ueq (fun t : Ul ℝ => f (x + t • v)) (fun t => h (x + t • v)) 0 := by
    obtain ⟨r, hr, hb⟩ := hg.monad_ball x
    have e (t : Ul ℝ) (ht : un (x + t • v - x) < r) :
        f (x + t • v) = h (x + t • v) := he t (hb _ ht)
    obtain ⟨f, rfl⟩ := hf.internal
    obtain ⟨h, rfl⟩ := hh.internal
    transfer [hr, e]
    generalize rep x _ = a, rep v _ = b, rep r _ = R
    intro hr e
    have hc : ContinuousAt (fun t : ℝ => ‖a + t • b - a‖) 0 := by fun_prop
    exact (hc.eventually (gt_mem_nhds (a := R) (by simpa using hr))).mono e
  have e := ud_congr heq 1
  udiff [hf, hh] at e
  · simpa using e
  · simp

namespace Attachment

variable {T : Setup} {c : Clock} {s : Bank} {P : Panel} {k : Ul Board → Ul V} {L : Leg V}
  {r : Wiring V} {Q : Panel} (h : Attachment T c s P k L r Q)
  {x v : Ul Board}

include h

/-! ### Left (retained) side -/

lemma left_east (x : Ul Board) :
    Q.left.east x = P.left.east (r.core x) := by
  simp only [Edge.east, h.left]

private lemma left_leaf (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) (v : Ul Pair) :
    ud Q.left.east x (leafDir v) = ud P.left.east (r.core x) (leafDir v) := by
  rw [(h.left_valid.shift hx).ud_east, h.ud_left hx, h.ud_core_leaf hx hz,
      (h.pre.left.shift (h.core_near hx)).ud_east]

section

variable (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0)
include hx hz

lemma left_along : Q.left.along x = P.left.along (r.core x) := h.left_leaf hx hz _

lemma left_across : Q.left.across x = P.left.across (r.core x) := h.left_leaf hx hz _

lemma left_tilt : Q.left.tilt x = P.left.tilt (r.core x) :=
  congrArg snd (h.left_along hx hz)

lemma left_jac : Q.left.jac x = P.left.jac (r.core x) := by
  simp only [Edge.jac, h.left_along hx hz, h.left_across hx hz]

end

private lemma ud_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Ul Board → Ul F} (hf : Good c.p ⊤ f (origin c) 1)
    (hg : Good c.p ⊤ g (origin c) 1)
    (hv : s.slot v = 0)
    (he : ∀ t : Ul ℝ, origin c + t • v ≈⟦c.p⟧ origin c →
      s.slot (origin c + t • v) = 0 →
      g (origin c + t • v) = f (r.core (origin c + t • v))) :
    ud g (origin c) v = ud f (origin c) (s.put v 0) := by
  rw [← h.core_origin] at hf
  rw [ud_congr_line c.small_p hg.oneCont (h.core_good.oneCont.post hf.oneCont),
    ud_post h.core_good.oneCont hf.oneCont, h.core_origin,
    h.ud_core_zero .nrefl (s.slot_origin _) hv]
  exact fun t hx => he t hx (by rw [slot_line, hv, slot_origin, smul_zero, zero_add])

lemma left_ud_east (hv : s.slot v = 0) :
    ud Q.left.east (origin c) v = ud P.left.east (origin c) (s.put v 0) :=
  h.ud_slice h.pre.left.east h.left_valid.east hv (fun _ _ _ => h.left_east _)

lemma left_ud_mat (hv : s.slot v = 0) :
    ud Q.left.mat (origin c) v = ud P.left.mat (origin c) (s.put v 0) :=
  h.ud_slice h.pre.left.mat h.left_valid.mat hv (fun _ _ _ => by rw [h.left_mat])

lemma left_ud_jac (hv : s.slot v = 0) :
    ud Q.left.jac (origin c) v = ud P.left.jac (origin c) (s.put v 0) :=
  h.ud_slice h.pre.left.jac h.left_valid.jac hv (fun _ => h.left_jac)

lemma left_ud_tilt (hv : s.slot v = 0) :
    ud Q.left.tilt (origin c) v = ud P.left.tilt (origin c) (s.put v 0) :=
  h.ud_slice h.pre.left.tilt h.left_valid.tilt hv (fun _ => h.left_tilt)

/-! ### Right (fresh) side -/

lemma right_east (x : Ul Board) :
    Q.right.east x = L.center (r.wing x) := by
  simp only [Edge.east, h.right, Leg.dst, fst_pair, Leg.center]

lemma right_ud_east (v : Ul Board) :
    ud Q.right.east (origin c) v =
      ud L.center (base P k c) (ud r.wing (origin c) v) := by
  rw [← h.wing_origin, funext h.right_east]
  exact ud_post h.wing_good.oneCont (h.leg .nrefl).center_good.oneCont _

section
variable (hx : x ≈⟦c.p⟧ origin c) (hz : s.slot x = 0) (hb : bud x = 0)
include hx hz hb

private lemma right_leaf (v : Ul Pair) :
    ud Q.right.east x (leafDir v) =
      uclm (L.east (r.wing x)) (ud P.right.east (r.core x) (leafDir v)) := by
  rw [(h.right_valid.shift hx).ud_east, h.ud_right hx, (h.leg hx).ud_dst, fst_pair,
    h.ud_wing hx, h.controls.fixed (leaf_fixed v), clasp_leaf,
    h.ud_bind_zero hx hz (s.slot_fixed (leaf_fixed v)), upair_zero,
    h.ud_core_leaf hx hz, (h.pre.right.shift (h.core_near hx)).ud_east]
  exact (h.leg hx).ud_east c.small_p (h.wing_plane hx hb) _

lemma right_along :
    Q.right.along x = uclm (L.east (r.wing x)) (P.right.along (r.core x)) :=
  h.right_leaf hx hz hb _

lemma right_across :
    Q.right.across x = uclm (L.east (r.wing x)) (P.right.across (r.core x)) :=
  h.right_leaf hx hz hb _

lemma right_jac : Q.right.jac x = P.right.jac (r.core x) := by
  rw [Edge.jac, h.right_along hx hz hb, h.right_across hx hz hb]
  exact (h.leg hx).east_area c.small_p (h.wing_plane hx hb) _ _

end

lemma right_ud_jac (hv : s.slot v = 0) (hb : bud v = 0) :
    ud Q.right.jac (origin c) v = ud P.right.jac (origin c) (s.put v 0) :=
  h.ud_slice h.pre.right.jac h.right_valid.jac hv
    (fun _ hx hz => h.right_jac hx hz (by simp [bud_line, hb]))

lemma right_ud_along (hv : s.slot v = 0) (hb : bud v = 0) :
    ud Q.right.along (origin c) v =
      uclm (ud L.east (base P k c) (ud r.wing (origin c) v)) (P.right.along (origin c)) +
      uclm (L.east (base P k c)) (ud P.right.along (origin c) (s.put v 0)) := by
  have hw := h.wing_good.oneCont
  have ha := h.core_good.oneCont
  have he := (h.leg .nrefl).east_good.oneCont
  have ht := (h.pre.right.shift (h.core_near .nrefl)).along.oneCont
  rw [ud_congr_line c.small_p h.right_valid.along.oneCont
      ((hw.post he).uclm (ha.post ht)),
    ud_uclm (hw.post he) (ha.post ht), ud_post hw he, ud_post ha ht, h.wing_origin,
    h.core_origin, h.ud_core_zero .nrefl (slot_origin ..) hv]
  exact fun _ hx => h.right_along hx (by simp [slot_line, hv]) (by simp [bud_line, hb])

lemma right_ud_mat (hv : s.slot v = 0) :
    ud Q.right.mat (origin c) v =
      ud L.north (base P k c) (ud r.wing (origin c) v) * P.right.mat (origin c) +
      L.north (base P k c) * ud P.right.mat (origin c) (s.put v 0) := by
  have hw := h.wing_good.oneCont
  have ha := h.core_good.oneCont
  have hn := (h.leg .nrefl).north_good.oneCont
  have hm := (h.pre.right.shift (h.core_near .nrefl)).mat.oneCont
  rw [h.right_mat, ud_end_mul (hw.post hn) (ha.post hm),
    ud_post hw hn, ud_post ha hm, h.wing_origin, h.core_origin,
    h.ud_core_zero .nrefl (slot_origin ..) hv]

lemma ud_wing_origin (hv : s.slot v = 0) (hb : bud v = 0) :
    ud r.wing (origin c) v =
      pair (k v) (pair (pair (ud P.right.east (origin c) (s.put v 0)) 0) (pair 0 (s.clasp v))) := by
  rw [h.ud_wing .nrefl, h.core_origin, h.ud_core_zero .nrefl (slot_origin ..) hv,
    h.ud_bind_zero .nrefl (slot_origin ..) hv,
    ← pair_fst_snd (ud P.right.f _ _).fst,
    (h.pre.right.normal .nrefl (origin_bud _)).push, bud_put, hb, uclm_zero_input,
    h.pre.right.ud_east]

lemma ud_wing_es :
    ud r.wing (origin c) es = Leg.atZero 0 (P.right.along (origin c)) := by
  unfold es
  have f := leaf_fixed (std Pair.e₁)
  rw [h.ud_wing_origin (s.slot_fixed f) (bud_plant ..), h.controls.fixed f,
    put_leaf, clasp_leaf, upair_zero]
  rfl

end Attachment
end OAI.MathematicalPhysics.NewtonianGravity.Two.F
