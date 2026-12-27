module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tremor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Temporary

/-! ## Flicker -/

/-!
Placement inequalities. `Foam` is an upwards-closed condition on the pad
at a single surface ensuring the motion from that surface to the version padded by δ.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open P3 Mask

abbrev slack (k : ℝ) := 8 / Real.exp (-k)

lemma slack_pos (k : ℝ) : 0 < slack k := div_pos (by norm_num) (Real.exp_pos _)

/-- The room for origin errors. -/
abbrev wall (_h : C.Covers G s) : ScaleD s :=
  Twist.base ((3:ℝ) • (C.R.ref + Dock.F C.R))

/-- Bounds needed to handle the scale and origin errors at surface D. -/
structure Foam (h : C.Covers G s) (D Q : ScaleD s) : Prop where
  wall : h.wall ≤ Q
  plus : (2:ℝ) • D + h.wall ≤ Q
  minus : (-2:ℝ) • D + h.wall ≤ Q

lemma foam_eventually (h : C.Covers G s) (D : NT u s) :
    ∃ N : NT u s, ∀ i Q, N.eval i ≤ Q → h.Foam (D.eval i) Q := by
  let H := h.wall.const u
  let p : Ctrl u ℝ := Ctrl.const u 2
  obtain ⟨T,l,m⟩ := exists_ge_ge (p • D + H) (-p • D + H)
  obtain ⟨N,j,k⟩ := exists_ge_ge H T
  refine ⟨N,fun i Q e => ⟨?_,?_,?_⟩⟩
  · exact ((Twist.evalHom u i).monotone' j).trans e
  · exact ((Twist.evalHom u i).monotone' (l.trans k)).trans e
  · exact ((Twist.evalHom u i).monotone' (m.trans k)).trans e

lemma Foam.bound {D Q : ScaleD s} (w : h.Foam D Q)
    {c r : ℝ} (e : |c| ≤ 2*r) :
    c • D + r • h.wall ≤ r • Q := by
  suffices c • D ≤ r • (Q - h.wall) by
    rwa [smul_sub, le_sub_iff_add_le] at this
  obtain ⟨l,m⟩ := abs_le.mp e
  rcases le_total 0 c with p|p
  · rw [show c • D = (c/2) • (2:ℝ) • D by module]
    exact (smul_le_smul_of_nonneg_left (le_sub_iff_add_le.mpr w.plus) (by positivity)).trans
      (smul_le_smul_of_nonneg_right (by linarith) (sub_nonneg.mpr w.wall))
  · rw [show c • D = (-c/2) • (-2:ℝ) • D by module]
    exact (smul_le_smul_of_nonneg_left (le_sub_iff_add_le.mpr w.minus) (by linarith)).trans
      (smul_le_smul_of_nonneg_right (by linarith) (sub_nonneg.mpr w.wall))

abbrev offset (_h : C.Covers G s) (p : Motion.Place) : ScaleD s :=
  Twist.rectangle (fun i => (p.dock i).offset C.R)

abbrev place (h : C.Covers G s) (p : Motion.Place) (D : ScaleD s) :=
  p.len • D + h.offset p

structure Flicker {U} (S : Scope h U) (p q : Cab k) (ε : Grain) : Prop where
  small : ε.val ≤ Real.exp (-k)/4
  thin : S.test.band.Thin ε.val
  len : |q.val.len - S.test.band.slope.lo * p.val.len| ≤ ε.val
  left (i : ↥s) :
    |q.val.left i - S.test.band.contract (realAxis i) (p.val.left i)| ≤ ε.val

namespace Flicker

variable {U : C.R.sat.C} {S : Scope h U} {p q : Cab k} {ε : Grain}
variable (w : Flicker S p q ε)
include w

lemma len_error {a} (t : a ∈ S.test.band.slope) :
    |a * p.val.len - q.val.len| ≤ 2*ε.val := by
  obtain ⟨l,m⟩ := abs_le.mp w.len
  have u := sub_nonneg.mpr t.1
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg u p.val.len_pos.le, ε.2.1]
  · linarith [mul_le_of_le_one_right u p.val.len_le, w.thin.slope_error t]

omit w in
private lemma log_gap {x y : ℝ} (px : Real.exp (-k) / 2 ≤ x) (py : 0 < y)
    (e : y - x ≤ 2*ε.val) :
    Real.log y - Real.log x < slack k * ε.val := by
  have t := Real.exp_pos (-k)
  have l : 0 < x := by linarith
  rw [← Real.log_div py.ne' l.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos py l)).trans_lt ?_
  rw [← div_self l.ne', ← sub_div, div_lt_iff₀ l]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left px
    (mul_nonneg (slack_pos _).le ε.2.1.le))
  rw [show slack k * ε.val * (Real.exp (-k)/2) = 4*ε.val by unfold slack; field_simp; ring]
  linarith [ε.2.1]

lemma log_error {a} (t : a ∈ S.test.band.slope) :
    |p.val.logLen + Real.log a - q.val.logLen| < slack k * ε.val := by
  have l := q.val.exp_le_len q.2
  have u : 0 < a := S.test.band.slope.pos.trans_le t.1
  obtain ⟨i,j⟩ := abs_le.mp (w.len_error t)
  erw [← Real.log_exp p.val.logLen, ← Real.log_exp q.val.logLen, add_comm _ (Real.log a),
    ← Real.log_mul u.ne' p.val.len_pos.ne']
  change |Real.log (a * p.val.len) - Real.log q.val.len| < _
  exact abs_lt.mpr ⟨neg_lt.mpr (by
    rw [neg_sub]
    exact log_gap (by linarith [w.small]) q.val.len_pos (by linarith)),
    log_gap (by linarith [Real.exp_pos (-k)]) (mul_pos u p.val.len_pos) j⟩

lemma tilted (x : Wrd ↥s) {a b} (l : slack k * ε.val ≤ b - a) :
    WW.Matched S.test.band.slope (tilt (x.shift p.val.logLen) a) (tilt (x.shift q.val.logLen) b) :=
  tilt_match _ _ (sub_lt_iff_lt_add'.mp
    ((abs_lt.mp (w.log_error S.test.band.slope.hi_mem)).2.trans_le l)) (by
      linarith [(abs_lt.mp (w.log_error S.test.band.slope.lo_mem)).1])

abbrev origin (S : Scope h U) := Active.baseline S.test h.solo ()

omit w in
lemma pole_origin (i : ↥s) : (origin S).pole i =
    (S.test.band.center (realAxis i)).r • C.R.ref -
      (S.test.band.center (realAxis i)).l • Dock.F C.R := by
  let c := S.test.band.center (realAxis i)
  change c.pole C.R.b = c.r • C.R.b • Pole.H - c.l • C.R.b • Mask.dy
  rw [Arc.pole]
  module

lemma origin_error {a} (t : a ∈ S.test.band.slope) :
    (1-a) • origin S + a • h.offset p.val - h.offset q.val ≤ ε.val • h.wall := by
  refine ⟨fun i => ?_, ?_⟩
  · let c := S.test.band.center (realAxis i)
    have n {d : ℝ} (l : c.l ≤ d) (r : d ≤ c.r) :
        |a * p.val.left i + (1-a)*d - q.val.left i| ≤ 3*ε.val := by
      obtain ⟨i',j⟩ := abs_le.mp (w.thin.contract_error t l r
        (p.val.nonneg i) (p.val.left_lt i).le)
      obtain ⟨x,y⟩ := abs_le.mp (w.left i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change ((1-a) • (origin S).pole i + a • p.val.left i • (C.R.ref - Dock.F C.R) -
      q.val.left i • (C.R.ref - Dock.F C.R)) ≤ ε.val • (3:ℝ) • (C.R.ref + Dock.F C.R)
    rw [pole_origin]
    calc
      _ = (a * p.val.left i + (1-a)*c.r - q.val.left i) • C.R.ref +
          (-(a * p.val.left i + (1-a)*c.l - q.val.left i)) • Dock.F C.R := by
            dsimp only [c]
            module
      _ ≤ (3*ε.val) • C.R.ref + (3*ε.val) • Dock.F C.R :=
        add_le_add (smul_le_smul_of_nonneg_right ((abs_le.mp (n c.lt.le le_rfl)).2)
          (show 0 ≤ C.R.b • Pole.H from smul_nonneg C.R.b_pos.le Pole.H_nonneg))
          (smul_le_smul_of_nonneg_right (neg_le.mp (abs_le.mp (n le_rfl c.lt.le)).1)
            (show 0 ≤ C.R.b • Mask.dy from smul_nonneg C.R.b_pos.le Mask.dy_nonneg))
      _ = _ := by module
  · simp [origin, Active.baseline, offset, wall]

lemma touch {D Q : ScaleD s} (f : h.Foam D Q) :
    S.Touch (h.place p.val D) (h.place q.val D + warp ε Q) := by
  refine ⟨rfl,rfl,fun a t => ?_⟩
  change origin S + a • (h.place p.val D - origin S) ≤ h.place q.val D + warp ε Q
  rw [← sub_le_iff_le_add']
  calc
    _ = (a * p.val.len - q.val.len) • D +
        ((1-a) • origin S + a • h.offset p.val - h.offset q.val) := by
          unfold place
          module
    _ ≤ _ := (add_le_add le_rfl (w.origin_error t)).trans (f.bound (w.len_error t))

end Flicker

end BSD.P4.Context.Covers
end

/-! ## Tune -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ}
variable {h : C.Covers G s}

open Drum Filter

variable {d : Drum C.R (Cab k)}

abbrev Key (d : Drum C.R (Cab k)) (I : Type) := I × d.Fine × Cab k

abbrev Stream (d : Drum C.R (Cab k)) (I : Type) := I × Σ j : d.Fine, d.Ed j

abbrev src (e : Stream d I) : Key d I := (e.1,e.2.1,d.g.p e.2.2.val)
abbrev tgt (e : Stream d I) : Key d I := (e.1,e.2.1,d.g.q e.2.2.val)

abbrev grain (j : d.Fine) : Grain :=
  ⟨δ j, Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩

abbrev ash (i : Key d I) := grain i.2.1
abbrev fuel (d : Drum C.R (Cab k)) (u : I → ℝ) (i : Key d I) := u i.1

structure Artist (h : C.Covers G s) (d : Drum C.R (Cab k)) where
  test {j} (e : d.Ed j) : Scope h (d.g.U e.val)
  move {j} (e : d.Ed j) : Flicker (test e) (d.g.p e.val) (d.g.q e.val) (grain j)

abbrev Artist.key (A : Artist h d) (e : Stream d I) := A.test e.2.2

structure Case (h : C.Covers G s) (d : Drum C.R (Cab k)) (I : Type) where
  lock : Key d I → h.Lock
  par (e : Stream d I) : (lock (src e)).key.Parallel (lock (tgt e)).key

abbrev Bare : Case h d I := ⟨fun _ => h.openLock,fun _ => .glob⟩

@[ext]
structure Tune (_h : C.Covers G s) (d : Drum C.R (Cab k)) (I : Type) where
  word : Key d I → Wrd ↥s
  f : Key d I → ScaleD s

namespace Tune
variable (A : Artist h d) (g : Case h d I) (x y : Tune h d I)

def Fits : Prop :=
  ∀ e : Stream d I, (A.key e).Fits
    (g.lock (src e)) (x.word (src e)) (x.f (src e))
    (g.lock (tgt e)) (y.word (tgt e)) (y.f (tgt e))

def Over : Prop :=
  ∀ i, h.Above (x.word i) (x.f i) (y.word i) (y.f i)

def Wide : Prop := ∀ i, h.Well (x.word i) (x.f i)

/-- Geometry change with small load gap, independent of Case. -/
structure Soft (u : I → ℝ) (x y : Tune h d I) : Prop where
  source : x.Wide
  target : y.Wide
  over : Over x y
  tiny : Tiny (fuel d u) ash (fun i =>
    h.load (y.word i) (y.f i) - h.load (x.word i) (x.f i))

abbrev lo (Q : Key d I → ScaleD s) : Tune h d I := ⟨x.word,Q⟩

structure Attune (Q : Key d I → ScaleD s) : Prop where
  notch (i) : (g.lock i).Notch (Q i) (x.f i)
  hi : x.Wide
  low : Wide (x.lo Q)

def Ready := ∃ Q, Attune g x Q

structure Tight (u : I → ℝ) (g : Case h d I) (x y : Tune h d I) : Prop extends Soft u x y where
  bass : ∃ Q R, Attune g x Q ∧ Attune g y R ∧ Soft u (x.lo Q) (y.lo R)

lemma Tight.ready2 {g : Case h d I} {x y} (t : Tight u g x y) : Ready g y := by
  obtain ⟨_,_,_,p,_⟩ := t.bass
  exact ⟨_,p⟩

abbrev crest (P : Pad u s) : Tune h d I :=
  ⟨fun i => tilt (x.word i) (slack k * ash i),fun i => x.f i + P.move (ash i) i.1⟩

/-- Geometry available for a tune. -/
def Voice (u : I → ℝ) (A : Artist h d) (x : Tune h d I) :=
  ∀ᶠ P : Pad u s in atTop, Fits A Bare x (x.crest P) ∧ Soft u x (x.crest P)

structure Song (u : I → ℝ) (A : Artist h d) (g : Case h d I) (x : Tune h d I) : Prop where
  high : Voice u A x
  low : ∃ D, (∀ i, (g.lock i).Notch (D i) (x.f i)) ∧ Voice u A (x.lo D)

variable {A g x}

lemma Voice.song (v : Voice u A x) : Song u A Bare x :=
  ⟨v,x.f,fun _ => notch_self _,v⟩

namespace Song

variable (v : Song u A g x)
include v

lemma often :
    ∀ᶠ P : Pad u s in atTop, Fits A g x (x.crest P) ∧ Tight u g x (x.crest P) := by
  obtain ⟨D,n,w⟩ := v.low
  filter_upwards [v.high,w] with P ⟨p,r⟩ ⟨q,s⟩
  exact ⟨fun i => (A.key i).fits (g.par _) (n _) ((n _).ship _)
    (p i).word (p i).cuts.top (q i).cuts.top,
    r,_,_,⟨n,r.source,s.source⟩, ⟨fun i => (n i).ship _,r.target,s.target⟩,s⟩

end Song

variable {y z : Tune h d I}

lemma refl : Over x x := fun _ => .up le_rfl

lemma Over.trans (p : Over x y) (q : Over y z) : Over x z :=
  fun i => (p i).trans (q i)

lemma crest_mono {P Q : Pad u s} (l : P ≤ Q) : Over (x.crest P) (x.crest Q) :=
  fun _ => .up (add_le_add le_rfl (Pad.mono_move _ _ l _ _))

lemma over_crest (P : Pad u s) : Over x (x.crest P) :=
  fun _ => ⟨(Quiver.tilted _ (slack_pos _).le _).climb, le_add_of_nonneg_right (Pad.pos_move ..)⟩

end Tune

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
