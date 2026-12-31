module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc

/-!
# Processing columns

Grating and tilt processing, and assembly of the hardware.
* `Path`: summary of semantics on a path, sufficient
  to verify a `ParedGood` contract.
* `UnitPlan`: hardware of a single DAC. Verification:
  * Fork, multiplication tree and join. Forward paths,
    `Active` in any narrow-scale mode.
  * Pre- and post-compose with smoothing to give the pared
    computation, with central comparison. And track it
    against actual performance on the normal LF ball.
  * Both shifts, both smoothing scales as needed, to
    establish `HWGood`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

variable [Epoch]

/-! ## Paths -/

/-- A path starting with smoothing, evaluated on input epoch.
`degree` for homogeneity. -/
structure Path (E : Mode) (s : ℋ Socket) (e : ℋ End)
    (ticks : ℋ ℤ) (degree : ℕ) (op : ℋ ParedOp) (central : ℋ (Scalar → Scalar)) : Prop where
  pure {f : ℋ LF} (hf : GoodLF E f) (k : ℋ ℤ) {x : ℋ Profile} (hx : Ball E E.w s x) :
    Pure E E.d e (op f k x) (central (s.pos x))
  flight {T : Trail E} {v : ℋ (X 3)} (hv : Velocity T.kind E.v v)
      (k : ℋ ℤ) {x : ℋ (ℝ → Profile)} (hx : Flight T E.w s v x) :
    Flying T E.d e v (fun t => op (T.f t) k (x t))
  twins {P : Pairing E} {k k' : ℋ ℤ} (hs : Shift P k k')
      {z : ℋ ℂ} {x y : ℋ Profile} (hx : Twins P E.w ⟨s, unit⟩ k z x y) :
    Twins P E.d e (k+ticks) (z ^ degree) (op P.f k x) (op P.g k' y)

/-- Re-index a pared operation by delivery rather than start epoch.
Delay can include a tail beyond this path (on read path). -/
def delay (n : ℤ) (op : ParedOp) : ParedOp :=
  fun f k => op f (k-n)

def fineMode {d v : ℝ} (hd : d ∈ Set.Icc M Ep.m) (hv : Low v) : Mode :=
  ⟨v, d, Ep.m, _, hv, hd.1, hd.2, .inr ⟨rfl, rfl⟩⟩

section
variable {E : Mode} {s s' : ℋ Socket}

namespace Path

variable {d : ℝ} {n : ℕ} {ticks lag : ℋ ℤ} {op : ℋ ParedOp} {c : ℋ (Scalar → Scalar)}

theorem scale
    (h : Path E s ⟨s', unit⟩ ticks n op c)
    {f : ℋ LF} (hf : GoodLF E f) (k : ℋ ℤ)
    {x : ℋ Profile} (hx : Ball E E.w s x)
    {z : ℋ ℂ} (hz : K.Bd 0 z) :
    K.Similar (op f k (z • x)) (z ^ n • op f k x) :=
  fun p => (h.twins (hf.shift p k)
    ⟨hx.smul_zero hz, hx, hz, fun _ _ _ => by simp only [Pi.smul_apply, sub_self]; exact Negl.zero⟩).center
    (Ep.RefTime.here_has _)

/-- For degree one, additivity is automatic! By scaling homogeneity,
the path equals (in powers) its first derivative at zero; by plots it's
analytic on the ball, so this derivative is additive. -/
theorem add (h : Path E s ⟨s', unit⟩ ticks 1 op c)
    {f : ℋ LF} (hf : GoodLF E f) (k : ℋ ℤ)
    {x y : ℋ Profile} (hx : Ball E E.w s x) (hy : Ball E E.w s y) :
    K.Similar (op f k (x+y)) (op f k x + op f k y) := by
  have hd : K.IsDisk (Ball E E.w s) :=
    ⟨.zero, Fit.add, fun ht hx => hx.smul_zero ht⟩
  let g : ℋ (Profile → Profile) := op f k
  have arc (p : ℋ (X 3)) : K.ArcMap (Ball E E.w s) (fun x => g x p) := by
    intro u v hu hv
    have l : Flight (hf.trail .arc) E.w s 0 (fun t => u + t • v) :=
      ⟨fun _ ht => hu.add (hd.smul ht hv),
        (travels_zero (.all rfl)).mpr fun q =>
          (Plot.const_bd (hu.rapid.pays q)).add
            ((K.plot_id _).smul (.const_bd (hv.rapid.pays q)))⟩
    exact (travels_zero (.all (Mat.mv_zero _))).mp (h.flight .zero k l).travels p
  have diff {v : ℋ Profile} (hv : Ball E E.w s v) :
      K.Similar (fun p => K.polarD v (fun z => g z p) 0) (g v) := by
    intro p b
    change K.Bd b (_ - g v p)
    suffices l : ∀ t : ℋ ℝ, K.PlotDom .arc t → K.Bd b (g (t • v) p - t • g v p) by
      simpa only [pcoeff_arc_smul, ite_true, polarD, zero_add] using
        pcoeff_sub_bd (f := fun t => g (t • v) p) (g := fun t => t • g v p) l 1
    intro t ht
    have ht' : K.Bd 0 (Complex.ofReal t) := Bd.mono_left ht (.all (by simp))
    have a := h.scale hf k hv ht' p b
    simpa only [pow_one, Complex.coe_smul, Pi.smul_apply, Pi.sub_apply] using a
  refine (diff (hx.add hy)).symm.trans (Similar.trans ?_ ((diff hx).add (diff hy)))
  exact fun p => (arc p).polarD_add hd hx hy hd.zero

/-- Discharge the generic pared contract for a path of odd degree.
Parity, locality and sync are all instances of the coupling. -/
theorem pared (hd : d ∈ Set.Icc M Ep.m) (hn : Odd n)
    (h : ∀ {v : ℝ} (hv : Low v), Path (fineMode hd hv) s ⟨s', unit⟩ ticks n op c)
    (hl : Ev (ticks ≤ lag)) :
    ParedGood bonus s s' d (delay lag op) c where
  fit hv hf k _ hx := ((h hv).pure hf (k-lag) hx).ball
  approx hv hf k _ hx := ((h hv).pure hf (k-lag) hx).split
  plots {m} {v} {f} hv hf hp k {x} hx xp := by
    have hx' : Flight (E := fineMode hd hv) ⟨m, f, hf, hp⟩ Ep.m s 0 x :=
      ⟨hx, (travels_zero (Ev.all rfl)).mpr xp⟩
    exact (travels_zero (Ev.all (Mat.mv_zero _))).mp
      ((h hv).flight .zero (k-lag) hx').travels
  translate {v} {f} hv hf hp k {x} hx a ha xa := by
    have hx' : Flight (E := fineMode hd hv) ⟨.arc, f, hf, hp⟩ Ep.m s a x :=
      ⟨hx, xa⟩
    have t := ((h hv).flight (.arc ha) (k-lag) hx').travels
    simp only [unit, Mat.one_mv] at t
    exact t
  odd hv hf k _ hx := by
    have t := (h hv).scale hf (k-lag) hx (K.const_bd (-1 : ℂ))
    simp only [hn.neg_one_pow, neg_smul, one_smul] at t
    exact t
  locality {v} {f} hv hf k _ _ hx hy p hp := by
    have hf : GoodLF (fineMode hd hv) f := hf
    exact ((h hv).twins (hf.shift p (k-lag)) (.one hx hy (fun _ => hp))).compare
      (Ep.RefTime.here_has _)
  sync {v} {f} {g} hv hf hg τ he k hk _ hx := by
    intro p
    let P : Pairing (fineMode hd hv) := ⟨f, g, hf, hg, τ, he, p⟩
    have hs : Shift P k (k+τ.epochs) := Ev.all rfl
    have hm : P.τ.has (Ep.mark (k-lag+ticks)) := hk.epoch (by evt [hl]; omega)
    exact ((h hv).twins (hs.sub lag) (.one hx hx (fun _ _ _ => by
      simp only [sub_self]; exact Negl.zero))).compare hm

end Path

theorem Smooth.Live.path [Ladder] [Shop] {A : Audience} {m : ℋ Smooth} (h : Smooth.Live A E m) :
    Path E m.src m.dst D 1 m.op (⇑m.central) where
  pure hf k _ hx := h.pure hf k hx
  flight := h.flight
  twins hs _ _ _ hx := by
    simp only [pow_one]
    exact h.twins hs hx

end

/-! ## Grating paths -/

namespace UnitPlan
open scoped EvRW

section
variable [Cur] (u : UnitPlan)

/-- One of the fork tiles, keyed by `b`. -/
def tap (b : Addr) : Tile :=
  ⟨u.fork, b, Fork.frame b, Fork.tone b⟩

def tapOut (b : Addr) : End := ⟨u.copy b, Fork.frame b⟩

def clone (i : Tooth) (n : ℕ) := u.tap (Fork.clone i n)

/-- One of the join tiles (imposes grating modulation). -/
def stripe (i : Tooth) : Tile :=
  ⟨u.join, Join.key i, unit, Join.tone i⟩

/-- Where we have smoothed and can proceed to polynomial processing. -/
def head : End := u.pre.dst

/-- Tilted read, just before post-processing. -/
def via : Socket := u.copy []

/-- Return path ticks (from head to cut). -/
def loopTicks := δ + termTicks + δ

def coeff (i : Tooth) : Scalar :=
  (u.stripe i).mask * (u.fold i).mask (grating.power i) *
    ∏ j ∈ Finset.range (grating.power i), (u.clone i j).mask

/-- One term through fanout, multiplication and joining row. -/
def leaf (i : Tooth) (f : LF) (k : ℤ) (x : Profile) : Profile :=
  (u.stripe i).forward f (k+δ+termTicks)
    ((u.fold i).eval (grating.power i) f (k+δ)
      (fun j => (u.clone i j).forward f k x))

def readout := u.tap []

theorem tap_only (b : Addr) (h : b ∈ Fork.keys) :
    u.fork.gate.rowsFor (u.fork.shape.out b) = {b} := by
  change {a ∈ Fork.keys | 0 :: a = 0 :: b} = _
  ext a
  simp only [Finset.mem_filter, List.cons.injEq, true_and, Finset.mem_singleton]
  exact and_iff_right_of_imp (fun e => e.symm ▸ h)

theorem read_tone (x : Profile) :
    spin u.readout.tone x = times tilt x := by
  funext y
  simp [readout, tap, spin, times, wave, Fork.tone_read, tilt, dotProduct, Fin.sum_univ_three]

theorem grate_wave (i : Tooth) :
    wave (u.stripe i).tone = grate i := by
  funext y
  simp [stripe, Join.tone, wave, grate, Grating.phase, smul_dotProduct, dotProduct_smul]

/-- Read path before tilt, as in `Hardware`, but indexed by start epoch. -/
def column (f : LF) (k : ℤ) (x : Profile) :=
  u.readout.forward f (k+D) (u.pre.op f k x)

/-- Return term before grating modulation, indexed by start epoch. -/
def term (i : Tooth) (f : LF) (k : ℤ) (x : Profile) :=
  u.leaf i f (k+D) (u.pre.op f k x)

def central : Central :=
  ⟨u.pre.central, u.post.central, u.coeff, u.readout.mask⟩

def back := D + loopTicks

def ahead := D + δ + D

/-- Assemble the hardware, aligning epochs at path end. -/
def box : Hardware where
  central := u.central
  bank := u.plan.program
  ret := u.ret
  out := u.out
  back := back
  ahead := ahead
  term i := delay back (u.term i)
  column := delay ahead u.column
  blur := delay D u.post.op
  via := u.via

/-- Return polynomial at zero grating displacement. -/
def response (f : LF) (k : ℤ) (x : Profile) :=
  ∑ i, times (grate i) (u.term i f k x)

end

theorem gap : M ≤ Ep.m :=
  sub_le_self _ (mul_nonneg (by norm_num) (Epoch.tiny_pos _).le)

/-- Use M for the post-smoother in any mode. -/
def broad (E : Mode) := { E with d := M, ge := le_rfl, le := gap }

/-- Running at a mode of narrow smoothing width, with
the blueprint staged for execution. -/
structure Active (A : Audience) (E : Mode) (u : ℋ UnitPlan) : Prop where
  staged : Staged A u.plan
  narrow : E.d = Ep.m

namespace Active
variable [Ladder] {A : Audience} {E : Mode} {u : ℋ UnitPlan}
  (H : Active A E u)
include H

omit [Ladder] in
theorem fork : Job.Armed A u.fork := H.staged.left.right.job

omit [Ladder] in
theorem join : Job.Armed A u.join := H.staged.right.left.right.job

theorem branch {b : Addr} (hb : b ∈ Fork.keys) :
    Tile.Through A E (u.tap b) u.head (u.tapOut b) 1 := by
  have h : Job.Key A u.fork b := ⟨H.fork, Ev.all hb⟩
  exact {
    toKey := h
    framed := framed_const (Fork.frame_frame hb)
    tx_here := Ev.all rfl
    phase_here := Ev.all rfl
    price := Ev.all rfl
    bd := by rw [H.narrow]; exact Fork.tone_bd b
    inEnd := by
      evt []
      change (⟨_, (spotFrame (Fork.P b) 0).mm (Fork.frame b)⟩ : End) = _
      rw [Fork.tracks hb]
      rfl
    outEnd := Ev.all rfl
    one := h.pumps 1
    two := h.pumps 2
    tuned := by
      evt []
      change screenGain (Fork.P b) straight * (Fork.amp b * star 1) = 1
      rw [star_one, mul_one]
      exact mul_inv_cancel₀ (screen_ne (Fork.ok hb) straight_ok)
  }

theorem read : Tile.Through A E u.readout u.head ⟨u.via, unit⟩ 1 := by
  have t := H.branch Fork.read_mem
  simp only [tapOut, Fork.frame_read] at t
  exact t

theorem copy (i : Tooth) {n : ℕ} (hn : n < grating.power i) :
    Tile.Through A E (u.clone i n) u.head ((u.fold i).src n) 1 :=
  H.branch (Fork.clone_mem i hn)

omit [Ladder] in
theorem stripe (i : Tooth) :
    Tile.Through A E (u.stripe i) (u.fold i).dst ⟨u.src, unit⟩ (grating.coeff i) := by
  have h : Job.Key A u.join (Join.key i) := ⟨H.join, Ev.all (Join.key_mem i)⟩
  have g := Join.ok (Join.key_mem i)
  exact {
    toKey := h
    framed := framed_const frame_unit
    tx_here := Ev.all rfl
    phase_here := by
      evt []
      change modulate _ (Join.tone (Join.tooth (Join.key i))) = _
      rw [Join.tooth_key]; rfl
    price := Ev.all rfl
    bd := by rw [H.narrow]; exact Join.tone_bd i
    inEnd := by
      evt []
      change (⟨u.product (Join.tooth (Join.key i)), (Join.frame i).mm unit⟩ : End) = _
      rw [Join.tooth_key, unit, Mat.mm_one]; rfl
    outEnd := Ev.all rfl
    one := h.pumps 1
    two := h.pumps 2
    tuned := by
      evt []
      change screenGain _ straight * (Join.amp (Join.key i) * star 1) = _
      rw [star_one, mul_one, Join.amp, Join.tooth_key]
      exact mul_div_cancel₀ _ (screen_ne g straight_ok)
  }

variable [Shop]

theorem fold (i : Tooth) : Fold.Good A E (u.fold i) (grating.power i) :=
  Fold.good (H.staged.right.left.left.item (Finset.mem_univ _))
    (lt_of_lt_of_le (by decide) (grating.power_ge i))

/-- Joined monomial calibration. -/
theorem cal (i : Tooth) : Cal (grating.coeff i) (u.coeff i) := by
  let c := grating.coeff i
  have init := (H.stripe i).cal.mul (H.fold i).cal
  rw [mul_one] at init
  suffices h : ∀ n ≤ grating.power i,
      Cal c ((u.stripe i).mask * (u.fold i).mask (grating.power i) *
        ∏ j ∈ Finset.range n, (u.clone i j).mask) from h _ le_rfl
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    exact fun _ => init
  | succ n ih =>
    intro hn
    have t := (ih (Nat.le_of_succ_le hn)).mul ((H.copy i hn).cal)
    simpa only [Finset.prod_range_succ, mul_one, mul_assoc] using t

variable {f : ℋ LF} {T : Trail E} {P : Pairing E} {R : Performance E A}
  {k k' : ℋ ℤ} {x y : ℋ Profile}

theorem pure (hf : GoodLF E f) (i : Tooth) (k : ℋ ℤ)
    {φ : ℋ Scalar} (hx : Pure E E.d u.head x φ) :
    Pure E E.d ⟨u.src, unit⟩ (u.leaf i f k x)
      (fun y => u.coeff i y * φ y ^ grating.power i) := by
  have h := (H.fold i).pure
    (φ := fun n => (u.clone i n).mask * φ)
    (x := fun n => (u.clone i n).forward f k x)
    hf (k+δ) (fun _ hn => (H.copy i hn).pure hf k hx)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h
  have m := (H.stripe i).pure hf (k+δ+termTicks) h
  simp only [← mul_assoc] at m
  exact m

theorem flying {v : ℋ (X 3)} (hv : Velocity T.kind E.v v)
    (i : Tooth) (k : ℋ ℤ) {x : ℋ (ℝ → Profile)}
    (hx : Flying T E.d u.head v x) :
    Flying T E.d ⟨u.src, unit⟩ v (fun t => u.leaf i (T.f t) k (x t)) :=
  (H.stripe i).flying hv _
    ((H.fold i).flying hv _ (fun _ hn => (H.copy i hn).flying hv k hx))

theorem twins (hs : Shift P k k')
    (i : Tooth) {z : ℋ ℂ} (hx : Twins P E.d u.head k z x y) :
    Twins P E.d ⟨u.src, unit⟩ (k+loopTicks) (z ^ grating.power i)
      (u.leaf i P.f k x) (u.leaf i P.g k' y) := by
  simp only [loopTicks, ← add_assoc]
  exact (H.stripe i).twins ((hs.add δ).add termTicks)
    ((H.fold i).twins (hs.add δ) (fun _ hn => (H.copy i hn).twins hs hx))

theorem read_actual (hx : Seen R E.d u.head.socket k x) :
    Delivered R E.d u.via (k+δ) (times tilt (u.readout.forward R.r.lf k x)) := by
  have o := H.read.deliver (Ev.all (u.tap_only _ Fork.read_mem)) hx
  simp only [read_tone] at o
  exact o

theorem ticket (hx : Seen R E.d u.head.socket k x) (i : Tooth) :
    Job.Ticket u.join R.r (k+δ+termTicks) (Join.key i)
      (times (grate i) (u.leaf i R.r.lf k x)) := by
  have he (n : ℕ) (hn : n < grating.power i) :=
    (H.copy i hn).deliver (Ev.all (u.tap_only _ (Fork.clone_mem i hn))) hx
  have ht (n : ℕ) : Ev ((u.clone i n).tone = 0) :=
    Ev.all (Fork.tone_ne (Fork.clone_ne i n))
  have o := (H.fold i).deliver (R := R) (k := k+δ)
    (x := fun n => (u.clone i n).forward R.r.lf k x)
    (fun n hn => by
      have t := he n hn
      evrw [ht n] at t
      simp only [spin_zero] at t
      exact t.given)
  have m := ((H.stripe i).ticket o.seen).2
  simp only [spin, grate_wave] at m
  exact m

theorem joined (hx : Seen R E.d u.head.socket k x) :
    Sent R.r u.src (k+loopTicks)
      (∑ i, times (grate i) (u.leaf i R.r.lf k x)) := by
  simp only [loopTicks, ← add_assoc]
  refine H.join.settle R.plays (b := []) ?_ ?_ (fun _ => Ev.all rfl) (H.ticket hx)
  · evt []
    change [] ∈ Join.shape.outs
    simp [Join.outs]
  evt []
  intro f
  change (∑ a ∈ {a ∈ Join.shape.keys | Join.shape.out a = []}, f a) = _
  simp [Join.keys, Join.out, Finset.sum_image Join.key_injective.injOn]

/-! ## Assembly with smoothing blocks -/

omit [Ladder] [Shop] in
theorem pre : Smooth.Live A E u.pre :=
  ⟨H.staged.left.left, Ev.all H.narrow.symm⟩

omit [Ladder] [Shop] in
theorem post : Smooth.Live A (broad E) u.post :=
  ⟨H.staged.right.right, Ev.all rfl⟩

theorem term (i : Tooth) :
    Path E u.src ⟨u.src, unit⟩ back (grating.power i) (u.term i) (u.central.term i) where
  pure hf k _ hx := H.pure hf i (k+D) (H.pre.pure hf k hx)
  flight hv k _ hx := H.flying hv i (k+D) (H.pre.flight hv k hx)
  twins hs _ _ _ hx := by
    simp only [back, ← add_assoc]
    exact H.twins (hs.add D) i (H.pre.twins hs hx)

theorem column : Path E u.src ⟨u.via, unit⟩ (D+δ) 1 u.column u.central.column where
  pure hf k _ hx := H.read.pure hf (k+D) (H.pre.pure hf k hx)
  flight hv k _ hx := H.read.flying hv (k+D) (H.pre.flight hv k hx)
  twins hs _ _ _ hx := by
    simp only [← add_assoc, pow_one]
    exact H.read.twins (hs.add D) (H.pre.twins hs hx)

/-- Pared return vs central, on either cut domain (full-cut application
at nominal LF and split shift zero). -/
theorem approx_response
    (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w u.src x) :
    Split u.src E.sh 0 (response u f k x) ∧
    Split u.src E.sh bonus
      (response u f k x - u.src.liftPos (u.central.ret 0 (u.src.pos x))) := by
  let z : ℋ (Tooth → Profile) := fun i => times (grate i) (u.term i f k x)
  let φ : ℋ (Tooth → Scalar) :=
    fun i y => grate i y * u.central.term i (u.src.pos x) y
  have a (i : Tooth) :
      Pure E E.d ⟨u.src, unit⟩ (z i) (φ i) := by
    have b := ((H.term i).pure hf k hx).wave (H.stripe i).bd
    simp only [unit, Mat.one_mv, spin, grate_wave] at b
    exact b
  constructor
  · exact Split.sum _ (fun i _ => (a i).ball.toSplit)
  · have e : Ev (u.central.ret 0 (u.src.pos x) = ∑ i, φ i) := by
      evt []
      funext y
      rw [Central.ret, Finset.sum_apply, sub_zero]
    evrw [e]
    simp only [response, Socket.liftPos_sum, ← Finset.sum_sub_distrib]
    exact Split.sum _ (fun i _ => (a i).split)

theorem first (hx : Seen R E.w u.src k x) :
    Seen R E.d u.head.socket (k+D) (u.pre.op R.r.lf k x) := by
  have t := H.pre.sent hx
  have hz : Ev (u.pre.extra = 0) := Ev.all rfl
  evrw [hz] at t
  simp only [Real.rpow_zero, one_smul] at t
  exact ⟨(H.pre.pure R.good k hx.ball).ball, t.head⟩

theorem sent (hx : Seen R E.w u.src k x) :
    Sent R.r u.src (k+back) (response u R.r.lf k x) := by
  simp only [back, ← add_assoc]
  exact H.joined (H.first hx)

theorem tail (hx : Seen R E.w u.src k x) :
    Sent R.r u.dst (k+ahead)
      (decode • u.post.op R.r.lf (k+D+δ)
        (times tilt (u.column R.r.lf k x))) := by
  simp only [ahead, ← add_assoc]
  let R' : Performance (broad E) A := ⟨R.r, R.plays, R.lf⟩
  have t := (H.read_actual (H.first hx)).seen
  exact H.post.sent (R := R') ⟨t.ball.mono E.relax le_rfl, t.head⟩

end Active

/-! ## Installed hardware -/

namespace Mounted
open scoped Price
variable [Ladder] [Shop] {E : Mode} {u : ℋ UnitPlan} {f : ℋ LF} {k : ℋ ℤ} {x : ℋ Profile}
    (H : Mounted u)
include H

theorem active (he : E.d = Ep.m) : Active (Plan.audience u.plan) E u :=
  ⟨H.staged, he⟩

/-- The pared approximation makes accurate predictions of actual run:
at start epoch k give fundamental, predict all tones after the delays. -/
theorem plays (he : E.d = Ep.m)
    (hf : FullLF E.v f) {v : ℋ Tape} (hv : FUnit u.src v)
    (hx : Ball E E.w u.src x) (eq : Ev (v k 1 = x)) :
    K.TrPays (200 * Ep.s)
      (u.ret f v (k+back) - fundamental (response u f k x)) ∧
    K.TrPays (200 * Ep.s)
      (u.out f v (k+ahead) - fundamental (decode • u.post.op f (k+D+δ)
        (times tilt (u.column f k x)))) := by
  have g : GoodLF E f := sharp hf
  let R : Performance E (Plan.audience u.plan) := ⟨_, H.runs g.top hv, hf⟩
  have t : Seen R E.w u.src k x := by
    refine ⟨hx, fun p _ => Pays.zero.congr ?_⟩
    evt [eq]
    change 0 = (u.run f v).take u.src k 1 - x
    rw [take_src, eq, sub_self]
  exact ⟨((H.active he).sent t).pays, ((H.active he).tail t).pays⟩

private def roughMode : Mode :=
  ⟨0, Ep.m, topCap, 0, ⟨le_rfl, by price⟩, gap, le_rfl, .inl ⟨rfl, rfl⟩⟩

omit H [Shop] in
private theorem small : bonus ≤ 1 := by price

/-- On rough cut and LF domains, actual return approximates central
and satisfies the split bound.

Compare to nominal LF first (LF Lipschitz, `nominal`), then to
pared nominal by `plays`, then to central by `approx_response`. -/
theorem actual (hf : FGood f) {v : ℋ Tape} (hv : FUnit u.src v) (k : ℋ ℤ) :
    SplitTrace u.src 0 0 (u.ret f v k) ∧
    SplitTrace u.src 0 bonus (u.ret f v k - u.box.centralRet u.src v k) := by
  let j : ℋ ℤ := k-back
  have hx : Ball roughMode roughMode.w u.src (v j 1) := (hv j).one
  have g : FullLF roughMode.v 0 := View.Band.zero
  have e := (H.plays (k := j) rfl g hv hx (Ev.all rfl)).1
  evrw [show Ev (j + back = k) from Ev.all (sub_add_cancel _ _)] at e
  have d : SplitTrace u.src 0 bonus (u.ret f v k - fundamental (response u 0 j (v j 1))) := by
    have t := ((H.nominal hf hv k).mono_cost small).add
      (SplitTrace.of_pays e (by price) (by price))
    simpa only [sub_add_sub_cancel] using t
  obtain ⟨a, b⟩ := (H.active (E := roughMode) rfl).approx_response (sharp g) j hx
  constructor
  · have m := (d.mono_cost bonus_pos.le).add a.fundamental
    simp only [sub_add_cancel] at m
    exact m
  · have m := d.add b.fundamental
    simp only [fundamental_sub, sub_add_sub_cancel] at m
    exact m

omit H [Ladder] [Shop] in
private theorem fine : Ep.m ∈ Set.Icc M Ep.m := ⟨gap, le_rfl⟩

/-- On tight fundamental cuts and lower LF cap (normal ball),
pared approximation is highly accurate. -/
theorem compare {v : ℝ} (hv : Low v) (hf : FullLF v f)
    {x : ℋ PStream} (hx : ∀ k : ℋ ℤ, PUnit u.src (x k)) :
    K.TPays (200 * Ep.s) (u.ret f (asTape x) - asTape (u.box.paredRet 0 f x)) ∧
    K.TPays (200 * Ep.s) (u.out f (asTape x) - asTape (u.box.paredOut f x)) := by
  have h : FUnit u.src (asTape x) := fun k =>
    (((hx k).mono (by price) le_rfl).shift (by norm_num)).fundamental
  have t (k : ℋ ℤ) := H.plays (E := fineMode fine hv) (k := k)
    rfl hf h (hx k) (Ev.all (fundamental_one _))
  constructor
  · intro k
    have b := (t (k-back)).1
    simp only [sub_add_cancel] at b
    simp only [Pi.sub_apply, asTape, Hardware.paredRet, sub_zero]
    exact b
  · intro k
    have b := (t (k-ahead)).2
    simp only [sub_add_cancel] at b
    evrw [show Ev (k-ahead+D+δ = k-D) from by evt []; unfold ahead; omega] at b
    exact b

theorem central : Central.Good u.central := by
  have a := H.active (E := roughMode) rfl
  exact {
    pre := a.pre.smoother
    post := a.post.smoother
    coeff i := (a.cal i).rapid
    weight := a.read.cal.rapid
    coeff_near i _ := (a.cal i).peak.center
    weight_near _ := a.read.cal.peak.center
  }

/-- Every installed plan meets the hardware specification, by the
assembly here and the rough theory in `Supply` and `Accuracy`. -/
theorem hardware :
    HWGood bonus u.plan.layout u.src u.dst u.box where
  bank := H.bank
  execute hr hx := H.execute hr hx
  timing := by
    evt [clock] with c
    have e : back = D + N * D := by unfold back loopTicks termTicks; omega
    have p := c.D_pos.le
    have d : (Ep.B : ℤ) ∣ D := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    change 0 ≤ back ∧ _ ∣ back ∧ 0 ≤ D + δ + D
    rw [e]
    exact ⟨add_nonneg p (mul_nonneg (Int.natCast_nonneg _) p),
      dvd_add d (dvd_mul_of_dvd_right d _), add_nonneg (add_nonneg p c.positive.le) p⟩
  bounds hd hf _ hx :=
    H.bounds hd hf hx (fun k =>
      (H.actual View.Band.zero (hx.mono (le_sub_iff_add_le.mpr hd.2) le_rfl) k).1)
  plots hf hp _ hx xp := H.plots (fun t ht => short (hf t ht)) hp hx xp
  through hf n _ _ hx hy he := H.through (short hf) n hx hy he
  sync hf hg τ _ he _ _ hx hy hxy := H.sync (short hf) (short hg) τ he hx hy hxy
  central := H.central
  approx hf _ hx n := (H.actual hf hx n).2
  term i := Path.pared fine (grating.odd i) (fun _ => (H.active rfl).term i) (Ev.all le_rfl)
  column := Path.pared fine odd_one (fun _ => (H.active rfl).column)
    (clock.mono fun c => le_add_of_nonneg_right c.D_pos.le)
  blur := Path.pared ⟨le_rfl, gap⟩ odd_one
    (fun hv => (H.active (E := fineMode fine hv) rfl).post.path) (Ev.all le_rfl)
  blur_linear hv hf n _ _ hx hy _ hz := by
    let g := (H.active (E := fineMode fine hv) rfl).post.path
    have s := g.scale hf (n-D) hx hz
    simp only [pow_one] at s
    exact (g.add hf (n-D) (hx.smul_zero hz) hy).trans (s.add .refl)
  compare hv hf _ hx := H.compare hv hf hx

end Mounted
end UnitPlan

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
