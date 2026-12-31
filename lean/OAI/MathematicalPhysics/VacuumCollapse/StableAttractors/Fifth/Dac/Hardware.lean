module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Contract

/-!
# DAC machine specification

Open-cut hardware contract (supplied by Logic after tuning). For installed
machines. This is used to prove `solution`; it isn't part of the DAC client API.

The pared operation uses positive-frequency fundamental profiles only. Its
return is factored into grating phases and analytic local columns. On the
output path, a column and a blurring operation are separated by a tilt.
Each pared return or output delivery depends on one (not later) cut epoch,
with explicit fixed delay; LF dependence need not be single-epoch. For
return the delay is a multiple of a batch.

The actual operation is also evaluated at open-cut data. The return
preserves the split ball and is close to the central return.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

open Ep (K RefTime)

/-- One block of the pared machine, indexed by delivery epoch of the
**entire** path on which it lies. -/
abbrev ParedOp := LF → ℤ → Profile → Profile

/-- Modulate the input by a scalar phase or factor pointwise. -/
def times (a : Scalar) (x : Profile) : Profile :=
  fun y => a y • x y

/-- Open-cut operations in their actual, pared, and central versions. -/
structure Hardware where
  central : Central
  /-- Master supply witness for this sublayout. -/
  bank : Witness
  /-- Actual open return. -/
  ret : LF → Tape → Tape
  /-- Actual output, priced (so includes decode factor). -/
  out : LF → Tape → Tape

  -- Pared path delays: back to cut, ahead to output.
  back : ℤ
  ahead : ℤ
  term : Fin grating.n → ParedOp
  column : ParedOp
  blur : ParedOp
  /-- Intermediate profile uses this socket's splitter. -/
  via : Socket

variable [Epoch]

/-- A profile history at the cut. -/
abbrev PStream := ℤ → Profile

def asTape (x : PStream) : Tape :=
  fun n => fundamental (x n)

namespace Hardware

/-- Pared return, allowing the grating to be recentered. -/
def paredRet [Cur] (h : Hardware) (c : X 3) (f : LF) (x : PStream) : PStream :=
  fun n => ∑ j, times (fun y => grate j (y - c)) (h.term j f n (x (n - h.back)))

/-- Pared output, including tilt, blur, and decode. -/
def paredOut [Cur] (h : Hardware) (f : LF) (x : PStream) : PStream :=
  fun n => decode • h.blur f n (times tilt (h.column f n (x (n - h.ahead))))

/-- Central return lifted to actual tapes: extract fundamental positive helicity,
apply the scalar operator and mount again. -/
def centralRet [Cur] (h : Hardware) (s : Socket) (x : Tape) : Tape :=
  fun n => fundamental (s.liftPos (h.central.ret 0 (s.pos (x (n - h.back) 1))))

end Hardware

abbrev PUnit (s : ℋ Socket) := Fit s 0.95 Ep.m 0

/-- Good on the low LF ball, with input profiles in the tight split unit
ball at cap m, output cap d. Includes locality on that output scale,
and a central comparison with cost `q`. -/
structure ParedGood (q : ℝ) (s s' : ℋ Socket) (d : ℝ) (op : ℋ ParedOp)
    (central : ℋ (Scalar → Scalar)) : Prop where
  fit {v : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {x : ℋ Profile} (hx : PUnit s x) :
    Fit s' 0.95 d 0 (op f n x)
  approx {v : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {x : ℋ Profile} (hx : PUnit s x) :
    Split s' 0.95 q (op f n x - s'.liftPos (central (s.pos x)))

  plots {k : PlotKind} {v : ℝ} {f : ℋ (ℝ → LF)} (hv : Low v)
      (hf : ∀ t : ℋ ℝ, K.PlotDom k t → SharpLF v (f t)) (hfp : Ep.lfView.Plot k f)
      (n : ℋ ℤ) {x : ℋ (ℝ → Profile)}
      (hx : ∀ t : ℋ ℝ, K.PlotDom k t → PUnit s (x t)) (hxp : K.Plots k x) :
    K.Plots k (fun t => op (f t) n (x t))
  translate {v : ℝ} {f : ℋ (ℝ → LF)} (hv : Low v)
      (hf : ∀ t : ℋ ℝ, K.Bd 0 t → SharpLF v (f t)) (hfp : Ep.lfView.Plot .arc f)
      (n : ℋ ℤ) {x : ℋ (ℝ → Profile)} (hx : ∀ t : ℋ ℝ, K.Bd 0 t → PUnit s (x t))
      (a : ℋ (X 3)) (ha : K.Fine v a) (hxp : K.Plots .arc (fun t y => x t (y + t • a))) :
    K.Plots .arc (fun t y => op (f t) n (x t) (y + t • a))
  odd {v : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {x : ℋ Profile} (hx : PUnit s x) :
    K.Similar (op f n (-x)) (-op f n x)
  locality {v : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {x x' : ℋ Profile} (hx : PUnit s x) (hx' : PUnit s x')
      (y : ℋ (X 3)) (he : ∀ z : ℋ (X 3), K.Bd (-d) (z - y) → K.Negl (x z - x' z)) :
    K.Negl (op f n x y - op f n x' y)
  sync {v : ℝ} {f g : ℋ LF} (hv : Low v) (hf : SharpLF v f) (hg : SharpLF v g)
      (τ : RefTime) (he : τ.Agrees Ep.lfView f g) (n : ℋ ℤ) (hn : τ.has (Ep.mark n))
      {x : ℋ Profile} (hx : PUnit s x) :
    K.Similar (op f n x) (op g (n + τ.epochs) x)

/-- Full testing LF ball (ordinary cap .051). -/
abbrev FGood := Zone.Good .dac

/-- Loose split unit ball on actual cuts. -/
abbrev UnitAt (s : ℋ Socket) (d : ℝ) := FitTape s 0 d 0

abbrev FUnit (s : ℋ Socket) := UnitAt s (0.051 - Ep.a)

/-- Open-cut hardware contract. `s`: return cut; `s'`: output.
`execute` realizes the actual operations. Comparison to central has cost `q`;
comparison of actual to pared (in low-cap regime) has high accuracy. -/
structure HWGood (q : ℝ) (l : ℋ Layout) (s s' : ℋ Socket) (h : ℋ Hardware) : Prop where
  bank : PlugCert .bank l h.bank
  execute {r : ℋ Run} (hr : PrePlug .dac l h.bank r) (hx : FUnit s (r.take s)) :
    K.TSimilar (r.give s) (h.ret r.lf (r.take s)) ∧
    K.TSimilar (r.give s') (h.out r.lf (r.take s))

  timing : Ev (0 ≤ h.back ∧ Ep.B ∣ h.back ∧ 0 ≤ h.ahead)

  -- Actual
  bounds {d : ℝ} {f : ℋ LF} (hd : High d) (hf : FullLF d f) {x : ℋ Tape}
      (hx : UnitAt s d x) :
    UnitAt s d (h.ret f x) ∧ TapeOK (d + Ep.a) (-runBudget) (h.out f x)
  plots {k : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom k t → FGood (f t)) (hfp : Ep.lfView.Plot k f)
      {x : ℋ (ℝ → Tape)} (hx : ∀ t : ℋ ℝ, K.PlotDom k t → FUnit s (x t))
      (hxp : K.TPlots k x) :
    K.TPlots k (fun t => h.ret (f t) (x t)) ∧ K.TPlots k (fun t => h.out (f t) (x t))
  through {f : ℋ LF} (hf : FGood f) (n : ℋ ℤ) {x y : ℋ Tape}
      (hx : FUnit s x) (hy : FUnit s y) (he : K.TThrough n x y) :
    K.TThrough n (h.ret f x) (h.ret f y)
  sync {f g : ℋ LF} (hf : FGood f) (hg : FGood g)
      (τ : RefTime) (hb : τ.Batch) (he : Zone.Agrees .dac τ f g)
      {x y : ℋ Tape} (hx : FUnit s x) (hy : FUnit s y) (hxy : τ.TSync x y) :
    τ.TSync (h.ret f x) (h.ret g y)

  -- Central
  central : Central.Good h.central
  approx {f : ℋ LF} (hf : FGood f) {x : ℋ Tape} (hx : FUnit s x) (n : ℋ ℤ) :
    SplitTrace s 0 q (h.ret f x n - h.centralRet s x n)

  -- Pared
  term (j : Fin grating.n) : ParedGood q s s Ep.m (h.term j) (h.central.term j)
  column : ParedGood q s h.via Ep.m h.column h.central.column
  blur : ParedGood q h.via s' M h.blur h.central.post
  blur_linear {v : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {x y : ℋ Profile} (hx : PUnit h.via x) (hy : PUnit h.via y)
      {z : ℋ ℂ} (hz : K.Bd 0 z) :
    K.Similar (h.blur f n (z • x + y)) (z • h.blur f n x + h.blur f n y)

  compare {v : ℝ} {f : ℋ LF} (hv : Low v) (hf : FullLF v f) {x : ℋ PStream}
      (hx : ∀ n : ℋ ℤ, PUnit s (x n)) :
    K.TPays (200 * Ep.s) (h.ret f (asTape x) - asTape (h.paredRet 0 f x)) ∧
    K.TPays (200 * Ep.s) (h.out f (asTape x) - asTape (h.paredOut f x))

/-- Hardware availability, with positive comparison cost and a single internal
family for all installations. -/
def HasHardware : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ h : ℋ (Addr → Addr → Hardware),
    ∀ r id : ℋ Addr, Installed (make r id) →
      HWGood q (make r id) (cut r) (output id) (h r id)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
