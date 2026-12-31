module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Response
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Poisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.AnalyticDisc.Recur


open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace OAI.Analysis.VectorCalculus
open scoped RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ShearTransfer
open Analysis.AsymptoticField FirstVariation Set PressureLaw Index
open scoped FastCol

variable [Scale]

/-!
## Weighted totals of ribbons

We can use `HasISum` directly since it doesn't require full model
compatibility (MV) or finite dimensionality. Using primitives gives
convenient mapping properties, including commutation with the NI
differential of a response.
-/

section
variable [RibbonResponse.Blade] {ι : Type} [Index ι]
open scoped Topology

/-- Weighted total in ribbon space, defined by existence of a discrete primitive. -/
def Total (w : ι → 𝓡) (f : ι → RibbonResponse.Ribbon) (x : RibbonResponse.Ribbon) :=
  HasISum 0 (count ι).last (fun i => w (decode i) • f (decode i)) x

variable {w : ι → 𝓡} {f g : ι → RibbonResponse.Ribbon} {x y : RibbonResponse.Ribbon}

theorem Total.change (hf : Total w f x) (h : ∀ i, f i = g i) (e : x = y) :
    Total w g y := by
  rwa [← e, ← funext h]

theorem Total.add (hf : Total w f x) (hg : Total w g y) :
    Total w (fun i => f i + g i) (x + y) := by
  obtain ⟨F, hF, s, rfl⟩ := hf
  obtain ⟨G, hG, t, rfl⟩ := hg
  refine ⟨_, hF.hadd hG, fun i hi => ?_, add_sub_add_comm ..⟩
  dsimp only
  rw [add_sub_add_comm, s i hi, t i hi, smul_add]

theorem Total.mul (hf : Total w f x) (r : RibbonResponse.Ribbon) :
    Total w (fun i => r * f i) (r * x) := by
  obtain ⟨F, hF, s, rfl⟩ := hf
  refine ⟨_, (NearlyInternalOn.const r).hmul hF, fun i hi => ?_, (mul_sub ..).symm⟩
  rw [← mul_sub, s i hi, mul_smul_comm]

theorem Total.pump (hf : Total w f x) :
    Total w (fun i => RibbonResponse.pump (f i)) (RibbonResponse.pump x) := by
  obtain ⟨F, hF, s, rfl⟩ := hf
  refine ⟨_, hF.pump, fun i hi => ?_, (map_sub ..).symm⟩
  rw [← map_sub, s i hi, map_smul]

theorem Responds.total {U : Set Phase} {H : Phase → 𝓡} (h : Responds U H)
    {z : Phase} (hz : U ∈ 𝓝 z) (hf : Total w f x) (hg : Total w g y) :
    pair w (fun i => fderiv 𝓡 H z (f i, g i)) = fderiv 𝓡 H z (x, y) := by
  obtain ⟨F, hF, s, rfl⟩ := hf
  obtain ⟨G, hG, t, rfl⟩ := hg
  refine HasISum.isum_eq ⟨_, h.ni_fderiv hz kSet_irange (hF.prod hG),
    fun i hi => ?_, (map_sub (fderiv 𝓡 H z) _ _).symm⟩
  dsimp only
  rw [← map_sub, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (Prod.ext (s i hi) (t i hi))

/-- For varying data, verify a total pointwise (assemble discrete primitives). -/
theorem total_ev (hw : Varies w) (hf : Varies f)
    (he : ∀ s, ∀ t ∈ RibbonResponse.tape, total
      (fun i => w i • RibbonResponse.ev s t (f i)) = RibbonResponse.ev s t x) :
    Total w f x := by
  have ni (s) : NearlyInternalOn (fun p => w (decode p.2) • RibbonResponse.ev s p.1 (f (decode p.2)))
      (RibbonResponse.tape ×ˢ (count ι).idx) :=
    hw.ni.liftRight.smul (hf.ni.ribbon_ev s).swapPair
  choose F hF step using fun s => exists_isum_primitive (g :=
    fun t i => w (decode i) • RibbonResponse.ev s t (f (decode i))) (ni s)
  let G i := RibbonResponse.pack fun s t => F s i t
  let J := irange (cceil 0) (cfloor (count ι).last + 1)
  have atG (s i) (hi : i ∈ J) (t) (ht : t ∈ RibbonResponse.tape) :
    RibbonResponse.ev s t (G i) = F s i t :=
    RibbonResponse.ev_pack (fun s => (hF s).holdLeft hi) s ht
  have hG : NearlyInternalOn G J :=
    RibbonResponse.ribbon_ni fun s => (hF s).congr (fun _ hp => atG s _ hp.1 _ hp.2)
  have law (s t) (ht : t ∈ RibbonResponse.tape) (i) (hi : i ∈ (count ι).idx) :
      RibbonResponse.ev s t (G (i + 1)) - RibbonResponse.ev s t (G i) =
        w (decode i) • RibbonResponse.ev s t (f (decode i)) := by
    obtain ⟨hi', hi''⟩ := mem_irange_succ hi
    rw [atG s _ hi'' _ ht, atG s _ hi' _ ht]
    exact step s t ht i hi
  refine ⟨G, hG, fun i hi => RibbonResponse.ribbon_ext fun s t ht => ?_,
    RibbonResponse.ribbon_ext fun s t ht => ?_⟩
  · dsimp only
    rw [RibbonResponse.ev_sub, RibbonResponse.ev_smul, law s t ht i hi]
  · rw [RibbonResponse.ev_sub, ← he s t ht]
    exact (isum_of_primitive ((hG.ribbon_ev s).holdRight ht) (law s t ht)).symm

end

/-!
## Slope synthesis interface

The track condition (Paper III (RL5)) is expressed using all
`Moment`s: polynomials in a=L(T-z) and L from the span of L, 1,
a and a². It is required on an open set, so can also be used with
dual numbers (for the test variations).
-/

/-- Coefficients on (L,1,a,a²). -/
structure Moment where
  i : 𝓡
  j : 𝓡
  k : 𝓡
  m : 𝓡

/-- Moment polynomial times `r / ((η+a)²+r²)`. -/
def Moment.score (M : Moment) (T η r L z : 𝓡) :=
  let a := L * (T - z)
  (M.i * L + M.j + M.k * a + M.m * a^2) * r / ((η + a)^2 + r^2)

namespace Moment
variable (M : Moment)

theorem ni {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {T η r L z : X → 𝓡} {S : Set X}
    (hT : NearlyInternalOn T S) (hη : NearlyInternalOn η S) (hr : NearlyInternalOn r S)
      (hL : NearlyInternalOn L S) (hz : NearlyInternalOn z S)
    (hp : ∀ x ∈ S, 0 < r x) :
    NearlyInternalOn (fun x => M.score (T x) (η x) (r x) (L x) (z x)) S := by
  unfold score
  dsimp only
  exact NearlyInternalOn.div (by fun_prop) (by fun_prop) fun _ hx => (Poisson.denom (hp _ hx) _).ne'

theorem reg {T η r L z : (𝓡 × 𝓡) → 𝓡} {S : Set (𝓡 × 𝓡)}
    (hT : RegularOn T S) (hη : RegularOn η S) (hr : RegularOn r S)
      (hL : RegularOn L S) (hz : RegularOn z S)
    (hp : ∀ x ∈ S, 0 < r x) :
    RegularOn (fun x => M.score (T x) (η x) (r x) (L x) (z x)) S := by
  unfold score
  dsimp only
  exact RegularOn.div (by fun_prop) (by fun_prop) fun _ hx => (Poisson.denom (hp _ hx) _).ne'

end Moment

/-!
## Value and derivative

`Value f x` says the value and derivative of f at zero are given
by the dual number x.
-/

/-- The value and derivative at zero. -/
structure Value (f : 𝓡 → 𝓡) (x : RibbonResponse.Duet) : Prop where
  zero : f 0 = base x
  deriv : HasDerivAt f (var x) 0

/-- Straight line witnessing a value and derivative. -/
def probe (x : RibbonResponse.Duet) (z : 𝓡) := base x + z * var x

/-- Action of a differentiable function on dual numbers. -/
def swing (f : 𝓡 → 𝓡) (x : RibbonResponse.Duet) : RibbonResponse.Duet :=
  both (f (base x)) (_root_.deriv f (base x) * var x)

namespace Value

variable {f g : 𝓡 → 𝓡} {x y : RibbonResponse.Duet}

theorem probe (x : RibbonResponse.Duet) : Value (probe x) x :=
  ⟨by simp [ShearTransfer.probe], hasDerivAt_add_smul _ _ _⟩

theorem swing (hf : Value f x) (hg : DifferentiableAt 𝓡 g (base x)) :
    Value (fun z => g (f z)) (swing g x) :=
  ⟨congrArg g hf.zero, HasDerivAt.comp 0
    (by rw [hf.zero]; exact hg.hasDerivAt) hf.deriv⟩

theorem const (c : 𝓡) : Value (fun _ => c) (algebraMap 𝓡 RibbonResponse.Duet c) :=
  ⟨rfl, hasDerivAt_const _ _⟩

theorem add (hf : Value f x) (hg : Value g y) :
    Value (fun z => f z + g z) (x + y) :=
  ⟨congrArg₂ _ hf.zero hg.zero, hf.deriv.add hg.deriv⟩

theorem sub (hf : Value f x) (hg : Value g y) :
    Value (fun z => f z - g z) (x - y) :=
  ⟨congrArg₂ _ hf.zero hg.zero, hf.deriv.sub hg.deriv⟩

theorem smul (c : 𝓡) (hf : Value f x) :
    Value (fun z => c * f z) (c • x) :=
  ⟨congrArg (c * ·) hf.zero, hf.deriv.const_mul c⟩

theorem mul (hf : Value f x) (hg : Value g y) :
    Value (fun z => f z * g z) (x * y) :=
  ⟨congrArg₂ _ hf.zero hg.zero, by
    rw [var_mul, ← hf.zero, ← hg.zero]
    exact hf.deriv.mul hg.deriv⟩

theorem sq (hf : Value f x) : Value (fun z => (f z)^2) (x^2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem inv (hf : Value f x) (hne : base x ≠ 0) :
    Value (fun z => (f z)⁻¹) x⁻¹ :=
  ⟨congrArg Inv.inv hf.zero,
    (hf.deriv.inv (hf.zero ▸ hne)).congr_deriv (by
      rw [hf.zero, RibbonResponse.var_inv, div_eq_mul_inv, ← inv_pow]
      ring)⟩

open Filter Topology in
theorem unique (i : Value f x) (j : Value g y) (e : f =ᶠ[𝓝 0] g) : x = y :=
  stereo_ext (i.zero.symm.trans (e.eq_of_nhds.trans j.zero))
    (i.deriv.unique (j.deriv.congr_of_eventuallyEq e))

end Value

/-!
## Programming the clock

`modulate f T` evaluates the clock program f at the clock T,
including test variations. If f is smooth, this operation is
line-differentiable in the ribbon algebra.
-/

section
variable {f : 𝓡 → 𝓡}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.RegOn.derive
    (h : Regular f) : Regular (deriv f) := by
  rw [deriv_as_dirDerivWithin]; exact h.cd uniqueDiffOn_univ 1

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.RegOn.diffAt
    (h : Regular f) (x : 𝓡) : DifferentiableAt 𝓡 f x :=
  differentiableOn_univ.mp h.diff _

section
variable (h : Regular f) (x v : RibbonResponse.Duet)
include h

private theorem ni_swing : NearlyInternal (swing f) :=
  (h.ni.after NearlyInternalOn.id.dbase).dboth
    (((Asymptotic.RegOn.derive h).ni.after NearlyInternalOn.id.dbase).mul NearlyInternalOn.id.dvar)

private theorem derivative (z : 𝓡) :
    HasDerivAt (fun z : 𝓡 => swing f (x + z • v)) (swing (deriv f) (x + z • v) * v) z := by
  have p (g : RibbonResponse.Duet → 𝓡) : HasDerivAt (fun u => g x + u * g v) (g v) z :=
    hasDerivAt_add_smul _ _ _
  refine (((Asymptotic.RegOn.diffAt h _).hasDerivAt.comp z (p base)).prodMk
    (((Asymptotic.RegOn.diffAt (Asymptotic.RegOn.derive h) _).hasDerivAt.comp z (p base)).mul
      (p var))).congr_deriv ?_
  refine Prod.ext rfl ?_
  dsimp only [Function.comp_apply]
  change _ = var (swing (deriv f) (x + z • v) * v)
  rw [var_mul]
  simp only [swing, base_both, var_both, var_add,
    RibbonResponse.var_smul, base_add, RibbonResponse.base_smul]
  ring

end

variable [RibbonResponse.Blade]

/-- Evaluate a function on a ribbon (works if regular). -/
def modulate (f : 𝓡 → 𝓡) (T : RibbonResponse.Ribbon) : RibbonResponse.Ribbon :=
  RibbonResponse.pack fun s t => swing f (RibbonResponse.ev s t T)

variable (h : Regular f)
include h

theorem ev_modulate (s : Bool) {t} (ht : t ∈ RibbonResponse.tape) (T : RibbonResponse.Ribbon) :
    RibbonResponse.ev s t (modulate f T) = swing f (RibbonResponse.ev s t T) :=
  RibbonResponse.ev_pack (fun _ => (ni_swing h).after (RibbonResponse.ni_ev ..)) s ht

theorem n_modulate (s : Bool) {t} (ht : t ∈ RibbonResponse.tape) (T : RibbonResponse.Ribbon) :
    (modulate f T).n s t = f (T.n s t) :=
  congrArg base (ev_modulate h s ht T)

theorem v_modulate (s : Bool) {t} (ht : t ∈ RibbonResponse.tape) (T : RibbonResponse.Ribbon) :
    (modulate f T).v s t = deriv f (T.n s t) * T.v s t :=
  congrArg var (ev_modulate h s ht T)

theorem line_modulate (T V : RibbonResponse.Ribbon) :
    HasLineDerivAt 𝓡 (modulate f) (modulate (deriv f) T * V) T V := by
  have m {g : 𝓡 → 𝓡} (hg : Regular g) : NearlyInternal (fun z : 𝓡 => modulate g (T + z • V)) := by
    have p : NearlyInternal (fun z : 𝓡 => T + z • V) :=
      (NearlyInternalOn.const T).hadd (NearlyInternalOn.id.hsmul (NearlyInternalOn.const V))
    exact RibbonResponse.ribbon_ni fun s => ((ni_swing hg).after (p.ribbon_ev s)).congr
      fun _ hp => ev_modulate hg s hp.2 _
  have d := RibbonResponse.ribbon_deriv (m h)
    ((m (Asymptotic.RegOn.derive h)).hmul (NearlyInternalOn.const V))
  rw [zero_smul, add_zero] at d
  refine d fun s t ht z => ?_
  simp only [RibbonResponse.ev_mul, ev_modulate h s ht, ev_modulate
    (Asymptotic.RegOn.derive h) s ht, RibbonResponse.ev_add, RibbonResponse.ev_smul]
  exact derivative h _ _ z

end

open Filter Topology

/-!
## Playing the keys

The keys are a fixed set of slopes, encoded by L,z (physical slope
is Lz). When weights have the required moments for a clock
program, we obtain totals in the ribbon algebra.
-/

/-- Lift a local sum identity to dual numbers by differentiation. -/
private theorem Value.sum_eq {a b} {f : 𝓡 → 𝓡 → 𝓡} {x : 𝓡 → RibbonResponse.Duet}
    {g : 𝓡 → 𝓡} {y : RibbonResponse.Duet}
    (hv : ∀ i ∈ irange a b, Value (fun z => f z i) (x i)) (hg : Value g y)
    (hx : NearlyInternalOn x (irange a b)) {U} (o : IsOpen U) (m : 0 ∈ U)
    (h : RegularOn (fun p => f p.1 p.2) (U ×ˢ irange a b))
    (e : (fun z => isum a b (f z)) =ᶠ[𝓝 0] g) :
    isum a b x = y := by
  apply stereo_ext
  · rw [← isum_map hx NearlyInternalOn.id.dbase base_sub, ← hg.zero, ← e.eq_of_nhds]
    exact isum_congr (fun i hi => (hv i hi).zero.symm)
  · rw [← isum_map hx NearlyInternalOn.id.dvar var_sub, ← hg.deriv.deriv, ← e.deriv_eq,
      deriv_as_dirDerivWithin]
    refine Eq.trans ?_ (h.cds_isum_const_open o m [1]).symm
    exact isum_congr fun i hi => ((hv i hi).deriv.deriv.symm.trans
      (congrFun (deriv_as_dirDerivWithin _) _))

/-- A fixed bank of shear parameters. -/
class Machine where
  Key : Type
  [index : Index Key]
  pilot : Key
  keyL : Key → 𝓡
  keyZ : Key → 𝓡
  kickSize : 𝓡
  varL : Varies keyL
  varZ : Varies keyZ
  kickSize_ne : kickSize ≠ 0

attribute [implicit_reducible, instance] Machine.index
export Machine (Key pilot keyL keyZ kickSize varL varZ kickSize_ne)

section
variable [Machine]

/-- Slope moment identities in a neighborhood of a clock value and shape. -/
def Chord (w : Key → 𝓡) (f : 𝓡 → 𝓡) (T η r : 𝓡) : Prop :=
  ∀ M : Moment, ∀ᶠ x : 𝓡 × 𝓡 × 𝓡 in 𝓝 (T, η, r),
    total (fun i => w i * M.score x.1 x.2.1 x.2.2 (keyL i) (keyZ i)) = M.i * f x.1

variable {w : Key → 𝓡} {f : 𝓡 → 𝓡}
  {T η r : RibbonResponse.Duet} (M : Moment)

/-- Lift chord to dual numbers (evaluate along lines in (T,η,r)). -/
theorem Chord.tangent (h : Chord w f (base T) (base η) (base r))
    (hw : Varies w) (hf : Regular f) (hr : 0 < base r)
    {p : Key → RibbonResponse.Duet} (hp : Varies p)
    (hv : ∀ i, Value
      (fun z => w i * M.score (probe T z) (probe η z) (probe r z) (keyL i) (keyZ i))
      (p i)) :
    total p = M.i • swing f T := by
  let U := {z | 0 < probe r z}
  have reg (x : RibbonResponse.Duet) : RegularOn (probe x) U :=
    (.add (.const _) (.mul .id (.const _)))
  refine Value.sum_eq (fun i _ => hv (decode i))
    (((Value.probe T).swing (Asymptotic.RegOn.diffAt hf _)).smul _)
    hp.ni (U := U) (isOpen_lt continuous_const (by unfold probe; fun_prop))
    (by simpa [U, probe] using hr)
    ((Suspension.discrete hw.ni).liftRight.mul
      (M.reg (reg T).liftLeft (reg η).liftLeft (reg r).liftLeft
        (Suspension.discrete varL.ni).liftRight (Suspension.discrete varZ.ni).liftRight
        (fun _ hp => hp.1)))
    ?_
  have lim (x : RibbonResponse.Duet) : Tendsto (probe x) (𝓝 0) (𝓝 (base x)) := by
    rw [← (Value.probe x).zero]; exact (Value.probe x).deriv.continuousAt
  exact ((lim T).prodMk_nhds ((lim η).prodMk_nhds (lim r))).eventually (h M)

end

variable [RibbonResponse.Blade]

/-- a = L(T−z). -/
def bend (T : RibbonResponse.Ribbon) (L z : 𝓡) := RibbonResponse.note L * (T - RibbonResponse.note z)

/-- Moment score lifted to ribbons. -/
def Moment.chime (M : Moment) (T η r : RibbonResponse.Ribbon) (L z : 𝓡) : RibbonResponse.Ribbon :=
  let a := bend T L z
  (RibbonResponse.note (M.i * L + M.j) + RibbonResponse.note M.k * a +
    RibbonResponse.note M.m * a^2) * r * (RibbonResponse.tone (η + a) r)⁻¹

theorem Moment.chime_value (M : Moment) (T η r : RibbonResponse.Ribbon)
    (L z : 𝓡) (hr : RibbonResponse.Bright r)
    (s : Bool) {t : 𝓡} (ht : t ∈ RibbonResponse.tape) :
    Value (fun w => M.score (probe (RibbonResponse.ev s t T) w) (probe (RibbonResponse.ev s t η) w)
      (probe (RibbonResponse.ev s t r) w) L z) (RibbonResponse.ev s t (M.chime T η r L z)) := by
  have hc := (hr.tone (η + bend T L z)).clear
  dsimp only [chime, score, div_eq_mul_inv]
  rw [RibbonResponse.ev_mul, RibbonResponse.ev_inv hc s ht, RibbonResponse.ev_mul]
  have ha : Value (fun w => L * (probe (RibbonResponse.ev s t T) w - z))
    (RibbonResponse.ev s t (bend T L z)) := by
    rw [bend, RibbonResponse.ev_mul, RibbonResponse.ev_sub,
      RibbonResponse.ev_note, RibbonResponse.ev_note]
    exact (Value.const _).mul ((Value.probe _).sub (Value.const _))
  refine Value.mul (Value.mul ?_ (Value.probe _)) (Value.inv ?_ (hc s t ht))
  · simp only [RibbonResponse.ev_add, RibbonResponse.ev_mul,
      RibbonResponse.ev_sq, RibbonResponse.ev_note]
    exact ((Value.const _).add ((Value.const _).mul ha)).add ((Value.const _).mul ha.sq)
  · simp only [RibbonResponse.tone, RibbonResponse.ev_add, RibbonResponse.ev_sq]
    exact ((Value.probe _).add ha).sq.add (Value.probe _).sq

/-- Lift the moment identities to ribbons. -/
theorem sound [Machine] {w : Key → 𝓡} {f : 𝓡 → 𝓡}
    (hw : Varies w) (hf : Regular f)
    {T η r : RibbonResponse.Ribbon} (hr : RibbonResponse.Bright r)
    (h : ∀ s, ∀ t ∈ RibbonResponse.tape, Chord w f (T.n s t) (η.n s t) (r.n s t)) (M : Moment) :
    Total w (fun i => M.chime T η r (keyL i) (keyZ i)) (M.i • modulate f T) := by
  have ni : Varies (fun i => M.chime T η r (keyL i) (keyZ i)) := by
    have a := varL.ni.note.hmul ((NearlyInternalOn.const T).hsub varZ.ni.note)
    have p := ((((NearlyInternalOn.const M.i).mul varL.ni).add (NearlyInternalOn.const M.j)).note.hadd
      ((NearlyInternalOn.const (RibbonResponse.note M.k)).hmul a)).hadd
        ((NearlyInternalOn.const (RibbonResponse.note M.m)).hmul a.hsq)
    exact (p.hmul (NearlyInternalOn.const r)).hmul
      ((((NearlyInternalOn.const η).hadd a).hsq.hadd (NearlyInternalOn.const (r^2))).hinv
        (fun _ _ => (hr.tone _).clear))
  refine total_ev hw ni (fun s t ht => ?_)
  rw [RibbonResponse.ev_smul, ev_modulate hf s ht]
  exact (h s t ht).tangent (T := RibbonResponse.ev s t T)
    (η := RibbonResponse.ev s t η) (r := RibbonResponse.ev s t r)
    M hw hf (hr s t ht) (hw.ni.smul ((ni.ni.ribbon_ev s).holdRight ht))
    (fun _ => (M.chime_value T η r _ _ hr s ht).smul _)

/-!
## Clock acceleration synthesis

We derive from the four moment identities the synthesis of the
clock-program vector field by triple tangents. This is the
calculation in §RL.o1; we use integration by parts in the form
of the Rota–Baxter identity.
-/

/-- For fixed shape and slope, the triple tangent.
The argument `W` is η+a, and `B` is the middle-shear clock. -/
def strike (Q r W B : RibbonResponse.Ribbon) (L : 𝓡) : Phase :=
  let d := 2 * Q * (W * B)
  (d, (W^2 - r^2) * B - RibbonResponse.note L * RibbonResponse.pump d)

theorem shift_pump (r : 𝓡) (V : RibbonResponse.Ribbon) :
    RibbonResponse.note r * RibbonResponse.pump V = RibbonResponse.pump (RibbonResponse.note r *
      V) := by rw [RibbonResponse.note_mul, RibbonResponse.note_mul, map_smul]

theorem bend_clock (Q : RibbonResponse.Ribbon) (L z : 𝓡) :
    Clock (bend (RibbonResponse.pump Q) L z) (RibbonResponse.note L * Q) := by
  rw [bend, RibbonResponse.note_mul, RibbonResponse.note_mul]
  exact ((pump_clock Q).shift z).scale L

private theorem strike_snd (Q η r V : RibbonResponse.Ribbon) (L z : 𝓡) :
    let a := bend (RibbonResponse.pump Q) L z
    let B := RibbonResponse.pump V
    (strike Q r (η + a) B L).2 =
      (η^2 - r^2) * B + 2 * η * (a * B) + RibbonResponse.pump (a^2 * V) +
        RibbonResponse.pump ((-(2 * Q * η)) * (RibbonResponse.note L * B)) := by
  intro a B
  have m : RibbonResponse.pump (a^2 * V) = a^2 * B -
    RibbonResponse.pump (2 * (RibbonResponse.note L * Q) * (a * B)) :=
    eq_sub_of_add_eq ((bend_clock Q L z).square V).symm
  dsimp only [strike]
  have n : RibbonResponse.note L * RibbonResponse.pump (2 * Q * ((η + a) * B)) =
      RibbonResponse.pump (2 * (RibbonResponse.note L * Q) * (a * B)) -
        RibbonResponse.pump ((-(2 * Q * η)) * (RibbonResponse.note L * B)) := by
    rw [shift_pump, ← map_sub]
    congr 1
    ring
  rw [m, n]
  ring

/-- Four total identities on C (kick-frame Q) imply synthesis. -/
theorem combine [Machine] {w : Key → 𝓡}
    {Q η r F : RibbonResponse.Ribbon} {C : Key → RibbonResponse.Ribbon} :
    let a i := bend (RibbonResponse.pump Q) (keyL i) (keyZ i)
    let W i := η + a i
    let B i := RibbonResponse.pump (C i)
    let y i := strike Q r (W i) (B i) (keyL i)
    let x := flow (Q, η) (2 * F)
    Total w C 0 →
    Total w (fun i => RibbonResponse.note (keyL i) * C i) F →
    Total w (fun i => a i * C i) 0 →
    Total w (fun i => (a i)^2 * C i) 0 →
    Total w (fun i => (y i).1) x.1 ∧ Total w (fun i => (y i).2) x.2 := by
  intro a W B y x hC hL ha hs
  -- Totals for B and LB are immediate. For aB integrate by parts.
  have b := hC.pump
  rw [map_zero] at b
  have lb : Total w (fun i => RibbonResponse.note (keyL i) * B i) (RibbonResponse.pump F) :=
    hL.pump.change (fun _ => (shift_pump ..).symm) rfl
  have ab : Total w (fun i => a i * B i) (RibbonResponse.pump (Q * RibbonResponse.pump F)) := by
    refine (ha.pump.add (lb.mul Q).pump).change ?_ (by rw [map_zero, zero_add])
    intro i
    rw [← mul_assoc, mul_comm Q (RibbonResponse.note _)]
    exact (bend_clock ..).symm
  constructor
  · refine (((b.mul η).add ab).mul (2 * Q)).change ?_ ?_
    · intro i
      dsimp only [y, strike, W]
      rw [add_mul]
    · simp [x, flow_fst, two_mul, add_mul, mul_add]
  · refine ((((b.mul (η^2 - r^2)).add (ab.mul (2 * η))).add hs.pump).add
      (lb.mul (-(2 * Q * η))).pump).change
      (fun _ => (strike_snd ..).symm) ?_
    simp only [x, flow, slide, mul_zero, zero_add, map_zero, add_zero, neg_mul,
      map_neg, ← sub_eq_add_neg]
    congr 1
    · simp [two_mul, add_mul, mul_add]
    · rw [show 2 * Q * η * RibbonResponse.pump F = η * (Q * (2 * RibbonResponse.pump F)) by ring]
      simp [two_mul]

/-- r = Q/D. -/
def height (D : RibbonResponse.Ribbon) (x : Phase) := x.1 * D⁻¹

/-- η after the first shear, shifted by the pitch. -/
def twist (x : Phase) (L z : 𝓡) := x.2 + bend (RibbonResponse.pump x.1) L z

/-- Q rotated into the kick flag after first shear. -/
def dose (D : RibbonResponse.Ribbon) (x : Phase) (L z : 𝓡) :=
  x.1 * (RibbonResponse.tone (twist x L z) (height D x))⁻¹

/-- Triple tangent in phase coordinates. -/
def swipe (D : RibbonResponse.Ribbon) (x : Phase) (L z : 𝓡) :=
  strike x.1 (height D x) (twist x L z) (RibbonResponse.pump (dose D x L z)) L

theorem Clear.height {D : RibbonResponse.Ribbon} (hd : RibbonResponse.Clear D) (x : Phase) :
    D * height D x = x.1 := by
  rw [ShearTransfer.height, mul_left_comm, hd.mul_inv, mul_one]

theorem Moment.dose (M : Moment) {D : RibbonResponse.Ribbon} (hd : RibbonResponse.Clear D)
    (x : Phase) (L z : 𝓡) :
    let a := bend (RibbonResponse.pump x.1) L z
    D * M.chime (RibbonResponse.pump x.1) x.2 (height D x) L z =
      (RibbonResponse.note (M.i * L + M.j) + RibbonResponse.note M.k *
        a + RibbonResponse.note M.m * a^2) * dose D x L z := by
  dsimp only [chime, ShearTransfer.dose, twist]
  rw [← mul_assoc, mul_left_comm D, Clear.height hd, mul_assoc]

/-- Our version of eq:RL2, opposite sign. -/
def play (D : RibbonResponse.Ribbon) (f : 𝓡 → 𝓡) := X D (modulate f)

/-- Synthesis hypothesis at a given state. -/
def TunedAt [Machine] (w : Key → 𝓡) (f : 𝓡 → 𝓡) (D : RibbonResponse.Ribbon) (x : Phase) :=
  ∀ s, ∀ t ∈ RibbonResponse.tape, Chord w f ((RibbonResponse.pump x.1).n s t)
    (x.2.n s t) ((height D x).n s t)

/-- Synthesize the field against a response differential. -/
theorem Responds.swipe [Machine] {U : Set Phase} {x : Phase} {g : Phase → 𝓡}
    (hg : Responds U g) (hx : U ∈ 𝓝 x)
    {D : RibbonResponse.Ribbon} (hd : RibbonResponse.Clear D)
      (hr : RibbonResponse.Bright (height D x))
    {w : Key → 𝓡} {f : 𝓡 → 𝓡} (hf : Regular f)
    (hw : Varies w) (ht : TunedAt w f D x) :
    pair w (fun i => fderiv 𝓡 g x (swipe D x (keyL i) (keyZ i))) =
      fderiv 𝓡 g x (play D f x) := by
  let C i := dose D x (keyL i) (keyZ i)
  let a i := bend (RibbonResponse.pump x.1) (keyL i) (keyZ i)
  have h (M : Moment) : Total w (fun i =>
      (RibbonResponse.note (M.i * keyL i + M.j) + RibbonResponse.note M.k *
        a i + RibbonResponse.note M.m * (a i)^2) * C i)
      (D * (M.i • modulate f (RibbonResponse.pump x.1))) :=
    ((sound hw hf hr ht M).mul D).change (fun _ => M.dose hd ..) rfl
  rw [play, X, mul_assoc (2 : RibbonResponse.Ribbon) D]
  have t := combine (Q := x.1) (η := x.2) (r := height D x) (C := C)
    (F := D * modulate f (RibbonResponse.pump x.1)) (w := w)
    (by simpa using h ⟨0, 1, 0, 0⟩) (by simpa using h ⟨1, 0, 0, 0⟩)
    (by simpa using h ⟨0, 0, 1, 0⟩) (by simpa using h ⟨0, 0, 0, 1⟩)
  exact hg.total hx t.1 t.2

end PressureFeedback.ShearTransfer

end

end OAI.MathematicalPhysics.NavierStokes
