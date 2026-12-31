module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BoothBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BlendAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

/-!
# Interpolation through readings

Internal to focused ports.

* Pointwise Tuned calculus: Taylor coefficients respect a blend,
  through a given tick, possibly with a lag.
* Main theorem `Band.output`: blend preservation up to a given tick
  from only partial input blend hypotheses, including the four-row lag.
* Applications to scroll inputs; equality, symmetry and sign selection.
  The increment principle is in `BoothTrial`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

open Aug

open ER Veil
open Source (Config Slots)

open Set Filter Topology

variable {c : Config}
variable {j : Job c} {v : j.Venue}

variable {ι : Type} [Fintype ι] {B : Blend ι} {z : Tick}

/-! ### Tuning at a point

`some i` is a node, `none` the center. `z` is the requested accuracy;
the delay is 0 for slow fields, 4 for fast fields.
-/

open Function (uncurry)

section

variable {D E F G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[elab_without_expected_type]
lemma chain₂ (x : D) {g : E × F → G} {a : D → E} {b : D → F}
    (ha : CAt ⊤ a x) (hb : CAt ⊤ b x) (h : CAt ⊤ g (a x, b x)) :
    CAt ⊤ (fun y => g (a y, b y)) x :=
  h.comp₂ ha hb

/-- A field is tuned up to tick `z` with delay `n` at `x` if jointly
smooth and (through those limits) its Taylor coefficients at `x`
satisfy the blend relation. We will use with `z ≤ B.cap`. -/
structure Tuned (B : Blend ι) (z : Tick) (n : ℕ)
    (f : Option ι → Plane → D → E) (x : D) : Prop where
  reg : ∀ i, CAt ⊤ (uncurry (f i)) (0, x)
  rel : z ≤ B.cap → ∀ t ≤ z, t.n + n ≤ z.n →
    B.Rel t (fun i => plotCoeff t (fun e => f (some i) e x))
      (plotCoeff t (fun e => f none e x))

variable {n : ℕ} {f : Option ι → Plane → D → E} {x : D}

namespace Tuned

lemma delay (h : Tuned B z 0 f x) (n : ℕ) : Tuned B z n f x :=
  ⟨h.reg, fun hz _ ht _ => h.rel hz _ ht ht.1⟩

lemma reg_swap (h : Tuned B z n f x) (i : Option ι) :
    CAt ⊤ (fun p : D × Plane => f i p.2 p.1) (x, 0) :=
  chain₂ (x, 0) contDiffAt_snd contDiffAt_fst (h.reg i)

lemma fixed (h : Tuned B z n f x) (i : Option ι) : CAt ⊤ (fun e => f i e x) 0 :=
  (h.reg i).left

lemma coeff (h : Tuned B z n f x) (i : Option ι) (t : Tick) :
    CAt ⊤ (fun x => plotCoeff t (fun e => f i e x)) x :=
  (h.reg_swap i).plotCoeff t

lemma dials (h : Tuned B z n f x) (hz : z ≤ B.cap)
    {t : Tick} (ht : t ≤ z) (hn : t.n + n ≤ z.n) :
    B.Dials t (fun i e => f (some i) e x) (fun e => f none e x) where
  reg _ := h.fixed _
  center := h.fixed none
  rel _ hu := h.rel hz _ (hu.trans ht) ((Nat.add_le_add_right hu.1 _).trans hn)

lemma self {g : Plane → D → E} (hg : CAt ⊤ (uncurry g) (0, x)) :
    Tuned B z n (fun _ => g) x :=
  ⟨fun _ => hg, fun _ _ _ _ => .const _⟩

lemma static {g : D → E} (hg : CAt ⊤ g x) :
    Tuned B z n (fun _ _ => g) x :=
  self hg.snd'

lemma pre {g : F → D} {x : F}
    (h : Tuned B z n f (g x)) (hg : CAt ⊤ g x) :
    Tuned B z n (fun i e y => f i e (g y)) x :=
  ⟨fun i => chain₂ (0, x) contDiffAt_fst hg.snd' (h.reg i), h.rel⟩

lemma fst' (h : Tuned B z n f x) (y : F) :
    Tuned B z n (fun i e p => f i e p.1) (x, y) :=
  h.pre (g := Prod.fst) contDiffAt_fst

lemma post (h : Tuned B z n f x) (g : E → F) (hg : ∀ i, CAt ⊤ g (f i 0 x)) :
    Tuned B z n (fun i e y => g (f i e y)) x where
  reg i := (hg i).comp (0, x) (h.reg i)
  rel hz _ ht hn := ((h.dials hz ht hn).post (ht.trans hz) (hg none)).rel _ le_rfl

lemma bind (h : Tuned B z n f x) (g : Option ι → Plane → E → F)
    (hg : ∀ i, ∀ᶠ y in 𝓝 (f i 0 x), Tuned B z n g y) :
    Tuned B z n (fun i e y => g i e (f i e y)) x where
  reg i := chain₂ (0, x) contDiffAt_fst (h.reg i) ((hg i).self_of_nhds.reg i)
  rel hz _ ht hn :=
    ((h.dials hz ht hn).bind (ht.trans hz)
      (g := fun i y e => g (some i) e y)
      (b := fun y e => g none e y)
      (fun _ => (hg none).self_of_nhds.reg_swap _)
      ((hg none).self_of_nhds.reg_swap _)
      ((hg none).mono fun _ hy => hy.dials hz ht hn)).rel _ le_rfl

lemma prodMk {g : Option ι → Plane → D → F} (h : Tuned B z n f x)
    (k : Tuned B z n g x) :
    Tuned B z n (fun i e y => (f i e y, g i e y)) x where
  reg i := (h.reg i).prodMk (k.reg i)
  rel hz _ ht hn := ((h.dials hz ht hn).prodMk (k.dials hz ht hn)).rel _ le_rfl

lemma add {g : Option ι → Plane → D → E} (h : Tuned B z n f x) (k : Tuned B z n g x) :
    Tuned B z n (fun i e y => f i e y + g i e y) x :=
  (h.prodMk k).post (fun p => p.1 + p.2) (fun _ => contDiffAt_fst.add contDiffAt_snd)

lemma sub {g : Option ι → Plane → D → E} (h : Tuned B z n f x) (k : Tuned B z n g x) :
    Tuned B z n (fun i e y => f i e y - g i e y) x :=
  (h.prodMk k).post (fun p => p.1 - p.2) (fun _ => contDiffAt_fst.sub contDiffAt_snd)

lemma fst {f : Option ι → Plane → D → E × F} (h : Tuned B z n f x) :
    Tuned B z n (fun i e y => (f i e y).1) x :=
  h.post Prod.fst (fun _ => contDiffAt_fst)

lemma snd {f : Option ι → Plane → D → E × F} (h : Tuned B z n f x) :
    Tuned B z n (fun i e y => (f i e y).2) x :=
  h.post Prod.snd (fun _ => contDiffAt_snd)

lemma act {g : Option ι → Plane → D → F} (h : Tuned B z n f x) (k : Tuned B z n g x)
    (L : E → F →L[ℝ] G) (hL : ∀ i, CAt ⊤ L (f i 0 x)) :
    Tuned B z n (fun i e y => L (f i e y) (g i e y)) x :=
  (h.prodMk k).post (fun p => L p.1 p.2) (fun i => (hL i).fst'.clm_apply contDiffAt_snd)

lemma pi {κ : Type} [Fintype κ] {f : Option ι → Plane → D → κ → E}
    (h : ∀ j, Tuned B z n (fun i e y => f i e y j) x) :
    Tuned B z n f x where
  reg i := CAt.pi_iff.mpr fun j => (h j).reg i
  rel hz t ht hn :=
    (Blend.Dials.pi_iff (f := fun i e => f (some i) e x)
      (a := fun e => f none e x) |>.mpr fun j => (h j).dials hz ht hn).rel t le_rfl

lemma eval {κ : Type} [Fintype κ] {f : Option ι → Plane → D → κ → E}
    (h : Tuned B z n f x) (j : κ) :
    Tuned B z n (fun i e y => f i e y j) x :=
  h.post (fun v => v j) (fun _ => CAt.pi_iff.mp contDiffAt_id j)

lemma advance (h : Tuned B z n f x) :
    Tuned B z 0 (fun i e y => e.1 ^ n • f i e y) x where
  reg i := (contDiffAt_fst.fst.pow n).smul (h.reg i)
  rel hz _ ht _ :=
    (Blend.Dials.xpow n (fun _ => h.fixed (some _)) (h.fixed none)
      (fun _ => h.dials hz)).rel _ ht

/-- Extract a fourth power of the first plotting variable from a difference. -/
lemma shift [CompleteSpace F] {g : Option ι → Plane → D → E}
    (hf : Tuned B z 4 f x) (hg : Tuned B z 4 g x) (L : E → F)
    (hL : ∀ i, CAt ⊤ L (f i 0 x)) :
    Tuned B z 0 (fun i e y => L (f i e y + e.1^4 • g i e y) - L (f i e y)) x := by
  simp only [← smul_slopeAt]
  have he : Tuned B z 4 (fun _ e _ => e.1^4) x := self (contDiffAt_fst.fst.pow _)
  refine ((hf.prodMk (hg.prodMk he)).post (fun p => slopeAt L p.1 p.2.1 p.2.2) ?_).advance
  intro i
  have h0 : CAt ⊤ L (f i 0 x + (0 : Plane).1^4 • g i 0 x) := by simpa using hL i
  exact contDiffAt_slopeAt contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
    ((hL i).of_le (by simp)) (h0.of_le (by simp))

/-- Differentiate in dummy variable `u` at `a x`, in a tuned family
pulled back along `b (x,u)` (e.g., varying only the first coordinate).
Need tuning as `u` varies to pass the derivative through a blend. -/
lemma pdAlong {κ : Type} [Axes G κ] (a : F → G) (b : F × G → D)
    {x : F} (ha : CAt ⊤ a x) (hb : CAt ⊤ b (x, a x))
    (h : ∀ᶠ u in 𝓝 (a x), Tuned B z n f (b (x, u))) (d : κ) :
    Tuned B z n (fun i e y => pd d (fun u => f i e (b (y, u))) (a y)) x where
  reg i := by
    let w := fun q : Plane × F => fun u => f i q.1 (b (q.2, u))
    have hw : CAt ⊤ (uncurry w) ((0, x), a x) :=
      chain₂ ((0, x), a x) contDiffAt_fst.fst
        (chain₂ ((0, x), a x) contDiffAt_fst.snd contDiffAt_snd hb) (h.self_of_nhds.reg i)
    exact (hw.fderiv (g := a ∘ Prod.snd) ha.snd' (by simp)).clm_apply contDiffAt_const
  rel hz _ ht hn := by
    have h0 := h.self_of_nhds.pre (g := fun u => b (x, u))
      (hb.comp (a x) (contDiffAt_const.prodMk contDiffAt_id))
    exact (Blend.Dials.pd (f := fun i u e => f (some i) e (b (x, u)))
      (a := fun u e => f none e (b (x, u))) (fun _ => h0.reg_swap _) (h0.reg_swap _)
      (h.mono fun _ hy => hy.dials hz ht hn) d).rel _ le_rfl

lemma deriv {κ : Type} [Axes D κ] (h : ∀ᶠ y in 𝓝 x, Tuned B z n f y) (d : κ) :
    Tuned B z n (fun i e => pd d (f i e)) x :=
  pdAlong id Prod.snd contDiffAt_id contDiffAt_snd h d

lemma grad {x : Pt} {f : Option ι → Plane → Pt → E}
    (h : ∀ᶠ y in 𝓝 x, Tuned B z n f y) :
    Tuned B z n (fun i e => grad4 (f i e)) x :=
  pi (fun d => deriv h d)

lemma jacobian {x : Pt} {f : Option ι → Plane → VecF}
    (h : ∀ᶠ y in 𝓝 x, Tuned B z n f y) :
    Tuned B z n (fun i e => jac (f i e)) x :=
  pi (fun l => pi fun d => (deriv h d).eval l)

lemma hessian {x : Pt} {f : Option ι → Plane → Pt → E}
    (h : ∀ᶠ y in 𝓝 x, Tuned B z n f y) :
    Tuned B z n (fun i e => hes4 (f i e)) x :=
  pi (fun d => pi fun c => deriv (h.eventually_nhds.mono fun _ hy => deriv hy c) d)

end Tuned

/-! ### Compact integration and reading -/

omit [NormedSpace ℝ D] in
/-- A pointwise blend passes through a reading because the blend
is characterized by finite linear equations. No measure theory
needed once we have linearity and congruence. -/
private lemma rel_moment {t : Tick} {U : Set D} {f : Option ι → D → E}
    (hf : ∀ i, ContinuousOn (f i) U)
    (hr : ∀ x ∈ U, B.Rel t (fun i => f (some i) x) (f none x))
    (L : (D → E) → F)
    (hL : ∀ r : ℝ, ∀ u, L (r • u) = r • L u)
    (hL_add : ∀ u v, ContinuousOn u U → ContinuousOn v U → L (u + v) = L u + L v)
    (hL_congr : ∀ u v, EqOn u v U → L u = L v) :
    B.Rel t (fun i => L (f (some i))) (L (f none)) := by
  refine Blend.Rel.of_equation fun r s e => ?_
  simp only [← hL]
  rw [← map_sum_on (ContinuousOn · U) L (fun a b => a.add b) continuousOn_const
    (fun a b => hL_add _ _ a b) (fun _ _ => (hf _).const_smul _)]
  refine hL_congr _ _ fun x hx => ?_
  rw [Finset.sum_apply]
  exact (hr x hx).equation e

private lemma tuned_integral {κ : Type} [Axes D κ] [Finite κ] [CompleteSpace E]
    (a b : ℝ) {f : Option ι → Plane → D × ℝ → E}
    (h : ∀ r, Tuned B z n f (x, r)) :
    Tuned B z n (fun i e y => ∫ r in a..b, f i e (y, r)) x where
  reg i := cAt_intervalIntegral (f := fun (p : Plane × D) r => f i p.1 (p.2, r))
    (fun r _ => chain₂ ((0, x), r) contDiffAt_fst.fst
      (contDiffAt_fst.snd.prodMk contDiffAt_snd) ((h r).reg i))
  rel hz t ht hn := by
    have hr (r : ℝ) := (h r).pre (g := fun r => (x, r)) (x := r)
      (contDiffAt_const.prodMk contDiffAt_id)
    have comm (i) :
        plotCoeff t (fun e => ∫ r in a..b, f i e (x, r)) =
          ∫ r in a..b, plotCoeff t (fun e => f i e (x, r)) := by
      simp only [plotCoeff]
      rw [pds_intervalIntegral (fun r _ => (hr r).reg i) _ le_top, intervalIntegral.integral_smul]
    simp only [comm]
    exact rel_moment (U := uIcc a b)
      (fun i r _ => ((hr r).coeff i t).continuousAt.continuousWithinAt)
      (fun r _ => (h r).rel hz _ ht hn)
      (fun u => ∫ r in a..b, u r)
      (fun _ _ => intervalIntegral.integral_smul ..)
      (fun _ _ hu hv => intervalIntegral.integral_add hu.intervalIntegrable hv.intervalIntegrable)
      (fun _ _ he => intervalIntegral.integral_congr he)

lemma Tuned.mean {κ : Type} [Axes D κ] [Finite κ] [CompleteSpace E]
    {f : Option ι → Plane → D × ℝ → E}
    (h : ∀ r, Tuned B z n f (x, r)) :
    Tuned B z n (fun i e => Cyc.mean (f i e)) x :=
  (tuned_integral _ _ h).post (fun v => (2 * Real.pi)⁻¹ • v)
    (fun _ => contDiffAt_const.smul contDiffAt_id)

lemma Reads.tuned {κ : Type} [Fintype κ] {L : (Pt → κ → ℝ) → Pt → F}
    {f : Option ι → Plane → Pt → κ → ℝ} {x : Pt}
    (hr : Reads j L) (h : ∀ y ∈ stencil j.base.L (patch j) x, Tuned B z n f y) :
    Tuned B z n (fun i e => L (f i e)) x where
  reg i := hr.cAt fun y hy => (h y hy).reg i
  rel hz t ht hn := by
    have comm (i) :
        plotCoeff t (fun e => L (f i e) x) =
          L (fun y => plotCoeff t (fun e => f i e y)) x := by
      have he := (hr.pds t.word (fun y hy => ((h y hy).reg i).lower le_top)).self_of_nhds
      simp only [plotCoeff]
      rw [he]
      exact (congrFun (hr.smul ..) x).symm
    simp only [comm]
    exact rel_moment
      (fun i y hy => ((h y hy).coeff i t).continuousAt.continuousWithinAt)
      (fun y hy => (h y hy).rel hz _ ht hn)
      (fun u => L u x)
      (fun _ _ => congrFun (hr.smul ..) x)
      (fun _ _ hu hv => (hr.germ_add hu hv).eq_of_nhds)
      (fun _ _ he => (hr.germ_congr he).eq_of_nhds)

end

/-! ### Input interface -/

/-- Time range of interest (`past` for the pinned vanishing property,
`full` otherwise). -/
structure Clock where
  times : Set ℝ
  op : IsOpen times
  down : IsLowerSet times

def full : Clock := ⟨univ, isOpen_univ, fun _ _ _ _ => trivial⟩
def past : Clock := ⟨Iio 0, isOpen_Iio, fun _ _ => lt_of_le_of_lt⟩

abbrev Feed (c : Config) := Plane → Sample c

/-- Taylor coefficient in each input field. -/
def record (q : Feed c) (z : Tick) : Sample c where
  slots x := plotCoeff z (fun e => (q e).slots x)
  metric x := plotCoeff z (fun e => (q e).metric x)
  amp p := plotCoeff z (fun e => (q e).amp p)
  phase x := plotCoeff z (fun e => (q e).phase x)
  target x := plotCoeff z (fun e => (q e).target x)

/-- Which input fields, at which points, at tick `t`, matter to the
output through `z` in time range `C`. (Only used for `t ≤ z`.)
Indexed by a functional of a sample (the field value); to apply
a hypothesis about all taps to e.g. `slots`, use `.slot x ht`.
To prove it, `cases` and the goal specializes to each field in turn. -/
inductive Tap (v : j.Venue) (C : Clock) (z t : Tick) :
    {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → (Sample c → E) → Prop where
| slot (x) : x ∈ C.times → Tap v C z t (fun q => q.slots x)
| metric (x) : x ∈ v.exterior → x 0 ∈ C.times → Tap v C z t (fun q => q.metric x)
| amp (x) (θ) : x ∈ v.exterior → x 0 ∈ C.times → t.n + 4 ≤ z.n →
    Tap v C z t (fun q => q.amp (x, θ))
| phase (x) : x ∈ v.exterior → x 0 ∈ C.times → t.n + 4 ≤ z.n →
    Tap v C z t (fun q => q.phase x)
| target (x : Pt) : x 0 ∈ C.times → Tap v C z t (fun q => q.target x)

/-- Smooth inputs about base slots and metric. -/
structure Fit (v : j.Venue) (q : Feed c) : Prop where
  base : Base j
  sound : v.Sound
  slots (t) : CAt ⊤ (fun p => (q p.1).slots p.2) (0, t)
  metric (x) : x ∈ v.exterior → CAt ⊤ (fun p => (q p.1).metric p.2) (0, x)
  amp (x θ) : x ∈ v.exterior → CAt ⊤ (fun p => (q p.1).amp p.2) (0, (x, θ))
  phase (x) : x ∈ v.exterior → CAt ⊤ (fun p => (q p.1).phase p.2) (0, x)
  target (x) : CAt ⊤ (fun p => (q p.1).target p.2) (0, x)
  shape : (q 0).slots = j.base.slots
  pull : EqOn (q 0).metric j.base.pull v.exterior

/-- A family of feeds respecting a blend at each tap. -/
structure Band (v : j.Venue) (B : Blend ι) (C : Clock) (z : Tick)
    (q : Option ι → Feed c) : Prop where
  fit (i) : Fit v (q i)
  tap (t : Tick) (ht : t ≤ z) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Sample c → E) (hl : Tap v C z t L) :
    B.Rel t (fun i => L (record (q (some i)) t)) (L (record (q none) t))

variable {C : Clock} {x : Pt}

namespace Fit
variable {q : Feed c}

lemma psi (h : Fit v q) : (q 0).psi = j.base.psi :=
  congrArg (path false) h.shape

lemma phi (h : Fit v q) : (q 0).phi = j.base.phi :=
  congrArg (path true) h.shape

lemma g [c.Ready] (h : Fit v q)
    (hx : j.base.psi x ∈ v.exterior) :
    (q 0).g x = j.base.g x := by
  unfold Monitor.g
  rw [h.psi, ← h.base.cancel, carryTensor_eq, carryTensor_eq, h.pull hx]

lemma band (h : Fit v q) (B : Blend ι) (C : Clock) (z : Tick) :
    Band v B C z (fun _ => q) where
  fit _ := h
  tap _ _ _ _ _ _ _ := .const _

end Fit

/-! ### Regions

In the lab, to take constraint derivatives we need metric
and other fields in zone (maps into the exterior interior).
The channel outputs can be computed more broadly in room
(to stay in the smooth region of the fixed settings); on
pulling back to aligned form we get the same room there.
-/

lemma time_germ (h : x 0 ∈ C.times) :
    ∀ᶠ y in 𝓝 x, y 0 ∈ C.times :=
  (time_cat x).continuousAt.eventually (C.op.mem_nhds h)

structure Zone (v : j.Venue) (C : Clock) (x : Pt) : Prop where
  int : j.base.psi x ∈ interior v.exterior
  time : x 0 ∈ C.times

structure Room (C : Clock) (x : Pt) : Prop where
  int : x ∈ interior (Cyl.tube 1)
  time : x 0 ∈ C.times

lemma Room.germ (h : Room C x) : ∀ᶠ y in 𝓝 x, Room C y :=
  (time_germ h.time).mp ((isOpen_interior.eventually_mem h.int).mono fun _ => Room.mk)

lemma room (hx : x ∈ Cyl.tube 0.8) (ht : x 0 ∈ C.times) : Room C x :=
  ⟨mem_interior_iff_mem_nhds.mpr (tube_germ hx (by norm_num)), ht⟩

section
variable [c.Ready] (hj : Base j)
include hj

lemma Room.phi (h : Room C x) : Room C (j.base.phi x) := by
  refine ⟨?_, h.time⟩
  change x ∈ hj.charts.homeo ⁻¹' interior _
  rw [Homeomorph.preimage_interior]
  exact interior_mono (fun _ => (hj.charts.phi_tube (by norm_num)).mpr) h.int

lemma Zone.germ (h : Zone v C x) : ∀ᶠ y in 𝓝 x, Zone v C y := by
  filter_upwards [time_germ h.time,
    (hj.charts.psi_reg x).continuousAt.eventually (isOpen_interior.eventually_mem h.int)]
    with y ht hy
  exact ⟨hy, ht⟩

lemma Zone.room (h : Zone v C x) : Room C x := by
  have hx := (hj.charts.psi_tube (by norm_num)).mp (hj.small (interior_subset h.int).1.1)
  exact ⟨mem_interior_iff_mem_nhds.mpr (tube_germ hx (by norm_num)), h.time⟩

lemma Zone.read (hv : v.Sound) (ht : x 0 ∈ C.times) {y}
    (hy : y ∈ stencil j.base.L (patch j) x) : Zone v C y :=
  ⟨hj.psi_exterior hv hy.1, C.down hy.2.2 ht⟩

omit hj in
lemma Fit.det {q : Feed c} (h : Fit v q) (hx : Zone v C x) :
    Mat.det (unpack ((q 0).g x)) ≠ 0 := by
  have he := interior_subset hx.int
  rw [h.g he]
  exact (h.base.lab_temporal ⟨_, he.1.1, h.base.charts.phi_psi x⟩).lorentz.det

end

/-! ### Propagation through the patch -/

lemma cross_cat (p : Four ℝ × T2) :
    CAt ⊤ (uncurry cross) p :=
  CAt.pi_iff.mpr fun i =>
    (CAt.pi_iff.mp (show CAt ⊤ Prod.fst p from contDiffAt_fst) i).smul contDiffAt_snd

namespace Band

variable {q : Option ι → Feed c}
variable (h : Band v B C z q)
include h

lemma base : Base j := (h.fit none).base
lemma sound : v.Sound := (h.fit none).sound

lemma slots {t : ℝ} (ht : t ∈ C.times) : Tuned B z 0 (fun i e => (q i e).slots) t :=
  ⟨fun i => (h.fit i).slots t, fun _ _ hw _ => h.tap _ hw _ (.slot t ht)⟩

lemma metric (hx : x ∈ v.exterior) (ht : x 0 ∈ C.times) :
    Tuned B z 0 (fun i e => (q i e).metric) x :=
  ⟨fun i => (h.fit i).metric x hx, fun _ _ hw _ => h.tap _ hw _ (.metric x hx ht)⟩

lemma amp (hx : x ∈ v.exterior) (ht : x 0 ∈ C.times) (θ : ℝ) :
    Tuned B z 4 (fun i e => (q i e).amp) (x, θ) :=
  ⟨fun i => (h.fit i).amp x θ hx, fun _ _ hw hn => h.tap _ hw _ (.amp x θ hx ht hn)⟩

lemma phase (hx : x ∈ v.exterior) (ht : x 0 ∈ C.times) :
    Tuned B z 4 (fun i e => (q i e).phase) x :=
  ⟨fun i => (h.fit i).phase x hx, fun _ _ hw hn => h.tap _ hw _ (.phase x hx ht hn)⟩

lemma target (ht : x 0 ∈ C.times) : Tuned B z 0 (fun i e => (q i e).target) x :=
  ⟨fun i => (h.fit i).target x, fun _ _ hw _ => h.tap _ hw _ (.target x ht)⟩

variable [c.Ready]

lemma chart (b : Bool) (ht : x 0 ∈ C.times) :
    Tuned B z 0 (fun i e => path b (q i e).slots) x := by
  refine (((h.slots ht).pre (g := fun y : Pt => y 0) (time_cat x)).prodMk (.static contDiffAt_id)).post
    (uncurry (move b)) (fun i => move_cat b ?_ x)
  rw [(h.fit i).shape]
  exact h.base.charts.pose_valid _

lemma psi (ht : x 0 ∈ C.times) :
    Tuned B z 0 (fun i e => (q i e).psi) x :=
  h.chart false ht

lemma phi (ht : x 0 ∈ C.times) :
    Tuned B z 0 (fun i e => (q i e).phi) x :=
  h.chart true ht

lemma jacPsi (ht : x 0 ∈ C.times) : Tuned B z 0 (fun i e => jac (q i e).psi) x :=
  Tuned.jacobian ((time_germ ht).mono fun _ => h.psi)

omit [c.Ready] in
private lemma psi_germ (hx : Zone v C x) (i : Option ι) :
    ∀ᶠ y in 𝓝 ((q i 0).psi x), y ∈ v.exterior ∧ y 0 ∈ C.times := by
  rw [(h.fit i).psi]
  exact (show ∀ᶠ y in 𝓝 _, _ from mem_interior_iff_mem_nhds.mp hx.int).and
    (time_germ hx.time)

lemma g (hx : Zone v C x) :
    Tuned B z 0 (fun i e y => (q i e).g y) x := by
  simp only [Monitor.g, carryTensor_eq]
  exact (h.jacPsi hx.time).act ((h.psi hx.time).bind _
    (fun i => (h.psi_germ hx i).mono fun _ hy => h.metric hy.1 hy.2)) _ (fun _ => carryTensor_cat _)

lemma angle (hx : Zone v C x) : Tuned B z 4 (fun i e => (q i e).angle) x :=
  ((h.psi hx.time).delay 4).bind (fun i e => (q i e).phase)
    (fun i => (h.psi_germ hx i).mono fun _ hy => h.phase hy.1 hy.2)

lemma u (hx : Zone v C x) (θ : ℝ) :
    Tuned B z 4 (fun i e p => (q i e).u p.2 p.1) (x, θ) := by
  simp only [Monitor.u, carryTensor_eq]
  have hc := (h.jacPsi hx.time).fst' θ
  have hp := (h.psi hx.time).fst' θ
  refine (hc.delay 4).act
    (((hp.prodMk (.static contDiffAt_snd)).delay 4).bind (fun i e => (q i e).amp) ?_) _
    (fun _ => carryTensor_cat _)
  exact fun i => (continuousAt_fst.eventually (h.psi_germ hx i)).mono fun _ hy => h.amp hy.1 hy.2 _

lemma grad_u (hx : Zone v C x) (θ : ℝ) :
    Tuned B z 4 (fun i e p => grad4 ((q i e).u p.2) p.1) (x, θ) :=
  Tuned.pi fun d => Tuned.pdAlong (f := fun i e (p : Pt × ℝ) => (q i e).u p.2 p.1)
    (x := (x, θ)) Prod.fst (fun a => (a.2, a.1.2))
    contDiffAt_fst (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    ((hx.germ h.base).mono fun _ hy => h.u hy θ) d

lemma dtheta (hx : Zone v C x) (θ : ℝ) :
    Tuned B z 4 (fun i e p => (q i e).dtheta p.2 p.1) (x, θ) :=
  Tuned.pdAlong (f := fun i e (p : Pt × ℝ) => (q i e).u p.2 p.1)
    (x := (x, θ)) Prod.snd (fun a => (a.1.1, a.2))
    contDiffAt_snd (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    (.of_forall fun _ => h.u hx _) ()

lemma angular (hx : Zone v C x) (θ : ℝ) :
    Tuned B z 4 (fun i e p => (q i e).angular p.2 p.1) (x, θ) := by
  have hp := Tuned.grad ((hx.germ h.base).mono fun _ => h.angle)
  have ha := hp.fst' θ
  exact (ha.prodMk (h.dtheta hx θ)).post (uncurry cross) (fun _ => cross_cat _)

lemma aux (hx : Room C x) :
    Tuned B z 0 (fun i e => gauge j (q i e).g) x :=
  (Tuned.static (h.base.fixed_smooth x (interior_subset hx.int))).fst.add
    (h.base.ia.tuned fun _ hy => h.g (Zone.read h.base h.sound hx.time hy))

/-- The fast fields are only tuned with delay 4; extracting
`e.1 ^ 4` from the constraint correction pays back the delay. -/
lemma correction (hx : Zone v C x) (θ : ℝ) :
    Tuned B z 0 (fun i e p =>
      (q i e).constraint j (e.1 ^ 4) p - (q i e).constraint j 0 p) (x, θ) := by
  let base (i) (e) (p : Pt × ℝ) : T2 × CP :=
    ((q i e).g p.1, grad4 (q i e).g p.1 + (q i e).angular p.2 p.1,
      gauge j (q i e).g p.1)
  let inc (i) (e) (p : Pt × ℝ) : T2 × CP :=
    ((q i e).u p.2 p.1, grad4 ((q i e).u p.2) p.1, 0)
  have hg := h.g hx
  have hd := Tuned.grad ((hx.germ h.base).mono fun _ => h.g)
  have ha := h.aux (hx.room h.base)
  have hb : Tuned B z 4 base (x, θ) :=
    ((hg.delay 4).fst' θ).prodMk
      ((((hd.delay 4).fst' θ).add (h.angular hx θ)).prodMk ((ha.delay 4).fst' θ))
  have hi : Tuned B z 4 inc (x, θ) :=
    (h.u hx θ).prodMk ((h.grad_u hx θ).prodMk (.static contDiffAt_const))
  let cons (p : T2 × CP) := conL p.1 p.2
  have he i e δ (p : Pt × ℝ) :
      (q i e).constraint j δ p = cons (base i e p + δ • inc i e p) := by
    rcases p with ⟨y, r⟩
    rw [Monitor.constraint_eq]
    simp only [base, inc, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rfl
  simp only [he, zero_smul, add_zero]
  exact hb.shift hi cons (fun i => con_cat ((h.fit i).det hx) _)

lemma signal (hx : Zone v C x) :
    Tuned B z 0 (fun i e => (q i e).signal j (e.1 ^ 4)) x := by
  have hd := Tuned.grad ((hx.germ h.base).mono fun _ => h.g)
  have ha := h.aux (hx.room h.base)
  simp only [Monitor.signal, funext (law_C j _)]
  exact (((h.g hx).prodMk (hd.prodMk ha)).post (fun p => conL p.1 p.2)
    (fun i => con_cat ((h.fit i).det hx) _)).add
      (Tuned.mean (fun θ => h.correction hx θ))

lemma settings (hx : Room C x) :
    Tuned B z 0 (fun i e => lab ((q i e).frozen j (e.1 ^ 4))) x := by
  have hf : Tuned B z 0 (fun _ _ => fixed j) x :=
    .static (h.base.fixed_smooth x (interior_subset hx.int))
  simp only [lab_monitor]
  exact (h.aux hx).prodMk (hf.snd.fst.prodMk
    ((hf.snd.snd.add
      (h.base.cap.tuned fun _ hy => h.g (Zone.read h.base h.sound hx.time hy))).sub
      (h.base.ic.tuned fun _ hy => h.signal (Zone.read h.base h.sound hx.time hy))))

lemma mixed (hx : Room C x) :
    Tuned B z 0 (fun i e x => mixTarget (lab ((q i e).frozen j (e.1 ^ 4)) x)
      ((q i e).target x)) x :=
  let ht := h.target hx.time
  ht.fst.prodMk ((h.settings hx).sub ht.snd)

lemma stack (hx : Room C x) :
    Tuned B z 0 (fun i e => aligned (q i e).phi (fun y =>
      mixTarget (lab ((q i e).frozen j (e.1 ^ 4)) y) ((q i e).target y))) x := by
  have hp := (time_germ hx.time).mono fun _ => h.phi
  have hjac := Tuned.jacobian hp
  have hx' := (hx.phi h.base).germ
  have hw := (h.phi hx.time).bind (fun i e y =>
    mixTarget (lab ((q i e).frozen j (e.1 ^ 4)) y) ((q i e).target y))
    (fun i => by rw [(h.fit i).phi]; exact hx'.mono fun _ => h.mixed)
  refine hjac.act ((Tuned.hessian hp).prodMk hw) carry (fun i => carry_cat ?_)
  rw [(h.fit i).phi]
  exact path_det true ((h.base.slots _ trivial).lower le_top) (h.base.charts.pose_valid _)

/-- Propagation theorem: the output is tuned with no delay. -/
lemma output (hx : Room C x) :
    Tuned B z 0 (fun i e => (q i e).output j (e.1 ^ 4)) x :=
  let hg := Tuned.grad (hx.germ.mono fun _ hy => (h.stack hy).snd.fst)
  ((h.stack hx).prodMk hg).post encode (fun _ => encode.contDiff.contDiffAt)

end Band

/-! ### Consequences -/

/-- The lab feedback plot. -/
def desk (j : Job c) (q : Feed c) (e : Plane) := lab ((q e).frozen j (e.1 ^ 4))

/-- The packed ports plot. -/
def board (j : Job c) (q : Feed c) (e : Plane) := (q e).output j (e.1 ^ 4)

def quotePort (j : Job c) (q : Feed c) (z : Tick) (x : Pt) :=
  plotCoeff z (fun e => board j q e x)

section
variable {q q' : Feed c}

lemma Band.quotePort [c.Ready] {q : Option ι → Feed c} (h : Band v B C z q)
    (hz : z ≤ B.cap) (hx : Room C x) :
    B.Rel z (fun i => quotePort j (q (some i)) z x) (quotePort j (q none) z x) :=
  (h.output hx).rel hz z le_rfl le_rfl

/-- Equality upstairs. -/
def Same (v : j.Venue) (C : Clock) (z : Tick) (q q' : Feed c) : Prop :=
  ∀ t ≤ z, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Sample c → E),
    Tap v C z t L → L (record q t) = L (record q' t)

namespace Same
variable (h : Same v C z q q') (hq : Fit v q) (hr : Fit v q')
include h hq hr

private lemma band : Band v (Blend.one z) C z (fun i => i.elim q' (fun _ => q)) where
  fit
    | none => hr
    | some _ => hq
  tap _ ht _ _ _ _ hl := (Blend.one_rel ..).mpr (h _ ht _ hl)

variable [c.Ready]

lemma desk_eq (hx : Room C x) :
    plotCoeff z (fun e => desk j q e x) = plotCoeff z (fun e => desk j q' e x) :=
  (Blend.one_rel ..).mp
    (((h.band hq hr).settings hx).rel (Blend.one_le_cap _) _ le_rfl le_rfl)

lemma quote_eq (hx : Room C x) : quotePort j q z x = quotePort j q' z x :=
  (Blend.one_rel ..).mp ((h.band hq hr).quotePort (Blend.one_le_cap _) hx)

end Same

namespace Fit
variable (h : Fit v q) [c.Ready]
include h

lemma desk_reg (hx : Room full x) : CAt ⊤ (uncurry (desk j q)) (0, x) :=
  ((h.band (Blend.one 0) full 0).settings hx).reg none

lemma board_reg (hx : Room full x) : CAt ⊤ (uncurry (board j q)) (0, x) :=
  ((h.band (Blend.one 0) full 0).output hx).reg none

lemma fixed_reg (hx : Room full x) : CAt ⊤ (fun e => board j q e x) 0 :=
  ((h.band (Blend.one 0) full 0).output hx).fixed none

lemma quote_reg (hx : Room full x) (z : Tick) : CAt ⊤ (quotePort j q z) x :=
  ((h.band (Blend.one 0) full 0).output hx).coeff none z

lemma phi_reg (x : Pt) : CAt ⊤ (fun p => (q p.1).phi p.2) (0, x) :=
  ((h.band (Blend.one 0) full 0).phi (x := x) trivial).reg none

end Fit

end

/-! ### Sign and echo -/

section
variable {q : Feed c} {t : Tick}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : Sample c → E}

lemma Tap.record (hl : Tap v C z t L) (q : Feed c) :
    L (record q t) = plotCoeff t (fun e => L (q e)) := by cases hl <;> rfl

lemma Tap.smooth (hl : Tap v C z t L) (h : Fit v q) : CAt ⊤ (fun e => L (q e)) 0 := by
  cases hl with
  | slot x => exact (h.slots x).left
  | metric x hx => exact (h.metric x hx).left
  | amp x θ hx => exact (h.amp x θ hx).left
  | phase x hx => exact (h.phase x hx).left
  | target x => exact (h.target x).left

private lemma feed_pre {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : Plane × D → E} {x : D} (h : CAt ⊤ f (0, x)) (r : Plane) :
    CAt ⊤ (fun p => f (r * p.1, p.2)) (0, x) := by
  have hr : CAt ⊤ (fun e => r * e) 0 :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)
  exact chain₂ (0, x) (g := f) hr.fst' contDiffAt_snd (by rw [mul_zero]; exact h)

lemma Fit.scale (h : Fit v q) (r : Plane) : Fit v (fun e => q (r * e)) where
  base := h.base
  sound := h.sound
  slots t := feed_pre (h.slots t) r
  metric _ hx := feed_pre (h.metric _ hx) r
  phase _ hx := feed_pre (h.phase _ hx) r
  amp _ _ hx := feed_pre (h.amp _ _ hx) r
  target x := feed_pre (h.target x) r
  shape := by rw [mul_zero]; exact h.shape
  pull := by rw [mul_zero]; exact h.pull

lemma coeff_eigen_zero {x : E} {s : ℝ} (hs : s ≠ 1) (he : s • x = x) : x = 0 :=
  of_not_not fun hx => hs (smul_left_injective ℝ hx (he.trans (one_smul ℝ x).symm))

/-- Vanishing by symmetry. A sign change on the plane kills an output
coefficient if the corresponding monomial has nontrivial character
and, through the given tick (with delays), all inputs of nontrivial
character vanish. -/
lemma Fit.selection [c.Ready] (h : Fit v q)
    (r : Plane) (hr : r.1 ^ 4 = 1) (hz : z.mono r ≠ 1)
    (select : ∀ t ≤ z, t.mono r ≠ 1 →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Sample c → E),
        Tap v C z t L → L (record q t) = 0)
    (hx : Room C x) : quotePort j q z x = 0 := by
  have hs : Same v C z (fun e => q (r * e)) q := by
    intro t ht _ _ _ L hl
    rw [hl.record]
    rw [show (fun e => L (q (r * e))) =
      (fun e => L (q (r.1 * e.1, r.2 * e.2))) from rfl,
      plotCoeff_scale _ r (hl.smooth h), ← hl.record]
    by_cases he : t.mono r = 1
    · rw [he, one_smul]
    · rw [select t ht he L hl, smul_zero]
  have eb (e : Plane) : board j q (r.1 * e.1, r.2 * e.2) x =
      board j (fun e => q (r * e)) e x := by simp only [board, mul_pow, hr, one_mul]; rfl
  refine coeff_eigen_zero hz (Eq.trans ?_ (hs.quote_eq (h.scale r) h hx))
  rw [quotePort, ← plotCoeff_scale z r (h.fixed_reg ⟨hx.int, trivial⟩)]
  exact congrArg _ (funext eb)

end

lemma record_zero (q : Feed c) : record q 0 = q 0 := by
  unfold record
  simp only [plotCoeff_origin]

lemma Fit.echo [c.Ready] {q : Feed c} (h : Fit v q)
    (n : ℤ)
    (per : ∀ t ≤ z, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : Sample c → E), Tap v full z t L →
      L ((record q t).translate j n) = L (record q t))
    (hx : Room full x) :
    quotePort j q z (j.echo n x) = quotePort j q z x := by
  let r : Feed c := fun e => (q e).translate j n
  have hs : Same v full z r q := fun _ ht => per _ ht
  have hb := @hs 0 (Tick.zero_le _)
  simp only [record_zero] at hb
  have ext (x) (hx : x ∈ v.exterior) : j.echo n x ∈ v.exterior :=
    (v.echo_exterior h.base.deck n).mpr hx
  have hr : Fit v r := {
    base := h.base
    sound := h.sound
    slots t := chain₂ (0, t) contDiffAt_fst
      (contDiffAt_snd.add contDiffAt_const) (h.slots _)
    metric x hx := chain₂ (0, x) contDiffAt_fst (j.echo_reg n x).snd' (h.metric _ (ext x hx))
    phase x hx := chain₂ (0, x) contDiffAt_fst (j.echo_reg n x).snd' (h.phase _ (ext x hx))
    amp x θ hx := chain₂ (0, (x, θ)) contDiffAt_fst
      ((j.echo_reg n x).fst'.prodMk contDiffAt_snd).snd' (h.amp _ θ (ext x hx))
    target x := chain₂ (0, x) contDiffAt_fst (j.echo_reg n x).snd' (h.target _)
    shape := (funext fun t => hb _ (.slot t trivial)).trans h.shape
    pull := fun x hx => (hb _ (.metric x hx trivial)).trans (h.pull hx)
  }
  refine Eq.trans ?_ (hs.quote_eq hr h hx)
  exact congrArg (plotCoeff z) (funext fun e => ((q e).output_translate h.base _ _).symm)

/-! ### Silence -/

/-- No amplitudes or target; only vary the slots and lab metric,
specified via a Play. Phase is immaterial. At the base this is silence
(no readings different from base). -/
def solo (p : Play c) (phase : ScalF) : Sample c where
  metric := p.pull
  slots := p.slots
  amp := 0
  phase := phase
  target := 0

/-- Exact aligned ports at that Play (without a target). -/
def mark (p : Play c) (x : Pt) := Ports.mk (p.ice.data x) 0

namespace Base
variable [c.Ready] (hj : Base j)
include hj

lemma silence_settings (φ : ScalF) (δ : ℝ) :
    Booth.lab ((solo j.base φ).frozen j δ) = Booth.lab j.base.frozen := by
  have hg : (solo j.base φ).g = j.base.g := hj.cancel
  rw [Monitor.settings_zero_amp rfl, hg]
  rfl

lemma silence_output (φ : ScalF) (δ : ℝ) :
    (solo j.base φ).output j δ = mark j.base := by
  rw [Sample.output, hj.silence_settings]
  exact send_zero _ _

lemma silence_fit (hv : v.Sound) (φ : Plane → ScalF)
    (hp : ∀ x ∈ v.exterior, CAt ⊤ (uncurry φ) (0, x)) :
    Fit v (fun e => solo j.base (φ e)) where
  base := hj
  sound := hv
  slots t := (hj.slots t trivial).snd'
  metric x hx := (hj.pull x hx.1).snd'
  phase := hp
  amp _ _ _ := contDiffAt_const
  target _ := contDiffAt_const
  shape := rfl
  pull _ _ := rfl

end Base

/-! ### Sampling a scroll -/

def launch (i : Tone) (θ : ℝ) : Ten ℂ →ₗ[ℝ] T2 :=
  .piMap (fun _ => Complex.reLm.comp (LinearMap.mulLeft ℝ (i.cis θ)))

/-- The trigonometric polynomial at a tick. -/
def pulse (s : Scroll c) (z : Tick) (x : Pt) (θ : ℝ) :=
  ∑ i ∈ z.tones, launch i θ (s.A i x)

/-- The sample coefficients. -/
def track (s : Scroll c) (r : Target) (z : Tick) : Sample c where
  slots := s.slots z
  metric := s.metric z
  phase := s.phase z
  amp p := pulse s z p.1 p.2
  target x := if z = ⟨4, true⟩ then r.fields x else 0

variable {s : Scroll c}

lemma pulse_congr {c' : Config} {s' : Scroll c'} {x' : Pt}
    (h : ∀ i : Tone, i.tick = z → s.A i x = s'.A i x') (θ : ℝ) :
    pulse s z x θ = pulse s' z x' θ :=
  Finset.sum_congr rfl fun i hi => congrArg (launch i θ) (h i (Tick.mem_tones.mp hi))

lemma pulse_zero (h : ∀ i : Tone, i.tick = z → s.A i x = 0) (θ : ℝ) :
    pulse s z x θ = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h i (Tick.mem_tones.mp hi), map_zero]

lemma sample_per (s : Scroll c) (r : Target) (e : Plane) : Cyc.Per (sample s r e).amp :=
  s.V_periodic e

lemma Sample.ext {q q' : Sample c} (hs : q.slots = q'.slots) (hg : q.metric = q'.metric)
    (ha : q.amp = q'.amp) (hp : q.phase = q'.phase) (ht : q.target = q'.target) :
    q = q' := by
  cases q; cases q'
  rename_i m _ m' _
  cases m; cases m'
  dsimp only at hs hg ha hp ht
  subst_vars
  rfl

/-- Internal spelling to keep the `Scroll.Neat` namespace for the API. -/
abbrev Neat (v : j.Venue) (s : Scroll c) := s.Neat v
namespace Neat

variable (hs : Neat v s)
include hs

lemma shape : s.slots 0 = j.base.slots := congrArg (fun p => p.2.1) hs.base

lemma base_metric : s.metric 0 = j.base.pull := congrArg Prod.fst hs.base

lemma record_sample (r : Target) (z : Tick) :
    record (sample s r) z = track s r z := by
  refine Sample.ext (funext (Book.plotCoeff_eval_at hs.slots z))
    (funext (Book.plotCoeff_eval_at hs.metric z)) ?_
    (funext (Book.plotCoeff_eval_at hs.phase z)) ?_
  · exact funext fun p => hs.ok.V_tc_sum p.2 p.1 z
  · funext x
    change plotCoeff z (fun e => (e.1 ^ 4 * e.2) • r.fields x) =
      if z = ⟨4, true⟩ then r.fields x else 0
    simpa [Tick.mono] using plotCoeff_mono_const z ⟨4, true⟩ (r.fields x)

lemma origin (r : Target) : sample s r 0 = solo j.base (s.phase 0) := by
  refine Sample.ext ((Book.eval_origin _).trans hs.shape)
    ((Book.eval_origin _).trans hs.base_metric) ?_ (Book.eval_origin _) ?_
  · funext p l
    change Sheet.eval 0 p.2 _ p.1 = 0
    rw [Sheet.eval_origin (hs.finite l), hs.mean l 0 rfl]
    rfl
  · change ((0 : ℝ)^4 * 0) • r.fields = 0
    rw [mul_zero, zero_smul]

lemma flip (r : Target) (e : Plane) :
    sample s r (-e.1, e.2) = (sample s r e).rotate Real.pi := by
  refine Sample.ext (Book.eval_flip hs.slots e) (Book.eval_flip hs.metric e) ?_
    (Book.eval_flip hs.phase e) ?_
  · funext p l
    exact Sheet.eval_flip _ _ _ _
  · simp only [sample, Sample.rotate, (by decide : Even 4).neg_pow]

variable {r : Target}

lemma fit (hj : Base j) (hv : v.Sound) (hr : COn ⊤ r.fields univ) :
    Fit v (sample s r) where
  base := hj
  sound := hv
  slots t := hs.slots_c 0 t
  metric _ hx := hs.metric_c 0 hx.1
  phase _ hx := hs.phi_c 0 hx
  amp _ θ hx := hs.V_c 0 hx θ
  target x := ((contDiffAt_fst.fst.pow 4).mul contDiffAt_fst.snd).smul (hr x trivial).snd'
  shape := by rw [hs.origin]; rfl
  pull := by rw [hs.origin]; exact fun _ _ => rfl

end Neat

def blank (j : Job c) (z : Tick) (x : Pt) : Ports ℝ :=
  if z = 0 then mark j.base x else 0

lemma codes_on (hx : x ∈ Cyl.tube 0.8) (r : Target) :
    s.codes j r z x = quotePort j (sample s r) z x := by
  simp only [Scroll.codes, ite_eq_left hx, Sample.ports_eq]
  rfl

lemma codes_off (hx : x ∉ Cyl.tube 0.8) (r : Target) :
    s.codes j r z x = blank j z x := by
  simp only [Scroll.codes, ite_eq_right hx]
  rfl

lemma codes_vanish {r : Target} (hz : z ≠ 0)
    (h : ∀ x, Room full x → quotePort j (sample s r) z x = 0) :
    s.codes j r z = 0 := by
  funext x
  by_cases hx : x ∈ Cyl.tube 0.8
  · exact (codes_on hx r).trans (h x (room hx trivial))
  · rw [codes_off hx, blank, ite_eq_right hz]
    rfl

lemma Same.codes [c.Ready] {s' : Scroll c} {r r' : Target}
    (h : Same v full z (sample s r) (sample s' r'))
    (hs : Fit v (sample s r)) (hs' : Fit v (sample s' r')) :
    s.codes j r z = s'.codes j r' z := by
  funext x
  by_cases hx : x ∈ Cyl.tube 0.8
  · rw [codes_on hx, codes_on hx, h.quote_eq hs hs' (room hx trivial)]
  · rw [codes_off hx, codes_off hx]

lemma zero_target : COn ⊤ Target.zero.fields univ :=
  fun _ _ => contDiffAt_const (c := (0 : Stack))

lemma track_zero (x : Pt) : (track s Target.zero z).target x = 0 := by
  simp only [track]; split <;> rfl

/-- Hypotheses for quiet readings through z. -/
structure Quiet (v : j.Venue) (z : Tick) (s : Scroll c) : Prop where
  slots : ∀ t ≤ z, t ≠ 0 → s.slots t = 0
  metric : ∀ t ≤ z, t ≠ 0 → EqOn (s.metric t) 0 v.exterior
  amp : ∀ i : Tone, i.tick ≤ z → i.n + 4 ≤ z.n → EqOn (s.A i) 0 v.exterior

namespace Quiet
variable [c.Ready] (h : Quiet v z s) (hj : Base j) (hv : v.Sound) (hs : Neat v s)
include h hj hv hs

lemma match_silence (hx : Room full x) :
    plotCoeff z (fun e => desk j (sample s Target.zero) e x) =
      plotCoeff z (fun _ => lab j.base.frozen x) ∧
    quotePort j (sample s Target.zero) z x = blank j z x := by
  let q := sample s Target.zero
  have hf := hs.fit hj hv zero_target
  have hg := hj.silence_fit hv (fun e => (q e).phase) hf.phase
  let r := fun e => solo j.base (q e).phase
  have same : Same v full z q r := by
    intro t ht E _ _ L hl
    by_cases he : t = 0
    · subst t
      rw [record_zero, record_zero]
      simp only [r, q, hs.origin]
      rfl
    have hit (hz : L (track s Target.zero t) = 0)
        (hc : (fun e => L (r e)) = fun _ => L (r 0)) :
        L (record q t) = L (record r t) := by
      unfold q
      rw [hs.record_sample, hz, hl.record, hc, plotCoeff_const, ite_eq_right he]
    cases hl with
    | phase => rfl
    | slot x => exact hit (congrFun (h.slots t ht he) x) rfl
    | metric _ hx => exact hit (h.metric t ht he hx) rfl
    | amp _ θ hx _ hn =>
      exact hit (pulse_zero (fun i hi => by subst t; exact h.amp i ht hn hx) θ) rfl
    | target x => exact hit (track_zero x) rfl
  constructor
  · refine (same.desk_eq hf hg hx).trans ?_
    simp only [desk, r, hj.silence_settings]
  · refine (same.quote_eq hf hg hx).trans ?_
    simp only [quotePort, board, r, hj.silence_output, plotCoeff_const, blank]

lemma codes (hz : z ≠ 0) : s.codes j Target.zero z = 0 := by
  refine codes_vanish hz (fun x hx => ?_)
  rw [(h.match_silence hj hv hs hx).2, blank, ite_eq_right hz]

end Quiet

/-! ### Rhythm -/

namespace Neat

variable [c.Ready] (hs : Neat v s) (hj : Base j) (hv : v.Sound)
variable {r : Target} (hr : COn ⊤ r.fields univ)
variable {pin : Bool} (hh : s.Rhythm v pin)

include hs hj hv hr

lemma odd (hz : Odd z.n) : s.codes j r z = 0 := by
  refine codes_vanish (fun he => ?_) (fun x hx => ?_)
  · subst z; simp at hz
  · have eb (e : Plane) : board j (sample s r) (-e.1, e.2) = board j (sample s r) e := by
      simp only [board, hs.flip, Sample.output_rotate _ _ (sample_per s r e),
        (by decide : Even 4).neg_pow]
    apply coeff_eigen_zero (s := (-1 : ℝ)^z.n) (by rw [hz.neg_one_pow]; norm_num)
    rw [quotePort, ← plotCoeff_flip z ((hs.fit hj hv hr).fixed_reg hx)]
    simp only [eb]

include hh

lemma codes_echo (hf : pin = false → r = Target.zero) (hz : (pin && z.δ) ≠ true) :
    Cyl.Periodic (s.codes j r z) j.base.L := by
  intro x
  have e (x) : j.echo 1 x = x + X.cons j.base.L 0 := by simp only [Job.echo, Int.cast_one, one_mul]; rfl
  rw [← e]
  by_cases hx : x ∈ Cyl.tube 0.8
  · rw [codes_on ((echo_tube 1).mpr hx), codes_on hx]
    refine (hs.fit hj hv hr).echo 1 ?_ (room hx trivial)
    intro t ht E _ _ L hl
    rw [hs.record_sample]
    have hb : (pin && t.δ) ≠ true := by
      rw [Ne, Bool.and_eq_true]
      rintro ⟨hp, hd⟩
      exact hz (Bool.and_eq_true _ _ |>.mpr ⟨hp, (Bool.le_iff_imp.mp ht.2) hd⟩)
    have hc := (ite_eq_right hb).mp (hh.chord t)
    cases hl with
    | slot y => exact hc.slots.int_mul 1 y
    | metric y =>
      change (s.chord t).metric (j.echo 1 y) = _
      rw [e]
      exact hc.metric y
    | phase y hy =>
      have hp := (ite_eq_right hb).mp (hh.phase t)
      exact hp y hy 1
    | amp y θ hy =>
      refine pulse_congr (fun i hi => ?_) θ
      subst t
      change (pin && i.δ) ≠ true at hb
      have ha := (ite_eq_right hb).mp (hh.amp i)
      exact ha y hy 1
    | target y =>
      simp only [Sample.translate, Function.comp_apply, track]
      split
      · next he =>
          subst t
          rw [hf (by simpa using hb)]
          rfl
      · rfl
  · rw [codes_off (mt (echo_tube 1).mp hx), codes_off hx, blank, blank]
    split
    · rw [e]
      exact congrArg (fun p => Ports.mk p 0) (hj.ice_periodic x)
    · rfl

private lemma before (hp : ∀ x : Pt, x 0 ≤ 0 → r.fields x = 0)
    (hz : (pin && z.δ) = true) (hx : Room past x) :
    quotePort j (sample s r) z x = 0 := by
  obtain ⟨hp', hz⟩ := Bool.and_eq_true _ _ |>.mp hz
  refine (hs.fit hj hv hr).selection (1, -1) (by norm_num)
    (by norm_num [Tick.mono, hz]) ?_ hx
  intro t _ ht _ _ _ L hl
  have hd : t.δ = true := Bool.eq_true_of_not_eq_false (fun h => ht (by simp [Tick.mono, h]))
  have hb := Bool.and_eq_true _ _ |>.mpr ⟨hp', hd⟩
  have hc := (ite_eq_left hb).mp (hh.chord t)
  rw [hs.record_sample]
  cases hl with
  | slot y h => exact hc.slots y (le_of_lt h)
  | metric y _ h => exact hc.metric y (le_of_lt h)
  | phase y hy h =>
    have ha := (ite_eq_left hb).mp (hh.phase t)
    exact ha y hy (le_of_lt h)
  | amp y θ hy h =>
    refine pulse_zero (fun i hi => ?_) θ
    subst t
    change (pin && i.δ) = true at hb
    have ha := (ite_eq_left hb).mp (hh.amp i)
    exact ha y hy (le_of_lt h)
  | target y h => simp only [track, hp y (le_of_lt h), ite_self]

lemma codes_late (hp : ∀ x : Pt, x 0 ≤ 0 → r.fields x = 0)
    (hz : (pin && z.δ) = true) (x : Pt) (ht : x 0 ≤ 0) : s.codes j r z x = 0 := by
  by_cases hx : x ∈ Cyl.tube 0.8
  · rw [codes_on hx]
    have hx' : Room full x := room hx trivial
    have hf : x ∈ closure ((fun y : Pt => y 0) ⁻¹' Iio 0) := by
      apply (isOpenMap_eval 0).preimage_closure_subset_closure_preimage
      rw [closure_Iio]
      exact ht
    exact tendsto_nhds_unique_of_frequently_eq
      ((hs.fit hj hv hr).quote_reg hx' z).continuousAt tendsto_const_nhds
      (((mem_closure_iff_frequently.mp hf).and_eventually hx'.germ).mono
        fun _ hy => hs.before hj hv hr hh hp hz ⟨hy.2.int, hy.1⟩)
  · rw [codes_off hx, blank, ite_eq_right (show z ≠ 0 from fun he => by subst z; simp at hz)]

end Neat

/-! ### Miscellaneous consequences -/

lemma Neat.near [c.Ready] (hs : Neat v s) (hj : Base j) (hv : v.Sound) (r : Target) (z : Tick)
    (hx : x ∈ Cyl.tube 0.8)
    (hn : ∀ᶠ y in 𝓝 (j.base.phi x), y ∉ patch j ∧ r.fields y = 0) :
    s.codes j r z x = plotCoeff z (fun e =>
      Ports.mk ((pullFrozen ((sample s r e).phi) j.base.law.base).data x) 0) := by
  have hf := hs.fit hj hv zero_target
  have hc : Tendsto (fun p : Plane × Pt => (sample s r p.1).phi p.2) (𝓝 (0, x)) (𝓝 (j.base.phi x)) := by
    rw [← hf.phi]
    exact (hf.phi_reg x).continuousAt
  rw [nhds_prod_eq] at hc
  have he : ∀ᶠ e in 𝓝 (0 : Plane), ∀ᶠ y in 𝓝 x,
      (sample s r e).phi y ∉ patch j ∧ r.fields ((sample s r e).phi y) = 0 :=
    (hc.eventually hn).curry
  rw [codes_on hx]
  refine plotCoeff_congr _ (he.mono fun e he => ?_)
  dsimp only [board, Sample.output]
  rw [lab_monitor, ← congrFun (send_zero _ _) x]
  refine send_congr _ (he.mono fun y hy => hj.feedback_off _ _ hy.1) ?_
  exact he.mono fun y hy => (congrArg ((e.1 ^ 4 * e.2) • ·) hy.2).trans (smul_zero _)

lemma Neat.codes_select [c.Ready] (hs : Neat v s) (hj : Base j) (hv : v.Sound)
    (r : Plane) (hr : r.1 ^ 4 = 1) (hz : z.mono r ≠ 1)
    (hslt : ∀ t ≤ z, t.mono r ≠ 1 → s.slots t = 0)
    (hg : ∀ t ≤ z, t.mono r ≠ 1 → EqOn (s.metric t) 0 v.exterior)
    (hp : ∀ t ≤ z, t.n + 4 ≤ z.n → t.mono r ≠ 1 → EqOn (s.phase t) 0 v.exterior)
    (ha : ∀ i : Tone, i.tick ≤ z → i.n + 4 ≤ z.n → i.tick.mono r ≠ 1 →
      EqOn (s.A i) 0 v.exterior) :
    s.codes j Target.zero z = 0 := by
  refine codes_vanish (fun he => ?_) (fun x hx =>
    (hs.fit hj hv zero_target).selection r hr hz ?_ hx)
  · subst z; simp [Tick.mono] at hz
  · intro t ht hm _ _ _ L hl
    rw [hs.record_sample]
    cases hl with
    | slot y => exact congrFun (hslt t ht hm) y
    | metric _ hy => exact hg t ht hm hy
    | phase _ hy _ hn => exact hp t ht hn hm hy
    | amp y θ hy _ hn =>
      exact pulse_zero (fun i hi => by subst t; exact ha i ht hn hm hy) θ
    | target y => exact track_zero y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth
