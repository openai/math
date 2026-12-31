module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.ArenaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun.Solar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TerminalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.KernelAPI

/-!
# Certification stage and field for the soft parametrix

Cs. We will prove three kinds of control at once on polynomial
expressions: cost bounds, feasibility, polynomiality along reader arcs.
Use `Tagged.Test` for a common graded scalar ring test, and
`Stage` to capture how to initialize it in each case, in
particular for the writing geometry.

* `Input`: the local algorithm input at one writing job.
* `Valid`: a job with unit reader.
* `Stage`: cases valid input, reader arc, execution.

We also set up the scales used in the calculations. Give each `Input`
a `Frame`, so we can solve for the writing pulses using the solar
calculus. Each `Stage` certifies the needed bounds on this frame
(`Stage.budget`). This checks in particular the handling of
vertical powers (longitude and reciprocal emission parameter)
and the small coefficients coming from the optical geometry.
All arguments here treat the writing stencil, coordinates
etc. via `ArenaAPI`.

Then insert the quartic driver into the frame, obtaining the soft
amplitudes and extracting the two symbolic kicks on the launch ramp.
`Stage.accurate` applies the Picard solve and proves the residuals are
small. (Evaluation on physical rays is treated separately.)
`Rich.kick_gap` isolates the leading part; this is concentrated in
the first kick and carries exactly the sensor modulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

section

open Ultra Param Tagged Cal Feas Code Low Bridge Stab
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/- A few utilities for this calculation. -/

section Finite

variable [Scale] {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {a : Hy ℝ}

lemma Cost.sunPi {x : Hy (ι → E)} (h : ∀ i : ι, Cost a (x i)) : Cost a x := by
  cases isEmpty_or_nonempty ι
  · exact .of_zero (.of_forall <| funext isEmptyElim)
  obtain ⟨j, e⟩ : ∃ j : Hy ι, Ev (‖x‖ ≤ ‖x j‖) := by
    refine (ev_exists (P := fun j => ‖x‖ ≤ ‖x j‖)).mp (.of_forall ?_)
    intro
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ (fun i => ‖x i‖) Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun k => hi k (Finset.mem_univ k))⟩
  obtain ⟨i, he⟩ := Tagged.finite_eq j
  exact .of_norm_le (h i) ((e.and he).mono fun he => he.2 ▸ he.1)

lemma Cost.sunAp {x : Hy (ι → E)} (h : Cost a x) (i : Hy ι) :
    Cost a (x i) :=
  .of_norm_le h (.of_forall (norm_le_pi_norm ..))

lemma Cost.sunEntry {κ : Type*} [Fintype κ] {x : Hy (Matrix ι κ E)} (h : Cost a x)
    (i : Hy ι) (j : Hy κ) : Cost a (x i j) :=
  (sunAp h i).sunAp j

lemma Cost.sunTx {n : ℕ} {t : Hy ℝ} {x : Hy (V n)}
    (ht : Cost a t) (hx : Cost a x) : Cost a (tx t x) := by
  refine sunPi (Fin.cases ?_ ?_)
  · simpa only [tx_zero]
  · intro i
    simpa only [tx_succ] using hx.sunAp i

lemma Cost.sunSp {n : ℕ} {x : Hy (V (n+1))}
    (h : Cost a x) : Cost a (sp x) :=
  sunPi fun i => h.sunAp i.succ

end Finite

namespace Write.Sun

/-! ## Stages -/

structure Input where
  k : ℤ
  l : Lane
  m : Fld

variable [Device]

structure Valid [Scale] (i : Hy Input) : Prop where
  job : Job i.k i.l
  read : ReadCost 0 i.m

lemma Valid.ok [Scale] {i : Hy Input} (v : Valid i) : Scale.Ok :=
  v.job.year.ok

structure Works [Session] (W : Work) (k : Var ℤ) (l : Hy Lane) (m : Var Fld) : Prop where
  here : ∃ b : Hy Bool, ∃ s : Hy ℕ, WriteHere W k b s
  lane : Ev (l ∈ active)
  read : ReadExec .low W (start k) m

namespace Works
variable [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld}
  (w : Works W k l m)

include w
lemma printHere : PrintHere W k := by
  obtain ⟨_, _, h⟩ := w.here
  exact h.toPrintHere

lemma job [Point] (a : Active W) : Job k l := ⟨w.printHere.alive a, w.lane⟩

lemma valid [Point] (a : Active W) : Valid ⟨k, l, m⟩ := ⟨w.job a, w.read.unit a⟩
end Works

inductive Stage {n : ℕ} : Test n → TV Input → Prop
  | point [Scale] (hn : 1243 ≤ n) (h : n ≤ YY) {i : Hy Input} (v : Valid i) :
    Stage (costTest v.ok h) i
  | arc [Scale] (hn : 1243 ≤ n) (h : n ≤ YY)
      {k : Hy ℤ} {l : Hy Lane} {m : Hy (ℝ → Fld)}
      (j : Job k l) (r : ReadArc m) :
    Stage (arcTest h) ⟨k, l, arcLift m⟩
  | exec [Session] (hn : 1243 ≤ n) (h : n ≤ (plan .low).k)
      {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld}
      (w : Works W k l m) :
    Stage (execTest (plan .low) W h) ⟨execLift k, l, execLift m⟩

namespace Stage

variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)
include s

lemma floor : 1243 ≤ n := by cases s <;> assumption

lemma lower {m : ℕ} (hm : 1243 ≤ m) (h : m ≤ n) : Stage (T.shrink h) i := by
  cases s with
  | point _ hn v => exact Stage.point hm (h.trans hn) v
  | arc _ hn j r => exact Stage.arc hm (h.trans hn) j r
  | exec _ hn w => exact Stage.exec hm (h.trans hn) w

lemma on (p : Hy (Input → Prop))
    (hp : ∀ [Scale] {i : Hy Input}, Valid i → Ev (p i)) :
    T.On (p i) := by
  cases s with
  | point _ _ v => exact .of_ev (hp v)
  | arc _ _ j r => exact arc_on.mpr (fun t ht => hp ⟨j, r.2 t ht⟩)
  | exec _ _ w => exact exec_on.mpr (here_iff.mpr (fun a => hp (w.valid a)))

variable {r r' : Hy ℝ}

/-- Real constants (depending on the job, not on the reader). -/
lemma coin (x : Hy (ℤ → Lane → ℝ))
    (cost : ∀ [Scale] {k : Hy ℤ} {l : Hy Lane}, Job k l → Cost r (x k l))
    (run : ∀ [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld},
      Works W k l m → Comp (plan .low) W (x k l)) :
    T.ok r (x i.k i.l) := by
  cases s with
  | point _ _ v => exact (cost v.job).ofReal.bound
  | @arc _ _ _ k l _ _ _ => exact arc_real.mpr (.const (x k l))
  | exec _ _ w => exact exec_real.mpr (run w)

/-- Repricing by testing at unit arguments with an actual job. -/
lemma reprice {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Hy (Input → (ι → ℝ) → ℝ)) (h : GoodReal T r (f i))
    (cost : ∀ [Scale] {i : Hy Input}, Valid i →
      ∀ {x : Hy (ι → ℝ)}, Cost 0 x → Cost r' (f i x)) :
    GoodReal T r' (f i) := by
  cases s with
  | point _ hn v =>
    obtain ⟨h, _⟩ := h
    refine ⟨h,?_⟩
    intro x t hx _
    exact (cost v (x := fun [u : UIdx] => @x u ⟨0,0⟩) (.of_one
      ((cost_vars (h := v.ok) (hl := hn)).mp hx))).ofReal
  | arc => exact h
  | exec => exact h

/-- Seed the test from a polynomial family (possibly reader dependent). -/
lemma prime {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Hy (Input → (ι → ℝ) → ℝ))
    (cost : ∀ [Scale] {i : Hy Input}, Valid i → PolyBound 1241 sub (f i) 1)
    (run : ∀ [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld},
      Works W k l m → ∀ {x : Var (ι → ℝ)}, Comp (plan .low) W x →
      Comp (plan .low) W (f ⟨k, l, m⟩ x))
    (poly : ∀ [Scale] {k : Hy ℤ} {l : Hy Lane} {m : Hy (ℝ → Fld)}, Job k l → ReadArc m →
      ∀ x : Hy (ι → ℝ), APoly (fun t => f ⟨k, l, m t⟩ x)) :
    GoodReal T 0 (f i) := by
  refine GoodReal.of_nodes ((std_giant (by decide)).mono s.floor) ?_ ?_
  · refine s.on (fun i => Taylor.IsPoly (giant 1243) (f i)) ?_
    intro _ i v
    obtain ⟨_, hd, h⟩ := (cost v).degree
    exact (h.and (hd.lt_giant (by decide))).mono fun h => h.1.mono h.2.le
  intro a ha
  have hx := Test.ok.node (T := T) ha
  cases s with
  | point _ _ v => exact ((Cost.of_one ((cost v).val (cost_vars.mp hx))).ofReal)
  | arc _ _ j r => exact arc_real.mpr (poly j r (Taylor.node a))
  | exec _ _ w => exact exec_real.mpr (run w (Comp.pi_fixed fun i => exec_real.mp (hx i)))

lemma fixed {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Hy (ℤ → Lane → (ι → ℝ) → ℝ))
    (cost : ∀ [Scale] {k : Hy ℤ} {l : Hy Lane}, Job k l → PolyBound 1241 sub (f k l) 1)
    (run : ∀ [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld},
      Works W k l m → ∀ {x : Var (ι → ℝ)}, Comp (plan .low) W x →
      Comp (plan .low) W (f k l x)) :
    GoodReal T 0 (f i.k i.l) :=
  s.prime (fun i => f i.k i.l) (fun v => cost v.job) run
    (fun {_ k l _} _ _ x => APoly.const (f k l x))

end Stage

/-! ## Widths -/

inductive Width
  | ramp
  | emit
  | v
  | pole
  | cut
  | tag

@[upar_def] def price [UIdx] : Width → ℝ
  | .ramp => ρ
  | .emit => 0.86 * δ
  | .v => 0.06
  | .pole => 1.1 * δ
  | .cut => 0.9 * δ
  | .tag => 3 * α

omit [Device] in
lemma price_std (w : Width) : Std ReaderLvl (price w) := by
  cases w <;> upar

def radiusAt [UIdx] (k : ℤ) (w : Width) : ℝ := h k ^ price w
def Input.w [UIdx] (i : Input) := radiusAt i.k

lemma Input.w_pos [UIdx] (i : Input) (w) : 0 < i.w w :=
  Real.rpow_pos_of_pos (h_pos _) _

lemma h_exact [Scale] {k : Hy ℤ} (j : AliveStack k) : ExactCost 1 (h k) := by
  refine .mk' (.of_forall (h_pos k)) ?_
  simp only [Real.rpow_one]
  exact ⟨(h_same j).1.mono level_le_sub, (h_same j).2.mono level_le_sub⟩

lemma width_exact [Scale] {k : Hy ℤ} (j : AliveStack k) (w : Width) :
    ExactCost (price w) (radiusAt k w) := by
  have : Fact Scale.Ok := ⟨j.ok⟩
  simpa only [one_mul, radiusAt] using (h_exact j).rpow ((price_std w).mono (by decide))

lemma Valid.hCost [Scale] {i : Hy Input} (v : Valid i) : ExactCost 1 (h i.k) :=
  h_exact v.job.year

lemma Valid.width [Scale] {i : Hy Input} (v : Valid i) (w : Width) :
    ExactCost (price w) (i.w w) :=
  width_exact v.job.year w

omit [Device] in
lemma price_comp [Session] (W : Work) (w : Width) : Comp (plan .low) W (price w) := by
  have hd : Comp (plan .low) W δ :=
    alpha_comp.div .ofNat fun _ => .of_le (.of_forall zero_le_one) (.of_forall (by norm_num))
  cases w with
  | ramp =>
    exact (Comp.nat_std (by upar)).inv fun _ => .of_le (.of_forall zero_le_one) (by upar)
  | emit => exact Comp.decimal.mul hd
  | v => exact .decimal
  | pole => exact Comp.decimal.mul hd
  | cut => exact Comp.decimal.mul hd
  | tag => exact Comp.ofNat.mul alpha_comp

namespace Stage
open scoped Ultra.Grow
variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)

include s

/-- Both a nonzero real and its inverse. -/
lemma exchange (x : Hy (ℤ → Lane → ℝ)) (r : Hy ℝ) (hr : Std ReaderLvl r)
    (cost : ∀ [Scale] {k : Hy ℤ} {l : Hy Lane}, Job k l → x k l ≐[sub] hh ^ r)
    (run : ∀ [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld},
      Works W k l m → Comp (plan .low) W (x k l)) :
    T.ok r (x i.k i.l) ∧ T.ok (-r) (Complex.ofReal (x i.k i.l)⁻¹) := by
  refine ⟨s.coin x (fun j => .of_real (cost j).1) run,
          s.coin (fun k l => (x k l)⁻¹) ?_ ?_⟩
  · intro _ _ _ j
    apply Cost.of_real
    ugrow [cost j, j.year.ok.pos]
  exact fun w => (run w).inv (fun a =>
    (Precision.low.hh_rpow (hr.mono Precision.low.min)).2.trans
      ((cost (w.job a)).2.mono Precision.low.sub_le))

lemma unit (x : Hy (ℤ → Lane → ℝ))
    (cost : ∀ [Scale] {k : Hy ℤ} {l : Hy Lane}, Job k l → x k l ≐[level YY] 1)
    (run : ∀ [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld},
      Works W k l m → Comp (plan .low) W (x k l)) :
    T.ok 0 (x i.k i.l) ∧ T.ok 0 (Complex.ofReal (x i.k i.l)⁻¹) := by
  simpa only [neg_zero] using s.exchange x 0 (.const _) (fun j => by
    simp only [Real.rpow_zero]
    exact ⟨(cost j).1.mono level_le_sub, (cost j).2.mono level_le_sub⟩) run

variable [DeviceOK]

lemma wave :
    T.ok 1 (h i.k) ∧ T.ok (-1) (Complex.ofReal (h i.k)⁻¹) :=
  s.exchange (fun k _ => h k) 1 (.const _) (fun j => (h_exact j.year).same)
    (fun w => h_comp w.printHere)

variable [RpowAPI]

lemma width (w : Width) :
    T.ok (price w) (i.w w) ∧ T.ok (-price w) (Complex.ofReal (i.w w)⁻¹) :=
  s.exchange (fun k _ => radiusAt k w) (price w) (price_std w)
    (fun j => (width_exact j.year w).same)
    (fun h => h_pow_comp h.printHere ((price_std w).mono Precision.low.min) (price_comp _ w))

lemma slopeEntry (j : Fin 2) : T.ok (0.02-3*α) (slope i.k j) :=
  s.coin (fun k _ => slope k j) (fun e =>
    (Cost.of_bound ((slope_bound e.year).mono level_le_sub)).sunAp j)
    (fun w => (slope_comp w.printHere).app j)

lemma dark : T.ok 0 (darkScale i.k i.l) := by
  refine s.coin darkScale ?_ (fun w => darkScale_comp w.printHere _)
  intro _ _ l j
  by_cases h : Ev (l.2 = none)
  · exact (Cost.const _).of_eq (darkScale_clear h)
  · have : Fact Scale.Ok := ⟨j.year.ok⟩
    exact (Cost.of_real ((darkScale_dark j.year (ev_not.mpr h)).1.mono level_le_sub)).mono
      (by upar)
end Stage

/-! ## Vector substitutions

Work componentwise with ordinary (rather than hyper-) finite indices.
-/

section

omit [Device]

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {T : Test n} {r : Hy ℝ}

def VGood (T : Test n) (r : Hy ℝ) (f : TV ((ι → ℝ) → κ → ℝ)) : Prop :=
  ∀ i : κ, GoodReal T r (fun x => f x i)

namespace VGood

variable {f g : TV ((ι → ℝ) → κ → ℝ)}

omit [DecidableEq κ] in
lemma ap (h : VGood T r f) (i : Hy κ) :
    GoodReal T r (fun x => f x i) := by
  obtain ⟨j, e⟩ := finite_eq i
  exact (h j).cong ((Test.On.of_ev e).mono fun e => by rw [e])

lemma comp (h : VGood T 0 f) {p : TV ((κ → ℝ) → ℝ)} (hp : GoodReal T r p) :
    GoodReal T r (fun x => p (f x)) :=
  hp.comp h.ap

omit [Fintype κ] [DecidableEq κ] in
lemma sub (hf : VGood T r f) (hg : VGood T r g) :
    VGood T r (fun x => f x - g x) :=
  fun i => (hf i).sub (hg i)

omit [Fintype κ] [DecidableEq κ] in
lemma lower {r' : Hy ℝ} (h : VGood T r f) (e : Ev (r' ≤ r)) :
    VGood T r' f :=
  fun i => (h i).lower e

lemma bind {κ' : Type} {p : TV ((κ → ℝ) → κ' → ℝ)}
    (h : VGood T 0 f) (hp : VGood T r p) :
    VGood T r (fun x => p (f x)) :=
  fun i => h.comp (hp i)

lemma tx {m : ℕ} {f : TV ((ι → ℝ) → ℝ)} {g : TV ((ι → ℝ) → V m)}
    (hf : GoodReal T r f) (hg : VGood T r g) :
    VGood T r (fun x => SmoothBranching.tx (f x) (g x)) := by
  refine Fin.cases ?_ ?_
  · simpa only [tx_zero]
  intro i
  simpa only [tx_succ] using hg i

lemma sp {m : ℕ} {f : TV ((ι → ℝ) → V (m+1))} (h : VGood T r f) :
    VGood T r (fun x => SmoothBranching.sp (f x)) :=
  fun i => h i.succ

end VGood
end

section
omit [Device]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : Test n} {r r' : Hy ℝ}

lemma grTotal [Fintype κ] {f : TV (κ → (ι → ℝ) → ℝ)}
    (h : ∀ j : κ, GoodReal T r (f j)) :
    GoodReal T r (fun x => ∑ j, f j x) := by
  refine GoodReal.sum (.const _) ?_
  intro i _
  obtain ⟨j, e⟩ := finite_eq i
  exact (h j).cong ((Test.On.of_ev e).mono fun e => by rw [e])

namespace VGood
variable {f g : TV ((ι → ℝ) → κ → ℝ)}

lemma cong (h : VGood T r f) (e : T.On (f = g)) : VGood T r g :=
  fun i => (h i).cong (e.mono fun e => by dsimp only; rw [e])

lemma add (hf : VGood T r f) (hg : VGood T r g) :
    VGood T r (fun x => f x + g x) := fun i => (hf i).add (hg i)

lemma neg (hf : VGood T r f) : VGood T r (fun x => -f x) := fun i => (hf i).neg

lemma zero : VGood (ι := ι) (κ := κ) T r (fun _ => 0) := fun _ => .zero

lemma smul {a : TV ((ι → ℝ) → ℝ)} (ha : GoodReal T r a) (hf : VGood T r' f) :
    VGood T (r + r') (fun x => a x • f x) :=
  fun i => ha.mul (hf i)

lemma mul (hf : VGood T r f) (hg : VGood T r' g) :
    VGood T (r + r') (fun x => f x * g x) :=
  fun i => (hf i).mul (hg i)

lemma dot [Fintype κ] (hf : VGood T r f) (hg : VGood T r' g) :
    GoodReal T (r + r') (fun x => f x ⬝ᵥ g x) :=
  grTotal (hf.mul hg)

lemma const {x : TV (κ → ℝ)} (hx : ∀ i : κ, T.ok r (x i)) :
    VGood (ι := ι) T r (fun _ => x) := fun i => .const (hx i)

end VGood

end

variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)

lemma Stage.repriceV {r r' : Hy ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : Stage T i) (f : Hy (Input → (ι → ℝ) → κ → ℝ)) (h : VGood T r (f i))
    (cost : ∀ [Scale] {i : Hy Input}, Valid i →
      ∀ {x : Hy (ι → ℝ)}, Cost 0 x → Cost r' (f i x)) :
    VGood T r' (f i) :=
  fun j => s.reprice (fun i x => f i x j) (h j) (fun v _ hx => (cost v hx).sunAp j)

/-! ## Geometry -/

section

variable [Projector]

abbrev Input.p [UIdx] (i : Input) := pmark i.k i.l
abbrev Input.r [UIdx] (i : Input) := rmark i.k i.l
abbrev Input.st [UIdx] (i : Input) := stencil i.k i.l i.m

variable [StencilOK]

lemma Works.stencil [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld}
    (w : Works W k l m) : StencilComp W k l := by
  obtain ⟨_, _, h⟩ := w.here
  exact StencilOK.comp h w.lane

namespace Stage
include s

lemma p :
    T.ok 0 i.p ∧ T.ok 0 (Complex.ofReal i.p⁻¹) :=
  s.unit pmark (fun j => (StencilOK.laws j).pmark_unit) (fun w => w.stencil.pmark)

lemma r : T.ok 0 i.r :=
  (s.unit rmark (fun j => (StencilOK.laws j).rmark_unit) (fun w => w.stencil.rmark)).1

private lemma pigment (f : Stencil → ℝ)
    (add : ∀ x y, f (x + y) = f x + f y)
    (smul : ∀ a : ℝ, ∀ x, f (a • x) = a • f x)
    (run : ∀ [Session] {W : Work} {x : Var Stencil},
      Comp (plan .low) W x → Comp (plan .low) W (f x)) :
    GoodReal T 0 (fun x => f (i.st x)) := by
  let L : Stencil →ₗ[ℝ] ℝ := ⟨⟨f, add⟩, smul⟩
  refine s.prime (fun i x => f (i.st x)) ?_ ?_ ?_
  · exact fun v => ((StencilOK.laws v.job).poly v.read).map L.toContinuousLinearMap
  · exact fun w _ hx => run (w.stencil.stencil w.read hx)
  exact fun j arc x => (((StencilOK.laws j).arc _ arc).apply x).map L

lemma st_a (j k : Fin 4) :
    GoodReal T 0 (fun x => (i.st x).a j k) :=
  s.pigment (fun p => p.a j k) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => h.fst.fst.entry j k)

lemma st_b (j : Fin 4) (c d : EAlg.SymIx) :
    GoodReal T 0 (fun x => (i.st x).b j c d) :=
  s.pigment (fun p => p.b j c d) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => (h.fst.snd.fst.app j).entry c d)

lemma st_c (c d : EAlg.SymIx) :
    GoodReal T 0 (fun x => (i.st x).c c d) :=
  s.pigment (fun p => p.c c d) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => h.fst.snd.snd.entry c d)

lemma st_m (j : Fin 4) :
    GoodReal T 0 (fun x => (i.st x).m j) :=
  s.pigment (fun p => p.m j) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => h.snd.fst.app j)

lemma st_low (c d : EAlg.SymIx) :
    GoodReal T 0 (fun x => (i.st x).low c d) :=
  s.pigment (fun p => p.low c d) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => h.snd.snd.fst.entry c d)

lemma st_d :
    GoodReal T 0 (fun x => (i.st x).d) :=
  s.pigment (fun p => p.d) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => h.snd.snd.snd)

end Stage
end

variable [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]

abbrev Input.canvas [UIdx] (i : Input) := jobCanvas i.k i.l
abbrev Input.a [UIdx] (i : Input) := i.canvas.a

section
variable [MarkReady]

lemma Valid.mark [Scale] {i : Hy Input} (v : Valid i) : MarkKnown i.k i.l :=
  MarkReady.known v.job

lemma Works.mark [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld}
    (w : Works W k l m) : MarkComp W k l := by
  obtain ⟨_, _, h⟩ := w.here
  exact MarkReady.comp h w.lane

include s in
lemma Stage.a : T.ok 0 i.a ∧ T.ok 0 (Complex.ofReal i.a⁻¹) :=
  s.unit (fun k l => (jobCanvas k l).a)
    (fun j => (MarkReady.known j).a) (fun w => w.mark.a)

end

variable [Playback] [RedRead] [Arena] [Angular]

namespace Input
variable [UIdx] (i : Input)

abbrev send := sendU i.k i.l
abbrev pull := back i.k i.l
abbrev focus := zoom i.k i.l
abbrev C := shear i.k i.l
abbrev offsetAt := offset i.k i.l
abbrev dil := stackDil i.k i.l

def angular (p : V 4) : V 2 := i.C *ᵥ ![i.send 1 p, i.send 2 p]

end Input

variable [ArenaOK]

lemma Valid.arena [Scale] {i : Hy Input} (v : Valid i) : ArenaLaws i.k i.l :=
  ArenaOK.laws v.job

lemma Works.arena [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld}
    (w : Works W k l m) : ArenaComp W k l := by
  obtain ⟨_, _, h⟩ := w.here
  exact ArenaOK.comp h w.lane

namespace Stage
include s

lemma send (j : Fin 4) : GoodReal T 0 (i.send j) :=
  s.fixed (fun k l => sendU k l j)
    (fun e => (ArenaOK.laws e).send_poly j) (fun w => w.arena.send j)

lemma pull : VGood T 0 i.pull := fun j =>
  s.fixed (fun k l x => back k l x j)
    (fun e => (ArenaOK.laws e).back_poly.apply j)
    (fun w _ hx => (w.arena.back hx).app j)

lemma focus : VGood T 0 i.focus := fun j =>
  s.fixed (fun k l x => zoom k l x j)
    (fun e => (ArenaOK.laws e).zoom_poly.apply j)
    (fun w _ hx => (w.arena.zoom hx).app j)

lemma longitudinal : T.ok (-1) (i.dil 0) :=
  s.coin (fun k l => stackDil k l 0)
    (fun j => by
      have : Fact Scale.Ok := ⟨j.year.ok⟩
      exact (ArenaOK.laws j).pitch.long.mono (by upar))
    (fun w => w.arena.dil.app 0)

lemma unlongitudinal :
    T.ok (1 - 0.207 * α) (Complex.ofReal ((i.dil 0)⁻¹)) :=
  s.coin (fun k l => (stackDil k l 0)⁻¹)
    (fun j => (ArenaOK.laws j).pitch.unlong)
    (fun w => w.arena.dil_inv.app 0)

lemma transverse (j : Fin 2) : T.ok (-α) (sp i.dil j) :=
  s.coin (fun k l => sp (stackDil k l) j)
    (fun e => by
      have : Fact Scale.Ok := ⟨e.year.ok⟩
      exact ((ArenaOK.laws e).pitch.angle.sunAp j).mono (by upar))
    (fun w => w.arena.dil.app j.succ)

variable [AngularOK] [AngularExec]

omit [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors] [Playback] [RedRead] [Arena]
  [ArenaOK] in
lemma C (j k : Fin 2) : T.ok 0 (i.C j k) :=
  s.coin (fun r l => shear r l j k)
    (fun e => (Cost.of_one ((AngularOK.shear_lim e).mono level_le_sub)).sunEntry j k)
    (fun w => by
      obtain ⟨_, _, h⟩ := w.here
      exact (AngularExec.shear_comp h w.lane).entry j k)

lemma angular : VGood T 0 i.angular := by
  intro j
  change GoodReal T 0 (fun x => ∑ k, i.C j k * ![i.send 1 x, i.send 2 x] k)
  refine grTotal (fun k => GoodReal.unit_mul (.const (s.C j k)) ?_)
  fin_cases k
  · exact s.send 1
  · exact s.send 2

lemma offsetAt {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : TV ((ι → ℝ) → ℝ)} (hf : GoodReal T 0 f) :
    VGood T 0 (fun x => i.offsetAt (f x)) := by
  refine ((VGood.tx hf VGood.zero).bind s.angular).cong ?_
  have e := s.on (fun i => ∀ t, i.offsetAt t = i.angular (tx t 0))
    (fun v => v.arena.offset_eq)
  exact e.mono fun e => funext fun _ => (e _).symm
end Stage

end Write.Sun
end

section
namespace Write.Sun

open Ultra Param Tagged Cal Low Bridge Stab
open EAlg (SymIx)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## The solar frame

Here the formal variables in `Solar` become concrete. `emit`
is the emission point, `observeAt` is the observation point:
both interaction coordinates (T, V, Y). They differ in the first
coordinate by the age times the ramp scale.
`pole` represents the inverse of the T-coordinate of `emit`
and `notes` represents an angular frequency.

Density profiles will later populate the tags, with derivative conventions:

* slot 0: on taking T derivative at emission, shift tag
  and divide by tag width;
* other slots: on differentiating in direction j (at emission),
  shift tag and multiply by derivative of corresponding
  socket phase (`send`), divided by cut width.

Slow phase: `notes` dotted with `angular` at emission.
Fast phase: `a Q T V / h` at emission.
-/

def focusLens (s : Stencil) : Lens SymIx where
  A i j := s.a i j
  B i := (s.b i).map Complex.ofReal
  C := s.c.map Complex.ofReal
  m i := s.m i
  b := s.low.map Complex.ofReal
  d := s.d

lemma lens_res (s : Stencil) (j : Table SymIx) :
    (focusLens s).res j = s.act j := by
  simp only [Stencil.act, WJ.LC.resid, neg_neg, Lens.res, focusLens, Complex.coe_smul]
  rfl

lemma lens_com (s : Stencil) (j : Table SymIx) :
    (focusLens s).com j = s.com j := by
  simp only [Lens.com, focusLens, Complex.coe_smul]
  rfl

def scaleAt (j : Fin 4) : Width := if j = 1 then .v else .emit

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {T : Test n} {r : Hy ℝ}

/-- Substitution at a small argument is close to substitution at zero. -/
lemma VGood.increment {p : TV ((ι → ℝ) → κ → ℝ)} {f : TV ((κ → ℝ) → ℝ)}
    (hp : VGood T r p) (hf : GoodReal T 0 f) (hr : Ev (0 ≤ r)) :
    GoodReal T r (fun x => f (p x) - f 0) := by
  refine (hf.comp_sub (hp.lower hr).ap VGood.zero.ap (g := r) ?_).cast
    (.of_forall (zero_add _))
  intro i
  exact (hp.ap i).cong (.of_forall <| funext fun _ => (sub_zero _).symm)

/-- Thus if also the value at zero is small, the whole substitution is. -/
lemma VGood.small {p : TV ((ι → ℝ) → κ → ℝ)} {f : TV ((κ → ℝ) → ℝ)}
    (hp : VGood T r p) (hf : GoodReal T 0 f) (h : T.ok r (f 0)) (hr : Ev (0 ≤ r)) :
    GoodReal T r (fun x => f (p x)) :=
  ((hp.increment hf hr).add (.const h)).cong (.of_forall <| funext fun _ => sub_add_cancel ..)

lemma GC.of_finite {α : Type} [Finite α] (a : Hy α) {f : TV (α → Cube → ℂ)}
    (h : ∀ b : α, GC T r (f b)) : GC T r (f a) := by
  obtain ⟨b, e⟩ := finite_eq a
  exact (h b).cong ((Test.On.of_ev e).mono fun e => by rw [e])

lemma Direction.Grade.of_finite {α : Type} [Finite α] (a : Hy α) {f : TV (α → Direction)}
    (h : ∀ b : α, Direction.Grade T r (f b)) : Direction.Grade T r (f a) where
  grad i := GC.of_finite a (f := fun a => (f a).grad i) (fun b => (h b).grad i)
  tag i := GC.of_finite a (f := fun a => (f a).tag i) (fun b => (h b).tag i)
  phase := GC.of_finite a (f := fun a => (f a).phase) (fun b => (h b).phase)

end

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]

namespace Input

variable [UIdx] (i : Input)

def emit (x : Cube) : V 4 := fun j => i.w (scaleAt j) * x (.q j)

def observeAt (x : Cube) : V 4 :=
  tx (i.emit x 0 + i.w .ramp * x .age) (sp (i.emit x))

def pole (x : Cube) : ℝ := (i.w .pole)⁻¹ * x .recip

def notes (x : Cube) : V 2 := fun j => (i.w .tag)⁻¹ * x (.harm j)

def Qat (x : Cube) : ℝ := 1 + slope i.k ⬝ᵥ i.notes x

def ia : ℂ := Complex.I * i.a

/-- Differentiating in coordinate j of the emission point,
holding fixed the other coordinates and observation T. -/
def pushGrad (j : Fin 4) (b : Slot) (x : Cube) : ℝ :=
  match b with
  | .age => if j = 0 then -(i.w .ramp)⁻¹ else 0
  | .q k => if j = k then (i.w (scaleAt k))⁻¹ else 0
  | .recip => if j = 0 then -(i.pole x * x .recip) else 0
  | .harm _ => 0

def pushTag (j k : Fin 4) (x : Cube) : ℝ :=
  if k = 0 then (if j = 0 then (i.w .tag)⁻¹ else 0)
  else pd j (i.send k) (i.emit x) * (i.w .cut)⁻¹

def pushPhase (j : Fin 4) (x : Cube) : ℝ :=
  i.notes x ⬝ᵥ (fun k => pd j (fun z => i.angular z k) (i.emit x))

def pushing (j : Fin 4) : Direction where
  grad b x := i.pushGrad j b x
  tag k x := i.pushTag j k x
  phase x := Complex.I * i.pushPhase j x

def frame : Frame SymIx where
  H := i.w .ramp
  D := hingeD i.k i.l
  ia := i.ia
  lam x := i.ia * i.Qat x
  freq x := (i.emit x 0 * (h i.k)⁻¹ : ℝ)
  R x := (h i.k * i.pole x : ℝ)
  slip x := (i.emit x 1 * i.pole x : ℝ)
  lens x := focusLens (i.st (i.observeAt x))
  dir
  | none => i.pushing 0
  | some j => if j = 0 then Direction.tick (i.w .ramp) else i.pushing j

end Input

variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]

namespace Stage

-- Internal context: hypotheses shared through frame certification
-- (even when proving individual bounds).

set_option linter.unusedSectionVars false

variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)
include s

lemma emitAt (j : Fin 4) : GoodReal T (price (scaleAt j)) (fun x => i.emit x j) :=
  (GoodReal.const (s.width _).1).mul_unit (.proj _)

lemma emit : VGood T (price .emit) i.emit := fun j =>
  (s.emitAt j).lower (by unfold scaleAt; split <;> upar)

lemma emit0 : VGood T 0 i.emit := s.emit.lower (by upar)

lemma pole : GoodReal T (-price .pole) i.pole :=
  (GoodReal.const (s.width _).2).mul_unit (.proj _)

lemma observe : VGood T ρ i.observeAt := by
  have p := s.emit.lower (show Ev (ρ ≤ _) by upar)
  exact .tx ((p 0).add ((GoodReal.const (s.width .ramp).1).mul_unit (.proj _))) p.sp

lemma observe0 : VGood T 0 i.observeAt := s.observe.lower (by upar)

lemma notes : VGood T (-price .tag) i.notes :=
  fun _ => (GoodReal.const (s.width _).2).mul_unit (.proj _)

lemma Qoffset : GoodReal T ρ (fun x => slope i.k ⬝ᵥ i.notes x) :=
  ((VGood.const s.slopeEntry).dot s.notes).lower (by upar)

lemma Qat : GoodReal T 0 i.Qat :=
  .add .one (s.Qoffset.lower (by upar))

lemma Qgap : GC T ρ (fun x => i.Qat x - (1 : ℂ)) := by
  refine (GC.real s.Qoffset).cong (.of_forall ?_)
  intro _ _
  funext
  simp [Input.Qat]

lemma Hinv : T.ok (-ρ) i.frame.H⁻¹ :=
  (s.width .ramp).2.cong (.of_forall (Complex.ofReal_inv _))

lemma ia : T.ok 0 i.ia :=
  Test.ok.I.unit_mul s.a.1

lemma iainv : T.ok 0 i.ia⁻¹ := by
  refine (Test.ok.I.neg.unit_mul s.a.2).cong (.of_forall ?_)
  intro _ _
  simp only [Input.ia, mul_inv, Complex.inv_I, Complex.ofReal_inv]

lemma D : T.ok 0 i.frame.D :=
  s.ia.unit_mul s.p.1

lemma Dinv : T.ok 0 i.frame.D⁻¹ := by
  refine (s.iainv.unit_mul s.p.2).cong (.of_forall ?_)
  intro _ _
  rw [Complex.ofReal_inv, ← mul_inv]; rfl

lemma lam : GC T 0 i.frame.lam :=
  (GC.const s.ia).unit_mul (.real s.Qat)

lemma pushGrad (j : Fin 4) (b : Slot) :
    GoodReal T (-1/8) (i.pushGrad j b) := by
  cases b with
  | age =>
    unfold Input.pushGrad
    dsimp only
    split
    · exact (GoodReal.const (s.width .ramp).2).neg.lower (by upar)
    exact .zero
  | q k =>
    unfold Input.pushGrad
    dsimp only
    split
    · exact (GoodReal.const (s.width (scaleAt k)).2).lower (by unfold scaleAt; split <;> upar)
    exact .zero
  | recip =>
    unfold Input.pushGrad
    dsimp only
    split
    · exact (s.pole.mul_unit (.proj _)).neg.lower (by upar)
    exact .zero
  | harm => exact .zero

lemma pushTag (j k : Fin 4) :
    GoodReal T (-1/8) (i.pushTag j k) := by
  unfold Input.pushTag
  split
  · split
    · exact (GoodReal.const (s.width .tag).2).lower (by upar)
    exact .zero
  exact ((s.emit0.comp ((s.send k).pd j)).unit_mul (.const (s.width .cut).2)).lower (by upar)

lemma pushPhase (j : Fin 4) :
    GoodReal T (-1/8) (i.pushPhase j) := by
  unfold Input.pushPhase
  exact (s.notes.dot (fun k => s.emit0.comp ((s.angular k).pd j))).lower (by upar)

lemma pushing (j : Fin 4) :
    Direction.Grade T (-1/8) (i.pushing j) where
  grad b := .of_finite (f := (i.pushing j).grad) b fun b => .real (s.pushGrad j b)
  tag k := .of_finite (f := (i.pushing j).tag) k fun k => .real (s.pushTag j k)
  phase := (GC.const .I).unit_mul (.real (s.pushPhase j))

lemma dir0 :
    Direction.Grade T (-ρ) (i.frame.dir (some 0)) :=
  Direction.grade_tick s.Hinv

lemma dir (j : Hy (Option (Fin 4))) :
    Direction.Grade T (-1/8) (i.frame.dir j) := by
  refine .of_finite (f := i.frame.dir) j ?_
  rintro (_ | j)
  · exact s.pushing 0
  by_cases hj : j = 0
  · subst j; exact s.dir0.lower (by upar)
  simpa only [Input.frame, ite_eq_right hj] using s.pushing j

/- The leading stencil coefficients: full wavelength discounts
on the weak principals; near their values at the mark on the mixed
coefficients, with at least a ramp width discount. -/

lemma weak (j : Fin 4) (hj : j ≠ 0) :
    GoodReal T 1 (fun p => (i.st p).a 1 j) ∧ GoodReal T 1 (fun p => (i.st p).a j 1) :=
  ⟨s.reprice (fun i p => (i.st p).a 1 j) (s.st_a ..)
    (fun v _ hp => ((StencilOK.laws v.job).weak v.read hp j hj).1),
   s.reprice (fun i p => (i.st p).a j 1) (s.st_a ..)
    (fun v _ hp => ((StencilOK.laws v.job).weak v.read hp j hj).2)⟩

private lemma atMark
    (f : Hy (Input → V 4 → ℝ)) (hf : GoodReal T 0 (f i))
    (cost : ∀ [Scale] {i : Hy Input}, Valid i → Cost 1 (f i 0)) :
    GoodReal T ρ (fun x => f i (i.observeAt x)) := by
  have key : GoodReal T 1 (fun _ : V 4 => f i 0) :=
    s.reprice (fun i _ => f i 0) (VGood.zero.comp hf) (fun v _ _ => cost v)
  exact s.observe.small hf
    ((key.lower (show Ev (ρ ≤ _) by upar)).eval (x := 0) (fun _ => .zero_real))
    (by upar)

lemma crossMixed :
    GC T ρ (fun x => (i.frame.lens x).cross 1 0 - i.p) := by
  have h := s.atMark
    (fun i p => (i.st p).a 0 1 + (i.st p).a 1 0 - i.p)
    (((s.st_a ..).add (s.st_a ..)).sub (.const s.p.1))
    (fun v => (StencilOK.laws v.job).principal v.read)
  refine (GC.real h).cong (.of_forall ?_)
  intro _ _
  funext x
  rw [Complex.ofReal_sub, Complex.ofReal_add, add_comm]
  rfl

lemma comMixed :
    GC T ρ (fun x => (i.frame.lens x).m 1 - i.r) := by
  have h := s.atMark
    (fun i p => (i.st p).m 1 - i.r)
    ((s.st_m _).sub (.const s.r))
    (fun v => (StencilOK.laws v.job).mixed v.read)
  exact (GC.real h).cong (.of_forall (funext fun _ => Complex.ofReal_sub ..))

lemma front_zero : GC T ρ (i.frame.front 0) := by
  -- λ × cross − ia × p = λ × (cross − p) + ia × p × (Q−1)
  refine ((s.lam.unit_mul s.crossMixed).add
    ((GC.const s.D).unit_mul s.Qgap)).cong (.of_forall ?_)
  intro _ _
  funext x
  change i.ia * i.Qat x * ((i.frame.lens x).cross 1 0 - i.p)
      + i.ia * i.p * (i.Qat x - 1)
    = i.ia * i.Qat x * ((i.frame.lens x).cross 1 0) - i.ia * i.p
  ring

lemma front (j : Hy (Fin 4)) (hj : Ev (j ≠ 0)) :
    GC T (1/8) (i.frame.front j) := by
  obtain ⟨k, e⟩ := finite_eq j
  have hk : k ≠ 0 := by
    obtain ⟨_, rfl, h⟩ := (e.and hj).exists
    exact h
  have g : GC T 1 (fun x => (i.frame.lens x).cross 1 k) :=
    (GC.real (s.observe0.comp (s.weak k hk).1)).add
      (.real (s.observe0.comp (s.weak k hk).2))
  refine ((s.lam.unit_mul g).lower (by upar)).cong
    ((Test.On.of_ev e).mono fun e => ?_)
  funext x
  simp only [Frame.front, e, ite_eq_right hk, sub_zero]

lemma leader : GC T ρ (fun x => i.frame.leader x - i.r) := by
  refine (((GC.real s.Qat).unit_mul s.comMixed).add
    ((GC.const s.r).unit_mul s.Qgap)).cong ?_
  have ha := s.on (fun i => i.a ≠ 0) (fun v => v.mark.a_pos.mono ne_of_gt)
  refine ha.mono fun h => ?_
  have hia : i.ia ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h)
  funext x
  change (i.Qat x : ℂ) * ((i.frame.lens x).m 1 - i.r)
      + i.r * ((i.Qat x : ℂ) - 1)
    = i.ia⁻¹ * (i.ia * i.Qat x) * ((i.frame.lens x).m 1) - i.r
  rw [inv_mul_cancel_left₀ hia]
  ring

/-- Certification for solving the transport: gap of a ramp width. -/
theorem budget : Frame.Budget T ρ i.frame where
  gap := by upar
  cap := by upar
  H := (s.width .ramp).1
  Hinv := s.Hinv
  Dinv := s.Dinv
  iainv := s.iainv
  lam := s.lam
  freq := .real ((s.emit0 0).unit_mul (.const s.wave.2))
  R := .real (((GoodReal.const s.wave.1).mul s.pole).lower (by upar))
  slip := .real (((s.emitAt 1).mul s.pole).lower (by unfold scaleAt; simp only [↓reduceIte]; upar))
  dir := s.dir
  dir_zero := s.dir0
  A j k := GC.of_finite
    (f := fun jk x => (i.frame.lens x).A jk.1 jk.2)
    (j, k) fun _ => .real (s.observe0.comp (s.st_a ..))
  B j c d := GC.of_finite
    (f := fun a x => (i.frame.lens x).B a.1 a.2.1 a.2.2)
    (j, c, d) fun _ => .real (s.observe0.comp (s.st_b ..))
  C c d := GC.of_finite
    (f := fun cd x => (i.frame.lens x).C cd.1 cd.2)
    (c, d) fun _ => .real (s.observe0.comp (s.st_c ..))
  m j := GC.of_finite
    (f := fun j x => (i.frame.lens x).m j)
    j fun _ => .real (s.observe0.comp (s.st_m ..))
  b c d := GC.of_finite
    (f := fun cd x => (i.frame.lens x).b cd.1 cd.2)
    (c, d) fun _ => .real (s.observe0.comp (s.st_low ..))
  d0 := .real (s.observe0.comp s.st_d)
  front := s.front
  front_zero := s.front_zero
  vv := .real (s.observe0.comp (s.weak 1 (by decide)).1)

end Stage
end Write.Sun
end

section
namespace Write.Sun
open Ultra Param Tagged Cal Low Bridge Stab
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## Two more substitutions

Into `Cube`: set its variables using an observation time coordinate,
an emission point, a scaled reciprocal variable, and a scaled angular
frequency. From `Cube`: setting the variables used for the quartic
source at emission.
-/

section
variable [Device]
namespace Input

variable [UIdx] (i : Input)

def coil (T : ℝ) (p : V 4) (u : ℝ) (k : V 2) : Cube
  | .age => (T - p 0) * (i.w .ramp)⁻¹
  | .q j => p j * (i.w (scaleAt j))⁻¹
  | .recip => u
  | .harm j => k j

omit [Device] [UIdx] in
private lemma neutral {a : ℝ} (h : a ≠ 0) (x : ℝ) : a * (x * a⁻¹) = x := by
  rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

lemma emit_coil (T p u k) : i.emit (i.coil T p u k) = p :=
  funext fun _ => neutral (i.w_pos _).ne' _

lemma observe_coil (T p u k) :
    i.observeAt (i.coil T p u k) = tx T (sp p) := by
  rw [observeAt, emit_coil, coil, neutral (i.w_pos _).ne', add_sub_cancel]

/-- Physical choice, using the complementary coordinate of the
emission point for the reciprocal. -/
def node (n : Harm) (T : ℝ) (p : V 4) : Cube :=
  i.coil T p (i.w .pole / p 0) (i.w .tag • freq n)

lemma emit_node (n T p) : i.emit (i.node n T p) = p :=
  i.emit_coil ..

lemma observe_node (n T p) :
    i.observeAt (i.node n T p) = tx T (sp p) :=
  i.observe_coil ..

lemma pole_node (n T p) : i.pole (i.node n T p) = (p 0)⁻¹ := by
  change (i.w .pole)⁻¹ * (i.w .pole / p 0) = _
  rw [div_eq_mul_inv, inv_mul_cancel_left₀ (i.w_pos _).ne']

lemma notes_node (n T p) : i.notes (i.node n T p) = freq n :=
  funext fun _ => inv_mul_cancel_left₀ (i.w_pos _).ne' _

lemma Q_node (n T p) : i.Qat (i.node n T p) = Q i.k n := by
  rw [Qat, notes_node]; rfl

lemma face_node (n p) : face (i.node n (p 0) p) = i.node n (p 0) p := by
  simp [face, node, Function.update_eq_self_iff, coil]

end Input

lemma Stage.coil [DeviceOK] [RpowAPI] {n : ℕ} {T : Test n} {i : TV Input}
    (s : Stage T i)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : TV ((ι → ℝ) → V 4)} {t u : TV ((ι → ℝ) → ℝ)} {k : TV ((ι → ℝ) → V 2)}
    (ht : GoodReal T ρ t)
    (hp : ∀ j : Fin 4, GoodReal T (price (scaleAt j)) (fun x => p x j))
    (hu : GoodReal T 0 u) (hk : VGood T 0 k) :
    VGood T 0 (fun x => i.coil (t x) (p x) (u x) (k x)) := by
  intro b
  cases b with
  | age =>
    have h : Ev (ρ ≤ price (scaleAt 0)) := by
      change Ev (ρ ≤ price .emit)
      upar
    exact ((ht.sub ((hp 0).lower h)).mul (.const (s.width .ramp).2)).cast
      (.of_forall (add_neg_cancel _))
  | q j => exact ((hp j).mul (.const (s.width _).2)).cast (.of_forall (add_neg_cancel _))
  | recip => exact hu
  | harm j => exact hk j

lemma Valid.coil [Scale] {i : Hy Input} (v : Valid i)
    {t u : Hy ℝ} {p : Hy (V 4)} {k : Hy (V 2)} (ht : Cost ρ t)
    (hp : ∀ j : Fin 4, Cost (price (scaleAt j)) (p j))
    (hu : Cost 0 u) (hk : Cost 0 k) :
    Cost 0 (i.coil t p u k) := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  refine Cost.sunPi (fun b => ?_)
  cases b with
  | age =>
    have h : Ev (ρ ≤ price (scaleAt 0)) := by
      change Ev (ρ ≤ price .emit)
      upar
    exact ((ht.sub ((hp 0).mono h)).mul (v.width .ramp).inv.cost).mono (by upar)
  | q j =>
    exact ((hp j).mul (v.width _).inv.cost).mono (.of_forall (add_neg_cancel _).ge)
  | recip => exact hu
  | harm j => exact hk.sunAp j

end

section
variable [Device] [Arena] [Angular]

def Input.returning [UIdx] (i : Input) (x : Cube) : Quad.Vars → ℝ
  | .x j => i.pull (i.emit x) j * (i.w .emit)⁻¹
  | .v => x (.q 1)
  | .recip => x .recip
  | .angle j => (i.Cᵀ *ᵥ fun k => x (.harm k)) j

lemma Input.return_angle [UIdx] (i : Input) (n T p j) :
    i.returning (i.node n T p) (.angle j) = ell i.k i.l n j := by
  change (i.Cᵀ *ᵥ (i.w .tag • freq n)) j = _
  rw [Matrix.mulVec_smul]
  rfl
end

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]

lemma Stage.returning {n : ℕ} {T : Test n} {i : TV Input}
    (s : Stage T i) : VGood T 0 i.returning := by
  intro j
  cases j with
  | x j =>
    have h0 := s.on (fun i => i.pull 0 = 0) (fun v => v.arena.back_zero)
    have hp := s.emit.small (s.pull j) (Test.ok.zero_real.cong_real
      (h0.mono (fun h => congrFun h.symm j))) (by upar)
    exact (hp.mul (.const (s.width _).2)).cast (.of_forall (add_neg_cancel _))
  | v => exact .proj _
  | recip => exact .proj _
  | angle j =>
    change GoodReal T 0 (fun x => ∑ k, i.C k j * x (Slot.harm k))
    exact grTotal (fun _ => (GoodReal.const (s.C ..)).unit_mul (.proj _))

end Write.Sun
end

/-! ## Soft field (Cs4–Cs5) -/

namespace Write.Sun
open scoped FilterAll

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

section
variable [Device] [Scale] {i : Hy Input}

abbrev Valid.test (v : Valid i) : Test 1243 := costTest v.ok (by decide)

lemma Valid.stage (v : Valid i) : Stage v.test i := .point le_rfl _ v

end

/-! ### Tagging a constant column -/

def bead (t : Tags) : ℂ := ∏ j, t j 0

/-- A vector tagged in order zero. -/
def glyph (v : SymIx → ℂ) : Col SymIx := fun _ t => bead t • v

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma shape_bead (z : ℂ) :
    Shape 1 Finset.univ (fun _ t => bead t * z : P ι) := by
  have b : Shape 1 Finset.univ (fun _ t => bead t : P ι) :=
    .prod_tag (n := fun _ => 0) (by simp)
  simpa using b.mul (Shape.const (d := 0) z) (by simp)

lemma quality_bead [Scale] {r : Hy ℝ} {z : Hy ℂ} (hz : Cost r z) (n : ℕ) :
    Quality (ι := ι) n Finset.univ r (fun _ t => bead t * z) := by
  refine ⟨⟨1, .const _, .of_forall (shape_bead _)⟩, fun {_ t} _ ht => ?_⟩
  have b : Cost 0 (bead t) :=
    Cost.prod_unit (.const _) (fun j _ => Cost.of_one (ht j 0 (.const _)))
  exact b.mul_left hz

end

lemma vg_glyph [Scale] {r : Hy ℝ} {v : Hy (SymIx → ℂ)} (hv : Cost r v)
    {n : ℕ} {h : Scale.Ok} {hn : n ≤ YY} :
    VG (costTest h hn) r (glyph v) :=
  fun c => (quality_bead (hv.sunAp c) n).good h hn

/-! ## Field and kicks -/

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]

namespace Input

variable [UIdx] (i : Input)

abbrev gate := jobGate i.k i.l
abbrev c := cal.write i.k
abbrev tilting := tilt i.k i.l

abbrev coat := paint i.k i.l i.m

def cell : Quad.Cell :=
  Quad.drive i.gate i.c (h i.k) i.tilting i.m i.coat

def force : Col SymIx :=
  fun x => i.cell.eval (i.returning x)

/-- Picard depth; gains ρ at each step. -/
def fuel := giant 1203

abbrev transport := i.frame.transport i.force

def fire := i.transport.solve fuel

/-- Symbolic kicks, indexed as in the launch timeline. -/
def kick : Bool → Col SymIx
  | false => i.frame.commOne i.fire
  | true => i.frame.commTwo i.fire

end Input

-- Here and below use a common context across groups of internal lemmas:
-- the data constructors above and final assembly statements at cutsets
-- aren't elaborated in this scope.

set_option linter.unusedSectionVars false

variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]

/-! ## Driver on a job -/

lemma run [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    Quad.Run (jobGate k l) (cal.write k) (h k) (tilt k l) where
  gate := j.gate_mem
  alive := j.write
  pos := .of_forall (h_pos _)
  wave := ⟨(h_same j.year).1.mono level_le_sub, (h_same j.year).2.mono level_le_sub⟩
  tilt := by
    have : Fact Scale.Ok := ⟨j.year.ok⟩
    exact ((Cost.of_bound ((tilt_bound j).mono level_le_sub)).mono (by upar)).bound

lemma Valid.coat [Scale] {i : Hy Input} (v : Valid i) (j : Fin 4) :
    Quad.Cell.Quality {j} 0 (i.coat j) :=
  BrushesOK.quality v.job v.read j

lemma Valid.cell [Scale] {i : Hy Input} (v : Valid i) :
    Quad.Cell.Quality Finset.univ 0 i.cell := by
  have r := Quad.DriverOK.result (run v.job)
  simpa using! r.quality v.read (.const (fun _ => 0)) v.coat

lemma arc_cell [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    ReadPoly (fun m => Input.cell ⟨k,l,m⟩) := by
  intro m hm
  exact (Quad.DriverOK.result (run j)).arc hm (BrushesOK.poly j m hm)
    (fun t ht a b => (BrushesOK.quality j (hm.2 t ht) a b).1)

lemma write_label [UIdx] (k : ℤ) : cal.label (cal.write k) = cal.labelStack k := by
  rw [Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]
  rfl

lemma Works.cell [Session] {W : Work} {k : Var ℤ} {l : Hy Lane} {m : Var Fld}
    (w : Works W k l m) :
    Quad.Cell.Runs (plan .low) W (Input.cell ⟨k,l,m⟩) := by
  obtain ⟨b,s,hk⟩ := w.here
  have gate : Ev (writeGate b (s,l) ∈ circuit.gates) :=
    filter_all _ => (¡WriterOK.valid).mem _ (¡(hk.mem_pen w.lane))
  have feas : Trial.Feasible .low W (actual (cal.label (cal.write k))) := by
    simp only [write_label]
    exact AnnualExec.feasible hk.plate fun e => by cases e
  have drives := Quad.DriverOK.comp gate feas (h_comp w.printHere) (tilt_comp hk w.lane)
    w.read (BrushesExec.exec hk w.lane w.read) fun a => by
      refine ⟨?_, fun j d => ((w.valid a).coat j d).1⟩
      have r := run (w.job a)
      exact ⟨gate, r.alive, r.pos, r.wave, r.tilt⟩
  intro c x t hx ht
  exact (drives c hx ht).congr ((hk.gate (l := l)).map fun e => by dsimp only; rw [← e]; rfl)

/-! ## Fire budget -/

namespace Stage
variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)
include s

lemma cell (d : SymIx) : Good T Finset.univ 0 (i.cell d) := by
  have le : Quad.driverLvl ≤ n := le_trans (by decide) s.floor
  apply Good.up (le := le)
  cases s with
  | point _ _ v => exact (v.cell d).good v.ok (by decide)
  | @arc _ _ hi k l m j a =>
    change Good (arcTest (le.trans hi)) _ _ _
    refine Good.of_aPoly ((arc_cell j m a).apply d) fun t h => ?_
    have v : Valid ⟨k,l,m t⟩ := ⟨j, a.2 t h⟩
    exact (v.cell d).1
  | @exec _ _ hi W _ _ _ w =>
    change Good (execTest _ W (le.trans hi)) _ _ _
    exact Good.of_runsP (w.cell d) fun a => ((w.valid a).cell d).1

lemma force : VG T 0 i.force :=
  VG.of_each fun d => (s.cell d).comp s.returning.ap

lemma fuel : Std n Input.fuel :=
  Std.mono (by unfold Input.fuel; upar) s.floor

theorem accurate :
    Transport.Accurate T 0 ρ (10 * A) i.transport i.fire := by
  have h := (s.budget.earns s.force).accurate _ s.fuel
  have e : Ev (10 * (A : ℝ) ≤ 0 + (Input.fuel + 1)*ρ) := by unfold Input.fuel; upar
  exact ⟨h.1, h.2.1, h.2.2.1.lower e, h.2.2.2.lower e⟩

lemma fire : VG T 0 i.fire := s.accurate.1

lemma kick (b : Bool) : VG T 0 (i.kick b) := by
  cases b
  · exact s.budget.commOne s.fire
  · exact (s.budget.commTwo s.fire).lower (by upar)

end Stage

/-! ## Leading bill

On a discounted ball of reader fields, the driver is given to leading order by
the clean kernel applied to painted heads. Three slots then just carry
the zero-th tags times fixed vectors; one slot is modulated by the
sensor ratio in the dark case.
-/

/-- Clean driver column. -/
def plain [UIdx] (k : ℤ) (l : Lane) :=
  Quad.kick (ticket (cal.labelStack k)) (jobGate k l) (swatches k l)

/-- Leading soft kick vector, before the timeline adjustment. -/
def golden [UIdx] (k : ℤ) (l : Lane) :=
  ((rmark k l : ℂ) * (hingeD k l)⁻¹) • plain k l

namespace Input
variable [UIdx] (i : Input)

/-- Low sensor multiplier, not yet with the outside dark scale. -/
def gain : ℝ :=
  if i.l.2 = none then 1 else h i.k ^ ι * listen i.k i.l i.m

def tax : ℝ := if i.l.2 = none then 0 else 1.4 * ι

def fee (j : Fin 4) : ℝ := if j = 1 then i.tax else 0

def stamp (j : Fin 4) : ℝ := if j = 1 then i.gain else 1

def pilot (j : Fin 4) := (i.stamp j : ℂ) • swatches i.k i.l j

def strike : Bool → (SymIx → ℂ)
  | false => (i.gain : ℂ) • golden i.k i.l
  | true => 0

end Input

structure Rich [Scale] (i : Hy Input) : Prop extends Valid i where
  taxRead : ReadCost (0.4 * ι) i.m

lemma Input.sum_fee [UIdx] (i : Input) : ∑ j, i.fee j = i.tax := by simp [Input.fee]

lemma Input.head_eq [UIdx] (i : Input) (j : Fin 4) (d : SymIx) :
    paintHead i.k i.l (if i.l.2.isSome then dye i.k i.l i.m else 1) j d = i.pilot j d := by
  simp only [paintHead, Input.pilot, swatches, Pi.smul_apply, smul_eq_mul, Input.stamp]
  by_cases h : j = 1
  · subst j
    cases e : i.l.2 <;> simp [Input.gain, e, dye]
    ring
  · simp [h]

lemma Input.run_pilot [UIdx] (i : Input) (t : Tags) :
    Quad.kick (ticket (cal.label i.c)) i.gate (fun j => t j 0 • i.pilot j)
      = bead t • (i.gain : ℂ) • plain i.k i.l := by
  rw [Quad.kick_smul]
  unfold Input.pilot Input.c
  rw [Quad.kick_smul, write_label]
  have e : ∏ j, (i.stamp j : ℂ) = (i.gain : ℂ) := by simp [Input.stamp, apply_ite Complex.ofReal]
  rw [e]
  rfl

variable [Schedule] [AnnualOK] [Quad.KernelOK] [Spec.PilotOK] [Spec.ShapesOK] [InkOK] [ListenAPI]

variable [Scale] {i : Hy Input}

namespace Valid
variable (v : Valid i)
include v

lemma live : Trial.Live (actual (cal.labelStack i.k)) :=
  AnnualOK.live (AliveStack.plate v.job.year)

lemma swatch (j : Fin 4) : Cost 0 (swatches i.k i.l j) := by
  apply Cost.sunPi
  intro d
  have p : Cost 0 (Spec.tagVec i.c ⟨i.gate, j⟩ d) :=
    Cost.of_one ((Spec.PilotOK.tag_bound v.job.write (t := ⟨i.gate,j⟩)
      (filter_all _ => circuit.mem_terms.mpr (¡v.job.gate_mem)) _).mono level_le_sub)
  by_cases h : j = 0
  · simp only [swatches, ite_eq_left h]
    exact (Cost.of_one ((InkOK.norm v.job).1.mono level_le_sub)).mul_left p
  by_cases g : j = 1
  · simp only [swatches, ite_eq_right h, ite_eq_left g]
    refine Cost.mul_left ?_ p
    by_cases e : Ev (i.l.2 = none)
    · exact (Cost.const _).of_eq (e.mono fun e => ite_eq_left e)
    · have c := Cost.std (Spec.ShapesOK.std_ratio.mono (by decide))
      exact ((Cost.const _).mul_left c).of_eq ((ev_not.mpr e).mono fun e => ite_eq_right e)
  · simp only [swatches, ite_eq_right h, ite_eq_right g]
    exact p.conj

lemma plain : Cost 0 (plain i.k i.l) := by
  have g := Quad.KernelOK.cost (d := fun _ => 0) v.live v.job.gate_mem
    (fun j => (v.swatch j).bound)
  simp only [Finset.sum_const_zero] at g
  exact g

lemma golden : Cost 0 (golden i.k i.l) :=
  (Cost.mul_left v.stage.r v.stage.Dinv).smul_left v.plain

end Valid

namespace Rich
variable (v : Rich i)

omit v in
lemma fee_std (i : Hy Input) : Std YY i.fee := by
  unfold Input.fee
  have t : Std YY i.tax := by
    by_cases e : Ev (i.l.2 = none)
    · exact (Std.const _).congr (e.mono fun e => (ite_eq_left e).symm)
    · have g : Std YY (1.4 * ι) := by upar
      exact g.congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)
  exact t.map (fun r j => if j = 1 then r else 0)

include v

lemma gain : Cost i.tax i.gain := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  by_cases e : Ev (i.l.2 = none)
  · refine ((Cost.const _).of_eq (e.mono fun e => ite_eq_left e)).mono ?_
    exact e.mono fun e => le_of_eq (ite_eq_left e)
  · have e := ev_not.mpr e
    have l := Cost.of_real (ListenAPI.listen_cost v.job e v.taxRead)
    have g := ((v.hCost.rpow (b := ι) (by upar)).cost.mul l).mono
      (show Ev (i.tax ≤ _) from ?_)
    · exact g.of_eq (e.mono fun e => ite_eq_right e)
    · exact e.mono fun e => by simp only [Input.tax, ite_eq_right e]; exact le_of_eq (by ring)

lemma pilot (j : Fin 4) : Cost (i.fee j) (i.pilot j) := by
  have h : Cost (i.fee j) (i.stamp j) := by
    by_cases e : j = 1
    · simp only [Input.fee, Input.stamp, ite_eq_left e]; exact v.gain
    · simp only [Input.fee, Input.stamp, ite_eq_right e]; exact .const _
  exact h.ofReal.smul_right (v.swatch j)

lemma strike (b : Bool) : Cost i.tax (i.strike b) := by
  cases b
  · exact v.gain.ofReal.smul_right v.golden
  · exact .zero

variable {x : Hy (Quad.Vars → ℝ)} {t : Hy Tags}

lemma leaf (ht : Quad.UnitTags t) (j : Fin 4) : Cost (i.fee j) (t j 0 • i.pilot j) :=
  (Cost.of_one (ht j 0 (.const _))).smul_left (v.pilot j)

omit v in
private lemma allowance (j : Fin 4) :
    Ev (i.fee j + ρ ≤ (if i.l.2.isSome ∧ j = 1 then 1.5 else 0.1) * ι) := by
  have g : Ev (1.4*ι + ρ ≤ 1.5*ι ∧ 0+ρ ≤ 0.1*ι) := by
    exact Ev.and (by upar) (by upar)
  refine g.mono fun ⟨a,b⟩ => ?_
  unfold Input.fee Input.tax
  cases i.l.2 <;> by_cases e : j = 1 <;> simp [e]
    <;> first | exact a | simpa using b

lemma coat_gap (hx : Cost 0 x) (ht : Quad.UnitTags t) (j : Fin 4) :
    Cost (i.fee j + ρ) ((i.coat j).eval x t - t j 0 • i.pilot j) := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  refine Cost.sunPi fun d => ?_
  have g := (BrushesOK.approx v.job v.taxRead j d).2 hx.bound_one ht
  simp only [Pi.sub_apply, Input.head_eq] at g
  exact ((Cost.of_bound g).mono (allowance j)).congr
    (.of_forall (congrArg (_ - ·) (mul_comm _ _)))

lemma coat_eval (hx : Cost 0 x) (ht : Quad.UnitTags t) (j : Fin 4) :
    Cost (i.fee j) ((i.coat j).eval x t) := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  exact (v.leaf ht j).of_diff ((v.coat_gap hx ht j).mono
    ((show Ev (0 ≤ ρ) by upar).mono fun e => le_add_of_nonneg_right e))

lemma coat_rich (j : Fin 4) : Quad.Cell.Quality {j} (i.fee j) (i.coat j) :=
  fun d => ⟨(v.coat j d).1, fun hx ht => (v.coat_eval (Cost.of_one hx) ht j).sunAp d⟩

lemma cell_rich : Quad.Cell.Quality Finset.univ i.tax i.cell := by
  simpa only [Input.sum_fee] using!
    (Quad.DriverOK.result (run v.job)).quality v.read (fee_std i) v.coat_rich

lemma cell_gap (hx : Cost 0 x) (ht : Quad.UnitTags t) :
    Cost (i.tax + ρ)
      (i.cell.eval x t - bead t • (i.gain : ℂ) • plain i.k i.l) := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  have g := (Quad.DriverOK.result (run v.job)).leading v.read (fee_std i) v.coat_rich
    x t hx.bound_one ht
  simp only [Input.sum_fee] at g
  refine ((Cost.of_bound g).mono ?_).tri ?_
  · exact (show Ev (ρ ≤ 100 * ι) by upar).mono fun e => add_le_add le_rfl e
  · simp only [← Input.run_pilot]
    have live : Trial.Live (actual (cal.label i.c)) := by
      simp only [Input.c, write_label]; exact v.live
    simpa only [Input.sum_fee] using!
      Cost.of_bound (Quad.KernelOK.diff live v.job.gate_mem
        (v.coat_eval hx ht) (v.leaf ht) (v.coat_gap hx ht))

lemma force : VG v.test i.tax i.force := by
  apply VG.of_each; intro d
  have g : Good v.test Finset.univ i.tax (i.cell d) :=
    Good.up (le := show Quad.driverLvl ≤ 1243 by decide)
      ((v.cell_rich d).good v.ok (by decide))
  exact g.comp v.stage.returning.ap

lemma force_gap :
    VG v.test (i.tax + ρ)
      (i.force - glyph ((i.gain : ℂ) • plain i.k i.l)) := by
  let z : Hy (SymIx → ℂ) := (i.gain : ℂ) • plain i.k i.l
  have hz : Cost i.tax z := v.gain.ofReal.smul_right v.plain
  refine VG.of_each fun d => ?_
  have qual : Quality Quad.driverLvl Finset.univ (i.tax + ρ)
      (fun x t => i.cell d x t - bead t * z d) := by
    have g := (v.cell_rich d).good v.ok (by decide)
    refine ⟨(g.sub ((quality_bead (hz.sunAp d) _).good _ _)).quality.1, fun hx ht => ?_⟩
    exact (v.cell_gap (Cost.of_one hx) ht).sunAp d
  have g : Good v.test Finset.univ (i.tax + ρ)
      (fun x t => i.cell d x t - bead t * z d) :=
    Good.up (le := show Quad.driverLvl ≤ 1243 by decide) (qual.good v.ok (by decide))
  exact g.comp v.stage.returning.ap

theorem kick_gap (b : Bool) :
    VG v.test (i.tax + ρ) (i.kick b - glyph (i.strike b)) := by
  obtain ⟨g₁, g₂⟩ := v.stage.budget.leading v.force v.force_gap v.stage.r
    v.stage.leader v.stage.fuel
  cases b
  · refine g₁.cong (.of_forall ?_)
    intro _ _
    change i.kick false - _ = i.kick false - _
    apply congrArg
    funext x t
    change ((i.r : ℂ) * i.frame.D⁻¹) • bead t • (i.gain : ℂ) • plain i.k i.l =
      bead t • (i.gain : ℂ) • ((i.r : ℂ) * i.frame.D⁻¹) • plain i.k i.l
    rw [smul_comm _ (bead t), smul_comm _ (i.gain : ℂ)]
  · refine g₂.cong (.of_forall ?_)
    intro _ _
    funext x t
    exact (show i.kick true x t = i.kick true x t - bead t • 0 by simp)

end Rich

end Write.Sun

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
