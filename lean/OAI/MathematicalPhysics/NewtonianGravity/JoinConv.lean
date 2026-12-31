module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Join
public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.CConv.Partial

import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

@[expose] public section
noncomputable section

/-!
## Convergence and crossed maps

Neighborhood convergence for families with parameters: preservation for center block
and transmission, with loss of one order. Also frame pushforward.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Two
open scoped ContDiff FastNormed Pair PortCache FrameCache

variable {P E ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k k' : ℕ∞ω} {l : Filter ι}

section
variable {d : ℕ} {F : ι → P → Cross d} {f : P → Cross d} {z : P × Port d}

theorem CConv.crossBlock
    (h : CConv k l z (fun i x => F i x.1 x.2) (fun x => f x.1 x.2)) (hk : k' + 1 ≤ k) :
    CConv k' l z (fun i x => (F i x.1).block x.2) (fun x => (f x.1).block x.2) :=
  ((h.fderiv_right hk).clm (Cross.pickBlock d) :)

theorem CConv.crossTransit
    (h : CConv k l z (fun i x => F i x.1 x.2) (fun x => f x.1 x.2)) (hk : k' + 1 ≤ k) :
    CConv k' l z (fun i x => (F i x.1).transit x.2) (fun x => (f x.1).transit x.2) :=
  ((h.fderiv_right hk).clm (Cross.pickTransit d) :)

end

variable [FiniteDimensional ℝ E] {F : ι → P → Cross 3} {f : P → Cross 3}
  {p : ι → E → P} {p' : E → P}
  {q : ι → E → Frm} {q' : E → Frm}
  {b : ι → E → Pair} {b' : E → Pair} {x : E}

theorem CConv.crossPush
    (h : CConv k l (p' x, (q' x).pt (b' x))
      (fun i z => F i z.1 z.2) (fun z => f z.1 z.2))
    (hp : CConv k' l x p p') (hq : CConv k' l x q q') (hb : CConv k' l x b b')
    (hk : k' + 1 ≤ k) :
    CConv k' l x
      (fun i y => (F i (p i y)).push (q i y) (b i y))
      (fun y => (f (p' y)).push (q' y) (b' y)) := by
  have arg := hp.prodMk ((hq.fst.prodMk (cConv_zero (F := Pair))).prodMk hb)
  have hval := (arg.post (h.of_le (le_self_add.trans hk))).fst.fst
  have hblock := (arg.post (h.crossBlock hk)).clm FrmLin.restrict
  exact (hval.prodMk ((hblock.clm (ContinuousLinearMap.mul ℝ FrmLin)).clm_apply hq.snd) :)

end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Solving the wind equation with convergence

The dial may itself be among the parameters. We use the root near binding zero.

* `solveNear`: implicit solution at dial zero, with smoothness.
* `solveConv`: as above, with convergence of smooth families.

See below for the analogous join theorems.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

open Filter
open Function (uncurry)
open scoped ContDiff FastNormed Topology

section
variable (p η : Pair) (g : ℝ → ℝ)

/-- Canonical binding using the root near zero; valid near dial zero. -/
def solve : ℝ := rootNear (residual p η g) 0

def ratio : ℝ := atten p η g (solve p η g)

theorem solve_const (h : η.2 = 0) : solve p η g = wb p η 0 := by
  have he (y) : residual p η g y = 0 ↔ y = wb p η 0 := by
    rw [residual, wb_const h _ (g y), sub_eq_zero]
  unfold solve rootNear
  split
  next h => exact (he _).mp h.choose_spec.1
  next h =>
    exfalso
    refine h ⟨_, (he _).mpr rfl, fun z hz => ?_⟩
    rw [(he _).mp hz, two_mul]
    exact le_add_of_nonneg_right dist_nonneg

@[simp] theorem solve_zero : solve p 0 g = 0 :=
  (solve_const p 0 g rfl).trans (wb_zero ..)

@[simp] theorem ratio_zero : ratio p 0 g = slope p 0 0 := atten_zero ..

end

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local implicit solution conclusions. -/
structure SolveNear (k : ℕ∞ω) (x : E) (p η : E → Pair) (g : E → ℝ → ℝ) : Prop where
  center : solve (p x) (η x) (g x) = 0
  smooth : CAt k (fun y => solve (p y) (η y) (g y)) x
  root : ∀ᶠ y in 𝓝 x, Root (p y) (η y) (g y) (solve (p y) (η y) (g y))
  unique : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), z.2 = wb (p z.1) (η z.1) (g z.1 z.2) →
    z.2 = solve (p z.1) (η z.1) (g z.1)
  ratio : ∀ {j}, j + 1 ≤ k → CAt j (fun y => ratio (p y) (η y) (g y)) x

/-- Local implicit solution with convergence. -/
structure SolveConv (k : ℕ∞ω) (l : Filter ι) (x : E)
    (p' η' : ι → E → Pair) (g' : ι → E → ℝ → ℝ)
    (p η : E → Pair) (g : E → ℝ → ℝ) : Prop where
  limit : SolveNear k x p η g
  conv : CConv k l x
    (fun i y => solve (p' i y) (η' i y) (g' i y))
    (fun y => solve (p y) (η y) (g y))
  root : ∀ᶠ z in l ×ˢ 𝓝 x,
    Root (p' z.1 z.2) (η' z.1 z.2) (g' z.1 z.2) (solve (p' z.1 z.2) (η' z.1 z.2) (g' z.1 z.2))
  unique : ∀ᶠ z in l ×ˢ 𝓝 (x, (0 : ℝ)),
    z.2.2 = wb (p' z.1 z.2.1) (η' z.1 z.2.1) (g' z.1 z.2.1 z.2.2) →
    z.2.2 = solve (p' z.1 z.2.1) (η' z.1 z.2.1) (g' z.1 z.2.1)
  ratio : ∀ {j}, j + 1 ≤ k → CConv j l x
    (fun i y => ratio (p' i y) (η' i y) (g' i y))
    (fun y => ratio (p y) (η y) (g y))

variable [FiniteDimensional ℝ E] {k : ℕ∞ω} {l : Filter ι} {x : E}
  {p' η' : ι → E → Pair} {g' : ι → E → ℝ → ℝ}
  {p η : E → Pair} {g : E → ℝ → ℝ}

section
private theorem safe_near {p η : Pair} {δ : ℝ} (h : Safe p η δ) :
    ∀ᶠ z in 𝓝 ((p, η), δ), Safe z.1.1 z.1.2 z.2 :=
  have i := continuousAt_id (x := ((p, η), δ))
  h.eventually i.fst.fst i.fst.snd i.snd

private theorem wb_fixed {p η : Pair} {δ : ℝ} (h : Safe p η δ) :
    CConv k l ((p, η), δ)
      (fun _ z => wb z.1.1 z.1.2 z.2) (fun z => wb z.1.1 z.1.2 z.2) :=
  cConv_fixed <| (safe_near h).mono fun _ h =>
    contDiffAt_wb contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd h

variable {δ : E → ℝ} {δ' : ι → E → ℝ}
  (hp : CConv k l x p' p) (hη : CConv k l x η' η) (hδ : CConv k l x δ' δ)
  (hs : Safe (p x) (η x) (δ x))
include hp hη hδ hs

theorem cConv_wb : CConv k l x
    (fun i y => wb (p' i y) (η' i y) (δ' i y))
    (fun y => wb (p y) (η y) (δ y)) :=
  ((hp.prodMk hη).prodMk hδ).post (wb_fixed hs)

theorem cConv_deriv_wb : CConv k l x
    (fun i y => deriv (wb (p' i y) (η' i y)) (δ' i y))
    (fun y => deriv (wb (p y) (η y)) (δ y)) :=
  ((hp.prodMk hη).prodMk hδ).post ((wb_fixed hs).deriv_right le_rfl)

theorem cConv_slope : CConv k l x
    (fun i y => slope (p' i y) (η' i y).1 ((η' i y).2 * δ' i y))
    (fun y => slope (p y) (η y).1 ((η y).2 * δ y)) :=
  ((hp.prodMk hη).prodMk hδ).comp_left
    (q := fun z : (Pair × Pair) × ℝ => slope z.1.1 z.1.2.1 (z.1.2.2 * z.2))
    ((safe_near hs).mono fun z h =>
      have i := contDiffAt_id (𝕜 := ℝ) (n := k) (x := z)
      contDiffAt_slope i.fst.fst i.fst.snd.fst (i.fst.snd.snd.mul i.snd) h)

end

theorem solveConv (hk : 1 ≤ k)
    (hp : CConv k l x p' p) (hη : CConv k l x η' η)
    (hg : CConv k l (x, 0) (fun i => uncurry (g' i)) (uncurry g))
    (hpos : Pos (p x)) (hz : η x = 0) :
    SolveConv k l x p' η' g' p η g := by
  have hs : Safe (p x) (η x) (g x 0) := hz.symm ▸ hpos.safe_zero _
  -- Residual and solution.
  let f : E × ℝ → ℝ := fun z => residual (p z.1) (η z.1) (g z.1) z.2
  let f' : ι → E × ℝ → ℝ := fun i z => residual (p' i z.1) (η' i z.1) (g' i z.1) z.2
  let b : E → ℝ := fun y => solve (p y) (η y) (g y)
  let b' : ι → E → ℝ := fun i y => solve (p' i y) (η' i y) (g' i y)
  have hb : ImplicitConv k l x 0 f' f b' b := by
    have i := cConv_id (k := k) (l := l) (x := (x, (0 : ℝ)))
    have hf : CConv k l (x, 0) f' f :=
      i.snd.sub (cConv_wb (i.fst.post hp) (i.fst.post hη) hg hs)
    have he (t : ℝ) : f (x, t) = t := by simp only [f, residual, hz, wb_zero, sub_zero]
    refine hf.implicit hk (he 0) ?_
    rw [funext he, fderiv_fun_id]
    exact ⟨.refl .., rfl⟩
  -- Evaluate gap and Jacobian at the solution.
  rw [← hb.center] at hg hs
  have hδ := (cConv_id.prodMk hb.conv).post hg
  let J := fun y => jac (p y) (η y) (g y) (b y)
  let J' := fun i y => jac (p' i y) (η' i y) (g' i y) (b' i y)
  have hJ {j} (hj : j + 1 ≤ k) : CConv j l x J' J := by
    have hj' : j ≤ k := le_self_add.trans hj
    have dw := (cConv_deriv_wb hp hη hδ hs).of_le hj'
    exact (cConv_const tendsto_const_nhds).sub (dw.mul (hg.deriv_param (hb.conv.of_le hj') hj))
  have hposJ : 0 < J x := by simp only [J, hz, jac_zero, zero_lt_one]
  have hratio {j} (hj : j + 1 ≤ k) :
      CConv j l x (fun i y => ratio (p' i y) (η' i y) (g' i y))
        (fun y => ratio (p y) (η y) (g y)) :=
    ((cConv_slope hp hη hδ hs).of_le (le_self_add.trans hj)).div (hJ hj) hposJ.ne'
  have hJ₀ := hJ (j := 0) (by rwa [zero_add])
  -- All together.
  refine ⟨?_, hb.conv, ?_, hb.unique.mono (fun _ h e => h (sub_eq_zero.mpr e)), hratio⟩
  · refine ⟨hb.center, hb.conv.eventually.mono (fun _ h => h.contDiffAt), ?_,
      hb.unique_limit.mono (fun _ h e => h (sub_eq_zero.mpr e)),
      fun hj => (hratio hj).eventually.mono fun _ h => h.contDiffAt⟩
    filter_upwards [hb.limit, hs.eventually hp.contDiffAt.continuousAt hη.contDiffAt.continuousAt
      hδ.contDiffAt.continuousAt, hJ₀.contDiffAt.continuousAt.eventually (lt_mem_nhds hposJ)]
      with _ he hsafe hj
    exact ⟨⟨sub_eq_zero.mp he, hsafe⟩, hj⟩
  · filter_upwards [hb.solves, hs.eventually hp.tendsto hη.tendsto hδ.tendsto,
      hJ₀.tendsto.eventually (lt_mem_nhds hposJ)] with _ he hsafe hj
    exact ⟨⟨sub_eq_zero.mp he, hsafe⟩, hj⟩

theorem solveNear (hk : 1 ≤ k)
    (hp : CAt k p x) (hη : CAt k η x) (hg : CAt k (uncurry g) (x, 0))
    (hpos : Pos (p x)) (hz : η x = 0) :
    SolveNear k x p η g :=
  (solveConv (l := (⊥ : Filter Unit)) (g' := fun _ => g) hk
    (cConv_fixed hp) (cConv_fixed hη) (cConv_fixed hg) hpos hz).limit

end OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

/-!
## Smooth convergence through joins

* `F.link G p η`: canonical choice of internal binding `B` for the join, using
  the root near zero; `F.join G p η`: the joined passage `F.via G B`.
* `joinNear`: near zero dial, links are regular (solving the matching equation,
  Jacobian positive); the formulas are smooth (include the dial among the
  parameters to get joint smoothness). Special case `joinNear_const`: the dial
  is the only varying parameter.
* `joinConv`: the same with convergence.

The final section gives physical realization theorems.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Cross

open Wind Filter
open Function (uncurry)
open scoped ContDiff Topology FastNormed Pair PortCache

variable {d : ℕ}

/-! ### Canonical joins -/

section
variable (F G : Cross d) (p η : Pair)

/-- Internal binding. -/
def link (z : Port d) : ℝ := solve p η (F.gap G z)

/-- Input to the first passage. -/
def linkL (z : Port d) : Port d := left z (F.link G p η z)

/-- Input to the second passage. -/
def linkR (z : Port d) : Port d := F.right z (F.link G p η z)

/-- Join at the canonical binding. -/
def join : Cross d := F.via G (F.link G p η)

/-- Attenuation ratio, with explicit singular factors removed. -/
def ratio (z : Port d) : ℝ := F.atten G p η z (F.link G p η z)

/-- Differentiable binding germ that solves the matching equation, with positive
Jacobian denominator. -/
structure RegularAt (z : Port d) : Prop extends F.LinkedAt G p η (F.link G p η) z where
  pos : 0 < F.jac G p η z (F.link G p η z)

theorem link_const (h : η.2 = 0) (z : Port d) :
    F.link G p η z = wb p η 0 :=
  solve_const p η _ h

theorem join_const (h : η.2 = 0) :
    F.join G p η = F.dial G (wb p η 0) :=
  congrArg (F.via G) (funext (F.link_const G p η h))

@[simp] theorem link_zero (z : Port d) : F.link G p 0 z = 0 := solve_zero ..

@[simp] theorem linkL_zero (z : Port d) : F.linkL G p 0 z = left z 0 := by
  rw [linkL, link_zero]

@[simp] theorem linkR_zero (z : Port d) : F.linkR G p 0 z = F.right z 0 := by
  rw [linkR, link_zero]

@[simp] theorem join_zero : F.join G p 0 = F.dial G 0 := by
  rw [F.join_const G p 0 rfl, wb_zero]

@[simp] theorem ratio_zero (z : Port d) : F.ratio G p 0 z = slope p 0 0 :=
  Wind.ratio_zero ..

end

namespace RegularAt

variable {F G : Cross d} {p η : Pair} {z : Port d} (h : F.RegularAt G p η z)
include h

theorem ratio_pos : 0 < F.ratio G p η z := h.atten_pos h.pos

theorem transit (hf : DifferentiableAt ℝ F (F.linkL G p η z))
    (hg : DifferentiableAt ℝ G (F.linkR G p η z)) :
    (F.join G p η).transit z =
      (η.1 * η.2 * F.ratio G p η z) *
        (F.transit (F.linkL G p η z) * G.transit (F.linkR G p η z)) :=
  h.toLinkedAt.transit hf hg h.pos

theorem sympAt {α : ℝ} (hf : F.SympAt α (F.linkL G p η z))
    (hg : G.SympAt α (F.linkR G p η z)) :
    (F.join G p η).SympAt α z :=
  h.toLinkedAt.sympAt hf hg

end RegularAt

/-! ### Families -/

variable {P Q ι : Type*}

section
variable (F G : P → Cross d) (p η : P → Pair)

/-- Family of joins. -/
def joinFam (u : P) : Cross d := (F u).join (G u) (p u) (η u)

/-- Link, as a function of parameters and port. -/
def linkFam (x : P × Port d) : ℝ := (F x.1).link (G x.1) (p x.1) (η x.1) x.2

/-- First input to the join, including parameters. -/
def linkLFam (x : P × Port d) : P × Port d := toLeft x (linkFam F G p η x)

/-- Second input to the join, including parameters. -/
def linkRFam (x : P × Port d) : P × Port d := toRight F x (linkFam F G p η x)

/-- Ratio factor. -/
def ratioFam (x : P × Port d) : ℝ := (F x.1).ratio (G x.1) (p x.1) (η x.1) x.2

end

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Local join conclusions in a neighborhood. -/
structure JoinNear (k : ℕ∞ω) (x : P × Port d)
    (F G : P → Cross d) (p η : P → Pair) : Prop where
  center : linkFam F G p η x = 0
  regular : ∀ᶠ y in 𝓝 x, (F y.1).RegularAt (G y.1) (p y.1) (η y.1) y.2
  unique : ∀ᶠ z in 𝓝 (x, (0 : ℝ)),
    z.2 = wb (p z.1.1) (η z.1.1) ((F z.1.1).gap (G z.1.1) z.1.2 z.2) →
    z.2 = linkFam F G p η z.1
  link : CAt k (linkFam F G p η) x
  left : CAt k (linkLFam F G p η) x
  right : CAt k (linkRFam F G p η) x
  join : CAt k (uncurry (joinFam F G p η)) x
  ratio : ∀ {j}, j + 1 ≤ k → CAt j (ratioFam F G p η) x

/-- Local join conclusions with convergence. -/
structure JoinConv (k : ℕ∞ω) (l : Filter ι) (x : P × Port d)
    (F' G' : ι → P → Cross d) (p' η' : ι → P → Pair)
    (F G : P → Cross d) (p η : P → Pair) : Prop where
  limit : JoinNear k x F G p η
  regular : ∀ᶠ z in l ×ˢ 𝓝 x,
    (F' z.1 z.2.1).RegularAt (G' z.1 z.2.1) (p' z.1 z.2.1) (η' z.1 z.2.1) z.2.2
  unique : ∀ᶠ z in l ×ˢ 𝓝 (x, (0 : ℝ)), let i := z.1; let y := z.2.1
    z.2.2 = wb (p' i y.1) (η' i y.1) ((F' i y.1).gap (G' i y.1) y.2 z.2.2) →
    z.2.2 = linkFam (F' i) (G' i) (p' i) (η' i) y
  link : CConv k l x (fun i => linkFam (F' i) (G' i) (p' i) (η' i)) (linkFam F G p η)
  left : CConv k l x (fun i => linkLFam (F' i) (G' i) (p' i) (η' i)) (linkLFam F G p η)
  right : CConv k l x (fun i => linkRFam (F' i) (G' i) (p' i) (η' i)) (linkRFam F G p η)
  join : CConv k l x
    (fun i => uncurry (joinFam (F' i) (G' i) (p' i) (η' i)))
    (uncurry (joinFam F G p η))
  ratio : ∀ {j}, j + 1 ≤ k → CConv j l x
    (fun i => ratioFam (F' i) (G' i) (p' i) (η' i)) (ratioFam F G p η)

variable {k : ℕ∞ω} {l : Filter ι} {x : P × Port d}
  {F' G' : ι → P → Cross d} {p' η' : ι → P → Pair}
  {F G : P → Cross d} {p η : P → Pair}

private theorem regular_of_root (hk : 1 ≤ k)
    (hb : ContDiffAt ℝ k (linkFam F G p η) x)
    (hr : ∀ᶠ y in 𝓝 x, Root (p y.1) (η y.1) ((F y.1).gap (G y.1) y.2) (linkFam F G p η y)) :
    (F x.1).RegularAt (G x.1) (p x.1) (η x.1) x.2 := by
  have hi : ContDiffAt ℝ k (fun z => (x.1, z)) x.2 := contDiffAt_const.prodMk contDiffAt_id
  have hd := (hb.comp x.2 hi).differentiableAt (one_pos.trans_le hk).ne'
  exact ⟨⟨hd, (hi.continuousAt.eventually hr).mono fun _ h => h.joins⟩, hr.self_of_nhds.pos⟩

private theorem around {X : Type*} [TopologicalSpace X] {x : X} {r : ι × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, r z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, r (z.1, y) := by
  obtain ⟨s, hs, t, ht, h⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨s, hs, _, ht.eventually_nhds,
    fun {_} hi {_} ht => ht.mono fun _ hy => h hi hy⟩

section
variable [FiniteDimensional ℝ P]

theorem joinConv (hk : 1 ≤ k)
    (hf : CConv k l (toLeft x 0) (fun i => uncurry (F' i)) (uncurry F))
    (hg : CConv k l (toRight F x 0) (fun i => uncurry (G' i)) (uncurry G))
    (hp : CConv k l x.1 p' p)
    (hη : CConv k l x.1 η' η)
    (hpos : Pos (p x.1)) (hz : η x.1 = 0) :
    JoinConv k l x F' G' p' η' F G p η := by
  -- With the binding free.
  have i := cConv_id (l := l) (k := k) (x := (x, (0 : ℝ)))
  have P₀ := i.fst.fst
  have z := i.fst.snd
  have b := i.snd
  have left := P₀.prodMk (z.fst.prodMk (z.snd.fst.prodMk b))
  have v := left.post hf
  have right := P₀.prodMk (v.fst.prodMk (b.prodMk z.snd.snd))
  have w := right.post hg
  have output := w.fst.prodMk (v.snd.fst.prodMk w.snd.snd)
  -- Wind equation with gap from above.
  have c := (cConv_id (l := l) (k := k) (x := x)).fst
  have s := solveConv (x := x) (g' := fun j y => (F' j y.1).gap (G' j y.1) y.2)
    (g := fun y => (F y.1).gap (G y.1) y.2)
    hk (c.post hp) (c.post hη) (w.snd.fst.sub v.snd.snd) hpos hz
  -- Specialize to the binding solution.
  rw [← s.limit.center] at left right output
  have graph := cConv_id.prodMk s.conv
  have cl := graph.post left
  have cr := graph.post right
  have co := graph.post output
  refine ⟨?_, ?_, s.unique, s.conv, cl, cr, co, s.ratio⟩
  · refine ⟨s.limit.center, ?_, s.limit.unique, s.limit.smooth,
      cl.eventually.mono (fun _ h => h.contDiffAt),
      cr.eventually.mono (fun _ h => h.contDiffAt),
      co.eventually.mono (fun _ h => h.contDiffAt), s.limit.ratio⟩
    filter_upwards [s.limit.smooth.ev, s.limit.root.eventually_nhds] with _ hb hr
    exact regular_of_root hk hb hr
  · filter_upwards [s.conv.eventually_contDiffAt, around s.root] with _ hb hr
    exact regular_of_root hk hb hr

theorem joinNear (hk : 1 ≤ k)
    (hf : CAt k (uncurry F) (toLeft x 0))
    (hg : CAt k (uncurry G) (toRight F x 0))
    (hp : CAt k p x.1)
    (hη : CAt k η x.1)
    (hpos : Pos (p x.1)) (hz : η x.1 = 0) :
    JoinNear k x F G p η :=
  (joinConv (l := (⊥ : Filter Unit)) (F' := fun _ => F) (G' := fun _ => G) hk
    (cConv_fixed hf) (cConv_fixed hg) (cConv_fixed hp) (cConv_fixed hη) hpos hz).limit

end

theorem joinNear_const {F G : Cross d} {p : Pair} {z : Port d}
    (hk : 1 ≤ k) (hf : CAt k F (left z 0)) (hg : CAt k G (F.right z 0)) (hp : Pos p) :
    JoinNear k ((0 : Pair), z) (fun _ => F) (fun _ => G) (fun _ => p) id :=
  joinNear hk
    (hf.comp ((0 : Pair), left z 0) cAt_snd)
    (hg.comp ((0 : Pair), F.right z 0) cAt_snd)
    .const .id hp rfl

theorem JoinNear.center_left (h : JoinNear k x F G p η) :
    linkLFam F G p η x = toLeft x 0 := by
  rw [linkLFam, h.center]

theorem JoinNear.center_right (h : JoinNear k x F G p η) :
    linkRFam F G p η x = toRight F x 0 := by
  rw [linkRFam, h.center]

theorem JoinConv.tendsto_left (h : JoinConv k l x F' G' p' η' F G p η) :
    Tendsto (fun z => linkLFam (F' z.1) (G' z.1) (p' z.1) (η' z.1) z.2)
      (l ×ˢ 𝓝 x) (𝓝 (toLeft x 0)) := by
  rw [← h.limit.center_left]
  exact h.left.tendsto

theorem JoinConv.tendsto_right (h : JoinConv k l x F' G' p' η' F G p η) :
    Tendsto (fun z => linkRFam (F' z.1) (G' z.1) (p' z.1) (η' z.1) z.2)
      (l ×ˢ 𝓝 x) (𝓝 (toRight F x 0)) := by
  rw [← h.limit.center_right]
  exact h.right.tendsto

/-! ### Patches of regularity -/

/-- Local condition for a good join; stable under smooth changes of parameters. -/
structure Joinable (k : ℕ∞ω) (F G : P → Cross d) (p η : P → Pair) (x : P × Port d) :
    Prop where
  regular : (F x.1).RegularAt (G x.1) (p x.1) (η x.1) x.2
  smooth : ContDiffAt ℝ k (linkFam F G p η) x

theorem Joinable.comp [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q → P} {y : Q × Port d}
    (h : Joinable k F G p η (f y.1, y.2)) (hf : ContDiffAt ℝ k f y.1) :
    Joinable k (F ∘ f) (G ∘ f) (p ∘ f) (η ∘ f) y := by
  have hc := h.smooth.comp (f := fun y => (f y.1, y.2)) y
    ((hf.comp y contDiffAt_fst).prodMk contDiffAt_snd)
  exact ⟨h.regular, hc⟩

theorem JoinNear.joinable (h : JoinNear k x F G p η) :
    ∀ᶠ y in 𝓝 x, Joinable k F G p η y :=
  (h.regular.and h.link.ev).mono fun _ h => ⟨h.1, h.2⟩

theorem JoinConv.joinable (h : JoinConv k l x F' G' p' η' F G p η) :
    ∀ᶠ z in l ×ˢ 𝓝 x, Joinable k (F' z.1) (G' z.1) (p' z.1) (η' z.1) z.2 :=
  (h.regular.and h.link.eventually_contDiffAt).mono fun _ h => ⟨h.1, h.2⟩

theorem JoinConv.patches {s t : Set (P × Port d)}
    (h : JoinConv k l x F' G' p' η' F G p η)
    (hs : s ∈ 𝓝 (toLeft x 0)) (ht : t ∈ 𝓝 (toRight F x 0)) :
    ∃ u ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ u,
      Joinable k (F' i) (G' i) (p' i) (η' i) y ∧
      linkLFam (F' i) (G' i) (p' i) (η' i) y ∈ s ∧
      linkRFam (F' i) (G' i) (p' i) (η' i) y ∈ t := by
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp (h.joinable.and
    ((h.tendsto_left.eventually (eventually_mem_set.mpr hs)).and
      (h.tendsto_right.eventually (eventually_mem_set.mpr ht))))
  exact ⟨{y | b y}, hb, ha.mono fun _ hi _ hy => hab hi hy⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Cross

/-!
## Genuine canonical joins

Here a regular canonical link with mesh dial gives physical realization.
`Realizes.join` is for explicit control of the domains, e.g., using
`JoinConv.patches`. Simpler germ conclusions:

* `Passes.join_near`: join at a small mesh dial (no parameters).
* `Realizes.join_near`: parameterized version at fixed masses and energy.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Cross

open Wind Filter Triple
open Function (uncurry)
open scoped ContDiff FastNormed Pair PortCache Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ}
    {H K L : Harbor} {α : ℝ}

namespace Realizes

variable {m : P → M} {h j : P → ℝ} {F G : P → Cross d} {p η : P → Pair}

theorem join {l l₁ l₂ : Filter (P × Port d)}
    (hf : Realizes H K m h j α F l₁) (hg : Realizes K L m h j α G l₂)
    (hs : K.IsSeam)
    (hj : ∀ᶠ x in l, Joinable ∞ F G p η x)
    (hp : ∀ᶠ x in l, p x.1 = K.par (m x.1) (h x.1))
    (hm : ∀ᶠ x in l, IsMesh (η x.1))
    (ht : Tendsto (linkLFam F G p η) l l₁)
    (hu : Tendsto (linkRFam F G p η) l l₂) :
    Realizes H L m h j α (joinFam F G p η) l := by
  refine hf.via (B := fun u => (F u).link (G u) (p u) (η u)) hg hs
    (hj.mono fun _ h => h.smooth) ?_ ht hu
  filter_upwards [hj, hp, hm] with _ hj hp hm
  rw [← hp]
  exact hj.regular.self.filled hm

theorem join_nhds {x : P × Port d}
    (hf : Realizes H K m h j α F (𝓝 (linkLFam F G p η x)))
    (hg : Realizes K L m h j α G (𝓝 (linkRFam F G p η x)))
    (hs : K.IsSeam)
    (hj : ∀ᶠ y in 𝓝 x, Joinable ∞ F G p η y)
    (hp : ∀ᶠ y in 𝓝 x, p y.1 = K.par (m y.1) (h y.1))
    (hm : ∀ᶠ y in 𝓝 x, IsMesh (η y.1)) :
    Realizes H L m h j α (joinFam F G p η) (𝓝 x) := by
  have hb : ContDiffAt ℝ ∞ (uncurry (fun u => (F u).link (G u) (p u) (η u))) x :=
    hj.self_of_nhds.smooth
  exact hf.join hg hs hj hp hm (contDiffAt_toLeft hb).continuousAt
    (contDiffAt_toRight hb hf.contDiffAt).continuousAt

theorem join_near [FiniteDimensional ℝ P] {m : M} {h : ℝ} {x : P × Port d}
    (hf : Realizes H K (fun _ => m) (fun _ => h) j α F (𝓝 (toLeft x 0)))
    (hg : Realizes K L (fun _ => m) (fun _ => h) j α G (𝓝 (toRight F x 0)))
    (hs : K.IsSeam) :
    ∀ᶠ z in 𝓝 ((0 : Pair), x), IsMesh z.1 →
      Realizes H L (fun _ => m) (fun _ => h) j α
        (fun u => (F u).join (G u) (K.par m h) z.1) (𝓝 z.2) := by
  have hc := joinConv (k := ∞) (l := 𝓝 (0 : Pair)) (x := x)
    (F' := fun _ => F) (G' := fun _ => G) (F := F) (G := G)
    (by simp)
    (cConv_fixed hf.smooth)
    (cConv_fixed hg.smooth)
    (cConv_const tendsto_const_nhds)
    (cConv_const tendsto_id)
    (hs.pos hf.passes.safe_dst) rfl
  rw [nhds_prod_eq]
  filter_upwards [hc.tendsto_left.eventually hf.eventually,
    hc.tendsto_right.eventually hg.eventually, around hc.joinable] with z f g hj hm
  exact f.join_nhds g hs hj (.of_forall fun _ => rfl) (.of_forall fun _ => hm)

end Realizes

theorem Passes.join_near {m : M} {h j : ℝ} {F G : Cross d} {x : Port d}
    (hf : F.Passes H K m h j α (𝓝 (left x 0)))
    (hg : G.Passes K L m h j α (𝓝 (F.right x 0)))
    (hs : K.IsSeam) :
    ∀ᶠ z in 𝓝 ((0 : Pair), x), IsMesh z.1 →
      (F.join G (K.par m h) z.1).Passes H L m h j α (𝓝 z.2) := by
  have h := Realizes.join_near (x := ((0 : ℝ), x)) (F := fun _ => F) (G := fun _ => G)
    (hf.const continuousAt_snd) (hg.const continuousAt_snd) hs
  have t : ContinuousAt (fun z => (z.1, (0 : ℝ), z.2)) ((0 : Pair), x) :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
  filter_upwards [t.eventually h] with _ hz hm
  exact (hz hm).passes

end OAI.MathematicalPhysics.NewtonianGravity.Two.Cross
