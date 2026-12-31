module

public import OAI.MathematicalPhysics.NewtonianGravity.LegBasic

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UMonad
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit

/-!
# Winding and joining

Here we solve the implicit wind equation, then give the joining construction
for legs.
-/

/-! ## Interface -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
open scoped Gauge Pair

/-! ### Interpolated wind equation -/

section
variable [World]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution to the wind equation. The phase gap (inlet after wind
minus outlet before wind) is `gap (y,b)` when the variable is `y`
and the binding is `b`. -/
structure Knot (g : Gauge (Ul ℝ)) (p : Pair) (x : Ul E)
    (gap : Ul (E × ℝ) → Ul ℝ) (η : Ul E → Ul Pair) (b : Ul E → Ul ℝ) : Prop where
  good : Good g ⊤ b x 1
  small {y} : un (y - x) ≺⟦g⟧ 1 → b y ≺⟦g⟧ 1
  size {y} : un (y - x) ≺⟦g⟧ 1 → b y ≍⟦g⟧ (η y).fst
  eqn {y} : un (y - x) ≺⟦g⟧ 1 →
    b y = std (Wind.wb p) (η y) (gap (pair y (b y)))
  safe {y} : un (y - x) ≺⟦g⟧ 1 →
    std (Wind.Safe p) (η y) (gap (pair y (b y)))
  /-- Phase-locked binding variation with the dial fixed. -/
  variation {y} : un (y - x) ≺⟦g⟧ 1 →
    ∃ c, c ≍⟦g⟧ (η y).fst * (η y).snd ∧
      ∀ v, ud η y v = 0 →
        ud b y v = c * ud (fun z => gap (pair z (b z))) y v
  zero {y} : un (y - x) ≺⟦g⟧ 1 → η y = 0 →
    b y = 0 ∧ ∀ v, ud b y v = (ud η y v).fst * std (Wind.factor p 0 0)

end

namespace Leg

section
variable [World] {P : Type*}

/-! ### Join specification -/

/-- Left argument at binding `b`. -/
@[ultra] def left (x : Ul (P × Dock)) (b : Ul ℝ) : Ul (P × Dock) :=
  pair x.fst (pair x.snd.fst (pair x.snd.snd.fst b))

/-- Right argument given left output `z`. -/
@[ultra] def rightOf (x : Ul (P × Dock)) (b : Ul ℝ) (z : Ul Dock) : Ul (P × Dock) :=
  pair x.fst (pair z.fst (pair b x.snd.snd.snd))

def right (L : Leg P) (x : Ul (P × Dock)) (b : Ul ℝ) : Ul (P × Dock) :=
  rightOf x b (L.f (left x b))

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Result of joining L to R with parameter-dependent winding.
We record what is needed of such joins in calibration, in
particular the multiplicative rule for transmission. -/
structure Joined (T : Setup) (g : Gauge (Ul ℝ)) (x : Ul (P × Dock))
    (spin : Ul P → Ul ℝ) (η : Ul P → Ul Pair) (L R J : Leg P) : Prop where
  valid : J.Valid g x
  law {y} : un (y - x) ≺⟦g⟧ 1 →
    ∃ b,
      un (left y b - left x 0) ≺⟦g⟧ 1 ∧ un (L.right y b - L.right x 0) ≺⟦g⟧ 1 ∧
      J.q y ≍⟦g⟧
        L.q (left y b) * R.q (L.right y b) * ((η y.fst).fst * (η y.fst).snd) ∧
      (UMesh (η y.fst) → L.Wet T (spin y.fst) (left y b) →
        R.Wet T (spin y.fst) (L.right y b) → J.Wet T (spin y.fst) y)
  center {y} : un (y - x) ≺⟦g⟧ 1 → η y.fst = 0 →
    J.center y = R.center (L.right y 0)
  tangent {y} : un (y - x) ≺⟦g⟧ 1 → η y.fst = 0 → ∀ v,
    let db := (ud η y.fst v.fst).fst * std (Wind.factor T.par 0 0)
    ud J.center y v = ud R.center (L.right y 0)
      (rightOf v db (ud L.f (left y 0) (left v db)))
  east {y} : un (y - x) ≺⟦g⟧ 1 → η y.fst = 0 → y.snd.fst.snd = 0 →
    J.east y = R.east (L.right y 0) * L.east (left y 0)
  north {y} : un (y - x) ≺⟦g⟧ 1 → η y.fst = 0 → y.snd.fst.snd = 0 →
    J.north y = R.north (L.right y 0) * L.north (left y 0)

end

end Leg
end OAI.MathematicalPhysics.NewtonianGravity.Two.F

end
end

/-!
## Wind solve

Existence of a `Knot`: given a phase gap rule as a function of binding and
parameters, tie the two ends by solving the implicit equation

`b = η₁ * factor(η₁, η₂ * gap(b))`.

Here both components of the dial `η` are tiny; the gap need only be
bounded in the gauge. The right hand side has tiny derivative with
respect to `b`; we use the implicit function theorem. For later
differential identities we also record the exact variation of `b`
with dial fixed.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul Filter
open scoped Gauge Close Pair Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Pair}

/-! ### Right hand side estimates -/

namespace Tie

lemma variation {η : E → Pair} {Δ : E → ℝ} {x : E} (hη : DifferentiableAt ℝ η x)
    (hd : DifferentiableAt ℝ Δ x) (hs : Wind.Safe p (η x) (Δ x))
    (v : E) (hv : fderiv ℝ η x v = 0) :
    fderiv ℝ (fun y => Wind.wb p (η y) (Δ y)) x v =
      (η x).1 * (η x).2 * Wind.slope p (η x).1 ((η x).2 * Δ x) * fderiv ℝ Δ x v := by
  let f (z : Pair × ℝ) := Wind.wb p z.1 z.2
  have hf : DifferentiableAt ℝ f (η x, Δ x) :=
    have hs' := Wind.contDiffAt_wb (k := 1) contDiffAt_const contDiffAt_id.fst contDiffAt_id.snd hs
    hs'.differentiableAt one_ne_zero
  have h {ξ : E → Pair} (hξ : DifferentiableAt ℝ ξ x) (hk : ξ x = η x)
      (hv : fderiv ℝ ξ x v = 0) :
      fderiv ℝ (fun y => Wind.wb p (ξ y) (Δ y)) x v =
        fderiv ℝ f (η x, Δ x) (0, fderiv ℝ Δ x v) := by
    have hg : DifferentiableAt ℝ f (ξ x, Δ x) := by rwa [hk]
    erw [(hg.hasFDerivAt.comp x (hξ.hasFDerivAt.prodMk hd.hasFDerivAt)).fderiv]
    simp [hv, hk]
  rw [h hη rfl hv, ← h (differentiableAt_const (η x)) rfl (by simp)]
  erw [(hs.wb_hasDerivAt.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  simp [mul_comm]

variable [World] {g : Gauge (Ul ℝ)} {η : Ul E → Ul Pair} {Δ : Ul E → Ul ℝ} {x : Ul E}

@[expose] public def wind (p : Pair) (η : Ul E → Ul Pair) (Δ : Ul E → Ul ℝ) (x : Ul E) :=
  std (Wind.wb p) (η x) (Δ x)

public structure Law (g : Gauge (Ul ℝ)) (p : Pair) (η : Ul E → Ul Pair) (Δ : Ul E → Ul ℝ)
    (x : Ul E) : Prop where
  good : Good g ⊤ (wind p η Δ) x 1
  size : wind p η Δ x ≍⟦g⟧ (η x).fst
  safe : std (Wind.Safe p) (η x) (Δ x)
  tangent : ∃ c, c ≍⟦g⟧ (η x).fst * (η x).snd ∧
    ∀ v, ud η x v = 0 → ud (wind p η Δ) x v = c * ud Δ x v
  zero : η x = 0 → wind p η Δ x = 0 ∧
    ∀ v, ud (wind p η Δ) x v = (ud η x v).fst * std (Wind.factor p 0 0)

public lemma law (hp : Wind.Pos p) (hη : Good g ⊤ η x 1) (ht : un (η x) ≺⟦g⟧ 1)
    (hd : Good g ⊤ Δ x 1) : Law g p η Δ x := by
  let arg (y : Ul E) := pair (η y).fst ((η y).snd * Δ y)
  have ha : Good g ⊤ arg x 1 :=
    hη.fst.pair ((hη.snd.mul hd).mono (by trop))
  have hn : arg x ≈⟦g⟧ std (0 : Pair) := by
    rw [show std (0 : Pair) = 0 by transfer; rfl, sub_zero]
    exact ht.vfst.vpair (by trop [ht.vsnd, hd.val])
  have reg := hp.regular_zero
  let f (z : Pair) := Wind.factor p z.1 z.2
  let s (z : Pair) := Wind.slope p z.1 z.2
  have hf : ContDiffAt ℝ ∞ f 0 := Wind.contDiffAt_factor contDiffAt_const
    contDiffAt_id.fst contDiffAt_id.snd reg
  have hs : ContDiffAt ℝ ∞ s 0 := Wind.contDiffAt_slope contDiffAt_const
    contDiffAt_id.fst contDiffAt_id.snd reg
  have eqn : wind p η Δ = fun y => (η y).fst * std f (arg y) := by
    funext y
    unfold wind arg
    transfer
    rfl
  have safe : std (Wind.Safe p) (η x) (Δ x) := by
    have hh : ∀ᶠ z in 𝓝 (0 : Pair), Wind.Regular p z.1 z.2 :=
      reg.eventually tendsto_const_nhds continuous_fst.continuousAt
        continuous_snd.continuousAt
    have ht := lift_near hn hh
    unfold arg at ht
    transfer [ht]
    exact id
  refine ⟨?_, ?_, safe, ?_, ?_⟩
  · rw [eqn]
    exact (hη.fst.mul (ha.post ((Good.std hf).shift hn) le_top)).mono (by trop)
  · rw [eqn]
    trop [lift_unit hf reg.factor_pos.ne' hn]
  · refine ⟨(η x).fst * (η x).snd * std s (arg x),
      by trop [lift_unit hs reg.slope_pos.ne' hn], ?_⟩
    unfold arg wind
    obtain ⟨_, rfl⟩ := hη.internal
    obtain ⟨_, rfl⟩ := hd.internal
    transfer [hη.ucont.differentiable le_top, hd.ucont.differentiable le_top, safe]
    exact fun hη hd safe v hv => variation hη hd safe v hv
  · unfold wind
    obtain ⟨_, rfl⟩ := hη.internal
    obtain ⟨_, rfl⟩ := hd.internal
    transfer [hη.ucont.differentiable le_top, hd.ucont.differentiable le_top]
    intro hη hd h0
    refine ⟨by rw [h0, Wind.wb_zero], fun v => ?_⟩
    exact (Wind.fderiv_wb_zero (differentiableAt_const p) hη hd hp h0 v).trans (mul_comm ..)

end Tie

/-! ### The implicit solve -/

open Tie

public theorem tie [World] [CompleteSpace E] {g : Gauge (Ul ℝ)} {x : Ul E} {gap η}
    (hg : SmallGauge g) (hp : Wind.Pos p) (hx : un x ≼⟦g⟧ 1)
    (hd : Good g ⊤ gap (pair x 0) 1)
    (hη : Good g ⊤ η x 1) (ht : un (η x) ≺⟦g⟧ 1) :
    ∃ b, Knot g p x gap η b := by
  let z := pair x (0 : Ul ℝ)
  have hi : Good g ⊤ (fun y => y) z 1 := Good.id (hx.vpair (by trop))
  have hj : Good g ⊤ η z.fst 1 := by simpa only [z, fst_pair] using hη
  let η' (y : Ul (E × ℝ)) := η y.fst
  have ht' : un (η' z) ≺⟦g⟧ 1 := by simpa only [η', z, fst_pair] using ht
  have w : Law g p η' gap z := law hp (hi.fst.post hj le_top) ht' hd
  let f (y : Ul (E × ℝ)) := y.snd - wind p η' gap y
  have hf : Good g ⊤ f z 1 := hi.snd.sub w.good
  have htiny : un (f z) ≺⟦g⟧ 1 := by
    unfold f
    rw [show z.snd = 0 from snd_pair ..]
    trop [w.size, ht'.vfst]
  have hl (v : Ul ℝ) (hv : un v ≼⟦g⟧ 1) : un (ud f z (pair 0 v) - v) ≺⟦g⟧ 1 := by
    have ui := hi.ucont.of_le (show 1 ≤ _ from le_top)
    have no : ud η' z (pair 0 v) = 0 := by
      unfold η'
      rw [ud_post ui.fst (hj.ucont.of_le le_top), ud_fst ui, ud_id, fst_pair _ v, ud_zero_input]
    obtain ⟨c, hc, e⟩ := w.tangent
    unfold f
    rw [ud_sub ui.snd (w.good.ucont.of_le le_top), ud_snd ui, ud_id, snd_pair,
      e _ no, sub_sub_cancel_left]
    have hb : un (ud gap z (pair 0 v)) ≼⟦g⟧ 1 := hd.vbound (by trop [hv])
    trop [hb, hc, ht'.vfst, ht'.vsnd]
  obtain ⟨b, i⟩ := hf.implicit_id hg le_top (by trop) htiny hl

  -- Reapply the estimates with the solution plugged in.
  let Δ (y : Ul E) := gap (pair y (b y))
  have hΔ : Good g ⊤ Δ x 1 := ((Good.id hx).pair i.good).post
    (hd.shift (.npair .nrefl (i.near .nrefl))) le_top
  have eqn {y} (hy : y ≈⟦g⟧ x) : b y = wind p η Δ y := by
    simpa only [f, snd_pair, wind, η', Δ, fst_pair, sub_eq_zero] using i.eqn hy
  have at_y {y} (hy : y ≈⟦g⟧ x) : Law g p η Δ y :=
    law hp (hη.shift hy) (by trop [hy.nmap hη, ht]) (hΔ.shift hy)
  have derivative {y} (hy : y ≈⟦g⟧ x) (v) : ud b y v = ud (wind p η Δ) y v :=
    ud_eq_of_monad hg i.good.internal (at_y hy).good.internal
      (fun z hz => eqn (hz.ntrans hy)) v
  refine ⟨b, i.good, ?_, ?_, eqn, fun hy => (at_y hy).safe, ?_, ?_⟩
  · intro y hy
    simpa only [sub_zero] using (i.near hy).nreal
  · intro y hy
    rw [eqn hy]
    exact (at_y hy).size
  · intro y hy
    simp only [derivative hy]
    exact (at_y hy).tangent
  · intro y hy
    simp only [eqn hy, derivative hy]
    exact (at_y hy).zero

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Joining two legs with a wind

`Route` packages the two legs and the solution of the wind
equation, `b`. This determines argument maps `a`, `d` to the two
legs, from which we read the new leg.

* Centers and binding agree across the wind, and `db` is
  proportional (at fixed dial) to the phase-gap variation.
  So area agrees too.
* On-mesh the physical fees add (including the winding time).
* To read the phase transmission look at varying the final
  binding only. Its effect on the gap is right transmission
  plus `O(db)`. This gives `db` comparable to right transmission
  times the wind cost; the joined transmission is `db` times
  left transmission.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg

open Ul
open scoped Gauge Close Pair FastNormed

variable [World] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Phase gap (after wind minus before) as a function on the leg
variables plus the intermediate binding. -/
def gap (L R : Leg P) (z : Ul ((P × Dock) × ℝ)) :=
  (R.src (L.right z.fst z.snd)).snd.snd - (L.dst (left z.fst z.snd)).snd.snd

lemma gap_good {g : Gauge (Ul ℝ)} {x} {L R : Leg P} (hx : un x ≼⟦g⟧ 1)
    (hL : L.Valid g (left x 0)) (hR : R.Valid g (L.right x 0)) :
    Good g ⊤ (L.gap R) (pair x 0) 1 := by
  unfold gap right rightOf left
  ujet! [hR.src_good, hL.dst_good, hL.good]
  · exact hx.vpair (by trop)
  all_goals
    simp only [fst_pair, snd_pair]
    exact .nrefl

structure Route (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  T : Setup
  g : Gauge (Ul ℝ)
  x : Ul (P × Dock)
  L : Leg P
  R : Leg P
  spin : Ul P → Ul ℝ
  η : Ul P → Ul Pair
  b : Ul (P × Dock) → Ul ℝ
  hT : T.Good
  hg : SmallGauge g
  bound : un x ≼⟦g⟧ 1
  hL : L.Valid g (left x 0)
  hR : R.Valid g (L.right x 0)
  hs : Good g ⊤ spin x.fst 1
  hη : Good g ⊤ η x.fst 1
  tiny : un (η x.fst) ≺⟦g⟧ 1
  knot : Knot g T.par x (L.gap R) (fun y => η y.fst) b

lemma Valid.symp_fixed {g} {L : Leg P} {x} (h : L.Valid g x)
    {v w : Ul (P × Dock)} (hv : v.fst = 0) (hw : w.fst = 0) :
    uport (ud L.dst x v) (ud L.dst x w) =
      uport (ud L.src x v) (ud L.src x w) := by
  rw [← pair_fst_snd v, ← pair_fst_snd w, hv, hw]
  exact h.symp_at _ _

namespace Route

variable (s : Route P) {y : Ul (P × Dock)}

/-! ### Arguments of the legs -/

def a (y) := left y (s.b y)

def d (y) := rightOf y (s.b y) (s.L.f (s.a y))

section

variable (hy : y ≈⟦s.g⟧ s.x)
include hy

lemma small : s.b y ≈⟦s.g⟧ 0 := by
  rw [sub_zero]
  exact (s.knot.small hy).vnorm

lemma near_a : s.a y ≈⟦s.g⟧ left s.x 0 :=
  hy.nfst.npair (hy.nsnd.nfst.npair (hy.nsnd.nsnd.nfst.npair (s.small hy)))

lemma near_d : s.d y ≈⟦s.g⟧ s.L.right s.x 0 := by
  have hl := s.hL.good.vcont (s.near_a hy)
  exact hy.nfst.npair (hl.nfst.npair ((s.small hy).npair hy.nsnd.nsnd.nsnd))

lemma valid_L : s.L.Valid s.g (s.a y) := s.hL.shift (s.near_a hy)

lemma valid_R : s.R.Valid s.g (s.d y) := s.hR.shift (s.near_d hy)

omit hy in
lemma planar_a (hp : y.snd.fst.snd = 0) : (s.a y).snd.fst.snd = 0 := by
  simpa only [a, left, snd_pair, fst_pair]

lemma planar_d (hp : y.snd.fst.snd = 0) : (s.d y).snd.fst.snd = 0 := by
  rw [d, rightOf, snd_pair, fst_pair]
  exact s.hL.planar (s.near_a hy) (s.planar_a hp)

lemma good_a : Good s.g ⊤ s.a y 1 := by
  unfold a left
  ujet! [s.knot.good.shift hy]
  exact hy.nbound s.bound

lemma good_d : Good s.g ⊤ s.d y 1 := by
  unfold d rightOf
  ujet! [s.knot.good.shift hy, (s.valid_L hy).good, s.good_a hy]
  exact hy.nbound s.bound

lemma da (v) : ud s.a y v = left v (ud s.b y v) := by
  unfold a left
  udiff [s.knot.good.shift hy]
  rfl

lemma dd (v) :
    ud s.d y v = rightOf v (ud s.b y v) (ud s.L.f (s.a y) (ud s.a y v)) := by
  unfold d rightOf
  udiff [s.knot.good.shift hy, (s.valid_L hy).good, s.good_a hy]
  rfl

end

/-! ### Joined leg -/

def windArg (y : Ul (P × Dock)) :=
  pair (s.spin y.fst) (s.L.dst (s.a y))

def J : Leg P where
  f y := pair (s.R.f (s.d y)).fst (pair (s.L.f (s.a y)).snd.fst (s.R.f (s.d y)).snd.snd)
  fee y := s.L.fee (s.a y) + std (windFee s.T) (s.windArg y) + s.R.fee (s.d y)

lemma source : s.J.src = fun y => s.L.src (s.a y) := by
  funext y
  simp only [src, J, a, left, fst_pair, snd_pair]

lemma target : s.J.dst = fun y => s.R.dst (s.d y) := by
  funext y
  simp only [dst, J, d, rightOf, fst_pair, snd_pair]

section

variable (hy : y ≈⟦s.g⟧ s.x)
include hy

lemma dsrc (v) : ud s.J.src y v = ud s.L.src (s.a y) (ud s.a y v) := by
  rw [source]
  udiff [(s.valid_L hy).src_good, s.good_a hy]
  rfl

lemma ddst (v) : ud s.J.dst y v = ud s.R.dst (s.d y) (ud s.d y v) := by
  rw [target]
  udiff [(s.valid_R hy).dst_good, s.good_d hy]
  rfl

lemma dη (v) : ud (fun z => s.η z.fst) y v = ud s.η y.fst v.fst := by
  udiff [s.hη.shift hy.nfst]
  rfl

/-- Dial fixed: binding variation is proportional to the variation of
the phase gap. -/
lemma variation :
    ∃ c, c ≍⟦s.g⟧ (s.η y.fst).fst * (s.η y.fst).snd ∧
      ∀ v : Ul (P × Dock), v.fst = 0 →
        ud s.b y v = c *
          ((ud s.R.src (s.d y) (ud s.d y v)).snd.snd -
           (ud s.L.dst (s.a y) (ud s.a y v)).snd.snd) := by
  obtain ⟨c, hc, w⟩ := s.knot.variation hy
  refine ⟨c, hc, fun v hv => ?_⟩
  rw [w v (by rw [s.dη hy, hv, ud_zero_input])]
  simp only [gap, fst_pair, snd_pair]
  change c * ud (fun z => (s.R.src (s.d z)).snd.snd - (s.L.dst (s.a z)).snd.snd) y v = _
  udiff [(s.valid_L hy).dst_good, (s.valid_R hy).src_good, s.good_a hy, s.good_d hy]
  rfl

lemma symp (v w : Ul Dock) :
    uport (ud s.J.dst y (pair 0 v)) (ud s.J.dst y (pair 0 w)) =
      uport (ud s.J.src y (pair 0 v)) (ud s.J.src y (pair 0 w)) := by
  have ha (v) : (ud s.a y (pair 0 v)).fst = 0 := by rw [s.da hy, left, fst_pair, fst_pair]
  have hd (v) : (ud s.d y (pair 0 v)).fst = 0 := by rw [s.dd hy, rightOf, fst_pair, fst_pair]
  have l := s.valid_L hy
  have r := s.valid_R hy
  obtain ⟨c, -, h⟩ := s.variation hy
  simp only [s.ddst hy, s.dsrc hy]
  rw [r.symp_fixed (hd v) (hd w), ← l.symp_fixed (ha v) (ha w)]
  symm
  have bind (v) : (ud s.L.dst (s.a y) (ud s.a y v)).snd.fst = ud s.b y v := by
    simp only [l.ud_dst, s.da hy, left, snd_pair, fst_pair]
  have bind' (v) : (ud s.R.src (s.d y) (ud s.d y v)).snd.fst = ud s.b y v := by
    simp only [r.ud_src, s.dd hy, rightOf, snd_pair, fst_pair]
  have center (v) : (ud s.L.dst (s.a y) (ud s.a y v)).fst =
      (ud s.R.src (s.d y) (ud s.d y v)).fst := by
    simp only [l.ud_dst, r.ud_src, s.dd hy, rightOf, fst_pair, snd_pair]
  apply uport_link c (center _) (center _) <;> rw [bind]
  · rw [bind']
  · rw [bind']
  · exact h _ (fst_pair ..)
  · exact h _ (fst_pair ..)

end

lemma windArg_good : Good s.g ⊤ s.windArg s.x 1 := by
  unfold windArg
  ujet! [s.hs, (s.valid_L .nrefl).dst_good, s.good_a .nrefl]
  exact s.bound

lemma valid : s.J.Valid s.g s.x := by
  have l := s.valid_L .nrefl
  have r := s.valid_R .nrefl
  have a := s.good_a .nrefl
  have d := s.good_d .nrefl
  refine ⟨s.bound, ?_, ?_, fun hy => s.symp hy⟩
  · dsimp only [J]
    ujet! [l.good, r.good, a, d]
  · intro y hy hp
    simpa only [J, fst_pair] using s.hR.planar (s.near_d hy) (s.planar_d hy hp)

lemma wet (hy : y ≈⟦s.g⟧ s.x) (hm : UMesh (s.η y.fst))
    (hw : s.L.Wet s.T (s.spin y.fst) (s.a y)) (hw' : s.R.Wet s.T (s.spin y.fst) (s.d y)) :
    s.J.Wet s.T (s.spin y.fst) y := by
  have eqn := s.knot.eqn hy
  have safe := s.knot.safe hy
  simp only [gap, fst_pair, snd_pair] at eqn safe
  have hl : (s.L.dst (s.a y)).snd.fst = s.b y := by
    simp only [dst, a, left, snd_pair, fst_pair]
  have hr : (s.R.src (s.d y)).snd.fst = s.b y := by
    simp only [src, d, rightOf, snd_pair, fst_pair]
  have hc : (s.L.dst (s.a y)).fst = (s.R.src (s.d y)).fst := by
    simp only [dst, src, d, rightOf, snd_pair, fst_pair]
  obtain ⟨join, cont⟩ := hw.wet.link hw'.wet s.hT hm safe hc (hl.trans hr.symm) (hl.trans eqn)
  refine ⟨?_, ?_⟩
  · rw [source, target]
    exact join
  · have cw : Cts _ (s.windArg y) := cont
    exact ((hw.cont.comp (s.good_a hy).cts).add (cw.comp (s.windArg_good.shift hy).cts)).add
      (hw'.cont.comp (s.good_d hy).cts)

/-! ### Transmission -/

def probe (P : Type*) [Zero P] : Ul (P × Dock) := pair 0 (pair 0 (pair 0 1))

lemma read {L : Leg P} {g} (h : L.Valid g y) :
    L.q y = (ud L.src y (probe P)).snd.snd := by
  rw [h.ud_src, snd_pair, snd_pair]
  rfl

lemma cost (hy : y ≈⟦s.g⟧ s.x) :
    s.J.q y ≍⟦s.g⟧
      s.L.q (s.a y) * s.R.q (s.d y) * ((s.η y.fst).fst * (s.η y.fst).snd) := by
  have l := s.valid_L hy
  have r := s.valid_R hy
  let v := probe P
  let δ := ud s.b y v
  let u := ud s.a y v
  let w := ud s.d y v
  let lout := ud s.L.dst (s.a y) u
  let rin := ud s.R.src (s.d y) w
  have da : u = δ • v := by
    rw [show u = left v δ from s.da hy _]
    unfold v probe
    transfer
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero]
  have read_J : s.J.q y = δ * s.L.q (s.a y) := by
    rw [read (s.valid.shift hy), read l, s.dsrc hy]
    change (ud s.L.src (s.a y) u).snd.snd = _
    rw [da, ud_smul_input, usnd_smul, usnd_smul]
    rfl

  -- Left tangent is O(δ), right tangent differs from the probe by O(δ).
  have bv : un v ≼⟦s.g⟧ 1 := by unfold v probe; trop
  have bu : un u ≼⟦s.g⟧ δ := by rw [da]; trop [bv]
  have bl : un lout ≼⟦s.g⟧ δ := by unfold lout; trop [l.dst_good.ud_le le_top u, bu]
  have dd : w = pair 0 (pair lout.fst (pair δ 1)) := by
    rw [show w = rightOf v δ (ud s.L.f (s.a y) u) from s.dd hy _]
    simp only [rightOf, v, probe, lout, l.ud_dst, fst_pair, snd_pair]
  have bw : un (w - v) ≼⟦s.g⟧ δ := by
    rw [dd]
    unfold v probe
    rw [← upair_sub, ← upair_sub, ← upair_sub, sub_zero, sub_zero, sub_zero, sub_self]
    trop [bl.vfst]
  have br : rin.snd.snd - s.R.q (s.d y) ≼⟦s.g⟧ δ := by
    unfold rin
    rw [read r, ← usnd_sub, ← usnd_sub, ← ud_sub_input]
    have h := r.src_good.ud_le le_top (w - v)
    exact h.vsnd.vsnd.nreal.trans (by trop [bw])

  obtain ⟨c, hc, h⟩ := s.variation hy
  have e : δ = c * (rin.snd.snd - lout.snd.snd) := h v (fst_pair ..)
  have tiny : c ≺⟦s.g⟧ 1 := by
    have ht : un (s.η y.fst) ≺⟦s.g⟧ 1 := by trop [hy.nfst.nmap s.hη, s.tiny]
    trop [ht.vfst, ht.vsnd, hc]
  have hb : δ ≍⟦s.g⟧ c * s.R.q (s.d y) := by
    trop [tiny, e, br, bl.vsnd.vsnd.nreal]
  rw [read_J]
  trop [hb, hc]

/-! ### With the dial set to zero -/

lemma image (y) : s.J.center y = s.R.center (s.d y) := by
  simp only [J, center, fst_pair]

lemma push (hy : y ≈⟦s.g⟧ s.x) (v) :
    (ud s.J.f y v).fst = (ud s.R.f (s.d y) (ud s.d y v)).fst := by
  simpa only [(s.valid.shift hy).ud_dst, (s.valid_R hy).ud_dst, fst_pair] using
    congrArg Ul.fst (s.ddst hy v)

section

variable (hy : y ≈⟦s.g⟧ s.x) (hz : s.η y.fst = 0)
include hy hz

lemma a_zero : s.a y = left y 0 := by rw [a, (s.knot.zero hy hz).1]

lemma d_zero : s.d y = s.L.right y 0 := by
  rw [d, s.a_zero hy hz, (s.knot.zero hy hz).1, right]

lemma db_zero (v) :
    ud s.b y v = (ud s.η y.fst v.fst).fst * std (Wind.factor s.T.par 0 0) := by
  rw [(s.knot.zero hy hz).2, s.dη hy]

lemma axes (hp : y.snd.fst.snd = 0) :
    s.J.east y = s.R.east (s.L.right y 0) * s.L.east (left y 0) ∧
    s.J.north y = s.R.north (s.L.right y 0) * s.L.north (left y 0) := by
  have l := s.valid_L hy
  have r := s.valid_R hy
  have j := s.valid.shift hy
  have e (v : Ul Pair) :=
    s.push hy (pair 0 (pair (pair v v) 0))
  simp only [j.ud_axes s.hg hp, s.dd hy, s.da hy, s.db_zero hy hz, left, rightOf, fst_pair,
    snd_pair, ud_zero_input, ufst_zero, usnd_zero, zero_mul, upair_zero,
    l.ud_axes s.hg (s.planar_a hp), r.ud_axes s.hg (s.planar_d hy hp),
    ← umul_apply] at e
  rw [← s.a_zero hy hz, ← s.d_zero hy hz]
  constructor
  · apply uclm_ext
    intro v
    simpa only [fst_pair] using congrArg Ul.fst (e v)
  · apply uclm_ext
    intro v
    simpa only [snd_pair] using congrArg Ul.snd (e v)

end

/-! ### Conclusion -/

lemma joined : Joined s.T s.g s.x s.spin s.η s.L s.R s.J where
  valid := s.valid
  law hy := ⟨_, s.near_a hy, s.near_d hy, s.cost hy, s.wet hy⟩
  center hy hz := by rw [s.image, s.d_zero hy hz]
  tangent hy hz v := by
    dsimp only
    rw [(s.valid.shift hy).ud_center, s.push hy, ← (s.valid_R hy).ud_center, s.dd hy,
      s.da hy, s.db_zero hy hz, s.a_zero hy hz, s.d_zero hy hz]
  east hy hz hp := (s.axes hy hz hp).1
  north hy hz hp := (s.axes hy hz hp).2

end Route

public theorem join [CompleteSpace P] {T : Setup} {g : Gauge (Ul ℝ)} {spin η}
    {L R : Leg P} (x : Ul (P × Dock)) (hT : T.Good) (hg : SmallGauge g) (hx : un x ≼⟦g⟧ 1)
    (hL : L.Valid g (left x 0)) (hR : R.Valid g (L.right x 0))
    (hs : Good g ⊤ spin x.fst 1) (hη : Good g ⊤ η x.fst 1) (ht : un (η x.fst) ≺⟦g⟧ 1) :
    ∃ J, Joined T g x spin η L R J := by
  obtain ⟨b, hb⟩ := tie hg hT.par_pos hx (gap_good hx hL hR)
    ((Good.id hx).fst.post hη le_top) ht
  let s : Route P := ⟨T, g, x, L, R, spin, η, b, hT, hg, hx, hL, hR, hs, hη, ht, hb⟩
  exact ⟨s.J, s.joined⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg
