module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Physical reading of anchors, marks, and gauge measurements

On any legitimate itinerary (`Trip.Forward` with legitimate atoms),
read actual motion and duration on intervals between marks. In anchor
coordinates this gives `Trip.Forward.passage`; it relates both rotation
and time to the endpoint-corrected increments of the whole return.

For the gauge convention, besides the identity of primitives in
`pred:gauge`, see `Anchor.standard_gauge`. There we show that the Darboux
longitude used in that identity really is Darboux: in the full anchored
chart, including the shift to this chosen meridian, the triple canonical
primitive pulls back to

```
                  p dq - θ dj + exact
```

(fixed energy, masses, pole; variable normalized spin; q, p standard
pairs). We give the function realizing the exact differential. This is
the stronger primitive-level statement, rather than just equality of
symplectic forms. (The coordinates themselves are related by the
explicit change using positive square root of scale on the pairs and a
translation on longitude.) No assertion here of literal `clock` elapsed time in
the anchored gauge itself: like longitude, the clock carries the endpoint
correction. Always use the physical-cut readings to measure elapsed time.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Triple Filter
open scoped Topology

variable {d : ℕ}

theorem OnOrbit.trans {a b c} {x y z : Loc d} {s t l k}
    (f : OnOrbit a b x y s l) (g : OnOrbit b c y z t k) (hd : d = 2 ∨ d = 3) :
    OnOrbit a c x z (s+t) (l+k) := by
  refine ⟨g.params.trans f.params, f.start, g.finish, ?_⟩
  have hm := f.start.param.2
  have he : azimuth d (l+k) = (azimuth d l).comp (azimuth d k) := azimuth_add hd l k
  rw [he, ← mapPt_mapPt]
  refine Split.Pass.trans f.pass ?_ hm
  apply (Split.A.pass_map_iff hm (isRot_azimuth hd l).isOrth.norm_map).mpr
  rw [← f.params]
  exact g.pass

namespace Trip

variable {T : Trip d} {x y : Loc d} {rev : Bool}

/-- Cumulate readings in stop gauges, as germs. -/
theorem Hit.compare (h : T.Hit rev x y) (i j : Stop) :
    ∀ᶠ z in 𝓝 x,
      let u := (T.toStop rev i).eval z
      let B := T.between i j
      (T.toStop rev j).eval z = B.eval u ∧
      (T.toStop rev j).yaw (T.prim j) z =
        (T.toStop rev i).yaw (T.prim i) z + B.yaw (T.prim j) u ∧
      (T.toStop rev j).clock (T.prim j) z =
        (T.toStop rev i).clock (T.prim i) z + B.clock (T.prim j) u := by
  filter_upwards [(h.reg_toStop i).eventually, (h.reg_toStop j).eventually] with z hi hj
  have hB : (T.between i j).Reg (T.prim i) (T.prim j) ((T.toStop rev i).eval z) := by
    rw [T.between_eq rev]
    refine .mul ?_ hi.inv
    rwa [Arr.eval_inv_eval]
  rw [show T.toStop rev j = T.between i j * T.toStop rev i from (between_mul ..).symm]
  exact ⟨rfl, hB.yaw_mul hi, hB.clock_mul hi⟩

/-- Between any strictly ordered physical marks: rotation and time
given by `yaw` and `clock`. -/
theorem Forward.onOrbit (h : T.Forward x y)
    (hd : d = 2 ∨ d = 3) (hl : ∀ a ∈ T.word, a.Legit)
    {i j : ℕ} (hij : i < j) (hj : j ≤ T.word.length) :
    ∀ᶠ z in 𝓝 ((T.pref i).eval x),
      let A := T.between (.mark i) (.mark j)
      let t := A.clock (epochPrim d) z
      0 < t ∧ OnOrbit (T.cut i) (T.cut j) z (A.eval z) t (A.yaw (epochPrim d) z) := by
  let A n := T.between (.mark i) (.mark n)
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ hij)
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, T.word[n]? = some a :=
      ⟨_, List.getElem?_eq_getElem (show n < T.word.length from hj)⟩
    let q := (T.pref n).eval x
    have hq : q ∈ a.core := h.core ha
    have L := hl a (List.mem_iff_getElem?.mpr ⟨_, ha⟩)
    have rg := L.valid.2 q hq
    have step : ∀ᶠ z in 𝓝 q,
        a.map.Reg (epochPrim d) (epochPrim d) z ∧ 0 < a.duration z ∧
          OnOrbit (T.cut n) (T.cut (n+1)) z (a.map.eval z) (a.duration z) (a.yaw z) := by
      rw [h.chain ha, cut_succ ha]
      exact rg.eventually.and
        ((rg.analytic_clock.continuousAt.eventually (lt_mem_nhds (L.positive q hq))).and
          (L.physical q hq))
    rcases (Nat.lt_succ_iff.mp hij).eq_or_lt with rfl | hlt
    · rw [between_succ ha]
      exact step.mono fun _ hz => hz.2
    · have rg' : (A n).Reg (epochPrim d) (epochPrim d) ((T.pref i).eval x) :=
        h.reg_between _ _
      have eq : (A n).eval ((T.pref i).eval x) = q := by
        change (_ * (T.pref i)⁻¹).eval _ = _
        rw [Arr.eval_mul, Arr.eval_inv_eval]; rfl
      have ht := rg'.analytic_eval.continuousAt
      rw [ContinuousAt, eq] at ht
      rw [← between_mul _ _ (.mark n), between_succ ha]
      filter_upwards [ih hlt ((Nat.le_succ _).trans hj), ht.eventually step, rg'.eventually]
          with z h₁ h₂ h₃
      dsimp only
      rw [Arr.eval_mul, h₂.1.clock_mul h₃, h₂.1.yaw_mul h₃]
      exact ⟨add_pos h₁.1 h₂.2.1, h₁.2.trans h₂.2.2 hd⟩

end Trip

section Gauge

variable (S : Param → ℝ)

/-- Use standard coordinates scaled with square root of the action. -/
@[expose] def standard (x : Loc d) : PC d := (Real.sqrt (S x.1)) • x.2

/-- Corrected longitude of `pred:gauge` in level coordinates, given a
Darboux longitude. -/
@[expose] def corrected (x : Loc d) (θ : ℝ) : ℝ :=
  θ - (1/2) * fderiv ℝ S x.1 ej * (∑ i, x.2.2 i * x.2.1 i)

/-- Identity of primitives in `pred:gauge`, evaluated on any variation
(masses fixed). -/
theorem gauge_identity (x : Loc d) (h : (Prim.level (d := d) S).Good x.1)
    (θ dj : ℝ) (v : PC d) :
    (∑ i, (standard S x).2 i *
      (fderiv ℝ (standard S) x ((dj, 0), v)).1 i) - θ * dj =
      (Prim.level S).beta x v - corrected S x θ * dj := by
  let r (p : Param) := Real.sqrt (S p)
  have hs : 0 < S x.1 := h.1
  have hd : DifferentiableAt ℝ S x.1 := h.2.differentiableAt
  have hr : DifferentiableAt ℝ r x.1 := hd.sqrt hs.ne'
  have rr : S =ᶠ[𝓝 x.1] (fun p => r p * r p) :=
    (hd.continuousAt.eventually (lt_mem_nhds hs)).mono
      (fun _ hp => (Real.mul_self_sqrt hp.le).symm)
  have de := AutoDiff.diffEq ℝ rr ej
  fd [hd, hr] at de
  have he (a : ℝ) : (a, 0) = a • ej := by
    simp only [ej, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  have dstd :
      fderiv ℝ (fun y : Loc d => r y.1 • y.2) x ((dj, 0), v) =
        (dj * fderiv ℝ r x.1 ej) • x.2 + r x.1 • v := by
    fd lhs [hr]
    rw [he, map_smul, smul_eq_mul]
  let q : Loc d → PC d := fun y => r y.1 • y.2
  rw [show standard S = q from rfl]
  unfold q corrected
  rw [de, dstd, sub_mul]
  simp only [Prim.beta, Prim.level, smul_apply, smul_eq_mul, Prim.bil_apply,
    Pi.zero_apply, sub_zero, one_mul, zero_mul]
  rw [sub_sub_eq_add_sub, sub_left_inj, rr.self_of_nhds,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_snd, Prod.smul_fst, Prod.fst_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  est []

end Gauge

/-! ## A passage in anchored gauges -/

@[expose] def Anchor.meridian (A : Anchor d) (z : Loc d × ℝ) : ℝ :=
  z.2 + A.push.yaw (epochPrim d) z.1

/-- Physical state (with longitude in anchor gauge as additional input).
At the physical cut itself we use the meridian of `EpochCut` to read
longitude. Thus, inputting longitude zero here means taking the anchor's
gauge meridian, not in general that of the epoch. -/
@[expose] def Anchor.state (A : Anchor d) (z : Loc d × ℝ) : Pt d :=
  mapPt (azimuth d (A.meridian z)) (A.cut.here (A.push.eval z.1))

namespace Trip

/-- Total duration of the physical passage. -/
@[expose] def duration (T : Trip d) (x : Loc d) : ℝ :=
  T.go.clock T.dst.prim x +
    T.dst.push.clock (epochPrim d) (T.go.eval x) - T.src.push.clock (epochPrim d) x

variable {T : Trip d} {x y : Loc d}

/-- The physical passage in terms of anchored coordinates. -/
theorem Forward.passage (h : T.Forward x y)
    (hd : d = 2 ∨ d = 3) (hl : ∀ a ∈ T.word, a.Legit) (hp : 0 < T.word.length) :
    ∀ᶠ z in 𝓝 x,
      T.src.cut.At (T.src.push.eval z) ∧
      T.dst.cut.At (T.dst.push.eval (T.go.eval z)) ∧
      0 < T.duration z ∧
      ∀ l, Split.A.Pass z.1.mass (T.duration z) (T.src.state (z, l))
        (T.dst.state (T.go.eval z, l + T.go.yaw T.dst.prim z)) := by
  have ho := h.onOrbit hd hl hp le_rfl
  rw [← body_eq, pref_zero, cut_zero, h.close] at ho
  have hdst : T.dst.Reg (T.go.eval x) := h.eval.symm ▸ h.dst
  have ht := (Arr.Reg.analytic_eval h.src).continuousAt
  filter_upwards [ht.eventually ho, Arr.Reg.eventually h.src,
    ht.eventually h.reg_body.eventually, h.reg_go.eventually,
    h.reg_go.analytic_eval.continuousAt.eventually (Arr.Reg.eventually hdst)]
    with z hz hs hb hg hf
  have eq : T.dst.push * T.go = T.body * T.src.push := by
    rw [go_eq, mul_inv_cancel_left]
  dsimp only at hz
  rw [← Arr.eval_mul, ← eq, Arr.eval_mul] at hz
  rw [duration, ← hf.clock_mul hg, eq, hb.clock_mul hs, add_sub_cancel_left]
  refine ⟨hz.2.start, hz.2.finish, hz.1, fun l => ?_⟩
  have e : T.dst.meridian (T.go.eval z, l + T.go.yaw T.dst.prim z) =
      T.src.meridian (z, l) + T.body.yaw (epochPrim d) (T.src.push.eval z) := by
    dsimp only [Anchor.meridian]
    rw [add_assoc, ← hf.yaw_mul hg, eq, hb.yaw_mul hs, add_assoc]
  have he (a b) : azimuth d (a+b) = (azimuth d a).comp (azimuth d b) := azimuth_add hd a b
  rw [Anchor.state, Anchor.state, e, he, ← mapPt_mapPt]
  exact (Split.A.pass_map_iff hz.2.start.param.2
    (isRot_azimuth hd _).isOrth.norm_map).mpr hz.2.pass

variable {b : Bool}

private lemma Hit.signed (h : T.Hit b x y) (hd : d = 2 ∨ d = 3)
    (hl : ∀ a ∈ T.word, a.Legit) (hp : 0 < T.word.length) (hm : x.1.mass.Pos) (l : ℝ) :
    ∃ t, Split.A.Pass x.1.mass t ((T.start b).state (x, l))
      ((T.finish b).state (y, l + (T.map b).yaw (T.finish b).prim x)) := by
  cases b
  · have f : T.Forward x y := h
    rw [← f.eval]
    exact ⟨_, (f.passage hd hl hp).self_of_nhds.2.2.2 l⟩
  · have f : T.Forward y x := h
    obtain rfl := f.eval
    change ∃ t, Split.A.Pass y.1.mass t (T.dst.state (T.go.eval y, l))
      (T.src.state (y, l + T.go⁻¹.yaw T.src.prim (T.go.eval y)))
    rw [f.reg_go.yaw_inv, ← sub_eq_add_neg]
    have P := (f.passage hd hl hp).self_of_nhds.2.2.2 (l - T.go.yaw T.dst.prim y)
    rw [sub_add_cancel] at P
    exact ⟨_, P.symm hm⟩

/-- To read all the way to a final cut (e.g. input to a hyperbolic chart):
this trip gives a physical passage with longitude increment given by the yaw,
placing the endpoint appropriately when starting with gauge longitude `l`. -/
theorem Hit.hop (h : T.Hit b x y)
    (ep : EpochCut.API d) (hd : d = 2 ∨ d = 3)
    (hl : ∀ a ∈ T.word, a.Legit) (hp : 0 < T.word.length) {c}
    (he : T.finish b = Anchor.base d c) (hy : c.At y) (l : ℝ) :
    y.1 = x.1 ∧ ∃ t, Hop y.1.mass (-1/2)
      ((sys x.1.mass d).ofOrd ((T.start b).state (x, l))) (c.station y)
      (t, l + (T.map b).yaw (epochPrim d) x) := by
  have eq : x.1 = y.1 := by rw [← h.eval]; rfl
  refine ⟨eq.symm, ?_⟩
  have hm := hy.param.2
  obtain ⟨t, P⟩ := h.signed hd hl hp (eq.symm ▸ hm) l
  rw [eq, he] at P
  simp only [Anchor.state, Anchor.meridian, Anchor.base, Arr.yaw_one, add_zero, Arr.eval_one] at P
  let r := l + (T.map b).yaw (epochPrim d) x
  have hz := (isRot_azimuth hd r).norm_map
  refine ⟨t, ?_⟩
  rw [Hop, eq, EpochCut.station_ofOrd, ← Split.ord_A hm, ← Split.ord_A hm,
    Split.mapR_ord _ hm hz, Split.pass_ord_iff _ hm]
  exact ⟨P, ((P.energy hm).symm.trans (Split.A.H_mapPt _ hz _)).trans (ep.facts hy).H⟩

end Trip

/-! ## Exact primitive of the gauge -/

namespace Anchor

open scoped RealInnerProductSpace FastNormed

private theorem spin_moment (z : Pt d) (u) :
    pairing d z.2 (mapPt (spin u) z).1 = ⟪u, J z⟫ := by
  rw [pairing_apply, mapPt_apply, mapQ_apply]
  dsimp only
  rw [inner_spin_right, inner_spin_right, ← inner_add_right]
  rfl

private theorem rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Pt d} {l : E → ℝ} {x v u dl j}
    (hd : d = 2 ∨ d = 3)
    (hf : Dx x v f u) (hl : Dx x v l dl)
    (hj : J (f x) = j • north d) :
    let g := fun z => mapPt (azimuth d (l z)) (f z)
    pairing d (g x).2 (fderiv ℝ g x v).1 = pairing d (f x).2 u.1 + j * dl := by
  intro g
  have hJ : J (g x) = j • north d := by
    unfold g
    rw [J_mapPt, hj, map_smul, wedgeMap_azimuth_north hd]
  have h : fderiv ℝ g x v =
      mapPt (spin (dl • north d)) (g x) + mapPt (azimuth d (l x)) u :=
    (((Dx.clm _ _ (mapPtL d d)).comp ((dx_azimuth hd _ _).comp hl)).clm_apply hf).eq
  rw [h, Prod.fst_add, map_add, spin_moment, hJ,
    real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_north hd,
    one_pow, mul_one, add_comm]
  exact congrArg (· + _) (pairing_mapQ (isRot_azimuth hd _).isOrth.norm_map _ _)

/-- Potential on the anchored chart, for passing from the triple
canonical primitive in split A coordinates to the gauge primitive. -/
@[expose] def potential (A : Anchor d) (z : Loc d × ℝ) : ℝ :=
  let y := A.cut.here (A.push.eval z.1)
  2 * pairing d y.1 y.2 + A.push.K z.1 + z.1.1.1 * A.meridian z

variable {A : Anchor d} {z : Loc d × ℝ} (ep : EpochCut.API d)

theorem analytic_meridian (h : A.Reg z.1) :
    AnalyticAt ℝ A.meridian z :=
  analyticAt_snd.add ((Arr.Reg.analytic_yaw h).comp analyticAt_fst)

include ep in
theorem analytic_gauge (h : A.Reg z.1) (ha : A.cut.At (A.push.eval z.1)) :
    AnalyticAt ℝ A.state z ∧ AnalyticAt ℝ A.potential z := by
  have hm := analytic_meridian h
  have hy := ((ep.ncHere ha).analyticAt.comp (Arr.Reg.analytic_eval h)).comp analyticAt_fst
  refine ⟨AnalyticAt.ngClmApply (AnalyticAt.ngClm ((analyticAt_azimuth d _).comp hm) (mapPtL d d)) hy, ?_⟩
  exact (((show AnalyticAt ℝ (fun _ => (2 : ℝ)) z from analyticAt_const).mul
    (AnalyticAt.ngClmApply (AnalyticAt.ngClm (analyticAt_fst.comp hy) (pairing d))
      (analyticAt_snd.comp hy))).add
    ((Arr.Reg.analytic_K h).comp analyticAt_fst)).add
    ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).mul hm)

include ep in
theorem gauge_primitive (hd : d = 2 ∨ d = 3) (h : A.Reg z.1)
    (ha : A.cut.At (A.push.eval z.1)) (dj : ℝ) (v : PC d) (dl : ℝ) :
    let w : Loc d × ℝ := (((dj, 0), v), dl)
    pairing d (A.state z).2 (fderiv ℝ A.state z w).1 =
      A.prim.beta z.1 v - z.2 * dj + fderiv ℝ A.potential z w := by
  intro w
  let f : Loc d × ℝ → Pt d := fun z => A.cut.here (A.push.eval z.1)
  let y : EpochLoc d := (-1/2, A.push.eval z.1)
  have hs := ep.facts (x := y) ha
  let dv := fderiv ℝ A.push.f z.1 w.1
  let dy : EpochLoc d := (0, (dj, 0), dv)
  let u := fderiv ℝ A.cut.state y dy
  have hz := (Dx.id z w).fst
  have hf : Dx z w f u := by
    have he := (Dx.fderiv (Arr.Reg.analytic_eval h).differentiableAt w.1).comp hz
    rw [Arr.Reg.fderiv_eval h] at he
    exact (Dx.fderiv hs.nc.analyticAt.differentiableAt dy).comp
      (f := fun x : Loc d × ℝ => (-1/2, A.push.eval x.1))
      ((Dx.const z w (-1/2 : ℝ)).prodMk he)
  have hk : fderiv ℝ A.push.K z.1 w.1 =
      homPrim (f z) u - A.prim.beta z.1 v - A.push.yaw (epochPrim d) z.1 * dj := by
    change _ = homPrim (A.cut.state y) (fderiv ℝ A.cut.state y dy) - _ - _
    rw [hs.hom dy rfl]
    exact Arr.Reg.differential h dj v
  have dk := (Dx.fderiv (Arr.Reg.analytic_K h).differentiableAt w.1).comp hz
  let dm := fderiv ℝ A.meridian z w
  have hm : Dx z w A.meridian dm := Dx.fderiv (analytic_meridian h).differentiableAt w
  have hp : fderiv ℝ A.potential z w =
      2 * (pairing d u.1 (f z).2 + pairing d (f z).1 u.2) + fderiv ℝ A.push.K z.1 w.1 +
      (dj * A.meridian z + z.1.1.1 * dm) := by
    have db := ((Dx.clm _ _ (pairing d)).comp hf.fst).clm_apply hf.snd
    have db' := (Dx.const z w (2 : ℝ)).mul db
    rw [zero_mul, zero_add] at db'
    exact ((db'.add dk).add (hz.fst.fst.mul hm)).eq
  refine (rotate (j := z.1.1.1) hd hf hm hs.J).trans ?_
  rw [hp, hk, homPrim, pairing_comm u.1, meridian]
  est

/-- Darboux primitive formula, in standard coordinates `(q,p,θ,j)`.
Here the longitude input to `state` is the **corrected** one,
`z.2 = corrected S z.1 θ`. Use any spin variation `dj`, any
reduced variation and any longitude variation. -/
theorem standard_gauge (ep : EpochCut.API d) (hd : d = 2 ∨ d = 3) (h : A.Reg z.1)
    (ha : A.cut.At (A.push.eval z.1))
    (S : Param → ℝ) (hg : A.prim = Prim.level S) (θ : ℝ)
    (hz : z.2 = corrected S z.1 θ) (dj : ℝ) (v : PC d) (dl : ℝ) :
    let w : Loc d × ℝ := (((dj, 0), v), dl)
    pairing d (A.state z).2 (fderiv ℝ A.state z w).1 =
      (∑ i, (standard S z.1).2 i * (fderiv ℝ (standard S) z.1 w.1).1 i) - θ * dj +
      fderiv ℝ A.potential z w := by
  have hp := Arr.Reg.source h
  rw [hg] at hp
  dsimp only
  rw [gauge_primitive ep hd h ha, gauge_identity S _ hp, hg, hz]

end Anchor
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
