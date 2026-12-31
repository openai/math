module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Panel

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Finale.Chart
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.Poincare

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Finale

open Ul Board Terminal
open scoped Gauge Pair Close UProd

set_option maxSynthPendingDepth 3
open Face

section Radial

/-!
## Primitive of a closed form on a monad

We will use this to get the action of the passage from the planar
symplectic property. We only need a local primitive. In addition to
internal smoothness we want good coarse bounds (including parameter
derivatives).
-/

open Set
open scoped FastNormed

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Integral

theorem continuousAt_jNorm {f : E → F} {x : E} {j : ℕ} (hf : ContDiffAt ℝ j f x) :
    ContinuousAt (jNorm j f) x := by
  refine ContinuousAt.finset_sup'_apply (f := fun i y => ‖iteratedFDeriv ℝ i f y‖)
    _ fun i hi => (hf.continuousAt_iteratedFDeriv ?_).norm
  exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

variable [CompleteSpace F]

/-- Estimate the integral's jet using the joint jet at a single time. -/
theorem exists_witness (f : E × ℝ → F) (x : E) (j : ℕ) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ M, CBound j f (x, t) M →
      CBound j (fun y => ∫ s in (0 : ℝ)..1, f (y, s)) x M := by
  by_cases h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ j f (x, t)
  · have hc : ContinuousOn (fun t => jNorm j f (x, t)) (Icc (0 : ℝ) 1) :=
      fun t ht => ((continuousAt_jNorm (h t ht)).comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
    refine ⟨t, ht, fun M hb => ?_⟩
    have hall (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : CBound j f (x, s) M := by
      rw [uIcc_of_le zero_le_one] at hs
      exact cBound_iff.mpr ⟨h s hs, (hm hs).trans hb.jNorm_le⟩
    simpa only [sub_zero, abs_one, one_mul] using cBound_intervalIntegral_joint hall
  · push Not at h
    obtain ⟨t, ht, hm⟩ := h
    exact ⟨t, ht, fun _ hb => (hm hb.contDiffAt).elim⟩

open Ul
variable [World] {g : Gauge (Ul ℝ)} {k : ℕ∞} {x : Ul E} {w : Ul ℝ}

@[ultra] def uint (f : Ul (E × ℝ) → Ul F) (x : Ul E) : Ul F :=
  std (fun h : E × ℝ → F => fun y => ∫ t in (0 : ℝ)..1, h (y, t)) (pack f) x

theorem jets_uint {f : Ul (E × ℝ) → Ul F}
    (h : ∀ t ∈ Icc (0 : Ul ℝ) 1, Jets g k f (pair x t) w) :
    Jets g k (uint f) x w := by
  obtain ⟨f, rfl⟩ := (h _ (left_mem_Icc.mpr zero_le_one)).internal
  refine jets_iff_ubound.mpr ⟨internal_app _, fun j hj => ?_⟩
  have hw : ∃ t ∈ Icc (0 : Ul ℝ) 1, ∀ M,
      ubound j f (pair x t) M → ubound j (uint f) x M := by
    transfer
    exact exists_witness ..
  obtain ⟨t, ht, hw⟩ := hw
  obtain ⟨M, hM, hb⟩ := (h t ht).ubound j hj
  exact ⟨M, hM, hw M hb⟩

end Integral

section Standard
open Symp AffineMap

def radial (c : E) (f : F × E → E →L[ℝ] ℝ) (y : F × E) : ℝ :=
  radial1 c (fun z => f (y.1, z)) y.2

theorem radial_deriv {f : F × E → E →L[ℝ] ℝ} {y : F × E} {c : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, let z := (y.1, lineMap c y.2 t)
      ContDiffAt ℝ (1 : ℕ) f z ∧ ∀ u v,
        fderiv ℝ f z (0, u) v = fderiv ℝ f z (0, v) u)
    (hd : DifferentiableAt ℝ (radial c f) y) (v : E) :
    fderiv ℝ (radial c f) y (0, v) = f y v := by
  simp only [Nat.cast_one] at h
  change (fderiv ℝ (radial c f) (y.1, y.2) ∘L ContinuousLinearMap.inr ℝ F E) v = _
  rw [← fderiv_slice_right hd]
  change fderiv ℝ (radial1 c (fun z => f (y.1, z))) y.2 v = f (y.1, y.2) v
  refine congrArg (fun L : E →L[ℝ] ℝ => L v) (hasFDerivAt_radial1 ?_ ?_).fderiv
  · intro t ht
    exact (h t ht).1.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · intro t ht
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [d1_apply, fderiv_slice_right ((h t ht).1.differentiableAt one_ne_zero)]
    exact sub_eq_zero.mpr ((h t ht).2 u v)

end Standard

open Ul
open scoped Gauge

variable [World] {g : Gauge (Ul ℝ)}
  {f : Ul (F × E) → Ul (E →L[ℝ] ℝ)} {x y : Ul (F × E)}

omit [NormedSpace ℝ F] in
theorem ray_near (hy : un (y - x) ≺⟦g⟧ 1) {t : Ul ℝ} (ht : t ∈ Icc (0 : Ul ℝ) 1) :
    un (pair y.fst (t • (y.snd - x.snd) + x.snd) - x) ≺⟦g⟧ 1 := by
  have h : un (pair y.fst (t • (y.snd - x.snd) + x.snd) - x) ≤ un (y - x) := by
    transfer [ht]
    intro h
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg h.1]
    exact max_le_max_left _ (mul_le_of_le_one_left (norm_nonneg _) h.2)
  trop [h, hy]

@[ultra] def integrand (c : Ul E) (f : Ul (F × E) → Ul (E →L[ℝ] ℝ)) (z : Ul ((F × E) × ℝ)) :
    Ul ℝ :=
  uclm (f (pair z.fst.fst (z.snd • (z.fst.snd - c) + c))) (z.fst.snd - c)

theorem good_radial (hx : un x ≼⟦g⟧ 1) (hf : Good g ⊤ f x 1) :
    Good g ⊤ (uint (integrand x.snd f)) x 1 := by
  intro y hy
  refine jets_uint (fun t ht => ?_)
  have h : un x.snd ≤ un x := by
    transfer
    exact le_max_right _ _
  unfold integrand
  ujet! [hf]
  · trop [hx, hy, ht.1, ht.2]
  · trop [hx, h]
  · rw [fst_pair, snd_pair]
    exact ray_near hy ht

/-- On a monad of a moderate point in (parameter × space), a closed
form (in space) with good joint estimates has a spatial primitive with
good joint estimates. -/
theorem potential (hx : un x ≼⟦g⟧ 1) (hf : Good g ⊤ f x 1)
    (h : ∀ y, un (y - x) ≺⟦g⟧ 1 → ∀ u v,
      uclm (ud f y (pair 0 u)) v = uclm (ud f y (pair 0 v)) u) :
    ∃ W, Good g ⊤ W x 1 ∧ ∀ y, un (y - x) ≺⟦g⟧ 1 → ∀ v,
      ud W y (pair 0 v) = uclm (f y) v := by
  obtain ⟨f, rfl⟩ := hf.internal
  have hw := good_radial hx hf
  refine ⟨_, hw, fun y hy v => ?_⟩
  have h' : ∀ t ∈ Icc (0 : Ul ℝ) 1,
      let z := pair y.fst (t • (y.snd - x.snd) + x.snd)
      ucont 1 f z ∧ ∀ u v,
        uclm (ud f z (pair 0 u)) v = uclm (ud f z (pair 0 v)) u := by
    intro t ht z
    have hz := ray_near hy ht
    exact ⟨(hf hz).cont 1 le_top, h z hz⟩
  transfer [h', (hw hy).ucont.differentiable le_top]
  exact fun h hd => radial_deriv h hd _

end Radial

section Calibration

variable [World] {T : Setup} {c : Clock} {α : Ul ℝ} {P : Panel} {x : Ul Board}
  {C : Chart} {r : Ul Face}

/-! ## Tuning goal: two candidates -/

structure Round where
  d : Ul Dials
  u : Ul ℝ
  i : Ul ℝ
  k : Ul ℤ

def Round.point (R : Round) := testPoint R.d R.u R.i

structure Tuned (T : Setup) (c : Clock) (x : Ul Board) (C : Chart) (R : Round) : Prop where
  dist : un (R.point - bench c x) ≼⟦c.g⟧ c.s Focus.precision
  filled : Filled c R.d
  pos : 0 < R.i
  i : R.i ≍⟦c.g⟧ c.s 0.4
  sigma : C.sigma R.point = 0
  gamma : C.Γ R.point ≍⟦c.g⟧ c.s 1
  wind (w : Cal) : w.p = std T.par → 2 * C.I R.point + w.turn R.k R.i = 0

lemma Tuned.close_g {R} (t : Tuned T c x C R) :
    R.point ≈⟦c.g⟧ bench c x := t.dist.trans_lt (margin c)

lemma Tuned.close {R} (t : Tuned T c x C R) :
    R.point ≈⟦c.p⟧ bench c x := t.close_g.mono c.pg

/-! ## Eliminate spin -/

def selectTest (spin : Task) (z : Ul (Dials × ℝ)) :=
  testPoint z.fst (spin z) z.snd

structure SpinOK (c : Clock) (x : Ul Board) (C : Chart) (spin : Task) : Prop where
  good : Good c.p ⊤ spin (seat c) 1
  shift : un (spin (seat c) - rsp x) ≼⟦c.g⟧ c.s prec
  zero {z} : z ≈⟦c.p⟧ seat c → C.sigma (selectTest spin z) = 0

namespace Built

variable (h : Built T c α P x C)
include h

lemma seat_bound : un (seat c) ≼⟦c.p⟧ 1 := by
  have b := h.bench_bound
  rw [bench, testPoint] at b
  have y := b.vfst
  have i := b.vsnd.vsnd.vfst.vsnd
  rw [fst_pair] at y
  rw [snd_pair, snd_pair, fst_pair, snd_pair] at i
  exact y.vpair i

lemma spin_solve : ∃ spin, SpinOK c x C spin := by
  let test (z : Ul ((Dials × ℝ) × ℝ)) := testPoint z.fst.fst z.snd z.fst.snd
  let f z := C.sigma (test z)
  have hb : un (rsp x) ≼⟦c.p⟧ 1 := h.valid.bound.vsnd.vfst
  let a := pair (seat c) (rsp x)
  have ha : test a = bench c x := by
    simp only [test, a, seat, fst_pair, snd_pair, bench]
  have near : test a ≈⟦c.p⟧ bench c x := by rw [ha]; exact .nrefl
  have gt : Good c.p ⊤ test a 1 := by
    unfold test testPoint
    ujet!
    exact h.seat_bound.vpair hb
  have gf : Good c.p ⊤ f a 1 := (h.sigma.shift near).comp gt le_top
  have h0 : un (f a) ≼⟦c.g⟧ c.s prec := by
    unfold f
    rw [ha]
    exact h.sigma_zero.vnorm
  have hl : ∀ v : Ul ℝ, un v ≼⟦c.p⟧ 1 →
      un (ud f a (pair 0 v)) ≺⟦c.p⟧ 1 → un v ≺⟦c.p⟧ 1 := by
    have dir : ud test a (pair 0 1) = eu := by
      unfold test testPoint
      udiff
      simp [eu, Window.eu]
    have unit : ud f a (pair 0 1) ≍⟦c.p⟧ 1 := by
      unfold f
      udiff [gt, h.sigma]
      · rw [dir]
        exact h.speed near
      · exact near
    intro v _ hv
    have e : pair (0 : Ul (Dials × ℝ)) v = v • pair 0 1 := by
      transfer
      simp [Prod.smul_mk]
    rw [e, ud_smul_input] at hv
    trop [unit, hv]
  obtain ⟨s, gs, sh, zero⟩ := solve gf hb h0 hl
  refine ⟨s, gs, sh, fun {z} hz => ?_⟩
  simpa only [selectTest, f, test, fst_pair, snd_pair] using zero z hz

end Built

variable {s : Task}

lemma SpinOK.dist (hs : SpinOK c x C s) :
    un (selectTest s (seat c) - bench c x) ≼⟦c.g⟧ c.s prec := by
  rw [selectTest, bench, seat, fst_pair, snd_pair]
  exact test_close .nrefl hs.shift .nrefl

lemma SpinOK.close (hs : SpinOK c x C s) :
    selectTest s (seat c) ≈⟦c.p⟧ bench c x :=
  (hs.dist.trans_lt (fine c)).mono c.pg

namespace Built

variable (h : Built T c α P x C) (hs : SpinOK c x C s)
include h hs

lemma path : Good c.p ⊤ (selectTest s) (seat c) 1 := by
  unfold selectTest testPoint
  ujet! [hs.good]
  exact h.seat_bound

lemma rank {d : Ul Dials} {i : Ul ℝ}
    (hb : un (pair d i) ≼⟦c.p⟧ 1)
    (hdi : (∃ j, d = basis j ∧ i = 0) ∨ (d = 0 ∧ i = 1)) :
    ud (fun z => C.Γ (selectTest s z)) (seat c) (pair d i) ≍⟦c.g⟧ 1 := by
  have v : ud (selectTest s) (seat c) (pair d i) =
      testPoint d (ud s (seat c) (pair d i)) i := by
    unfold selectTest testPoint
    udiff [hs.good]
    rw [fst_pair, snd_pair]
  have hp := h.path hs
  have hg := h.gamma.shift hs.close
  have zero := ud_match c.small_p (@hs.zero) .nrefl (pair d i)
    (by udpair [hp, h.sigma.shift hs.close])
  udiff [hp, hg]
  have hw := hp.vbound hb
  rw [v] at zero hw ⊢
  exact (h.response hs.close hw zero hdi).mono c.pg

/-! ## Apply scalar tuning -/

lemma tuned {d i} (hd : un (d - nominal c) ≼⟦c.g⟧ c.s Focus.precision)
    (filled : Filled c d)
    (q : Candidate c T.par (fun z => C.Γ (selectTest s z)) (fun z => C.I (selectTest s z)) d i) :
    pair d i ≈⟦c.g⟧ seat c ∧
    ∃ R, Tuned T c x C R ∧ R.point = selectTest s (pair d i) := by
  have b : c.s 0.4 ≼⟦c.g⟧ c.s Focus.precision := c.s_small.le (by decide +kernel)
  have near : un (pair d i - seat c) ≼⟦c.g⟧ c.s Focus.precision :=
    hd.npair (q.near.le.trans b).vnorm
  have n := near.trans_lt (margin c)
  obtain ⟨k, hk⟩ := q.wind
  let R : Round := ⟨d, s (pair d i), i, k⟩
  have e : R.point = selectTest s (pair d i) := by rw [selectTest, fst_pair, snd_pair]; rfl
  refine ⟨n, R, ⟨?_, filled, q.pos, ?_, ?_, ?_, ?_⟩, e⟩
  · rw [e]
    exact (near.nmap ((h.path hs).gauge c.pg) (margin c)).ntrans (hs.dist.trans (slack c))
  · change i ≍⟦c.g⟧ c.s 0.4
    trop [q.near]
  · rw [e]
    exact hs.zero (n.mono c.pg)
  · rw [e]
    exact q.value
  · intro w hw
    rw [e]
    exact hk w hw

omit hs in
/-- Two calibrated tests with opposite signs of Γ. -/
lemma two (hT : T.Good) (tune : Tune c) :
    ∃ R S, Tuned T c x C R ∧ Tuned T c x C S ∧
      un (R.point - S.point) ≼⟦c.g⟧ c.s 1 ∧ C.Γ R.point < 0 ∧ 0 < C.Γ S.point := by
  obtain ⟨u, hu⟩ := h.spin_solve
  let H (z) := C.Γ (selectTest u z)
  let B (z) := C.I (selectTest u z)
  have hp := h.path hu
  have h0 : H (seat c) ≼⟦c.g⟧ c.s prec :=
    ((hu.dist.nmap (h.gamma.gauge c.pg) (fine c)).nbound h.gamma_zero.vnorm).nreal
  obtain ⟨d, i, j, hd, filled, q, q', hij, signs⟩ :=
    tune T.par H B hT.par_pos
      (((h.gamma.shift hu.close).comp hp le_top).gauge c.pg)
      (((h.I.shift hu.close).comp hp le_top).gauge c.pg)
      h0 (fun j => h.rank hu (by unfold basis; trop) (.inl ⟨j, rfl, rfl⟩))
      (h.rank hu (by trop) (.inr ⟨rfl, rfl⟩))
  obtain ⟨_, R, hR, eR⟩ := h.tuned hu hd filled q
  obtain ⟨n, S, hS, eS⟩ := h.tuned hu hd filled q'
  refine ⟨R, S, hR, hS, ?_⟩
  rw [eR, eS]
  exact ⟨Gauge.LE.nmap (.npair .nrefl hij.vnorm) ((hp.gauge c.pg).shift n) c.tiny, signs⟩

end Built

/-- Required sign of the action derivatives, written in terms of the chart. -/
def SignOK (C : Chart) (R : Round) : Prop :=
  0 < -C.Γ R.point / ud C.Γ R.point ey * ud C.Y R.point ej

namespace Built

variable (h : Built T c α P x C)
include h

lemma planar_bud (hr : r ≈⟦c.p⟧ bench c x) : bud (C.lift r) = 0 := by
  rw [h.board hr, bud_raw]

variable {R : Round} (t : Tuned T c x C R)
include t

lemma passes_at : P.Passes T c (C.lift R.point) := by
  apply h.passes (h.near t.close)
  unfold Live
  rw [h.board t.close, fst_raw, fst_pair, snd_pair, Round.point, testPoint, fst_pair]
  exact ⟨rfl, t.filled⟩

/-! ## Phase variations -/

lemma yj : ud C.Y R.point ej ≍⟦c.g⟧ c.s Exp.r := by
  have n := t.close
  have a := (h.passes_at t).right (h.planar_bud n) _ (h.st_y n)
  rw [← h.dey n, h.east_right n, h.zy n, h.dright n] at a
  simp only [dock, snd_pair] at a
  rw [← h.jy n]
  apply a
  have b : outlet ey = 0 := by simp [ey, outlet, Window.ey]
  rw [b, ufst_zero]
  exact .vpair (by trop) t.gamma.1.vnorm

lemma zi : ud C.Z R.point ei ≍⟦c.g⟧ 1 := by
  have n := t.close
  have a := (h.passes_at t).left (h.planar_bud n) _ (h.st_z n)
  rw [← h.dez n, h.east_left n, h.dleft n] at a
  simp only [dock, snd_pair] at a
  have b : inlet ez = 0 := by simp [ez, inlet, Window.ez]
  rw [b, ufst_zero, h.iz n, ← Chart.Γ] at a
  trop [a, t.gamma]

/-! ## Terminal slope -/

lemma slope :
    0 < ud C.Z R.point ez ∧
    ud C.Z R.point ez ≺⟦c.p⟧ 1 ∧
    ud C.Z R.point ez ≍⟦c.g⟧ 1 := by
  have n := t.close
  have ac := ((h.accuracy t.dist).nmap (h.valid.right.across.gauge c.pg) (margin c)).ntrans
    (h.aimed.across.trans (slack c))
  have vt := (ac.trans_lt (margin c)).nfst
  have mt := (ac.trans_lt (margin c)).nsnd
  rw [fst_pair] at vt
  rw [snd_pair] at mt
  trop [vt, mt, h.t_out n, (h.geo n).yt, t.gamma, c.tiny,
    c.sp_unit 1, c.sp.pos 1, c.pg, c.tiny_p]

lemma center : C.Z R.point ≺⟦⊥⟧ 1 := by
  have a : un (P.right.east x) ≺⟦c.p⟧ 1 :=
    (h.aimed.center.trans_lt (fine c)).mono c.pg
  have b := (h.valid.right.east.vcont (h.near t.close)).nsnd
  rw [Edge.east, h.right t.close, dock, fst_pair, fst_pair, snd_pair, fst_pair] at b
  apply Gauge.LT.mono (g := c.p) _ bot_le
  trop [a.vsnd, b]

/-! ## Selecting the sign -/

omit t in
lemma choose (hT : T.Good) (tune : Tune c) :
    ∃ R, Tuned T c x C R ∧ SignOK C R := by
  obtain ⟨R, S, tR, tS, d, n, p⟩ := h.two hT tune
  have o : c.s 1 ≺⟦c.g⟧ c.s Exp.r := c.s_small.lt (by decide +kernel)
  -- The yj and yyz factors retain their signs.
  have y := (d.nmap (((h.Y.vgood ej_bound).shift tS.close).gauge c.pg) c.tiny).trans_lt o
  have z := (d.nmap (((h.gamma.vgood ey_bound).shift tS.close).gauge c.pg) c.tiny).trans_lt c.tiny
  have one : SignOK C R ∨ SignOK C S := by
    unfold SignOK
    trop [y, z, h.yj tS, (h.yyz tS.close).mono c.pg, n, p]
  exact one.elim (fun h => ⟨_, tR, h⟩) (fun h => ⟨_, tS, h⟩)

end Built

/-! ## Recovering the action -/

variable {R : Round} {z : Ul Window}

section

def Round.base (R : Round) : Ul Window := pair R.u (pair (pair 0 R.i) 0)

lemma round_point : R.point = pair R.d R.base := rfl

lemma Tuned.approach (t : Tuned T c x C R) (hz : z ≈⟦c.p⟧ R.base) :
    pair R.d z ≈⟦c.p⟧ bench c x := by
  refine Gauge.LT.ntrans ?_ t.close
  rw [round_point]
  exact .npair .nrefl hz

abbrev Action := Ul Window → Ul ℝ

def planar (T : Setup) (c : Clock) (R : Round) (W : Action) : Cal :=
  ⟨c.s, W, std T.par, std T.σ, R.u, R.i, R.k⟩

abbrev Q := Bed × Bed

def dot : Q →L[ℝ] Q →L[ℝ] ℝ := by
  refine LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℝ
      (fun p w => w.1.1 * p.1.1 + w.1.2 * p.1.2 + w.2.1 * p.2.1 + w.2.2 * p.2.2)
      ?_ ?_ ?_ ?_))
  all_goals intros; vector

lemma dot_apply (p w : Ul Q) :
    uclm (uclm (std dot) p) w =
      w.fst.fst * p.fst.fst + w.fst.snd * p.fst.snd +
        w.snd.fst * p.snd.fst + w.snd.snd * p.snd.snd := by
  transfer
  rfl

def momentum (C : Chart) (R : Round) (z : Ul Window) : Ul Q :=
  pair (pair (C.Y (pair R.d z)) (C.I (pair R.d z)))
    (pair (C.Z (pair R.d z)) (C.J (pair R.d z)))

namespace Built

variable (h : Built T c α P x C) (t : Tuned T c x C R)
include h t

lemma round_bound : un (pair R.d R.base) ≼⟦c.p⟧ 1 :=
  t.close.nbound h.bench_bound

lemma base_bound : un R.base ≼⟦c.p⟧ 1 := by
  simpa only [snd_pair] using (h.round_bound t).vsnd

lemma dial_bound : un R.d ≼⟦c.p⟧ 1 := by
  simpa only [fst_pair] using (h.round_bound t).vfst

lemma momentum_good : Good c.p ⊤ (momentum C R) R.base 1 := by
  unfold momentum
  ujet! [h.Y, h.I, h.Z, h.J]
  · exact h.dial_bound t
  · exact h.base_bound t
  · exact t.close

lemma potential_aux :
    ∃ W : Action, Good c.p ⊤ W R.base 1 ∧ ∀ z, z ≈⟦c.p⟧ R.base → ∀ v,
      ud W z (pair 0 v) = uclm (uclm (std dot) (momentum C R z)) v := by
  have hm := h.momentum_good t
  refine potential (h.base_bound t) (hm.fixed_mul dot) ?_
  intro y hy u v
  have he := ud_fixed_mul (std dot) (hm.shift hy).oneCont
  rw [he, he, dot_apply, dot_apply]
  have a := h.closed (t.approach hy) (pair 0 (pair 0 v)) (pair 0 (pair 0 u))
    (by rw [fst_pair]) (by rw [snd_pair, fst_pair]) (by rw [fst_pair])
    (by rw [snd_pair, fst_pair])
  unfold momentum
  udiff [h.Y, h.I, h.Z, h.J]
  · simpa only [inlet, outlet, fst_pair, snd_pair] using a
  · exact t.approach hy

end Built

variable {W : Action}

/-- The planar momentum fields come from W. -/
structure Generates (T : Setup) (c : Clock) (C : Chart) (R : Round) (W : Action) : Prop where
  good : Good c.p ⊤ W R.base 1
  wy {z : Ul Window} : z ≈⟦c.p⟧ R.base → (planar T c R W).Wy z = C.Y (pair R.d z)
  wi {z : Ul Window} : z ≈⟦c.p⟧ R.base → (planar T c R W).Wi z = C.I (pair R.d z)
  wz {z : Ul Window} : z ≈⟦c.p⟧ R.base → (planar T c R W).Wz z = C.Z (pair R.d z)
  wj {z : Ul Window} : z ≈⟦c.p⟧ R.base → (planar T c R W).Wj z = C.J (pair R.d z)

namespace Built

variable (h : Built T c α P x C) (t : Tuned T c x C R)
include h t

lemma action : ∃ W, Generates T c C R W := by
  obtain ⟨W, gw, hw⟩ := h.potential_aux t
  refine ⟨W, gw, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change ud W z Window.ey = _
    rw [Window.ey, hw z hz, dot_apply]
    simp [momentum]
  · intro z hz
    change ud W z Window.ei = _
    rw [Window.ei, hw z hz, dot_apply]
    simp [momentum]
  · intro z hz
    change ud W z Window.ez = _
    rw [Window.ez, hw z hz, dot_apply]
    simp [momentum]
  · intro z hz
    change ud W z Window.ej = _
    rw [Window.ej, hw z hz, dot_apply]
    simp [momentum]

variable (a : Generates T c C R W)
include a

omit h t a in
lemma win_y : un Window.ey ≼⟦c.p⟧ 1 := by unfold Window.ey; trop

omit h t in
lemma wy_good : Good c.p ⊤ (planar T c R W).Wy R.base 1 := a.good.vgood win_y

lemma dy (hz : z ≈⟦c.p⟧ R.base) (v) :
    ud (planar T c R W).Wy z v = ud C.Y (pair R.d z) (pair 0 v) := by
  refine ud_match c.small_p (@a.wy) hz v ?_
  udpair [wy_good a, h.Y]
  · exact hz
  · exact t.approach hz

lemma dz (hz : z ≈⟦c.p⟧ R.base) (v) :
    ud (planar T c R W).Wz z v = ud C.Z (pair R.d z) (pair 0 v) := by
  have g : Good c.p ⊤ (planar T c R W).Wz R.base 1 := a.good.vgood (by unfold Window.ez; trop)
  refine ud_match c.small_p (@a.wz) hz v ?_
  udpair [g, h.Z]
  · exact hz
  · exact t.approach hz

lemma dyy (v) :
    ud (planar T c R W).Wyy R.base v = ud C.sigma R.point (pair 0 v) := by
  have g : Good c.p ⊤ (planar T c R W).Wyy R.base 1 := (wy_good a).vgood win_y
  have e (z) (hz : z ≈⟦c.p⟧ R.base) :
      (planar T c R W).Wyy z = C.sigma (pair R.d z) :=
    h.dy t a hz Window.ey
  refine ud_match c.small_p e .nrefl v ?_
  udpair [g, h.sigma]
  · exact t.close

omit a in
lemma u_near : R.u - 1 ≺⟦⊥⟧ 1 := by
  have d := (t.close.nsnd.nfst).mono bot_le
  rw [Round.point, bench, testPoint, testPoint,
    snd_pair, snd_pair, fst_pair, fst_pair] at d
  exact (d.ntrans h.rsp.vnorm).nreal

omit h t in
lemma fourth :
    (planar T c R W).Wyyyy (planar T c R W).base ≼⟦c.p⟧ 1 :=
  ((((wy_good a).vgood win_y).vgood win_y).vbound win_y).nreal

omit h t a in
lemma std_pos_unit {x : ℝ} (hx : 0 < x) :
    0 < std x ∧ std x ≍⟦c.g⟧ 1 := by
  have p : 0 < std x := by transfer; exact hx
  trop [p]

/-- All planar calibration conditions. -/
lemma valid_planar (sign : SignOK C R) (hT : T.Good) :
    Cal.Valid (planar T c R W) := by
  let A := planar T c R W
  change Cal.Valid A
  have wi : A.Wi A.base = C.I R.point := a.wi .nrefl
  have yy : A.Wyy A.base = C.sigma R.point := h.dy t a .nrefl Window.ey
  have yz : A.Wyz A.base = C.Γ R.point := h.dy t a .nrefl Window.ez
  have yj : A.Wyj A.base = ud C.Y R.point ej := h.dy t a .nrefl Window.ej
  have zz : A.Wzz A.base = ud C.Z R.point ez := h.dz t a .nrefl Window.ez
  have zi : A.Wzi A.base = ud C.Z R.point ei := h.dz t a .nrefl Window.ei
  have yyu : A.Wyyu A.base = ud C.sigma R.point eu := h.dyy t a Window.eu
  have yyz : A.Wyyz A.base = ud C.Γ R.point ey := by
    refine (h.dyy t a Window.ez).trans ?_
    exact ud2_symm ((h.Y.shift t.close).ucont.of_le le_top) ey ez
  have p₁ := std_pos_unit (c := c) hT.par_pos.1
  have p₂ := std_pos_unit (c := c) hT.par_pos.2
  exact {
    small := c.s_small
    σ_pos := (std_pos_unit (c := c) hT.σ_pos).1
    u := h.u_near t
    W := a.good.gauge c.pg
    p1_pos := p₁.1
    p2_pos := p₂.1
    p1 := p₁.2
    p2 := p₂.2
    i_pos := t.pos
    i := t.i
    wind := by rw [wi]; exact t.wind A rfl
    yy := yy.trans t.sigma
    yz := by rw [yz]; exact t.gamma
    yj := by rw [yj]; exact h.yj t
    zz_pos := by rw [zz]; exact (h.slope t).1
    zz := by rw [zz]; exact (h.slope t).2.2
    zi := by rw [zi]; exact h.zi t
    yyu := by rw [yyu]; exact (h.speed t.close).mono c.pg
    yyz := by rw [yyz]; exact (h.yyz t.close).mono c.pg
    delta := by
      rw [zz, yyz]
      unfold A
      trop [(h.slope t).2.1, h.yyz t.close, fourth a]
    sign := by rw [yz, yyz, yj]; exact sign
  }

end Built

end

/-! ## The spatial passage -/

/-- Restrict the planar lift to fixed dials. -/
def flat (C : Chart) (R : Round) (z : Ul Window) : Ul Board :=
  C.lift (pair R.d z)

def mat (P : Panel) (C : Chart) (R : Round) (z : Ul Window) : Ul Pair.End :=
  P.mat (flat C R z)

/-- Left inverse normal matrix. -/
def pull (P : Panel) (C : Chart) (R : Round) (z : Ul Window) : Ul Pair.End :=
  uadj (P.left.mat (flat C R z))

/-- Extend the lift by inserting a normal component; convert the
initial normal by the inverse normal matrix. -/
def extend (P : Panel) (C : Chart) (R : Round) (y : Ul WindowN) : Ul Board :=
  let b := flat C R y.fst
  plant b.fst (rsp b) (st b) (uclm (pull P C R y.fst) y.snd) (bindings b)

def src (P : Panel) (C : Chart) (R : Round) (y : Ul WindowN) : Ul Dock :=
  P.left.f (extend P C R y)

def dst (P : Panel) (C : Chart) (R : Round) (y : Ul WindowN) : Ul Dock :=
  P.right.f (extend P C R y)

def fee (P : Panel) (C : Chart) (R : Round) (y : Ul WindowN) : Ul Pair :=
  P.fee (extend P C R y)

namespace Built

variable (h : Built T c α P x C) (t : Tuned T c x C R)
include h t

lemma flat_near (hz : z ≈⟦c.p⟧ R.base) : flat C R z ≈⟦c.p⟧ x :=
  h.near (t.approach hz)

lemma flat_bud (hz : z ≈⟦c.p⟧ R.base) : bud (flat C R z) = 0 :=
  h.planar_bud (t.approach hz)

lemma flat_good : Good c.p ⊤ (flat C R) R.base 1 := by
  unfold flat
  ujet! [h.lift]
  · exact h.dial_bound t
  · exact h.base_bound t
  · exact t.close

lemma mat_good : Good c.p ⊤ (mat P C R) R.base 1 :=
  (h.valid.mat.shift (h.flat_near t .nrefl)).comp (h.flat_good t) le_top

lemma pull_good : Good c.p ⊤ (pull P C R) R.base 1 :=
  ((h.valid.left.mat.shift (h.flat_near t .nrefl)).comp (h.flat_good t) le_top).adj

lemma extend_good : Good c.p ⊤ (extend P C R) (pair R.base 0) 1 := by
  unfold extend plant st rsp bindings
  ujet! [h.flat_good t, h.pull_good t]
  · exact (h.base_bound t).vpair (by trop)
  · rw [fst_pair]; exact .nrefl

lemma extend_zero (hz : z ≈⟦c.p⟧ R.base) :
    extend P C R (pair z 0) = flat C R z := by
  simp only [extend, fst_pair, snd_pair, uclm_zero_input]
  rw [← h.flat_bud t hz, plant_eta]

variable {y : Ul WindowN}

lemma extend_near (hy : y ≈⟦c.p⟧ pair R.base 0) :
    extend P C R y ≈⟦c.p⟧ x := by
  refine ((h.extend_good t).vcont hy).ntrans ?_
  rw [h.extend_zero t .nrefl]
  exact h.flat_near t .nrefl

lemma src_good : Good c.p ⊤ (src P C R) (pair R.base 0) 1 :=
  (h.valid.left.good.shift (h.extend_near t .nrefl)).comp (h.extend_good t) le_top

lemma dst_good : Good c.p ⊤ (dst P C R) (pair R.base 0) 1 :=
  (h.valid.right.good.shift (h.extend_near t .nrefl)).comp (h.extend_good t) le_top

lemma physical (hy : y ≈⟦c.p⟧ pair R.base 0) :
    Sails T y.fst.fst .past .future (src P C R y) (dst P C R y) (fee P C R y) ∧ Cts (fee P C R) y := by
  have n := hy.nfst
  rw [fst_pair] at n
  have s : rsp (extend P C R y) = y.fst.fst := by
    simp only [extend, rsp_plant]
    rw [flat, h.board (t.approach n), rsp_raw, snd_pair]
  have live : Live c x (extend P C R y) := by
    simp only [Live, extend, fst_plant]
    rw [flat, h.board (t.approach n), fst_raw, fst_pair, snd_pair, fst_pair]
    exact ⟨rfl, t.filled⟩
  have a := (h.passes (h.extend_near t hy) live).wet
  rw [← s]
  exact ⟨a.wet, a.cont.comp ((h.extend_good t).shift hy).cts⟩

lemma normal_dir (hz : z ≈⟦c.p⟧ R.base) (v : Ul Pair) :
    bud (ud (extend P C R) (pair z 0) (pair 0 v)) = uclm (pull P C R z) v := by
  have e y (_ : y ≈⟦c.p⟧ pair R.base (0 : Ul Pair)) :
      bud (extend P C R y) = uclm (pull P C R y.fst) y.snd := bud_plant ..
  have n : pair z (0 : Ul Pair) ≈⟦c.p⟧ pair R.base 0 := hz.npair .nrefl
  have d := ud_match c.small_p e n (pair 0 v) (by
    unfold bud
    udpair [h.extend_good t, h.pull_good t]
    · exact n
    · rw [fst_pair]; exact hz)
  simpa only [fst_pair, snd_pair, uclm_zero_input, zero_add, bud] using d

lemma normal (hz : z ≈⟦c.p⟧ R.base) (v : Ul Pair) :
    (ud (src P C R) (pair z 0) (pair 0 v)).fst.snd = v ∧
    (ud (dst P C R) (pair z 0) (pair 0 v)).fst.snd = uclm (mat P C R z) v := by
  unfold src dst
  udiff [h.valid.left.good, h.valid.right.good, h.extend_good t]
  · have n := h.flat_near t hz
    have b := h.flat_bud t hz
    rw [h.extend_zero t hz, (h.valid.left.normal n b).push, (h.valid.right.normal n b).push,
      h.normal_dir t hz, mat, Panel.mat, umul_apply]
    exact ⟨uapply_adj_apply (h.valid.left.det n b) v, rfl⟩
  · exact hz.npair .nrefl
  · exact h.extend_near t (hz.npair .nrefl)

lemma det (hz : z ≈⟦c.p⟧ R.base) : udet (mat P C R z) = 1 :=
  (h.valid.shift (h.flat_near t hz)).det (h.flat_bud t hz)

lemma aim :
    un (mat P C R R.base - std Pair.rot α) ≼⟦c.g⟧ c.s Focus.precision :=
  ((h.accuracy t.dist).nmap (h.valid.mat.gauge c.pg) (margin c)).ntrans
    (h.rotate.trans (slack c))

/-- Activation in the exterior coordinates. -/
lemma activated :
    (uclm (uadj (mat P C R R.base) * ud (mat P C R) R.base Window.ey)
      (std Pair.e₁)).fst ≍⟦c.p⟧ 1 := by
  have m : mat P C R R.base ≈⟦c.p⟧ P.mat x :=
    h.valid.mat.vcont (h.flat_near t .nrefl)
  have dm : ud (mat P C R) R.base Window.ey ≈⟦c.p⟧ ud P.mat x es := by
    unfold mat flat
    udiff [h.valid.mat, h.lift]
    · exact h.valid.mat.vdiff es_bound (h.flat_near t .nrefl) (h.lift_y t.close)
    · exact t.close
    · exact h.flat_near t .nrefl
  suffices e : (uclm (uadj (mat P C R R.base) * ud (mat P C R) R.base Window.ey)
      (std Pair.e₁)).fst ≈⟦c.p⟧ P.active x by trop [e, h.active]
  unfold Panel.active uadj
  vgrade [m, dm, h.valid.mat.val, h.valid.mat.vbound es_bound]

lemma planar_eq {W} (a : Generates T c C R W) (hz : z ≈⟦c.p⟧ R.base) :
    src P C R (pair z 0) = dock z.snd.fst (-(planar T c R W).inGrad z) 0 ∧
    dst P C R (pair z 0) = dock z.snd.snd ((planar T c R W).outGrad z) 0 := by
  have neg (u v : Ul ℝ) : -pair u v = pair (-u) (-v) := by transfer; rfl
  rw [Cal.inGrad, Cal.outGrad, a.wy hz, a.wi hz, a.wz hz, a.wj hz, neg]
  rw [src, dst, h.extend_zero t hz, flat, h.left (t.approach hz), h.right (t.approach hz)]
  simp only [inlet, outlet, snd_pair, and_self]

lemma finish (hT : T.Good) (sign : SignOK C R) :
    ∃ f : Focus, f.Valid T α ∧ f.s = c.s := by
  obtain ⟨W, a⟩ := h.action t
  have center : (planar T c R W).Wz R.base ≺⟦⊥⟧ 1 := by
    rw [a.wz .nrefl]
    exact h.center t
  let f : Focus := {
    toCal := planar T c R W
    src := src P C R
    dst := dst P C R
    fee := fee P C R
    mat := mat P C R }
  refine ⟨f, ?_, rfl⟩
  exact {
    toValid := h.valid_planar t a sign hT
    spin := rfl
    par := rfl
    src := (h.src_good t).gauge c.pg
    dst := (h.dst_good t).gauge c.pg
    mat := (h.mat_good t).gauge c.pg
    wet := fun hy => h.physical t (hy.mono c.pg)
    center := center
    planar := fun hz => h.planar_eq t a (hz.mono c.pg)
    normal := fun hz => h.normal t (hz.mono c.pg)
    det := fun hz => h.det t (hz.mono c.pg)
    aim := h.aim t
    active := (h.activated t).mono c.pg
  }

end Built

end Calibration

/-- From prepared panel and scalar tuning to calibrated passage. -/
public theorem spec : Spec := by
  intro _ T hT c tune α prep
  obtain ⟨_, _, _, h⟩ := construct prep
  obtain ⟨_, t, sign⟩ := h.choose hT tune
  exact h.finish t hT sign

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Finale
