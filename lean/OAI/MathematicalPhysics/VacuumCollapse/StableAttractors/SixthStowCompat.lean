module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowCompatibility
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp

-- internal

/-!
# Compatibility on closed regions (V E1)

Pulling the equation and gauge residual between the cylinders on a
possibly closed domain where they match. `Frozen.Corresponds` is
a general tool for transferring zero-equation properties.
`Bare` and `Compatible.corresponds` specialize to the region (such as
overlap) where only the prescribed gauge and the effective scale remain
(no actuators).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
set_option autoImplicit false

open ER Set Filter Topology

namespace Cyl
open scoped Price

/-! ## Pullbacks across the overlap -/

variable {x : X 4} {s : Side}

private lemma germ_cross (hx : x ∈ over) :
    (cross s.other ∘ cross s) =ᶠ[𝓝 x] id := /-impl-/ by
  filter_upwards [continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds (over_rad hx))]
    with y hy
  exact cross_cross hy

lemma pullCov_cross (hx : x ∈ over) (v : VecF) :
    pullCov (cross s) (pullCov (cross s.other) v) x = v x := /-impl-/ by
  have h₁ := over_rad hx
  have h₂ := over_rad (cross_over (s := s) hx)
  rw [← pullCov_comp (cross_cAt h₂.1).diff1 (cross_cAt h₁.1).diff1,
    pullCov_congr (germ_cross hx) rfl, pullCov_id]

lemma pullVec_cross (hx : x ∈ over) (v : VecF) :
    pullVec (cross s) (pullVec (cross s.other) v) x = v x := /-impl-/ by
  have h₁ := over_rad hx
  have h₂ := over_rad (cross_over (s := s) hx)
  rw [← pullVec_comp (cross_cAt h₂.1).diff1 (cross_cAt h₁.1).diff1,
    pullVec_congr (germ_cross hx) rfl, pullVec_id]

lemma pullTen_cross (hx : x ∈ over) (v : TenF) :
    pullTen (cross s) (pullTen (cross s.other) v) x = v x := /-impl-/ by
  have h₁ := over_rad hx
  have h₂ := over_rad (cross_over (s := s) hx)
  rw [← pullTen_comp (cross_cAt h₂.1).diff1 (cross_cAt h₁.1).diff1,
    pullTen_congr (germ_cross hx) rfl, pullTen_id]

lemma pullConn_cross (hx : x ∈ over) (v : ConnF) :
    pullConn (cross s) (pullConn (cross s.other) v) x = v x := /-impl-/ by
  have h₁ := over_rad hx
  have h₂ := over_rad (cross_over (s := s) hx)
  rw [← pullConn_comp (cross_cAt h₂.1) (cross_cAt h₁.1) (cross_det h₂) (cross_det h₁),
    pullConn_congr (germ_cross hx) rfl, pullConn_id]

variable {i e : Settings}

lemma Compatible.conn_inner (h : Compatible i e) (hx : x ∈ over) :
    i.conn x = pullConn (cross .inner) e.conn x := /-impl-/
  (pullConn_cross (s := .inner) hx _).symm.trans
    (pullConn_congr EventuallyEq.rfl (h.conn _ (cross_over hx)).symm)

lemma Compatible.T_inner (h : Compatible i e) (hx : x ∈ over) :
    i.T x = pullVec (cross .inner) e.T x := /-impl-/
  (pullVec_cross (s := .inner) hx _).symm.trans
    (pullVec_congr EventuallyEq.rfl (h.T _ (cross_over hx)).symm)

lemma Compatible.b_inner (h : Compatible i e) (hx : x ∈ over) :
    i.b x = pullCov (cross .inner) e.b x := /-impl-/
  (pullCov_cross (s := .inner) hx _).symm.trans
    (pullCov_congr EventuallyEq.rfl (h.b _ (cross_over hx)).symm)

/-! ## Fixed connection -/

open Real.smoothTransition

lemma fixConn_eq (ha : 0.3 ≤ rad x) (hb : rad x ≤ 1.2) :
    fixConn .outer x = pullConn (cross .outer) (fixConn .inner) x := /-impl-/ by
  simp only [fixConn]
  rw [one_of_one_le (by price), one_of_one_le (by price), one_smul, one_smul]

lemma fixConn_over (hx : x ∈ over) :
    fixConn .outer x = pullConn (cross .outer) (fixConn .inner) x := /-impl-/
  fixConn_eq ((by norm_num : (0.3 : ℝ) ≤ 0.5).trans hx.1) (hx.2.trans (by norm_num))

lemma fixConn_zero (hx : rad x ≤ 0.2 ∨ 1.3 ≤ rad x) :
    fixConn .outer x = 0 := /-impl-/ by
  simp only [fixConn]
  rcases hx with hx | hx
  · rw [zero_of_nonpos (by price), zero_smul]
  · rw [zero_of_nonpos (show (1.3 - rad x) * 10 ≤ 0 by price), zero_smul, smul_zero]

lemma fixConn_periodic (s : Side) (L : ℝ) : Periodic (fixConn s) L := /-impl-/ by
  intro x
  cases s
  · rfl
  have hr : rad (x + X.cons L 0) = rad x := rad_echo .inner L x
  have hp : pullConn (cross .outer) 0 (x + X.cons L 0) = pullConn (cross .outer) 0 x :=
    congrFun (shift_pullConn (cross_tick .outer L) 0) x
  simp only [fixConn, hr, hp]

lemma fixConn_smooth (s : Side) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fixConn s) := /-impl-/ by
  cases s
  · exact contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx' : rad x ∈ Icc (0.2 : ℝ) 1.3
  · have hx : rad x ∈ Ioo (0 : ℝ) 1.5 := ⟨by price [hx'.1], by price [hx'.2]⟩
    have hr := rad_cAt (k := ⊤) hx.1
    simp only [fixConn]
    exact ContDiffAt.smul
      (Real.smoothTransition.contDiffAt.comp _
        ((hr.sub contDiffAt_const).mul contDiffAt_const))
      (ContDiffAt.smul
        (Real.smoothTransition.contDiffAt.comp _
          ((contDiffAt_const.sub hr).mul contDiffAt_const))
        (cAt_pullConn (cross_cAt hx.1) (cross_det hx) contDiffAt_const))
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [continuous_rad.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx')]
      with y hy
    exact fixConn_zero (Or.imp le_of_not_ge le_of_not_ge (not_and_or.mp hy))

end Cyl

namespace ER

/-- Low regularity sufficient for transferring equations. -/
structure Frozen.BasicOn (s : Frozen) (g : TenF) (D : Set (X 4)) : Prop where
  field : COn 2 g D
  aux : COn 1 s.a D
  temporal : ∀ x ∈ D, Temporal (tensor g x)

/-- Compatibility of two frozen systems on region D.
`φ` maps D into D'. -/
structure Frozen.Corresponds (s t : Frozen) (g h : TenF) (D D' : Set (X 4)) (φ : VecF) :
    Prop where
  left : s.BasicOn g D
  right : t.BasicOn h D'
  thick : D ⊆ closure (interior D)
  maps : MapsTo φ D D'
  smooth : COn 3 φ D
  jacobian : ∀ x ∈ D, (jac φ x).det ≠ 0
  field : EqOn g (pullTen φ h) D
  aux : EqOn s.a (pullAux φ t.a) D
  lam : EqOn s.lam (t.lam ∘ φ) D
  f : EqOn s.f (pullTen φ t.f) D

/-- Bare settings. No cap stress, gauge responses, constraint terms.
The scale may be independent of the settings object. -/
structure Frozen.Bare (s : Frozen) (i : Settings) (D : Set (X 4))
    (l : ScalF) (Λ : ℝ) : Prop where
  reg : COn 1 l D
  a : ∀ x ∈ D, s.a x = Raw.aux (grad4 l x) (i.conn x) (i.T x) (i.b x)
  lam : ∀ x ∈ D, s.lam x = Λ * Real.exp (2 * l x)
  f : ∀ x ∈ D, s.f x = 0

variable {s t : Frozen} {g h : TenF} {D D' : Set (X 4)} {φ : VecF} {x : X 4}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : X 4 → E}

-- begin internal

private lemma matchJets {k : ℕ∞} (hd : D ⊆ closure (interior D))
    (hu : COn k u D) (hv : COn k v D) (e : EqOn u v D) (hx : x ∈ D) :
    JEq x k u v :=
  JEq.of_closure (hu x hx) (hv x hx) (closure_mono (interior_mono (fun _ hy => e hy)) (hd hx))

-- end internal

lemma grad4_eqOn (hd : D ⊆ closure (interior D))
    (hu : COn 1 u D) (hv : COn 1 v D) (e : EqOn u v D) :
    EqOn (grad4 u) (grad4 v) D := /-impl-/
  fun _ hx => funext fun i => (matchJets hd hu hv e hx).jets [i] le_rfl

lemma hes4_eqOn (hd : D ⊆ closure (interior D))
    (hu : COn 2 u D) (hv : COn 2 v D) (e : EqOn u v D) :
    EqOn (hes4 u) (hes4 v) D := /-impl-/
  fun _ hx => funext fun i => funext fun j => (matchJets hd hu hv e hx).jets [i, j] le_rfl

end

lemma input_eqOn (hd : D ⊆ closure (interior D))
    (hg : COn 2 g D) (hh : COn 2 h D)
    (hs : COn 1 s.a D) (ht : COn 1 t.a D)
    (e : EqOn g h D) (ea : EqOn s.a t.a D) (el : EqOn s.lam t.lam D)
    (ef : EqOn s.f t.f D) :
    EqOn (s.input g) (t.input h) D := /-impl-/ by
  intro x hx
  simp only [Frozen.input, Frozen.data, e hx,
    grad4_eqOn hd (hg.lower (by decide)) (hh.lower (by decide)) e hx,
    hes4_eqOn hd hg hh e hx, ea hx, grad4_eqOn hd hs ht ea hx, el hx, ef hx]

lemma normalizer_ne_zero {m : Ten ℝ} (h : Temporal (unpack m)) : normalizer m ≠ 0 := /-impl-/ by
  have hu : unpack (invTen m) = Mat.inv (unpack m) :=
    unpack_pack_eq h.lorentz.symm.inv
  have hv := h.neg
  rw [dtCov, ← axis_pi, Mat.bil_axis_axis] at hv
  rw [normalizer, hu]
  exact inv_ne_zero hv.ne

namespace Frozen.Corresponds

variable (e : s.Corresponds t g h D D' φ)
include e

lemma input (hx : x ∈ D) :
    s.input g x = (pullFrozen φ t).input (pullTen φ h) x := /-impl-/
  input_eqOn e.thick e.left.field
    (fun y hy => cAt_pullTen (e.smooth y hy) (e.right.field _ (e.maps hy)))
    e.left.aux
    (fun y hy => cAt_pullAux (e.smooth y hy) (e.jacobian y hy) (e.right.aux _ (e.maps hy)))
    e.field e.aux e.lam e.f hx

lemma C (hx : x ∈ D) :
    s.C g x = pullCov φ (t.C h) x := /-impl-/ by
  rw [← C_pull ((e.smooth _ hx).lower (by decide)) (e.jacobian _ hx)
      ((e.right.field _ (e.maps hx)).lower (by decide))
      (e.right.temporal _ (e.maps hx)).lorentz.det]
  exact congrArg (fun j => j.C j.u) (e.input hx)

lemma stress (hx : x ∈ D) :
    s.stress g x = pullTen φ (t.stress h) x := /-impl-/ by
  rw [← stress_pull (e.smooth _ hx) (e.jacobian _ hx)
      (e.right.field _ (e.maps hx)) (e.right.temporal _ (e.maps hx)).lorentz.det
      (e.right.aux _ (e.maps hx))]
  exact congrArg (fun j => j.stress j.u) (e.input hx)

lemma C_zero (hx : x ∈ D) :
    s.C g x = 0 ↔ t.C h (φ x) = 0 := /-impl-/ by
  have hd : (jac φ x).tp.det ≠ 0 := by simpa using e.jacobian _ hx
  rw [e.C hx, pullCov, ← Mat.mv_zero (jac φ x).tp, Mat.mv_injective hd |>.eq_iff,
    Mat.mv_zero]

lemma F_zero (hx : x ∈ D) :
    s.F g x = 0 ↔ t.F h (φ x) = 0 := /-impl-/ by
  have hz : s.reduce g x = pullTen φ (t.reduce h) x := by
    rw [← reduce_pull (e.smooth _ hx) (e.jacobian _ hx)
      (e.right.field _ (e.maps hx)) (e.right.temporal _ (e.maps hx)).lorentz.det
      (e.right.aux _ (e.maps hx))]
    exact congrArg (fun j => j.reduced j.u) (e.input hx)
  simpa only [F_eq_reduce, smul_eq_zero, normalizer_ne_zero (e.left.temporal _ hx),
      normalizer_ne_zero (e.right.temporal _ (e.maps hx)), false_or,
      hz, pullTen_eq] using map_eq_zero_iff _ (pullSym_injective (e.jacobian _ hx))

end Frozen.Corresponds

section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {cs : List (Channel ι E)}

lemma responseRep_eq_zero {t L : ℝ} {x : X 4}
    (h : ∀ m : ℤ, ∀ c ∈ cs, x + X.cons (m * L) 0 ∉ tsupport c.act)
    (u : X 4 → ι → ℝ) :
    responseRep t L cs u x = 0 := /-impl-/ by
  unfold responseRep
  exact (response_zero_near _ (by
    simpa only [Int.cast_neg, neg_mul, shiftBlock] using h (-⌊(x 0 - t) / L⌋))).self_of_nhds

lemma responseRep_out {t L : ℝ} {k : ℕ∞} {W : Set (X 4)} {d : ℝ}
    (hc : ∀ c ∈ cs, c.Good k W d)
    (hx : ∀ m : ℤ, x + X.cons (m * L) 0 ∉ W) (u) :
    responseRep t L cs u x = 0 := /-impl-/
  responseRep_eq_zero (fun m c hm ht => hx m ((hc c hm).actSupp ht)) u

end

/-- If no scale channels are used, the repeated law is bare on D
when D is disjoint from all actuator windows. -/
lemma Settings.Channels.repeated_bare {i : Settings} {k : ℕ∞} {W : Set (X 4)} {d : ℝ}
    (h : i.Channels k W d) (hscale : i.scale = []) (t L : ℝ)
    (hd : ∀ x ∈ D, ∀ n : ℤ, x + X.cons (n * L) 0 ∉ W)
    (hl : COn 1 i.ell D) (hf : ∀ x ∈ D, i.f x = 0) (g : TenF) :
    ((i.repeated t L).freeze g).Bare i D i.ell i.Lambda := /-impl-/ by
  refine ⟨hl, ?_, ?_, ?_⟩
  · intro x hx
    rw [h.rep_a hscale, responseRep_out h.gauge (hd x hx), add_zero]
  · intro x hx
    change i.base.lam x * Real.exp (2 * 0) = _
    rw [mul_zero, Real.exp_zero, mul_one]
    rfl
  · intro x hx
    let q := (i.repeated t L).C g
    change i.f x + responseRep t L i.cap g x - responseRep t L i.constraint q x = 0
    rw [hf x hx, responseRep_out h.cap (hd x hx),
      responseRep_out h.constraint (hd x hx), add_zero, sub_zero]

section
variable {i j : Settings} {l l' : ScalF} {Λ : ℝ}

lemma Frozen.Bare.corresponds (hs : s.Bare i D l Λ) (ht : t.Bare j D' l' Λ)
    (hd : D ⊆ closure (interior D)) (hm : MapsTo φ D D')
    (hφ : COn 3 φ D) (hj : ∀ x ∈ D, (jac φ x).det ≠ 0)
    (hc : EqOn i.conn (pullConn φ j.conn) D)
    (hT : EqOn i.T (pullVec φ j.T) D)
    (hb : EqOn i.b (pullCov φ j.b) D)
    (hl : EqOn l (l' ∘ φ) D)
    (hs' : s.BasicOn g D) (ht' : t.BasicOn h D')
    (hg : EqOn g (pullTen φ h) D) :
    s.Corresponds t g h D D' φ := /-impl-/ by
  refine ⟨hs', ht', hd, hm, hφ, hj, hg, ?_, ?_, ?_⟩
  · have ha : COn 1 (l' ∘ φ) D := fun x hx =>
      (ht.reg _ (hm hx)).chain ((hφ x hx).lower (by decide))
    intro x hx
    rw [hs.a x hx, grad4_eqOn hd hs.reg ha hl hx,
      pull_cov_grad ((hφ x hx).diff (by decide)) (ht.reg _ (hm hx)).diff1,
      hc hx, hT hx, hb hx]
    unfold pullAux pullCov pullConn pullVec
    simp only [Function.comp_apply, ht.a _ (hm hx)]
    rfl
  · intro x hx
    rw [hs.lam x hx, Function.comp_apply, ht.lam _ (hm hx), hl hx]
    rfl
  · intro x hx
    rw [hs.f x hx, pullTen_eq, ht.f _ (hm hx), map_zero]

end
end ER

namespace Cyl

/-- Transfer on the overlap for bare systems. -/
lemma Compatible.corresponds {i e : Settings} (c : Compatible i e)
    {s t : Frozen} {g h : TenF} {D D' : Set (X 4)} {l l' : ScalF} {Λ : ℝ}
    (hs : s.Bare e D l Λ) (ht : t.Bare i D' l' Λ)
    (hd : D ⊆ closure (interior D))
    (ho : D ⊆ over) (hm : MapsTo (cross .outer) D D')
    (hl : EqOn l (l' ∘ cross .outer) D)
    (hs' : s.BasicOn g D) (ht' : t.BasicOn h D')
    (hg : EqOn g (pullTen (cross .outer) h) D) :
    s.Corresponds t g h D D' (cross .outer) := /-impl-/
  hs.corresponds ht hd hm
    (fun _ hx => cross_cAt (over_rad (ho hx)).1)
    (fun _ hx => cross_det (over_rad (ho hx)))
    (fun _ hx => c.conn _ (ho hx))
    (fun _ hx => c.T _ (ho hx))
    (fun _ hx => c.b _ (ho hx))
    hl hs' ht' hg

end Cyl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
