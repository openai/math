module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell.Shard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell

open scoped Names

open_stabilization_methods

/-!
# Shell analysis: substituting view traces

Playback is the emitter evaluated at a view path along the ray,
and the variation also uses a path of view directions. We support:

* parameters throughout, even in the tape;
* fixed or varying rates in the variation (the former gives the
  sharp exponents);
* great freedom in constructing the paths — for example, they can
  use an auxiliary smooth field matching a low-regularity one in
  just the needed jets.

We only use ordinary linearization, even in applications built
upon many derivatives: these derivatives are taken via parameters,
not via repeated linearization.

This file gives estimates off the ray and in wedge weights,
and converts the single-page high order cancellation to a pointwise
residual estimate in the wedge.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

section

open Capsule

variable {θ : Turf}
local notation "FF" => V 4 → Ten ℝ

/-! ## Playback and its leading term -/

section

variable (c : Capsule) (g v : Packet θ)

abbrev eye (g : Packet θ) := g.i.view
abbrev deye (g v : Packet θ) := g.i.dview v.i

def head : FF :=
  JP c.S.r c.P g.i.J (fun k => Dv θ.L (g.tape k))

def dhead : FF :=
  JP c.S.r c.P (g.i.dJ v.i) (fun k => Dv θ.L (g.tape k))
    + head c {g with tape := v.tape}

variable [Engine]

def sound (ch : Channel) : FF :=
  match ch with
  | .full => c.cusp g ∘ g.chart
  | .error => c.cusp g ∘ g.chart - head c g

def dsound (ch : Channel) : FF :=
  match ch with
  | .full => c.followCusp g v
  | .error => c.followCusp g v - dhead c g v

end

/-! ## Identities, support -/

structure SetUp (c : Capsule) (g : Packet θ) : Prop where
  valid : θ.Valid
  sector : c.S.Valid
  period : 0 < c.P
  rates : g.i.r = c.S.r
  well (t) : (eye g t).Well c.cut
  central (x) : x ∈ c.S.domain → ‖sp (g.chart x)‖ < 0.6
  diff : Differentiable ℝ (eye g)

def hit (c : Capsule) (p : Tape) (x : V 4) : Prop :=
  ∃ k, sp (c.S.r.unroll (k * c.P) x) ∈ tsupport (p k)

namespace SetUp

section
open scoped SmoothBranching.Ultra.UPar

variable [Engine] [EmitAPI] {c : Capsule} {g : Packet θ} (h : SetUp c g)

lemma cusp (x : V 4) :
    c.cusp g x = emit θ c.cut c.P g.tape (x, eye g (x 0)) := by
  simpa only [tx_sp] using! EmitAPI.play g.i c.cut c.P g.tape (x 0) (sp x)

include h

lemma dcusp (v : Packet θ) (x : V 4) :
    c.dcusp g v x =
      fderiv ℝ (emit θ c.cut c.P g.tape) (x, eye g (x 0)) (0, deye g v (x 0)) +
      emit θ c.cut c.P v.tape (x, eye g (x 0)) := by
  simpa only [tx_sp] using! EmitAPI.dplay h.valid h.period g.tape v.tape
    (i := g.i) (v := v.i) (h.well (x 0)) (sp x)

lemma emit_diff (t : ℝ) (x : V 4) :
    DifferentiableAt ℝ (emit θ c.cut c.P g.tape) (x, eye g t) := by
  have r : Reach θ 1 0.001 :=
    ⟨by norm_num, le_rfl, by upar at h.valid.tower⟩
  exact (EmitAPI.cd h.valid h.period (Or.inl r) (h.well t) x).differentiableAt (by simp)

lemma follow (v : Packet θ) (x : V 4) :
    c.followCusp g v x =
      fderiv ℝ (emit θ c.cut c.P g.tape) (g.chart x, eye g (x 0))
        (v.move x, deye g v (x 0))
      + pulse c v.tape x (eye g (x 0)) := by
  let z := g.chart x
  let L : V 4 →L[ℝ] ℝ := .proj 0
  have he := ((h.emit_diff (z 0) z).hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk
    ((h.diff _).hasFDerivAt.comp z L.hasFDerivAt))).fderiv
  have hv : L (v.move x) = 0 := rfl
  unfold followCusp
  rw [h.dcusp, show c.cusp g =
    (emit θ c.cut c.P g.tape) ∘ (fun y => (id y, (eye g ∘ L) y)) from funext cusp]
  rw [he, add_right_comm]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv, map_zero]
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  rfl

lemma sound_eq (ch) (x : V 4) :
    sound c g ch x = total ch c g.tape x (eye g (x 0)) := by
  have e : (c.cusp g ∘ g.chart) x = pulse c g.tape x (eye g (x 0)) :=
    cusp (g := g) (c := c) (g.chart x)
  have r : (eye g (x 0)).r = c.S.r := h.rates
  have d : head c g x = lead c g.tape x (eye g (x 0)) := by
    simp only [head, lead, JP, jp, r]
    rfl
  cases ch with
  | full => exact e
  | error => exact congrArg₂ (· - ·) e d

lemma pulse_deriv (v : Packet θ) (x : V 4) :
    let w := eye g (x 0)
    let v₁ := deye g v (x 0)
    HasDerivAt (fun t : ℝ => pulse c g.tape x (w + t • v₁))
      (c.followCusp g v x - pulse c v.tape x w) 0 := by
  intro w v₁
  have e (t : ℝ) : shot (w + t • v₁) x = g.chart x + t • v.move x := by
    change tx (x 0) ((w.frame + t • v₁.frame).X (sp x)) =
      tx (x 0) (w.frame.X (sp x)) + t • tx 0 (v₁.frame.X (sp x))
    rw [(Slot.lin_X _).map_add, (Slot.lin_X _).map_smul, ← tx_smul, ← tx_add, mul_zero, add_zero]
  have s : HasDerivAt (fun t : ℝ => (g.chart x + t • v.move x, w + t • v₁)) (v.move x, v₁) 0 := by
    apply HasDerivAt.prodMk
    · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (v.move x)).const_add (g.chart x)
    · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₁).const_add w
  rw [h.follow, add_sub_cancel_right]
  simp_rw [pulse, e]
  refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ s
  simpa using (h.emit_diff (x 0) (g.chart x)).hasFDerivAt

omit [Engine] [EmitAPI] in
private lemma jp_formula {R : ℝ} (hR : 0 < R) (hl : Loaded c θ R g.tape)
    {x : V 4} (hx : sp x ≠ 0) :
    ∃ z : V 2, ∀ J,
      JP c.S.r c.P J (fun k => Dv θ.L (g.tape k)) x = J (x 0) *ᵥ z := by
  obtain ⟨I, hb⟩ := h.sector.wvalid.box_at h.period hR (x := x) (.of_forall hx)
  have b := ev_const.mp hb
  let n := c.S.pageBase c.P x
  let z (k : ℤ) : V 2 := c.S.r.msg (x 0 - k * c.P) *ᵥ
    Dv θ.L (g.tape k) (sp (c.S.r.unroll (k * c.P) x))
  refine ⟨∑ j ∈ I, z (n + j), fun J => ?_⟩
  rw [Matrix.mulVec_sum]
  apply sum_offsets (f := fun k => J (x 0) *ᵥ z k)
  intro k hk
  have e : sp (c.S.r.unroll (k * c.P) x) ∉ tsupport (Dv θ.L (g.tape k)) :=
    fun e => hk (b.germ.self_of_nhds k (hl.box k (tsupport_Dv_subset _ _ e)))
  simp [z, image_eq_zero_of_notMem_tsupport e]

omit [Engine] [EmitAPI] in
lemma lead_deriv [TransportAPI] {R : ℝ} (hR : 0 < R) (hl : Loaded c θ R g.tape)
    {v : Packet θ} (hv : v.i.r = 0) {x : V 4} (hx : sp x ≠ 0) :
    let w := eye g (x 0)
    let v₁ := deye g v (x 0)
    HasDerivAt (fun t : ℝ => lead c g.tape x (w + t • v₁))
      (dhead c g v x - lead c v.tape x w) 0 := by
  intro w v₁
  have eg : w.r = c.S.r := h.rates
  have el : lead c v.tape x w = head c {g with tape := v.tape} x := by
    simp only [lead, eg, head, JP, jp]
    rfl
  have ev (t : ℝ) : (w + t • v₁).r = c.S.r := by
    change w.r + t • v.i.r = _
    simp [eg, hv]
  obtain ⟨z, hz⟩ := h.jp_formula hR hl hx
  rw [el, dhead, Pi.add_apply, add_sub_cancel_right, hz]
  simp_rw [lead, ev, hz]
  have dw : HasDerivAt (fun t : ℝ => w + t • v₁) v₁ 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₁).const_add w
  have j : HasDerivAt (fun t : ℝ => (w + t • v₁).J) (fderiv ℝ View.J w v₁) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := View.J) (l' := fderiv ℝ View.J w) ?_ dw
    simpa using ((TransportAPI.smooth h.valid (h.well (x 0)).toFine).cd_J.differentiableAt
      (by simp)).hasFDerivAt
  exact ((mulVecB.flip z).hasFDerivAt.comp_hasDerivAt _ j)

/-- Only the base tape contribution. -/
lemma dsound_eq [TransportAPI] {R : ℝ} (hR : 0 < R) (hl : Loaded c θ R g.tape)
    (ch : Channel) (v : Packet θ) (hv : ch = .error → v.i.r = 0)
    {x : V 4} (hx : sp x ≠ 0) :
    dsound c g v ch x - total ch c v.tape x (eye g (x 0)) =
      deriv (fun t : ℝ => total ch c g.tape x (eye g (x 0) + t • deye g v (x 0))) 0 := by
  cases ch with
  | full => exact (h.pulse_deriv v x).deriv.symm
  | error =>
    have hp := (h.pulse_deriv v x).sub (h.lead_deriv hR hl (hv rfl) hx)
    simp only [dsound, Pi.sub_apply, total, haze]
    rw [sub_sub_sub_comm]
    exact hp.deriv.symm

lemma off [FlashAPI] {p : Tape} (hp : Fed θ c.P p)
    {x : V 4} (hc : ‖sp (g.chart x)‖ < 0.6) (he : ¬ hit c p x) :
    emit θ c.cut c.P p (g.chart x, eye g (x 0)) = 0 ∧
    fderiv ℝ (emit θ c.cut c.P p) (g.chart x, eye g (x 0)) = 0 := by
  have hu : On c x (eye g (x 0)) := ⟨h.valid, h.period, h.well _, hc⟩
  have eqr : (eye g (x 0)).r = c.S.r := h.rates
  have e (k : ℤ) : flash θ c.cut (k * c.P) (p k) =ᶠ[𝓝 (g.chart x, eye g (x 0))] 0 :=
    hu.flash_zero (by rw [eqr]; exact fun e => he ⟨k, e⟩)
  have z := EmitAPI.sum h.valid h.period hp hc.le (h.well (x 0))
  rw [← z.1.tsum_eq, ← z.2.tsum_eq]
  simp_rw [fun k => (e k).self_of_nhds, fun k => (e k).fderiv_eq (𝕜 := ℝ)]
  simp

lemma vanish [FlashAPI] (hp : Fed θ c.P g.tape)
    {x : V 4} (hc : ‖sp (g.chart x)‖ < 0.6) (he : ¬ hit c g.tape x) :
    c.cusp g (g.chart x) = 0 := by
  rw [cusp]
  exact (h.off hp hc he).1

lemma dvanish [FlashAPI] (hp : Fed θ c.P g.tape)
    {v : Packet θ} (hq : Fed θ c.P v.tape)
    {x : V 4} (hc : ‖sp (g.chart x)‖ < 0.6)
    (he : ¬ hit c g.tape x) (hf : ¬ hit c v.tape x) :
    c.dcusp g v (g.chart x) = 0 ∧ c.followCusp g v x = 0 := by
  have z := (h.off hp hc he).2
  have w := (h.off hq hc hf).1
  rw [h.dcusp, h.follow, show g.chart x 0 = x 0 from rfl, z, w,
    show pulse c v.tape x (eye g (x 0)) = 0 from w]
  simp

end
end SetUp

section

variable {c : Capsule} {x : V 4}

lemma jp_zero (θ : Turf) {p : Tape} (h : ¬ hit c p x) (J) :
    JP c.S.r c.P J (fun k => Dv θ.L (p k)) x = 0 := by
  have e (k : ℤ) : sp (c.S.r.unroll (k * c.P) x) ∉ tsupport (Dv θ.L (p k)) :=
    fun e => h ⟨k, tsupport_Dv_subset _ _ e⟩
  simp_rw [JP, jp, fun k => image_eq_zero_of_notMem_tsupport (e k)]
  simp

lemma ahead {p : Tape} (hs : c.S.Valid)
    (hc : ∀ k, Clears c.S.r c.S.lo (p k)) (h : hit c p x) :
    c.S.ρ (sp x) * (c.S.lo + 5) ≤ sp x 0 := by
  obtain ⟨k, hk⟩ := h
  have e : (c.S.lo + 5) * c.S.ρ (sp (c.S.r.unroll (k * c.P) x))
      ≤ sp (c.S.r.unroll (k * c.P) x) 0 := hc k _ hk
  rw [hs.unroll_ρ, hs.unroll_sp, Pi.mul_apply, Rates.scale_zero,
    mul_comm (c.S.lo + 5), mul_assoc] at e
  exact le_of_mul_le_mul_left e (inv_pos.mpr (Rates.d_pos ..))

lemma miss {p : Tape} (hs : c.S.Valid) (hc : ∀ k, Clears c.S.r c.S.lo (p k))
    (hx : x ∈ c.S.lower) : ¬ hit c p x := by
  intro h
  exact hx.2.2.2.not_ge ((mul_le_mul_of_nonneg_left (show c.S.lo ≤ c.S.lo + 5 by linarith)
    (hs.ρ_nonneg _)).trans (ahead hs hc h))

lemma miss_ray {p : Tape} {R : ℝ} (hp : Loaded c θ R p) (hR : 0 < R)
    (hx : sp x = 0) : ¬ hit c p x := by
  rintro ⟨k, h⟩
  rw [sp_unroll, hx, mul_zero] at h
  exact (inv_pos.mpr hR).not_ge (by simpa using (hp.box k h).1.1)

lemma off_ray (hs : c.S.Valid) (hx : x ∈ c.S.domain) : sp x ≠ 0 := by
  have h := hs.v_lt hx.2
  intro e
  rw [e] at h
  change 0 < c.S.r.rho 0 * c.S.hi at h
  simp at h

end

/-! ## Estimates with parameters -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Cast (U : Hy (Set X)) (c : Hy Capsule) (g : Hy (X → Packet θ))
    : Prop extends Hall θ U c where
  setup : Ev (∀ p ∈ U, SetUp c (g p))
  fine (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ,
    ∃ w : View θ, w.Fine ∧ Near (𝓝 w) (eye (g p) t)

structure Air (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) (g : Hy (X → Packet θ))
    : Prop extends Cast U c g where
  base : Fund θ B U c 1 0 (fun p => (g p).tape)
  trace (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ,
    AllJetAt B 1 (fun z => eye (g z.1) z.2) (p, t)

def Fixed (U : Hy (Set X)) (v : Hy (X → Packet θ)) :=
  Ev (∀ p ∈ U, (v p).i.r = 0)

structure Wind (B : Budget) (U : Hy (Set X)) (c : Hy Capsule)
    (g v : Hy (X → Packet θ)) (A : Hy (ℝ → ℝ)) (l : Hy ℝ) : Prop where
  tape : Fund θ B U c A l (fun p => (v p).tape)
  trace (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ,
    AllJetAt B (A t) (fun z => deye (g z.1) (v z.1) z.2) (p, t)
  zero : Ev (0 ≤ l)
  loss : Fixed U v ∨ Ev (1 ≤ l)

variable {B : Budget} {U : Hy (Set X)} {c : Hy Capsule} {g v : Hy (X → Packet θ)}
  {p : Hy X} {x : Hy (V 4)} {A : Hy (ℝ → ℝ)} {l : Hy ℝ}

omit [NormedSpace ℝ X] in
lemma Cast.at_param (h : Cast U c g) (hp : Ev (p ∈ U)) : Ev (SetUp c (g p)) :=
  (h.setup.and hp).mono fun h => h.1 p h.2

omit [NormedSpace ℝ X] in
lemma Cast.spot (h : Cast U c g) (hp : Ev (p ∈ U))
    (hx : Ev (‖sp ((g p).chart x)‖ < 0.6)) :
    Spot c x (eye (g p) (x 0)) where
  active := ((h.at_param hp).and hx).mono
    (fun e => ⟨e.1.valid, e.1.period, e.1.well _, e.2⟩)
  fine := h.fine p hp _
  rates := (h.at_param hp).mono (fun e => e.rates)

omit [NormedSpace ℝ X] in
lemma Cast.central (h : Cast U c g) (hp : Ev (p ∈ U)) (hx : Ev (x ∈ c.S.domain)) :
    Ev (‖sp ((g p).chart x)‖ < 0.6) :=
  ((h.at_param hp).and hx).mono fun e => e.1.central x e.2

/-! ### Aligned estimates -/

variable {w : Hy (View θ)} {s : Hy ℝ}

private abbrev panTime (c : Capsule) (x : V 4) (s : ℝ) (z : X × V 4) :=
  (z.1, pan c x s z.2 0)

private lemma panTime_step :
    Step B (panTime c x s) (p, 0) := by
  unfold panTime pan
  simp only [Pi.add_apply, Pi.mul_apply, Rates.scale4_zero, one_mul]
  exact Step.id.fst.prod ((Step.const _).add (Step.id.snd.apply 0))

/-- Emitter in pan coordinates, with an extra view variation variable. -/
private def chime [Engine] (ch : Channel) (c : Capsule)
    (g : X → Packet θ) (f : X → Tape) (x : V 4) (s : ℝ) (z : Drum θ X) :=
  let y := pan c x s z.1.2
  total ch c (f z.1.1) y (hear (eye (g z.1.1) (y 0)) s z.2)

section
variable [Engine] [EmitAPI] [FlashAPI] [TransportAPI]
    (h : Air B U c g)
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ c.S.band))

include h hp hx

private lemma Air.chime_jet (ch : Channel) {f : Hy (X → Tape)}
    (hf : Fund θ B U c A l f) :
    AllJetAt B (A (x 0) * c.S.ρ (sp x) ^ (c.lead + ch.bonus θ - l))
      (chime ch c g f x (c.S.ρ (sp x))) ((p, 0), 0) := by
  let s : Hy ℝ := c.S.ρ (sp x)
  let w : Hy (View θ) := eye (g p) (x 0)
  let a : Hy (Drum θ X) := ((p, 0), 0)
  let P : Hy (X × V 4 → View θ) := fun z =>
    eye (g z.1) (pan c x s z.2 0) - w
  have hj : AllJetAt B 1 P (p, 0) := by
    have t := h.trace p hp (x 0)
    exact (panTime_step.run (t.congr_point (.of_forall (by simp [panTime])))).sub (.const t.val)
  let D : Hy (Drum θ X → Drum θ X) := fun z => (z.1, P z.1 + z.2)
  have d : Step B D a :=
    Step.id.fst.prod ((Step.of_jet (Step.id.fst.run hj)).add Step.id.snd)
  have j := hf.jet ch h.toHall (scale_band h.sector hx)
    (h.spot hp (h.central hp (hx.mono fun h => h.1))) hp
  apply (d.run (j.congr_point (.of_forall (by simp [a, D, P, w])))).congr
  filter_upwards [hp, h.openU, h.setup] with _ hp hu hg
  filter_upwards [continuousAt_fst.fst.eventually (hu.mem_nhds hp)] with z hz
  dsimp only [D, chime]
  congr 1
  have e (v w b : View θ) (r) (hr : v.1 = w.1) :
      hear v r b = hear w r (v - w + b) := by
    apply Prod.ext
    · simp [hear, View.r, hr]
    · simp only [hear, Prod.snd_add, Prod.snd_sub]; abel
  exact e _ _ _ _ ((hg _ hz).rates.trans (hg _ hp).rates.symm)

private lemma Air.strike (ch : Channel) {f : Hy (X → Tape)}
    (hf : Fund θ B U c A l f) :
    AllJetAt B (A (x 0) * c.S.ρ (sp x) ^ (c.lead + ch.bonus θ - l))
      (fun z => total ch c (f z.1) (c.S.zoom x z.2) (eye (g z.1) (c.S.zoom x z.2 0))) (p, 0) := by
  have j := (Step.id.prod (.const 0)).run (h.chime_jet hp hx ch hf)
  simpa only [chime, hear_zero] using! j

end

section

private lemma Wind.fast (hv : Wind B U c g v A l) (hU : Ev (IsOpen U))
    (hp : Ev (p ∈ U)) (hs : Ev (0 < s ∧ s ≤ 1)) (t : Hy ℝ) :
    AllJetAt B (A t * s ^ (-l))
      (fun z => Shell.fast s (deye (g z.1) (v z.1) z.2)) (p, t) := by
  have j := hv.trace p hp t
  rcases hv.loss with he | he
  · apply (j.congr ?_).mono
    · refine .trans (.of_ev_eq (.of_forall (mul_one _).symm)) (.mul .rfl ?_)
      apply Budget.Bound.of_le (.of_forall zero_le_one)
      filter_upwards [hs, hv.zero] with _ hs hl
      simpa using Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (neg_nonpos.mpr hl)
    · filter_upwards [hp, hU, he] with _ hp hu he
      filter_upwards [continuousAt_fst.eventually (hu.mem_nhds hp)] with z hz
      exact Prod.ext (by change s⁻¹ • (v z.1).i.r = (v z.1).i.r; rw [he _ hz, smul_zero]) rfl
  · have si : 1 ≲[B] s⁻¹ :=
      .of_le (.of_forall zero_le_one) (hs.mono fun e => (one_le_inv₀ e.1).mpr e.2)
    refine (fast_jet si j).mono (.trans (.of_ev_eq (.of_forall (mul_comm ..))) (.mul .rfl ?_))
    apply Budget.Bound.of_le (hs.mono fun e => (inv_pos.mpr e.1).le)
    filter_upwards [hs, he] with _ hs he
    simpa [Real.rpow_neg hs.1.le] using
      Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (neg_le_neg he)

end

section
variable [Engine] [EmitAPI] [FlashAPI] [TransportAPI]
    (h : Air B U c g)
include h

lemma Air.sound (ch : Channel) :
    JointPure B U c.S 1 (c.lead + ch.bonus θ)
      (fun p => Shell.sound c (g p) ch) where
  band := by
    intro p hp x hx
    have j := h.strike hp hx ch h.base
    simp only [sub_zero] at j
    apply j.congr
    filter_upwards [hp, h.setup, h.openU] with _ hp he hu
    filter_upwards [continuousAt_fst.eventually (hu.mem_nhds hp)] with z hz
    exact (he _ hz).sound_eq ch _
  lower := by
    obtain ⟨_, _, hl⟩ := h.base.load
    filter_upwards [h.setup, h.base.clears, hl] with _ he hc hl p hp x hx
    have e := he _ hp
    have hs := miss e.sector (hc p hp) hx
    have z := e.vanish (hl p hp).fed (e.central x (e.sector.lower_subset hx)) hs
    cases ch with
    | full => exact z
    | error =>
      exact sub_eq_zero.mpr (z.trans (jp_zero θ hs _).symm)

omit h [Engine] [EmitAPI] [FlashAPI] [TransportAPI] in
private lemma hear_deriv {f : View θ → Ten ℝ} {w : View θ} {s : ℝ}
    (hs : 0 < s) (hd : DifferentiableAt ℝ (fun u => f (hear w s u)) 0) (v : View θ) :
    deriv (fun t : ℝ => f (w + t • v)) 0 =
      fderiv ℝ (fun u => f (hear w s u)) 0 (fast s v) := by
  have j : HasDerivAt (fun t : ℝ => t • fast s v) (fast s v) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (fast s v)
  have a : HasDerivAt (fun t : ℝ => f (hear w s (t • fast s v)))
      (fderiv ℝ (fun u => f (hear w s u)) 0 (fast s v)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt _ (l := fun u => f (hear w s u)) ?_ j
    simpa using hd.hasFDerivAt
  have e (t : ℝ) : t • fast s v = fast s (t • v) :=
    Prod.ext (SMulCommClass.smul_comm t s⁻¹ v.r) rfl
  simp_rw [e, hear_fast _ hs] at a
  exact a.deriv

lemma Air.dsound (hv : Wind B U c g v A l) (ch : Channel)
    (hr : ch = .error → Fixed U v) :
    JointPure B U c.S A (c.lead + ch.bonus θ - l)
      (fun p => Shell.dsound c (g p) (v p) ch) where
  band := by
    intro p hp x hx
    let s : Hy ℝ := c.S.ρ (sp x)
    have hs : Ev (0 < s ∧ s ≤ 1) :=
      (h.sector.valid.and hx).mono fun e => ⟨e.1.ρ_pos e.2, (e.1.ρ_lt_one_band e.2).le⟩
    have b := h.strike hp hx ch hv.tape
    have j := h.chime_jet hp hx ch h.base
    simp only [sub_zero, Pi.one_apply, one_mul] at j
    have jv := (panTime_step (c := c) (s := s) (p := p) (x := x)).run
      ((hv.fast h.openU hp hs (x 0)).congr_point (.of_forall (by simp [panTime])))
    have j' := ((Step.id.prod (.const 0)).run (jet_right j)).clm_apply jv
    apply ((j'.mono ?_).add b).congr
    · obtain ⟨_, hR, hl⟩ := h.base.load
      have r : Ev (∀ p ∈ U, ch = .error → (v p).i.r = 0) := by
        by_cases e : ch = .error
        · exact (hr e).mono fun r p hp _ => r p hp
        · exact .of_forall (fun _ _ he => (e he).elim)
      filter_upwards [h.openU, hp, h.sector.valid, hx, h.setup, r, hl, (j 1).cd]
        with _ hu hp hs hx he r hl cd
      filter_upwards [continuousAt_fst.eventually (hu.mem_nhds hp),
        continuousAt_snd.eventually
          ((c.S.tendsto_zoom x).eventually (hs.isOpen_domain.mem_nhds hx.1)),
        (continuousAt_id.prodMk_nhds continuousAt_const).eventually (cd.eventually (by simp))]
        with y hp hx' cd
      apply sub_eq_iff_eq_add.mp
      refine ((he _ hp).dsound_eq hR (hl _ hp) ch _ (r _ hp) (off_ray hs hx')).trans ?_
      apply hear_deriv (hs.ρ_pos hx)
      exact (cd.differentiableAt (by simp)).comp _ ((differentiableAt_const y).prodMk differentiableAt_id)
    · apply Budget.Bound.of_ev_eq
      filter_upwards [hs] with _ hs
      rw [sub_eq_add_neg, Real.rpow_add hs.1 _ (-l), mul_left_comm]
  lower := by
    obtain ⟨_, _, hl⟩ := h.base.load
    obtain ⟨_, _, hl'⟩ := hv.tape.load
    filter_upwards [h.setup, h.base.clears, hv.tape.clears, hl, hl'] with _ he hc hc' hl hl' p hp x hx
    have e := he _ hp
    have hs := miss e.sector (hc p hp) hx
    have hs' := miss e.sector (hc' p hp) hx
    have z := (e.dvanish (hl p hp).fed (hl' p hp).fed
      (e.central x (e.sector.lower_subset hx)) hs hs').2
    cases ch with
    | full => exact z
    | error =>
      rw [Shell.dsound, Pi.sub_apply, dhead, head, Pi.add_apply, jp_zero θ hs,
        jp_zero θ hs', z]
      simp

end

/-! ### Off-ray estimates in ordinary coordinates -/

/-- Off-ray bound for a pulse, accompanied by a zero region.
Here and below, `x` is still the aligned point. -/
structure Broadcast (B : Budget) (U : Hy (Set X)) (c : Hy Capsule)
    (g : Hy (X → Packet θ)) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (u : Hy (X → FF)) : Prop where
  jet (p : Hy X) : Ev (p ∈ U) → ∀ x : Hy (V 4),
    Ev (‖sp ((g p).chart x)‖ < 0.6) → Ev (sp x ≠ 0) → ∀ k : ℕ,
    JetAt B k (A (x 0) * span c.S x ^ (b - k)) (fun z => u z.1 z.2)
      (p, (g p).chart x)
  clears : Ev (∀ p ∈ U, ∀ x : V 4, ‖sp ((g p).chart x)‖ < 0.6 →
    sp x = 0 ∨ sp x 0 < c.S.ρ (sp x) * (c.S.lo + 5) → u p ((g p).chart x) = 0)

variable [Engine]

section
variable (c : Capsule) (t : X → Tape)
variable (u v : X → V 4 → View θ)

/-- Emitter with test path. -/
abbrev eval (z : X × V 4) :=
  emit θ c.cut c.P (t z.1) (z.2, u z.1 z.2)

abbrev variation (r : X → Tape) (z : X × V 4) :=
  fderiv ℝ (emit θ c.cut c.P (t z.1)) (z.2, u z.1 z.2) (0, v z.1 z.2) + eval c r u z

end

variable [EmitAPI] [FlashAPI] [TransportAPI]

section

variable (h : Hall θ U c) (hs : Scale c.S x s) (hw : Spot c x w) (hp : Ev (p ∈ U))
    {t r : Hy (X → Tape)}
    {u v : Hy (X → V 4 → View θ)}
    (hu : Step B (fun z => u z.1 z.2) (p, shot w x))
    (he : Ev (u p (shot w x) = w))

include h hs hw hp hu he

lemma Fund.eval_jet (f : Fund θ B U c A l t) (k : ℕ) :
    JetAt B k (A (x 0) * s ^ (c.lead - l - k)) (eval c t u) (p, shot w x) :=
  (Step.id.prod hu).run_jet ((f.emit_jet h hs hw hp k).congr_point
    (he.mono fun e => Prod.ext rfl e.symm))

lemma Fund.variation_jet (f : Fund θ B U c 1 0 t)
    (d : Fund θ B U c A l r) (hl : Ev (0 ≤ l))
    (hv : AllJetAt B (A (x 0)) (fun z => v z.1 z.2) (p, shot w x))
    (k : ℕ) :
    JetAt B k (A (x 0) * s ^ (c.lead - l - 1 - k)) (variation c t u v r)
      (p, shot w x) := by
  have db := d.eval_jet h hs hw hp hu he k
  have fb := f.emit_jet h hs hw hp (k + 1)
  simp only [Pi.one_apply, one_mul, sub_zero] at fb
  let ψ : Hy (X × V 4 → Drum θ X) := fun z => (z, u z.1 z.2)
  let L : View θ →L[ℝ] Drum θ X := .inr ..
  let proj := (ContinuousLinearMap.compL ℝ _ _ (Ten ℝ)).flip L
  have fd : JetAt B k (s ^ (c.lead - ↑(k + 1)))
      (fun z : Drum θ X =>
        (fderiv ℝ (emit θ c.cut c.P (t z.1.1)) (z.1.2, z.2)).comp (.inr ..))
      (ψ (p, shot w x)) := by
    apply ((fb.fderiv.map proj).congr ?_).congr_point
    · exact he.mono fun e => Prod.ext rfl e.symm
    · filter_upwards [fb.cd] with _ cd
      filter_upwards [cd.eventually (by simp)] with z cd
      have b := ((hasFDerivAt_const (𝕜 := ℝ) z.1.1 (z.1.2, z.2)).prodMk
        hasFDerivAt_fst).prodMk hasFDerivAt_snd
      have g := ((cd.differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun y => ((z.1.1, y.1), y.2)) (z.1.2, z.2) b).fderiv
      exact ContinuousLinearMap.ext fun v => congrArg (· (0, v)) g
  have fj := ((Step.id.prod hu).run_jet fd).clm_apply (hv k) (.const _)
  have bd := ((hw.m.sub d.loss).sub (.const 1)).sub (.const (k : ℝ))
  apply (fj.mono ?_).add (db.mono ?_)
  · exact .trans (.of_ev_eq (.of_forall (mul_comm ..))) (.mul .rfl
      (B.of_bound (power_mono hs.limited hs.pos (hw.m.sub (.const _)) bd
        (hl.mono (fun h => by push_cast; linarith only [h])))))
  · exact .mul .rfl (B.of_bound (power_mono hs.limited hs.pos ((hw.m.sub d.loss).sub
      (.const _)) bd (.of_forall (by intro; linarith only))))

end

section
variable (h : Air B U c g)
include h

omit [Engine] [EmitAPI] [FlashAPI] [TransportAPI] in
private lemma Air.eye_step (hp : Ev (p ∈ U)) (y : Hy (V 4)) :
    Step B (fun z : X × V 4 => eye (g z.1) (z.2 0)) (p, y) :=
  .of_jet ((Step.id.fst.prod (Step.id.snd.apply 0)).run
    (g := fun z => eye (g z.1) z.2) (h.trace _ hp _))

lemma Air.broadcast :
    Broadcast B U c g 1 c.lead (fun p => c.cusp (g p)) where
  jet p hp x hc hx k := by
    have hw := h.spot hp hc
    have j := h.base.eval_jet h.toHall (scale_span h.sector hx hw.spatial) hw hp
      (u := fun p y => eye (g p) (y 0)) (h.eye_step hp _) (.of_forall (by intro; rfl)) k
    simp only [sub_zero] at j
    exact j.congr (.of_forall (.of_forall fun _ => SetUp.cusp _))
  clears := by
    obtain ⟨_, hR, hl⟩ := h.base.load
    filter_upwards [h.setup, h.base.clears, hl] with _ he hc hl p hp x he' hx
    apply (he p hp).vanish (hl p hp).fed he'
    rcases hx with hx|hx
    · exact miss_ray (hl p hp) hR hx
    · exact fun ha => hx.not_ge (ahead (he p hp).sector (hc p hp) ha)

lemma Air.broadcast_d (hv : Wind B U c g v A l) :
    Broadcast B U c g A (c.lead - l - 1) (fun p => c.dcusp (g p) (v p)) where
  jet p hp x hc hx k := by
    have hw := h.spot hp hc
    have j := h.base.variation_jet h.toHall (scale_span h.sector hx hw.spatial) hw hp
      (u := fun p y => eye (g p) (y 0))
      (v := fun p y => deye (g p) (v p) (y 0))
      (h.eye_step hp _) (.of_forall (by intro; rfl)) hv.tape hv.zero
      ((Step.id.fst.prod (Step.id.snd.apply 0)).run
        (g := fun z => deye (g z.1) (v z.1) z.2) (hv.trace _ hp (x 0))) k
    apply j.congr
    filter_upwards [h.setup, hp, h.openU] with _ he hp hu
    filter_upwards [continuousAt_fst.eventually (hu.mem_nhds hp)] with _ hp
    exact (he _ hp).dcusp _ _
  clears := by
    obtain ⟨_, hR, hl⟩ := h.base.load
    obtain ⟨_, hR', hl'⟩ := hv.tape.load
    filter_upwards [h.setup, h.base.clears, hv.tape.clears, hl, hl'] with _ he hc hc' hl hl' p hp x he' hx
    refine ((he p hp).dvanish (hl p hp).fed (hl' p hp).fed he' ?_ ?_).1
    · exact hx.elim (miss_ray (hl p hp) hR)
        (fun h ha => h.not_ge (ahead (he p hp).sector (hc p hp) ha))
    · exact hx.elim (miss_ray (hl' p hp) hR')
        (fun h ha => h.not_ge (ahead (he p hp).sector (hc' p hp) ha))

end

/-! ### Tape bookkeeping -/

omit [Engine] [FlashAPI] [EmitAPI] [TransportAPI]

variable {f : Hy (X → Tape)} {a : Hy ℝ} {R : ℝ}

lemma jet_size {r : Hy (X → Page)} (hb : Ev (tsupport (r p) ⊆ Page.box R))
    (hj : ∀ y : Hy (V 3), AllJetAt B a (fun z => r z.1 z.2) (p, y)) (k : ℕ) :
    size k (r p) ≲[B] a := by
  have s (y : Hy (V 3)) : AllJetAt B a (⇑(r p)) y :=
    ((Step.const p).prod Step.id).run (g := fun z => r z.1 z.2) (hj y)
  obtain ⟨C, hC, hp, h⟩ := B.uniform (fun _ => True) (jnorm k (r p)) (fun _ => a)
    (fun y _ => (s y k).bound)
  refine .trans (y := max R 1 ^ k * (C * |a|))
    (.of_le (.of_forall (apply_nonneg ..)) ?_) ?_
  · filter_upwards [hb, hp, h] with _ hb hp h
    have hc := mul_nonneg hp.le (abs_nonneg a)
    have hnn := mul_nonneg (pow_nonneg ((show (0 : ℝ)≤1 by simp).trans (le_max_right R _)) k) hc
    refine size_le hnn fun i hi j hj x => ?_
    by_cases hx : x ∈ tsupport (r p)
    · refine mul_le_mul ?_ ((iteratedFDeriv_le_jnorm hj).trans
        ((le_abs_self _).trans (h x trivial))) (norm_nonneg _) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) ((Page.norm_le_of_mem_box (hb hx)).trans
        (le_max_left _ 1)) i).trans (pow_le_pow_right₀ (le_max_right _ _) hi)
    · rw [((notMem_tsupport_iff_eventuallyEq.mp hx).iteratedFDeriv ℝ j).eq_of_nhds,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact hnn
  · exact .mul_left (.const _) (.mul_left (B.bound_one.mpr hC) (.abs .rfl))

lemma size_jet {r : Hy Page} (h : ∀ k : ℕ, size k r ≲[B] a)
    (p : Hy X) (y : Hy (V 3)) :
    AllJetAt B a (fun z => r z.2) (p, y) := by
  apply Step.id.snd.run (g := ⇑r)
  intro k
  refine ⟨.of_forall (by intro; exact (r.smooth k).contDiffAt),
    .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (h k)⟩
  exact .of_forall (jnorm_le_iff.mpr fun i hi =>
    by simpa using le_size (Nat.zero_le k) hi r y)

lemma page_in {p : Page} (h : tsupport p ⊆ Page.box R) : Page.In R p :=
  fun _ hx => (h (subset_closure hx)).1

lemma fed {r : Hy Tape} (hR : 0 < R)
    (hb : Ev (∀ j, tsupport (r j) ⊆ Page.box R))
    (h : ∀ j : Hy ℤ, size (θ.S ^ 4) (r j) ≲[B] a * Real.exp (0.001 * |j * c.P|)) :
    Ev (Loaded c θ R r) := by
  obtain ⟨C, -, -, u⟩ := B.uniform (fun _ => True) (fun j => size (θ.S ^ 4) (r j))
    (fun j => a * Real.exp (0.001 * |(j : ℤ) * c.P|)) (fun j _ => h j)
  filter_upwards [hb, u] with _ hb u
  refine ⟨⟨R, hR, C*|a|, tape_iff.mpr fun j => ⟨page_in (hb j), ?_⟩⟩, hb⟩
  simpa [abs_mul, mul_assoc] using (le_abs_self _).trans (u j trivial)

lemma prepaid {c : Capsule} (h : c.Tapes B U A f) :
    Fund θ B U c A 0 f where
  loss := .const _
  clears := h.clears
  page p hp k t _ y := by simpa using h.joint p hp k y t
  load := by
    obtain ⟨R, hR, hb⟩ := h.box
    refine ⟨R, hR, ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_⟩
    have hb' : Ev (∀ j, tsupport (f p j) ⊆ Page.box R) :=
      (hb.and hp).mono fun h => h.1 p h.2
    apply fed (B := B) (a := A 0) hR hb'
    intro j
    apply (jet_size (r := fun p => f p j) (hb'.mono (fun h => h j))
      (fun y => h.joint p hp j y 0) _).trans
    refine .of_abs_le (.of_forall ?_)
    intro
    rw [abs_mul, Real.abs_exp]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))

lemma Fund.size (h : Fund θ B U c A l f) (hp : Ev (p ∈ U)) (k : ℕ)
    {j : Hy ℤ} {t : Hy ℝ} (hd : c.S.r.d (j * c.P) t ≲ 1) :
    size k (f p j) ≲[B] A t * c.S.r.d (j * c.P) t ^ (-l) := by
  obtain ⟨R, -, hb⟩ := h.load
  exact jet_size (r := fun p => f p j)
    ((hb.and hp).mono (fun h => (h.1 p h.2).box j)) (h.page p hp j t hd) k

variable {r : Hy Tape}

lemma credit (hl : l ≲ 1) (hl' : Ev (0≤l)) (hs : Ev (l * c.S.r.κ ≤ 0.001))
    (h : Taped B c.S.r c.S.lo (fun j t => A t * Real.exp (l * c.S.r.κ*|t - j * c.P|)) r) :
    Fund θ B U c A l (fun _ => r) where
  loss := hl
  clears := h.clears.mono fun h _ _ => h
  load := by
    obtain ⟨R, hR, hb⟩ := h.box
    refine ⟨R, hR, (fed (B := B) (a := A 0) hR hb ?_).mono fun h _ _ => h⟩
    intro j
    refine (h.size _ j 0).trans (.mul .rfl (.of_le (.of_forall (Real.exp_nonneg _)) ?_))
    filter_upwards [hs] with _ hs
    rw [zero_sub, abs_neg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  page p _ j t hd y := size_jet (fun k => by
      apply (h.size k j t).trans
      apply Budget.Bound.mul .rfl (B.of_bound ?_)
      refine .trans (.of_le (.of_forall (Real.exp_nonneg _)) ?_)
        ((power_mono hd (.of_forall (Rates.d_pos ..)) hl hl.neg
          (hl'.mono (fun h => (neg_nonpos.mpr h).trans h))).add .rfl)
      refine .of_forall ?_
      intro
      rw [Rates.d_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos
        (Real.exp_pos _), Real.log_exp]
      rcases abs_choice (t - j * c.P) with h|h
      · rw [h]
        ring_nf
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [h]
        ring_nf
        exact le_add_of_nonneg_left (Real.exp_nonneg _)) p y

lemma free (h : Taped B c.S.r c.S.lo 1 r) :
    Fund θ B U c 1 0 (fun _ => r) :=
  credit (.const _) (.of_forall le_rfl) (.of_forall (by norm_num))
    (h.mono fun _ _ => by simpa using (Budget.Bound.rfl (x := 1) (b := B)))

lemma debit {ν : Hy ℝ} (hn : ν ≲ 1)
    (ha : Ev (∀ t, A t = Real.exp (ν * c.S.r.κ * t)))
    (hκ : Ev (0 ≤ c.S.r.κ)) (hs : Ev (|ν| * c.S.r.κ ≤ 0.001))
    (h : Taped B c.S.r c.S.lo (fun j _ => A (j * c.P)) r) :
    Fund θ B U c A (max 0 ν) (fun _ => r) := by
  suffices h' : Fund θ B U c A |ν| (fun _ => r) by
    have h0 : max 0 ν ≲ 1 := .trans (.of_le (.of_forall (le_max_left _ _))
      (.of_forall (max_le (abs_nonneg _) (le_abs_self _)))) hn.abs
    refine ⟨h0, h'.load, h'.clears, fun p _ j t hd y => size_jet (fun k => ?_) p y⟩
    refine (h.size k j t).trans (.trans (.of_ev_eq ?_) (.mul .rfl (B.of_bound
      (power_mono hd (.of_forall (Rates.d_pos ..)) hn.neg h0.neg
        (.of_forall (neg_le_neg (le_max_right _ _)))))))
    filter_upwards [ha] with _ ha
    rw [ha, ha, Rates.d_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ←Real.exp_add]
    congr 1; ring
  apply credit hn.abs (.of_forall (abs_nonneg _)) hs
  refine h.mono fun j t => .of_abs_le ?_
  filter_upwards [ha, hκ] with _ ha hκ
  rw [ha, ha, ←Real.exp_add, Real.abs_exp, Real.abs_exp, Real.exp_le_exp, ←sub_le_iff_le_add']
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_sub_comm]

end

open Capsule
open SmoothBranching.Stab.Laser (j2_add j2_zero)

variable {θ : Turf} [Engine]

abbrev play (c : Capsule) (g : Packet θ) (r : Tape) :=
  (g.i.play c.cut c.P r).uncurry

abbrev dplay (c : Capsule) (g v : Packet θ) (r s : Tape) :=
  (g.i.dplay v.i c.cut c.P r s).uncurry

variable [EmitAPI] [FlashAPI]

section
open SmoothBranching.Extensions
variable {c : Capsule} {g v : Packet θ} {r : Tape} {x : V 4}
  {w : View θ} {n : ℤ} {I : Finset ℤ} {R : ℝ}

lemma Scan.enumerate (h : Scan c R n I x w) (hr : Loaded c θ R r)
    (hR : 0 < R) (hx : sp x ≠ 0) :
    let E := emit θ c.cut c.P
    E r =ᶠ[𝓝 (shot w x, w)] ∑ j ∈ I, E (Pi.single (n + j) (r (n + j))) := by
  let read (z : V 4 × View θ) :=
    (tx (z.1 0) (z.2.frame.inv (sp z.1)), z.2)
  have ht : Tendsto read (𝓝 (shot w x, w)) (𝓝 (x, w)) := by
    have eq : read (shot w x, w) = (x, w) := by simp [read, shot, h.well.ok.inv_X]
    rw [←eq]
    refine (show ContDiffAt ℝ 1 read _ from
      (ContDiffAt.tx ((contDiffAt_apply _ _ 0 _).comp _ contDiffAt_fst) (Slot.cd_inv
        contDiffAt_snd.snd.fst.fst ((spCLM 3).contDiff.comp_contDiffAt _ contDiffAt_fst)
        h.well.ok)).prodMk contDiffAt_snd).continuousAt
  dsimp only
  filter_upwards [ht.eventually (h.stay hR hx)] with z hs
  have hz : (shot (read z).2 (read z).1, (read z).2) = z := by
    have h0 : z.2.frame.OK := hs.well.ok
    simp [shot, read, h0.X_inv]
  rw [←hz, Finset.sum_apply]
  refine (hs.pulse_eq hr).trans (Finset.sum_congr rfl fun j _ =>
    (emit_single h.valid h.time hR (page_in (hr.box _)) hs.central.le hs.well _).symm)

private abbrev location (g : Packet θ) (y : V 4) := (y, eye g (y 0))

private abbrev solo (c : Capsule) (g v : Packet θ) (r : Tape) (y : V 4) :=
  fderiv ℝ (emit θ c.cut c.P r) (location g y) (0, deye g v (y 0))

omit [FlashAPI] in
private lemma play_emit (y : V 4) :
    play c g r y = emit θ c.cut c.P r (location g y) :=
  SetUp.cusp (g := {g with tape := r}) y

variable (h : SetUp c g)

include h

omit [FlashAPI] in
private lemma split (v : Packet θ) (r s : Tape) :
    dplay c g v r s = solo c g v r + play c g s := by
  funext y
  rw [dplay, Ground.uncurry_apply, EmitAPI.dplay h.valid h.period r s (h.well _), tx_sp,
    Pi.add_apply, play_emit]

omit [FlashAPI] in
private lemma emit_cd (y : V 4) (r : Tape) :
    ContDiffAt ℝ 3 (emit θ c.cut c.P r) (location g y) :=
  EmitAPI.cd h.valid h.period (plays_three h.valid _ _) (h.well _) y

omit [Engine] [EmitAPI] [FlashAPI] in
private lemma stay :
    Tendsto (location g) (𝓝 (g.chart x)) (𝓝 (shot (eye g (x 0)) x, eye g (x 0))) :=
  continuousAt_id.prodMk (h.diff.continuous.continuousAt.comp (continuous_apply 0).continuousAt)

variable (hs : Scan c R n I x (eye g (x 0))) (hr : Loaded c θ R r)
    (hR : 0 < R) (hx : sp x ≠ 0)

abbrev isolate (r : Tape) (j : ℤ) : Tape := Pi.single j (r j)

include hs hr hR hx in
private lemma play_germ :
    play c g r =ᶠ[𝓝 (g.chart x)] ∑ j ∈ I, play c g (isolate r (n + j)) := by
  filter_upwards [(stay h).eventually (hs.enumerate hr hR hx)] with y hy
  simpa only [Finset.sum_apply, play_emit] using hy

omit [FlashAPI] in
private lemma solo_dplay {y : V 4} (hy : ‖sp y‖ ≤ 0.6) :
    solo c g v r y = dplay c g v r 0 y := by
  rw [split h, Pi.add_apply, play_emit]
  have eq := (EmitAPI.sum h.valid h.period fed_zero hy (h.well (y 0))).1.tsum_eq
  simp only [Pi.zero_apply, flash_zero, tsum_zero] at eq
  rw [show emit θ _ _ 0 (location g y) = _ from eq.symm, add_zero]

include hs hr hR hx in
private lemma dplay_germ (v : Packet θ) :
    solo c g v r =ᶠ[𝓝 (g.chart x)] ∑ j ∈ I, dplay c g v (isolate r (n + j)) 0 := by
  filter_upwards [(stay h).eventually ((hs.enumerate hr hR hx).fderiv (𝕜 := ℝ)),
    (spCLM 3).continuous.continuousAt.norm.eventually (gt_mem_nhds hs.central)] with y hy hc
  rw [solo, hy, fderiv_sum, sum_apply, Finset.sum_apply]
  · exact Finset.sum_congr rfl fun _ _ => solo_dplay h hc.le
  · exact fun _ _ => (emit_cd h y _).differentiableAt (by decide)

omit h [Engine] [EmitAPI] [FlashAPI] in
private lemma j2_sum {f : ℤ → V 4 → Ten ℝ} {y : V 4}
    (hf : ∀ j, ContDiffAt ℝ 2 (f j) y) :
    j2 (∑ j ∈ I, f j) y = ∑ j ∈ I, j2 (f j) y := by
  induction I using Finset.induction with
  | empty => simpa using (j2_zero (E := Ten ℝ) (x := y))
  | insert j I h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, j2_add (hf j), ih]
    rw [show (∑ x ∈ I, f x) = fun y => ∑ x ∈ I, f x y by funext; rw [Finset.sum_apply]]
    exact ContDiffAt.sum (fun i _ => hf i)

variable (hc : ContDiffAt ℝ 2 (eye g) (x 0))
    (hd : ContDiffAt ℝ 2 (deye g v) (x 0))
include hc

omit h [Engine] [EmitAPI] [FlashAPI] in
private lemma loc_cd : ContDiffAt ℝ 2 (location g) (g.chart x) :=
  contDiffAt_id.prodMk (hc.comp (f := fun y : V 4 => y 0) (g.chart x)
      (contDiffAt_apply _ _ _ _))

omit [FlashAPI] in
lemma play_cd (r : Tape) : ContDiffAt ℝ 2 (play c g r) (g.chart x) :=
  ((emit_cd h _ r).of_le (by decide)).comp _ (loc_cd hc) |>.congr_of_eventuallyEq
    (.of_forall play_emit)

include hd in
omit [FlashAPI] in
private lemma solo_cd (r : Tape) : ContDiffAt ℝ 2 (solo c g v r) (g.chart x) :=
  (((emit_cd h _ r).fderiv_right (by decide)).comp _ (loc_cd hc)).clm_apply
    (contDiffAt_const.prodMk (hd.comp (f := fun y : V 4 => y 0) (g.chart x)
      (contDiffAt_apply _ _ _ _)))

omit [FlashAPI] in
include hd in
lemma dplay_cd (r s : Tape) : ContDiffAt ℝ 2 (dplay c g v r s) (g.chart x) :=
  split h v r s ▸ ((solo_cd h hc hd r).add (play_cd h hc s))

include hs hr hR hx

lemma play_sum :
    j2 (play c g r) (g.chart x) =
      ∑ j ∈ I, j2 (play c g (isolate r (n + j))) (g.chart x) :=
  (j2_congr (play_germ h hs hr hR hx)).trans (j2_sum (fun _ => play_cd h hc _))

include hd in
lemma dplay_sum (s : Tape) :
    j2 (dplay c g v r s) (g.chart x) =
      (∑ j ∈ I, j2 (dplay c g v (isolate r (n + j)) 0) (g.chart x)) +
      j2 (play c g s) (g.chart x) := by
  rw [split h, j2_add (solo_cd h hc hd r) (play_cd h hc s),
    j2_congr (dplay_germ h hs hr hR hx v),
    j2_sum (fun _ => dplay_cd h hc hd _ _)]

end

/-! ### Residual cancellation -/

local notation "LensSet" θ : max => Set (Lens θ (focus θ))

def tested (g : Packet θ) (t : ℝ) (δ : ℝ) (l : V 4 → LC SymIx ℝ) (M : ℝ) :=
  SliceBound (depth θ) (fun y => l (tx t y)) (Metric.closedBall (sp (g.i.tip t)) δ) M

structure Target (g : Packet θ) (H : LensSet θ) (t δ M : ℝ) : Prop where
  motion : g.i.Motion univ
  lens : g.i.lens (focus θ) t ∈ H
  test : tested g t δ g.i.lc M

structure TargetD (g v : Packet θ) (t δ N : ℝ) : Prop where
  motion : g.i.DMotion v.i univ
  trace : ContDiffAt ℝ 2 (deye g v) t
  test : tested g t δ (g.i.dlc v.i) N

section
variable (c : Capsule) (g : Packet θ) (x : V 4)

abbrev error (r : Tape) :=
  (g.i.lc (g.chart x)).resid (j2 (play c g r) (g.chart x))

abbrev derror (v : Packet θ) (r s : Tape) :=
  (g.i.lc (g.chart x)).resid (j2 (dplay c g v r s) (g.chart x)) +
    (g.i.dlc v.i (g.chart x)).resid (j2 (play c g r) (g.chart x))

private def bill (δ M : ℝ) (r : Tape) (W : ℝ) :=
    ‖error c g x r‖ ≤ (M + 1) * W ∧
    ∀ v N, TargetD g v (x 0) δ N → ∀ s,
      ‖derror c g x v r s - error c g x s‖ ≤
        ((M + 1)* ‖g.i.dlens v.i (focus θ) (x 0)‖ + N) * W

private abbrev fee (C : ℝ) (r : Tape) (j : ℤ) :=
  C * size (θ.S ^ 4) (r j) * c.S.r.d (j * c.P) (x 0) ^ (boost θ)

end

variable [PrismAPI]

private lemma cap (hθ : θ.Valid)
    {δ P k R : ℝ} (hδ : 0 < δ) (hP : 0 < P) (hk : 0 < k) (hR : 0 < R)
    {H : LensSet θ} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine) :
    ∃ C, ∀ (c : Capsule), c.P = P → c.cut = k →
      ∀ (g : Packet θ) (x : V 4) (M : ℝ), SetUp c g → Target g H (x 0) δ M →
      ContDiffAt ℝ 2 (eye g) (x 0) → sp x ≠ 0 →
      dist (sp (g.chart x)) (sp (g.i.tip (x 0))) ≤ δ / 4 →
      ∀ n I, Scan c R n I x (eye g (x 0)) →
        (∀ j ∈ I, c.S.r.d (↑(n + j) * c.P) (x 0) ≤ 1) →
        ∀ r, Loaded c θ R r →
          bill c g x δ M r (∑ j ∈ I, fee (θ := θ) c x C r (n + j)) := by
  obtain ⟨C, hC⟩ := PrismAPI.residual hθ hk hP hR hK hf hδ
  refine ⟨C, ?_⟩
  rintro c rfl rfl g x M h ht hc hx hd n I hs ht' r hr
  have ha := hC univ .univ (x 0) (mem_univ _) g.i ht.motion (h.well _) ht.lens
  rw [h.rates] at ha
  have rb := fun j (hj : j ∈ I) => ha (n + j) (ht' j hj)
    (sp (g.chart x)) hs.central hd (r (n + j)) (page_in (hr.box _)) g.i.lc M
    (.of_forall fun _ => rfl) ht.test
  rw [show tx (x 0) (sp (g.chart x)) = g.chart x from tx_sp (g.chart x)] at rb
  have p := play_sum h hs hr hR hx hc
  constructor
  · rw [error, p, ←LC.residL_apply, map_sum, Finset.mul_sum]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => (rb j hj).1)
  intro v N ht s
  rw [derror, dplay_sum h hs hr hR hx hc ht.trace s, LC.resid_add, error,
    add_right_comm, add_sub_cancel_right, p,
    ←LC.residL_apply, map_sum, ←LC.residL_apply, map_sum, ←Finset.sum_add_distrib, Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj =>
    (rb j hj).2 v.i ht.motion (g.i.dlc v.i) N (.of_forall fun _ => rfl) ht.test)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [Engine] [EmitAPI] [FlashAPI] [PrismAPI] in
private lemma sum_budget {B : Budget} (I : Finset ℤ) {f : Hy (ℤ → ℝ)} {a : Hy ℝ}
    (h : ∀ j ∈ I, f j ≲[B] a) :
    (∑ j ∈ I, f j) ≲[B] a := by
  induction I using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {B : Budget} {U : Hy (Set X)} {c : Hy Capsule} {g v : Hy (X → Packet θ)}
  {p : Hy X} {x : Hy (V 4)} {A : Hy (ℝ → ℝ)} {l : Hy ℝ}
  {δ : ℝ} {H : LensSet θ} {M N : Hy ℝ}

local notation "rad" => c.S.ρ (sp x)
local notation "T₀" => x 0

variable (h : Air B U c g) (hp : Ev (p ∈ U)) (hx : Ev (x ∈ c.S.band))
  (hs : c.S.ρ (sp x) ≺ 1) (hδ : 0 < δ)
  (hd : Ev (dist (sp ((g p).chart x)) (sp ((g p).i.tip (x 0))) ≤ δ / 4))
  (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
  (ht : Ev (Target (g p) H (x 0) δ M))

include h hp hx hs hδ hd hK hf ht

private lemma payment {f : Hy (X → Tape)} (hu : Fund θ B U c A l f) :
    ∃ W : Hy ℝ, W ≲[B] A T₀ * rad ^ (boost θ - l) ∧
      Ev (bill c (g p) x δ M (f p) W) := by
  obtain ⟨_, hP, he⟩ := h.period
  obtain ⟨_, hk, he'⟩ := h.cut
  obtain ⟨_, hR, hl⟩ := hu.load
  obtain ⟨C, hC⟩ := cap h.valid hδ hP hk hR hK hf
  have sc := scale_band h.sector hx
  obtain ⟨I, hb⟩ := h.box sc.ne hR
  let n : Hy ℤ := c.S.pageBase c.P x
  refine ⟨∑ j ∈ I, fee (θ := θ) c x C (f p) (n + j), ?_, ?_⟩
  · apply sum_budget I (f := fun j => fee (θ := θ) c x C (f p) (n + j))
    intro j hj
    have e := (h.cued sc hb hj).d
    have d := hu.size hp (θ.S ^ 4) (e.1.trans hs.bound)
    have pow {a : Hy ℝ} := power_same (a := a) e (.of_forall (Rates.d_pos ..)) sc.pos
    have b := d.trans (.mul .rfl (B.of_bound (pow hu.loss.neg).1))
    refine ((Budget.Bound.const C |>.mul_left b).mul
      (B.of_bound (pow (.const (boost θ))).1)).trans (.of_ev_eq ?_)
    filter_upwards [sc.pos] with _ hp
    rw [mul_assoc, ← Real.rpow_add hp, add_comm (-_), ← sub_eq_add_neg]
  · have hlim : Ev (∀ j ∈ I, c.S.r.d (↑(n + j) * c.P) (x 0) ≤ 1) := by
      refine (eventually_all_finset I).mpr fun j hj => ?_
      have hlt := ((h.cued sc hb hj).d.1.trans_strict hs).lt
      exact hlt.mono fun l => (le_abs_self _).trans (by simpa using l.le)
    have spot := h.spot hp (h.central hp (hx.mono fun e => e.1))
    have cd := (((Step.const p).prod Step.id).run
      (g := fun q => eye (g q.1) q.2) (h.trace p hp T₀) 2).cd
    filter_upwards [he, he', h.at_param hp, ht, cd, sc.ne, hd, spot.active, spot.rates, hb, hlim, hl, hp]
      with _ he he' hg ht hc hx hd ha hr hb hlim hl hp
    exact hC c he he' (g p) x M hg ht hc hx hd n I (ha.scan hr hb) hlim _ (hl p hp)

variable (hM : M ≲[B] 1)
include hM

private lemma bill_bound {f : Hy (X → Tape)} (hu : Fund θ B U c A l f) :
    ‖error c (g p) x (f p)‖ ≲[B] A T₀ * rad ^ (boost θ - l) := by
  obtain ⟨_, w, b⟩ := payment h hp hx hs hδ hd hK hf ht hu
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (b.mono (fun e => e.1)))
    (.mul_left (hM.add .rfl) w)

lemma Air.cancel : ‖error c (g p) x (g p).tape‖ ≲[B] rad ^ (boost θ) := by
  simpa using bill_bound h hp hx hs hδ hd hK hf ht hM h.base

lemma Air.cancel_d (hv : Wind B U c g v A l)
    (hd' : Ev (TargetD (g p) (v p) (x 0) δ N)) (hN : N ≲[B] A T₀)
    (hl : ‖(g p).i.dlens (v p).i (focus θ) (x 0)‖ ≲[B] A T₀) :
    ‖derror c (g p) x (v p) (g p).tape (v p).tape‖ ≲[B] A T₀ * rad ^ (boost θ - l) := by
  obtain ⟨W, w, b⟩ := payment h hp hx hs hδ hd hK hf ht h.base
  have w' : W ≲[B] rad ^ (boost θ - l) := by
    have w0 : W ≲[B] rad ^ (boost θ) := by simpa using w
    exact w0.trans (B.of_bound (power_mono hs.bound (scale_band h.sector hx).pos
      (.const _) (.sub (.const _) hv.tape.loss) (hv.zero.mono (fun e => sub_le_self _ e))))
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_sub_add _ _)))
    (.add ?_ (bill_bound h hp hx hs hδ hd hK hf ht hM hv.tape))
  exact .trans (.of_le (.of_forall (norm_nonneg _)) ((b.and hd').mono
    (fun e => e.1.2 _ _ e.2 _))) (.mul (((hM.add .rfl).mul_left hl).add hN) w')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell
