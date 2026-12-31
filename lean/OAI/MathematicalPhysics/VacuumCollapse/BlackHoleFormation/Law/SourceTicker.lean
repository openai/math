module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceScript
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePrice
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.ChamberKinematics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift

/-! # Stability and invariance of the turn functional -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## Continuity of ticket readings

Work with families in one dummy parameter. We use ordinary convergence
here, leaving open the option of differencing readings for two nearby
parameter values.
-/

namespace Ticker

private lemma nz {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp <| hx.symm ▸ zero_lt_one

lemma Regular.good [SpeedAPI] {a : Ticker} (h : a.Regular) :
    SphereField.Good a.field 3 univ where
  cd {t x} ht hx := by
    have hd := Graph.jet_cd (k := 3) (h.reg.cd ht hx) (by decide)
    exact (angular_cd (k := 3) (q := (t,x)) (by decide) (nz hx)
      (h.reg.pos ht hx) ((h.cd.of_le (by decide)).contDiffAt) (h.sliced _) _).comp (t,x) hd
  tangent {t x} _ hx := by
    have he : angle (a.jet (t,x)).1.2 = x := angle_eq hx
    simpa only [he, Ticker.field] using angular_tangent a.g (a.jet (t,x))
  one_le := by decide
  le_infty := by decide
  interval := isPreconnected_univ
  zero_mem := trivial

section Families

variable {ι : Type} {l : Filter ι} {a : Ticker} {b : ι → ℝ → Ticker}

/-- Convergence as tickers jointly in a parameter, to a
parameter-independent limit; near parameter zero. -/
structure FamilyLimit (l : Filter ι) (b : ι → ℝ → Ticker) (a : Ticker) : Prop extends a.Regular where
  metric (p) : TendsCAt 4 l (fun i x => (b i x.1).g x.2) (fun x => a.g x.2) (0,p)
  radius (q : ℝ × V 3) (hq : rad q.2 = 1) :
    TendsCAt 4 l (fun i x => (b i x.1).r x.2) (fun x => a.r x.2) (0,q)

namespace FamilyLimit

variable (h : FamilyLimit l b a)
include h

private def inputs (a : Ticker) (j : Jet) :=
  (a.g (place j.1 j.2.1), j.1.2, j.2)

private lemma inputs_tends {j : Jet} (hx : j.1.2 ≠ 0) :
    TendsCAt 4 l (fun i p => inputs (b i p.1) p.2)
      (fun p => inputs a p.2) (0,j) := by
  have u := tendsCAt_id (l := l) (n := 4) (x := ((0:ℝ),j))
  have v := u.snd
  have w := (v.fst.prodMk v.snd.fst).post (place_cd hx j.2.1)
  exact ((u.fst.prodMk w).andThen (h.metric _)).prodMk (v.fst.snd.prodMk v.snd)

private lemma jet_tends (q : ℝ × V 3) (hx : rad q.2 = 1) :
    TendsCAt 3 l (fun i p => (p.1, (b i p.1).jet p.2))
      (fun p => (p.1, a.jet p.2)) (0,q) := by
  have u := tendsCAt_id (l := l) (n := 3) (x := ((0:ℝ),q))
  have r := h.radius q hx
  exact u.fst.prodMk (u.snd.prodMk
    ((r.of_le (by decide : (3:ℕ∞ω) ≤ 4)).prodMk (r.fderiv2 (by decide))))

variable [SpeedAPI]

private lemma speed_tends (q : ℝ × V 3) (hx : rad q.2 = 1) :
    TendsCAt 4 l (fun i p => speed (b i p.1).g p.2)
      (fun p => speed a.g p.2) (0,a.jet q) := by
  exact (h.inputs_tends (j := a.jet q) (nz hx)).post
    (speedAt_cd (by decide) (h.sliced _) (nz hx) (h.reg.pos trivial hx) _)

lemma defect (q : ℝ × V 3) (hx : rad q.2 = 1) :
    TendsCAt 3 l (fun i p => (b i p.1).defect p.2)
      (fun p => a.defect p.2) (0,q) := by
  have s := (h.speed_tends q hx).of_le (by decide : (3:ℕ∞ω) ≤ 4)
  exact (h.jet_tends q hx).andThen s

lemma rate (q : ℝ × V 3) (hx : rad q.2 = 1) :
    TendsCAt 3 l (fun i p => (b i p.1).rate p.2)
      (fun p => a.rate p.2) (0,q) := by
  have j := h.jet_tends q hx
  have d := j.andThen ((h.speed_tends q hx).fderiv2 (by decide))
  exact (d.clm_apply (tendsCAt_fixed (c := ((0,1,0) : Jet)))).neg

lemma field (q : ℝ × V 3) (hx : rad q.2 = 1) :
    TendsCAt 3 l (fun i p => (b i p.1).field p.2)
      (fun p => a.field p.2) (0,q) := by
  have hr := h.reg.pos (t := q.1) trivial hx
  have i := h.inputs_tends (j := a.jet q) (nz hx)
  have v := i.post (velocityAt_cd (by decide) (h.sliced _) (nz hx) hr _)
  have t := (i.snd.fst.prodMk (i.snd.snd.fst.prodMk v)).post (turn_cd (nz hx) hr _)
  have r := (h.jet_tends q hx).andThen (t.of_le (by decide))
  exact r

private lemma flow (t s : ℝ) {x : V 3} (hx : rad x = 1) :
    TendsCAt 3 l (fun i p => (odeC (b i p.1).field).flowMap p.2)
      (fun p => (odeC a.field).flowMap p.2) (0,t,x,s) := by
  have g := h.toRegular.good
  have hx' (u) : rad ((odeC a.field).flow t x u) = 1 :=
    g.rad_flow trivial trivial hx
  refine (tendsCAt_flowMap_param
    (v := fun _ => a.field) (D := fun _ => {q | ContDiffAt ℝ 1 a.field q})
    (w := fun i e => (b i e).field) (D' := fun i e => {q | ContDiffAt ℝ 1 (b i e).field q})
    (k := 3) (g.lives trivial trivial hx) (.of_forall fun _ => odeC_good _)
    (.of_forall fun _ => odeC_good _) (by decide) (by decide) ?_ ?_
    (fun u _ => h.field _ (hx' u))).1
  · intro u _
    exact continuousAt_snd.eventually
      ((g.cd_one (t := u) trivial (hx' u)).eventually (by decide))
  · intro u _
    filter_upwards [(h.field (u,_) (hx' u)).eventually_contDiffAt
      (k := 1) (by decide) (by decide)] with z hz
    exact hz.comp z.2.2 (f := fun q => (z.2.1,q))
      (contDiffAt_const.prodMk contDiffAt_id)

private lemma go (t s : ℝ) {x : V 3} (hx : x ≠ 0) :
    TendsCAt 3 l (fun i p => (b i p.1).go p.2.1 p.2.2.1 p.2.2.2)
      (fun p => a.go p.2.1 p.2.2.1 p.2.2.2) (0,t,s,x) := by
  have u := tendsCAt_id (l := l) (n := 3) (x := ((0:ℝ),t,s,x))
  have ax := u.snd.snd.snd.post (contDiffAt_angle hx)
  have v := u.fst.prodMk (u.snd.fst.prodMk (ax.prodMk u.snd.snd.fst))
  exact v.andThen (h.flow t s (rad_angle x))

lemma ticket (t s : ℝ) {x : V 3} (hx : x ≠ 0) :
    TendsCAt 3 l (fun i p => (b i p.1).ticket p.2)
      (fun p => a.ticket p.2) (0,t,s,x) := by
  have id := tendsCAt_id (l := l) (n := 3) (x := ((0:ℝ),t,s,x))
  let f (z : Ticker) (p : ℝ × ℝ × V 3) (u : ℝ) := z.rate (u,z.go p.1 u p.2.2)
  suffices hh : ∀ u ∈ uIcc t s, TendsCAt 3 l
      (fun i p => f (b i p.1.1) p.1.2 p.2) (fun p => f a p.1.2 p.2) ((0,t,s,x),u) by
    have hr := id.snd.fst.integral id.snd.snd.fst hh (by decide)
    have hc := (h.go t s hx).prodMk hr
    exact hc
  intro u _
  have hy : rad (a.go t u x) = 1 := h.toRegular.good.rad_flow trivial trivial (rad_angle _)
  have j := tendsCAt_id (l := l) (n := 3) (x := (((0:ℝ),t,s,x),u))
  have p := j.fst.snd
  have g := (j.fst.fst.prodMk (p.fst.prodMk (j.snd.prodMk p.snd.snd))).andThen (h.go t u hx)
  have r := (j.fst.fst.prodMk (j.snd.prodMk g)).andThen (h.rate (u,_) hy)
  exact r

end FamilyLimit
end Families

namespace RegularLimit

variable {ι : Type} {l : Filter ι} {a : Ticker} {b : ι → Ticker}
  (h : a.RegularLimit l b)
include h

private lemma family : FamilyLimit l (fun i _ => b i) a where
  toRegular := h.toRegular
  metric p := by
    have u := tendsCAt_id (l := l) (n := 4) (x := ((0:ℝ),p))
    exact u.snd.andThen (h.metric p)
  radius q hq := by
    have u := tendsCAt_id (l := l) (n := 4) (x := ((0:ℝ),q))
    exact u.snd.andThen (h.radius q hq)

variable [SpeedAPI]

lemma ticket (t s : ℝ) {x : V 3} (hx : x ≠ 0) :
    TendsCAt 3 l (fun i => (b i).ticket) a.ticket (t,s,x) := by
  have u := tendsCAt_id (l := l) (n := 3) (x := (t,s,x))
  exact ((tendsCAt_fixed (c := (0:ℝ))).prodMk u).andThen (h.family.ticket t s hx)

lemma defect (q : ℝ × V 3) (hq : rad q.2 = 1) :
    TendsCAt 3 l (fun i => (b i).defect) a.defect q := by
  have u := tendsCAt_id (l := l) (n := 3) (x := q)
  exact ((tendsCAt_fixed (c := (0:ℝ))).prodMk u).andThen (h.family.defect q hq)

end RegularLimit

end Ticker

/-!
## Exponentially weighted ticket convergence

A parameter trick. Blend each window from its limit along a line,
*amplifying* its error by the weight as the parameter moves. We still
have convergence, uniformly near parameter zero, to the constant
family of limit windows. The same therefore holds for ticket readings;
differencing along a parameter interval of length `1 / weight` gives
the desired exponentially small error — just another smooth difference
quotient.

The parameter interpolation needn't be physically meaningful.
Only the turn functional is evaluated on interpolants.
-/

lemma boost_pos (c : ℝ) (n : ℕ) : 0 < boost c n := Real.exp_pos _

lemma summable_boost {c : ℝ} (hc : c < 0) : Summable (boost c) := by
  apply (summable_geometric_of_lt_one (Real.exp_pos c).le (Real.exp_lt_one_iff.mpr hc)).congr
  intro n
  rw [boost, mul_comm, Real.exp_nat_mul]

lemma tendsto_inv_boost {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (boost c n)⁻¹) atTop (𝓝 0) := by
  apply (summable_boost (neg_neg_of_pos hc)).tendsto_atTop_zero.congr
  intro n
  rw [boost, boost, neg_mul, Real.exp_neg]

section Fading

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω} {c d : ℝ}
  {f : ℕ → E → F} {f₀ : E → F} {x : E}

lemma Fading.mono (h : Fading k c f f₀ x) (hd : d ≤ c) :
    Fading k d f f₀ x := by
  rcases hd.eq_or_lt with rfl | hd
  · exact h
  have ht := (summable_boost (sub_neg.mpr hd)).tendsto_atTop_zero
  have u : TendsCAt k atTop (fun n _ => boost (d-c) n) (fun _ => 0) x :=
    tendsCAt_const ht
  refine (u.smul h).congr (.of_forall ?_) (.of_forall ?_)
  · rintro ⟨n,p⟩
    simp only [Pi.smul_apply, smul_smul, boost, ← Real.exp_add, ← add_mul, sub_add_cancel]
  · exact fun _ => zero_smul _ _

private lemma partial_zero (F₀ : E → F) (x : E) :
    fderiv ℝ (fun p : ℝ × E => F₀ p.2) (0,x) (1,0) = 0 := by
  by_cases h : DifferentiableAt ℝ (fun p : ℝ × E => F₀ p.2) (0,x)
  · have d := h.hasFDerivAt.comp (0:ℝ) (f := fun y => (y,x)) (hasFDerivAt_prodMk_left 0 x)
    exact d.hasDerivAt.unique (hasDerivAt_const (0:ℝ) (F₀ x))
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

private lemma along [CompleteSpace F] {G : ℕ → ℝ × E → F} (hc : 0 < c)
    (h : TendsCAt 3 atTop G (fun p => f₀ p.2) (0,x))
    (h0 : ∀ n y, G n (0,y) = f₀ y)
    (h1 : ∀ n y, G n ((boost c n)⁻¹,y) = f n y) :
    Fading 2 c f f₀ x := by
  have u₀ : TendsCAt 2 (atTop : Filter ℕ) (fun _ y => ((0:ℝ),y))
      (fun y => (0,y)) x := tendsCAt_fixed.prodMk tendsCAt_id
  have u₁ : TendsCAt 2 atTop (fun n y => ((boost c n)⁻¹,y))
      (fun y => (0,y)) x :=
    (tendsCAt_const (tendsto_inv_boost hc)).prodMk tendsCAt_id
  have d : TendsCAt 2 atTop (fun n y => boost c n • (((boost c n)⁻¹,y) - (0,y)))
      (fun _ => (1,0)) x := by
    simpa only [Prod.mk_sub_mk, sub_zero, sub_self, Prod.smul_mk, smul_eq_mul,
      mul_inv_cancel₀ (boost_pos _ _).ne', smul_zero] using
      (tendsCAt_fixed (n := 2) (l := (atTop : Filter ℕ)) (x := x)
        (c := ((1,0) : ℝ × E)))
  have t := u₀.smul_sub_post u₁ (c := boost c) d h (by decide) (by decide)
  refine t.congr (.of_forall ?_) (.of_forall ?_)
  · rintro ⟨n,y⟩
    rw [h0,h1]
    rfl
  · exact fun y => partial_zero f₀ y

end Fading

namespace Ticker

private def blend (a : Ticker) (b : Ticker) (u t : ℝ) : Ticker where
  g := a.g + t • (u • (b.g - a.g))
  r := a.r + t • (u • (b.r - a.r))

private lemma blend_zero (a b : Ticker) (u : ℝ) : blend a b u 0 = a := by
  simp only [blend, zero_smul, add_zero]

private lemma blend_inv (a b : Ticker) {u : ℝ} (hu : u ≠ 0) :
    blend a b u u⁻¹ = b := by
  simp only [blend, inv_smul_smul₀ hu, add_sub_cancel]

private lemma family {a : Ticker} {b : ℕ → Ticker} {c : ℝ}
    (r : a.Regular)
    (hg : ∀ p, Fading 4 c (fun n => (b n).g) a.g p)
    (hr : ∀ q : ℝ × V 3, rad q.2 = 1 → Fading 4 c (fun n => (b n).r) a.r q) :
    FamilyLimit atTop (fun n => blend a (b n) (boost c n)) a where
  toRegular := r
  metric p := by
    have i := tendsCAt_id (n := 4) (x := ((0:ℝ),p)) (l := (atTop : Filter ℕ))
    have z := (i.snd.post r.cd.contDiffAt).add (i.fst.smul (i.snd.andThen (hg p)))
    simp only [Pi.zero_apply, smul_zero, add_zero] at z
    exact z
  radius q hx := by
    have i := tendsCAt_id (n := 4) (x := ((0:ℝ),q)) (l := (atTop : Filter ℕ))
    have z := (i.snd.post (r.reg.cd trivial hx)).add (i.fst.smul (i.snd.andThen (hr q hx)))
    simp only [Pi.zero_apply, smul_zero, add_zero] at z
    exact z

lemma SwiftLimit.ticket [SpeedAPI] {a : Ticker} {b : ℕ → Ticker}
    (h : a.SwiftLimit b) :
    ∃ c > 0, ∀ (t s : ℝ) (x : V 3), x ≠ 0 →
      Fading 2 c (fun n => (b n).ticket) a.ticket (t,s,x) := by
  obtain ⟨cg,hcg,hg⟩ := h.fastMetric
  obtain ⟨cr,hcr,hr⟩ := h.fastRadius
  have hc := lt_min hcg hcr
  refine ⟨_, hc, fun t s x hx => ?_⟩
  have v := family h.toRegular (c := min cg cr)
    (fun p => (hg p).mono (min_le_left ..))
    (fun q hy => (hr q hy).mono (min_le_right ..))
  exact along hc (v.ticket t s hx)
    (fun n y => by dsimp only; rw [blend_zero])
    (fun n y => by dsimp only; rw [blend_inv _ _ (boost_pos _ n).ne'])

end Ticker

/-!
## Conformal window invariance

A shifted readout, even after multiplying the metric by arbitrary
positive factors, is given exactly by the turn functional on the
shifted ticker.
-/

namespace Ticker

lemma angular_conformal {g g' : V 4 → Mat 4 4}
    (he : ∀ p, ∃ c > (0:ℝ), g' p = c • g p) : angular g' = angular g := by
  funext j
  obtain ⟨c, hc, e⟩ := he (place j.1 j.2.1)
  unfold angular velocity velocityAt
  rw [e, smul_minVel hc]

namespace Window

variable {a b : Ticker} {w : ℝ} (h : a.Window w b)
include h

lemma defect (t : ℝ) (x : V 3) : b.defect (t,x) = a.defect (w+t,x) := by
  unfold Ticker.defect
  rw [speed_conformal h.conformal, add_comm w t,
    show (t+w,x) = (t,x) + (w,0) by simp, jet_shift h.radius, speed_shift (fun _ => rfl)]

lemma field : b.field = fun q => a.field (w + q.1,q.2) := by
  funext q
  unfold Ticker.field
  rw [angular_conformal h.conformal, show (w+q.1,q.2) = q + (w,0) by ext <;> simp [add_comm],
    jet_shift h.radius, angular_shift (fun _ => rfl)]

lemma rate (t : ℝ) (x : V 3) : b.rate (t,x) = a.rate (w+t,x) := by
  unfold Ticker.rate
  rw [add_comm, show (t+w,x) = (t,x) + (w,0) by simp, jet_shift h.radius,
    alpha_shift (fun _ => rfl)]
  unfold alpha
  rw [speed_conformal h.conformal]

lemma go (t s : ℝ) (x : V 3) : b.go t s x = a.go (w+t) (w+s) x := by
  unfold Ticker.go
  rw [h.field, odeC_flow_shift]

lemma fee (t s : ℝ) (x : V 3) : b.fee t s x = a.fee (w+t) (w+s) x := by
  unfold Ticker.fee
  simp only [h.rate, h.go]
  exact intervalIntegral.integral_comp_add_left (fun u => a.rate (u,a.go (w+t) u x)) w

lemma ticket (t s : ℝ) (x : V 3) :
    b.ticket (t,s,x) = a.ticket (w+t,w+s,x) :=
  Prod.ext (h.go ..) (h.fee ..)

end Window
end Ticker

/-!
## The turn functional in a market

On an actual window it reads exact steps of the horizon.
-/

namespace Market
variable [SpeedAPI] {ρ : ℝ} {c : Core} (b : Market ρ c) {t s : ℝ} {x : V 3}
include b

private lemma field_cd (ht : t ≤ 0) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (Ticker.ofCore c).field (t,x) := by
  have hr := b.reg (place (t,x) (c.h.r (t,x))) ht
  have hx0 : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  exact (angular_cd (q := (t,x)) (k := 1) (by decide) hx0
    (b.horizon.reg.pos ht hx) (hr.1.of_le (by decide)) hr.2.self_of_nhds _).comp (t,x) <|
    jet_cd (k := 1) (b.horizon.reg.cd ht hx) (by decide)

lemma go_angle (ht : t ≤ 0) (hs : s ≤ 0) (x : V 3) :
    (Ticker.ofCore c).go t s x = traceAngle c t s (angle x) := by
  have hsol : (odeC (Ticker.ofCore c).field).Sol (fun r => traceAngle c t r (angle x)) (Iic 0) :=
    fun _ hr => ⟨b.field_cd hr (b.rad_trace ht hr (rad_angle x)),
      (b.horizontal ht hr (rad_angle x)).hasDerivWithinAt⟩
  simpa only [Ticker.go, b.trace_self ht (rad_angle x)] using
    (odeC_good _).eq_of_sol isPreconnected_Iic hsol ht hs

lemma fee_angle (ht : t ≤ 0) (hs : s ≤ 0) (x : V 3) :
    (Ticker.ofCore c).fee t s x = price c t s (angle x) := by
  apply intervalIntegral.integral_congr
  intro r hr
  beta_reduce
  rw [b.go_angle ht (hr.2.trans (max_le ht hs))]
  rfl

lemma go (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    (Ticker.ofCore c).go t s x = traceAngle c t s x := by
  rw [b.go_angle ht hs, angle_eq hx]

lemma fee (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    (Ticker.ofCore c).fee t s x = price c t s x := by
  rw [b.fee_angle ht hs, angle_eq hx]

lemma ticket_cd (ht : t ≤ 0) (hs : s ≤ 0) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun y => (Ticker.ofCore c).ticket (t,s,y)) x := by
  simp only [Ticker.ticket, b.go_angle ht hs, b.fee_angle ht hs]
  exact (((b.trace_cd ht hs (rad_angle x)).of_le (by decide)).prodMk
    (b.price_cd ht hs (rad_angle x))).comp x
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_angle hx)))

end Market

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
