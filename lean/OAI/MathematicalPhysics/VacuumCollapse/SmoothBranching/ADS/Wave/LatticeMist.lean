module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMaintain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinPlay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Differentiating the gas solution

Reflecting synthesis. Given the gas module (`VaporLaw`), differentiability
at zero forcing (with respect to masses) follows by holomorphicity here
on open balls for the wallet of liftable masses.

* Derivatives inherit slowness and locality, and indeed can be uniformly
  approximated by difference quotients.
* Furthermore in slowly varying interiors one can replace an actual
  potential derivative by an entirely **scalar** benchmark derivative,
  at high accuracy. Use holomorphicity already on lines with just-detectable
  variations, and flat comparison there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Engine

section
variable [Zoom] [ArcTheory]
variable {E F : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Gauze F]
variable {W : Wallet E} {V : Wallet F} {a b p r : ℝ}
  {f : E → F} {o x y : E}

theorem Engine.OnBall.quote (h : OnBall W V a b f o)
    (hx : x ∈ W.ball a o) (hy : W p y) (hr : a < r+p) :
    V (r+b+2*(p-a)) (difZ f x y - (mon r)⁻¹ • (f (x + mon r • y) - f x)) := by
  have k := ((h.jet hx (p := (r+p)-a)
    (by rw [add_sub_cancel]; exact hy.smul (Price.mon r))).2.2 (sub_pos.mpr hr)).2
  rw [h.difZ_smul hx hy.has] at k
  have l := k.sub_symm.smul (ExactPrice.mon r).low.inv
  rw [smul_sub, inv_smul_smul₀ (mon_pos _).ne'] at l
  exact l.mono (by linarith only)

end

variable [Request] [Design] [Block] [Loom]

namespace Vapor

/-! ## Balls of liftable masses -/

def purse : Wallet (Site → K) where
  val := Tangent
  law := {
    zero := ⟨.const _, .zero⟩
    add h g := ⟨h.lifts.add g.lifts, h.price.add g.price⟩
    smul {_ _ _ a} k h := ⟨(LiftsOn.const a).smul h.lifts, k.smul h.price⟩
    mono h r := ⟨h.lifts, h.price.mono r⟩
    close h := ⟨(h _ (sub_one_lt _)).lifts, .close (fun q r => (h q r).price)⟩
    bound h := h.price
    limit k h := by
      refine ⟨LiftsOn.limit (fun r => ?_), k.price (h.mono fun _ hx => hx.price)⟩
      obtain ⟨n, l, near⟩ := (h.and (k r)).exists
      exact ⟨_, l.lifts, fun i _ => near i⟩
  }

variable {σ y τ : Site → K} {p r : ℝ}

theorem Tangent.wallet (h : Tangent p y) : purse p y := h

theorem Margins.weights (h : Margins σ) (hp : 0 < p) (ht : τ ∈ purse.ball p σ) : Weights τ :=
  let k : Tangent p (τ - σ) := ht
  h.weigh ((k.lifts.add h.lifts).congr (fun _ _ => sub_add_cancel ..)) (k.price.high hp)

variable [Vapor] [SiteTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [VaporLaw]

namespace Margins

variable (h : Margins σ)
include h

theorem balls (hp : 0 < p) :
    OnBall purse purse p p (fun τ => pot τ 0) σ ∧
    OnBall purse purse p p (fun τ => gap τ 0) σ := by
  have k := h.toWeights.input.output
  have weigh {τ} (ht : τ ∈ purse.ball p σ) := (h.weights hp ht).input
  have arc {τ} (a : Arc τ) (m : Set.MapsTo τ delta (purse.ball p σ)) :=
    VaporLaw.arc (fun _ hx => weigh (m hx)) a (.const _)
  have near {τ} (ht : τ ∈ purse.ball p σ) :=
    h.close h.toWeights.input (by rw [sub_self]; exact .zero)
      (weigh ht) hp ((Wallet.mem_ball.mp ht).price) (by rw [sub_self]; exact .zero)
  exact
    ⟨⟨fun _ a m => (arc a m).2.2, fun τ ht =>
      ⟨(weigh ht).output.pot_lifts.sub k.pot_lifts, (near ht).pot⟩⟩,
     ⟨fun _ a m => (arc a m).2.1, fun τ ht =>
      ⟨(weigh ht).output.gap_lifts.sub k.gap_lifts, (near ht).gap⟩⟩⟩

end Margins

def breath (p b : ℝ) : K := mon (max (2-p) (b+1-2*p))

theorem Margins.approx (h : Margins σ) (hy : Tangent p y) (b) :
    let t := breath p b
    let τ := σ + t • y
    Weights τ ∧
    Price b (dpot σ y - t⁻¹ • (pot τ 0 - pot σ 0)) ∧
    Price b (dgap σ y - t⁻¹ • (gap τ 0 - gap σ 0)) := by
  obtain ⟨P, G⟩ := h.balls zero_lt_one
  let r := max (2-p) (b+1-2*p)
  have a : 1 < r+p := by linarith only [show 2-p ≤ r from le_max_left ..]
  have c : b ≤ r+1+2*(p-1) := by linarith only [show b+1-2*p ≤ r from le_max_right ..]
  exact ⟨h.weights zero_lt_one (Wallet.add_mem_ball Wallet.ball_self
      ((hy.wallet.smul (Price.mon r)).mono a.le)),
    (P.quote Wallet.ball_self hy.wallet a).price.mono c,
    (G.quote Wallet.ball_self hy.wallet a).price.mono c⟩

private theorem lifts {P R : Type} [Reps P R] {U : Set P} {σ y : P → Site → K}
    (h : ∀ z ∈ U, Margins (σ z)) (hy : ∀ z ∈ U, Tangent p (y z))
    (l : Joint U σ) (m : Joint U y) :
    Joint U (fun z => dpot (σ z) (y z)) := by
  have lift {τ : P → Site → K} (w : ∀ z ∈ U, Weights (τ z)) (j : Joint U τ) :=
    (VaporLaw.lifts (fun _ hz => (w _ hz).input) j (LiftsOn.const 0)).2.2
  have k := lift (fun _ hz => (h _ hz).toWeights) l
  refine LiftsOn.limit fun b => ?_
  have e (z) (hz : z ∈ U) := (h z hz).approx (hy z hz) b
  have j := lift (fun _ hz => (e _ hz).1)
    (LiftsOn.add l ((LiftsOn.const (breath p b)).smul m))
  exact ⟨_, (LiftsOn.const (breath p b)⁻¹).smul (LiftsOn.sub j k),
    fun z hz => ((e z.1 hz).2.1 z.2).sub_symm⟩

private theorem plays [PlayLaw] {i : Site} (h : Margins σ) (hy : Tangent p y)
    (a : 0.25 * Jj ≤ r) (b : r ≤ 0.5 * Jj) (c : mon (-r) ≤ i.steps 0)
    (g : PlaysAt r i σ) (k : PlaysAt r i y) :
    PlaysAt r i (dpot σ y) := by
  have play {τ} (w : Weights τ) (j : PlaysAt r i τ) :=
    (VaporLaw.plays w.input a b c j (Plays.const 0)).2
  refine PlayLaw.of_approx (by zprice [a]) fun q => ?_
  obtain ⟨w, e, -⟩ := h.approx hy q
  have j := play w (g.add (Plays.smul (.const (breath p q)) k))
  refine ⟨_, Plays.smul (.const (breath p q)⁻¹) (j.sub (play h.toWeights g)), ?_⟩
  exact fun _ _ _ => e _

private theorem localize {i : Site} (h : Margins σ) (hy : Tangent p y)
    (zero : ∀ j, i.steps j ≤ radius → y j = 0) :
    Price (p + saving) (dpot σ y i) ∧ Price (p + saving) (dgap σ y i) := by
  let r := max (2-p) (p+saving+1-2*p)
  let t := mon r
  let τ := σ + t • y
  obtain ⟨w, P, G⟩ := h.approx hy (p + saving)
  have cost : Price (r+p) (τ - σ) := by
    rw [show τ - σ = t • y from add_sub_cancel_left ..]
    exact (Price.mon _).smul hy.price
  have eq (j) (hj : i.steps j ≤ radius) : τ j = σ j := by simp [τ, zero j hj]
  obtain ⟨g, k⟩ := VaporLaw.locality w h.toWeights cost eq
  have aux {x z : K} (u : Price (p + saving) (x - t⁻¹ • z)) (v : Price (r+p+saving) z) :
      Price (p + saving) x := by
    rw [← sub_add_cancel x (t⁻¹ • z)]
    exact u.add (((ExactPrice.mon r).low.inv.smul v).mono (by linarith only))
  exact ⟨aux (P i) k, aux (G i) g⟩

/-! ## Interior -/

/-- Flat comparison when still in the ball about σ and matching the
constant array locally up to a price error. -/
private theorem compare (h : Margins σ) (w : Weights τ) (hw : High 0 (τ-σ))
    (pos : 0 < r) (hr : r ≤ saving) {i : Site} (hi : radius < i.steps 0) {u}
    (c : ∀ j, i.steps j ≤ radius → Price r (τ j - u)) :
    Price r (pot τ 0 i - flat u) := by
  let τ' (j) := if i.steps j ≤ radius then u else τ j
  have lifts : Lifts τ' :=
    ((Site.lifts_steps_left i).int_le_const (fun _ _ => Site.steps_int ..) _).if_then_else
      (.const _) w.lifts
  have cost : Price r (τ'-τ) := by
    intro j
    rw [Pi.sub_apply]
    unfold τ'
    split
    next d => exact (c j d).sub_symm
    · rw [sub_self]; exact .zero
  have w' := h.weigh lifts ((cost.high pos).sub_trans hw)
  have g := h.close w.input hw w'.input pos cost (by rw [sub_self]; exact .zero)
  exact (g.pot i).sub_symm.sub_trans
    ((VaporLaw.interior w' hi (fun _ d => ite_eq_left d)).2.mono hr)

omit [SiteTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] in
private theorem flat_line {u a} (hu : |u - 1| ≤ light / 2) (ha : Price 0 a) :
    Arc (fun t => flat (u + t • a)) := by
  let b (x) (i : Site) := if i = 0 then light else x
  have l (x) : Lifts (b x) :=
    (LiftsOn.id.site_eq (.const 0)).if_then_else (.const _) (.const _)
  have m : Margins (b u) :=
    ⟨l _, fun i hi => by simpa only [b, ite_eq_right hi], by
      simp only [b, ite_eq_left, sub_self, abs_zero]
      exact div_nonneg light_pos.le (by norm_num)⟩
  have line : Arc (fun t => b (u + t • a)) := by
    intro i
    by_cases hi : i = 0
    · simp only [b, ite_eq_left hi]
      exact .const _
    simp only [b, ite_eq_right hi]
    exact .line ..
  have w (t : K) (ht : High 0 t) : Weights (b (u + t • a)) := by
    refine m.weigh (l _) ?_
    obtain ⟨r, hr, cost⟩ := show High 0 (t • a) from by simpa using ht.smul_price ha
    refine ⟨r, hr, fun i => ?_⟩
    by_cases hi : i = 0
    · simp only [Pi.sub_apply, b, ite_eq_left hi, sub_self]
      exact .zero
    simpa [b, hi]
  exact (VaporLaw.arc (fun t ht => (w t ht).input) line (.const _)).2.2 _

private theorem interior_zero (h : Margins σ) (hy : Tangent 0 y)
    {i : Site} {u a}
    (hi : radius < i.steps 0) (hu : |u - 1| ≤ light / 2) (pos : 0 < r) (hr : r ≤ saving)
    (k : ∀ j, i.steps j ≤ radius → Price r (σ j - u) ∧ Price r (y j - a)) :
    Price r (dpot σ y i - a * difZ flat u 1) := by
  have pa : Price 0 a := by
    have c := (k i (i.steps_self.trans_le (mon_pos _).le)).2
    simpa only [sub_sub_cancel] using (hy.price i).sub (c.mono pos.le)
  let z (t : K) := σ + t • y
  have near (t : K) (ht : High 0 t) : High 0 (z t - σ) := by
    simpa only [z, add_sub_cancel_left, zero_add] using ht.smul_price hy.price
  have w (t) (ht : High 0 t) := h.weigh
    (h.lifts.add ((LiftsOn.const t).smul hy.lifts)) (near t ht)

  let f (t) := pot (z t) 0 i - flat (u + t • a)
  have arc : Arc f :=
    ((VaporLaw.arc (fun t ht => (w t ht).input) (.gline σ y) (.const _)).2.2 i).sub
      (flat_line hu pa)
  have pf (t) (ht : High 0 t) : Price r (f t) := by
    apply compare h (w t ht) (near t ht) pos hr hi
    intro j d
    rw [add_sub_add_comm, ← smul_sub]
    exact (k j d).1.add (by simpa using ht.price.smul (k j d).2)
  have df := arc.price_difZ pf zero_mem_delta Price.one
  have flat_diff : HasDifZ flat u a (a * difZ flat u 1) := by
    simpa only [smul_eq_mul, mul_one] using
      (hasDifZ_of_arc (flat_line hu Price.one)).dir_smul a
  have d : HasDifZ f 0 1 (dpot σ y i - a * difZ flat u 1) :=
    ((hasDifZ_line_iff.mpr
      ((h.balls zero_lt_one).1.hasDifZ Wallet.ball_self hy.wallet.has)).apply i).sub
        (hasDifZ_line_iff.mpr flat_diff)
  rwa [d.difZ, add_zero] at df

private theorem variation (h : Margins σ) (hy : Tangent p y) : Variation σ y p := by
  obtain ⟨P, G⟩ := h.balls zero_lt_one
  have v := hy.wallet.has
  exact {
    pot_deriv := P.hasDifZ Wallet.ball_self v
    gap_deriv := G.hasDifZ Wallet.ball_self v
    pot_bound := add_sub_cancel 1 p ▸ P.derivative Wallet.ball_self hy.wallet
    gap_bound := add_sub_cancel 1 p ▸ G.derivative Wallet.ball_self hy.wallet
    pot_add hz := P.difZ_add Wallet.ball_self v hz.wallet.has
    pot_smul := P.difZ_smul Wallet.ball_self v
    locality := localize h hy
    interior := by
      intro i r u a hi hu pos hr k
      let t := mon (-p)
      have yt : purse 0 (t • y) := by
        simpa only [neg_add_cancel] using hy.wallet.smul (Price.mon (-p))
      have e := interior_zero h yt hi hu pos hr (a := t • a) (fun j d => ⟨(k j d).1, by
        rw [Pi.smul_apply, ← smul_sub]
        simpa only [neg_add_cancel_left] using (Price.mon (-p)).smul (k j d).2⟩)
      have s : dpot σ (t • y) = t • dpot σ y := P.difZ_smul Wallet.ball_self v _
      rw [s, Pi.smul_apply, smul_mul_assoc, ← smul_sub] at e
      unfold t at e
      rw [mon_neg] at e
      simpa only [smul_inv_smul₀ (mon_pos p).ne'] using (Price.mon p).smul e
  }

theorem solveAD [PlayLaw] : VaporAD := ⟨variation, lifts, plays⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Vapor.solveAD

end Vapor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
