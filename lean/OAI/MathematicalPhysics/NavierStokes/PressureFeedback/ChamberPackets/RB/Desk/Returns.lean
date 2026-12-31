module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RB.TestEquationsAndCoercivity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RB.TameProjectionEstimate


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology
open scoped FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.RB

open Cargo

variable {p : CostBounds}

/-!
### Contraction at the physical growth rate

A Bielecki budget for closing Picard iteration with a rate
nearly as cheap as S^1.11. This needs both

* following the transported quantity in physical components;
* the sharper projection estimate in the active zones,
  not through a generic packet estimate.

This way we can afford a finite iteration, as needed for
probe degree and QC budgets.

-/

namespace Desk

variable (d : Desk p)

/-- Momentum increment in response to a velocity increment. -/
def take (Z : Field) : Field := prim d.a d.f.b (d.kick Z)

/-- Source in physical components. -/
def force (Z : Field) : Field := fun t z =>
  cross (Z t z) (adjug (d.r.O t z) (d.f.η z))

def drive (Z : Field) : Field := d.force Z -
  fun t z => transp (d.r.A t z) (d.mom (d.take Z) t z)

/-! ### Physical equation -/

theorem force_eq (Z t z) :
    d.force Z t z = transp (d.r.O t z) (d.kick Z t z) :=
  (transp_cross_left ..).symm

private theorem unit_deriv {E : Type} [NormedRing E] [CompleteSpace E] [NormedAlgebra ℝ E]
    (U : ℝ → Eˣ) {u I t} (h : HasDerivWithinAt (fun s => (U s : E)) u I t) :
    HasDerivWithinAt (fun s => (↑(U s)⁻¹ : E)) (-(↑(U t)⁻¹ * u * ↑(U t)⁻¹)) I t := by
  rw [show (fun s => (↑(U s)⁻¹ : E)) = Ring.inverse ∘ (fun s => (U s : E))
    from funext fun s => (Ring.inverse_unit (U s)).symm]
  exact (hasFDerivAt_ringInverse (U t)).comp_hasDerivWithinAt t h

private theorem moving {z} (hz : z.1 ∈ cabins d.c 200) :
    HasDerivR (fun t => transp (d.r.O t z))
      (fun t => -(transp (d.r.A t z) * transp (d.r.O t z))) (Icc d.a d.f.b) := by
  apply HasDerivR.mono _ (Icc_subset_Icc_left d.ha.1)
  have hm := d.h.woven.muted
  have hc := d.ok.cabins_inside (j := 1000) (by norm_num) (by norm_num) hz
  let U (t) : (Mat 3 3)ˣ :=
    ⟨d.f.o.F t z, d.r.O t z, by rw [d.O_eq t hz, mat_mul_inverse (hm.det_ne _ _ hc)],
      d.hr.inverse _ _ hz⟩
  apply hasDerivR_of_deriv
  intro t ht
  have h : HasDerivWithinAt (fun s => d.r.O s z) (-(d.r.O t z * d.r.A t z)) d.f.period t := by
    rw [d.hr.skew _ _ hz, ← mul_assoc]
    exact unit_deriv U (hm.deriv_F d.ok.toChartOk hc ht)
  have := (transpCLM ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  rw [map_neg, transpCLM_apply, transp_mul] at this
  exact this

theorem clip_O {z} (hz : z.1 ∈ cabins d.c 200) {t} (ht : d.a ≤ t) :
    d.r.O (clip d.a d.f.b t) z = d.r.O t z := by
  have hc := d.ok.cabins_inside (j := 1000) (by norm_num) (by norm_num) hz
  have he : clip d.a d.f.b t = clip d.f.a d.f.b t := by
    have ha := le_min ht d.ha.2
    rw [clip, max_eq_right ha, clip, max_eq_right (d.ha.1.trans ha)]
  rw [he, d.O_eq _ hz, d.O_eq t hz]
  exact congrArg _ (d.h.woven.muted.frozen_F d.ok.toChartOk hc t)

variable [p.Ready] {Z : Field}

theorem good_drive (h : Good Z) : Good (d.drive Z) := by
  have hh := d.good_kick h
  rw [drive, show d.force Z = d.mom (d.kick Z) from funext fun t => funext (d.force_eq Z t)]
  exact (d.good_mom hh).sub
    ((d.hr.good.map (transpCLM ℝ)).clm (d.good_mom (hh.prim _ _)))

private theorem slope (h : Good Z) {z} (hz : z.1 ∈ cabins d.c 200) :
    HasDerivR (fun t => d.mom (d.take Z) t z) (fun t => d.drive Z t z)
      (Icc d.a d.f.b) := by
  have hv := (d.good_kick h).hasDtR_prim d.a d.f.b z
  have hm := d.moving hz
  refine ⟨hm.cont.clm_apply hv.cont, ?_⟩
  intro t ht
  rw [drive, Pi.sub_apply, Pi.sub_apply, d.force_eq]
  rw [sub_eq_neg_add]
  exact (hm.deriv t ht).clm_apply (hv.deriv t ht)

/-- The equation used for the growth estimate. The increment in physical
components feels a transport rate `A` and the forcing in physical components. -/
theorem moving_momentum (h : Good Z) :
    d.mom (d.take Z) = prim d.a d.f.b (d.drive Z) := by
  funext t z
  by_cases hz : z.1 ∈ cabins d.c 200
  · rcases le_total t d.a with ht|ht
    · simp [mom, take, prim_eq_zero ht]
    have hc := clip_mem d.ha.2 t
    rw [prim, ((d.slope h hz).mono (Icc_subset_Icc_right hc.2)).integral_eq_sub hc.1
      ((d.good_drive h).intervalIntegrable z _ _)]
    simp only [mom, take, d.clip_O hz ht, prim_left, Pi.zero_apply, map_zero, sub_zero]
    simp only [prim, clip_eq hc]
  · obtain ⟨x, i⟩ := z
    have hx : x ∉ cabins d.c 0 := fun e => hz (d.ok.cabins_mono (by norm_num) e)
    have hk (t) : d.kick Z t (x, i) = 0 := by
      rw [kick, d.hr.eta_lives x hx, cross_zero_right]
    simp [mom, take, prim, drive, d.force_eq, hk]

/-! ### Exponential budget -/

def surge (t : ℝ) := Real.exp (p.S ^ (1.12 : ℝ) * clip d.a d.f.b t)

theorem one_surge (t) : 1 ≤ d.surge t := by
  have h : 0 ≤ clip d.a d.f.b t :=
    (d.h.woven.start.trans d.ha.1).trans left_le_clip
  exact Real.one_le_exp (by spend [h])

theorem surge_le (t) : d.surge t ≤ p.x 1.13 := by
  rw [surge, CostBounds.Ready.x_eq, Real.exp_le_exp]
  push_cast
  spend [(clip_mem d.ha.2 t).2.trans d.h.woven.stop]

omit [p.Ready] in
theorem surge_prim {W : Field} (h : Good W) {B} (hb : 0 ≤ B)
    {i} (hw : ∀ t, d.E (slice (W t) i) (B * d.surge t * p.S ^ (1.12 : ℝ))) (t) :
    d.E (slice (prim d.a d.f.b W t) i) (B * d.surge t) := by
  have hc := clip_mem d.ha.2 t
  let a := p.S ^ (1.12 : ℝ)
  let f := fun s => B * Real.exp (a * s)
  have hf : Continuous (fun s => f s * a) := by unfold f; fun_prop
  have hi := hf.intervalIntegrable (μ := MeasureTheory.volume) d.a (clip d.a d.f.b t)
  have hd (s) : HasDerivAt f (f s * a) s := by
    simpa [f, mul_assoc] using (((hasDerivAt_id' s).const_mul a).exp.const_mul B)
  refine (eOn_integral (h.slice i) hc.1 hi ?_).weaken ?_
  · intro s hs
    have g := hw s
    rw [surge, clip_eq ⟨hs.1.le, hs.2.trans hc.2⟩] at g
    exact g
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
    exact sub_le_self _ (mul_nonneg hb (Real.exp_pos _).le)

/-- Velocity increment estimate, with better cost on active zones. -/
structure Air (Z : Field) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  raw (t i) : d.E (slice (Z t) i) (p.a 890 * (B * d.surge t))
  near (t i) : d.E (d.β • slice (Z t) i) (p.L ^ 20 * (B * d.surge t))

namespace Air

variable {d} {B : ℝ}

theorem zero (hb : 0 ≤ B) : d.Air 0 B := by
  refine ⟨hb, ?_, ?_⟩
  · intro t i
    exact HolderJetOn.zero.weaken (by spend [hb, d.one_surge t])
  · intro t i
    exact via .zero
      (by spend [hb, d.one_surge t]) (fun x => show d.β x • (0 : R3) = 0 from smul_zero _)

variable (h : d.Air Z B)
include h

private theorem forcing (t i) :
    d.E (slice (d.force Z t) i) (p.S ^ (1.111 : ℝ) * (B * d.surge t)) := by
  have wh := (d.hr.whirl t i).order (d.hk.2.trans (by decide))
  refine via (cross_E (h.near t i) wh) (by spend [h.nonneg, d.one_surge t]) ?_
  intro x
  dsimp only [slice, force, Pi.smul_apply']
  by_cases hx : x ∈ cabins d.c 0
  · rw [d.β_one hx, one_smul]
  · rw [d.hr.eta_lives x hx, map_zero, cross_zero_right, cross_zero_right]

private theorem physical (hg : Good Z) (t i) :
    d.E (slice (d.mom (d.take Z) t) i) (1 / 10 * B * d.surge t) := by
  let P := fun r => ∀ t,
    d.E (slice (d.mom (d.take Z) t) i) (r * B * d.surge t)
  have hb := h.nonneg
  -- Initial cost: commute nothing.
  have init : P (p.a 892) := by
    intro t
    have take : d.E (slice (d.take Z t) i) (p.a 891 * B * d.surge t) := by
      refine d.surge_prim (d.good_kick hg) (by spend [hb]) (fun s => ?_) t
      exact (cross_E ((d.O_E s i).clm_apply (h.raw s i)) (d.η_E i)).weaken
        (by spend [hb, d.one_surge s])
    exact ((transpose_E (d.O_E t i)).clm_apply take).weaken
      (by spend [hb, d.one_surge t])
  have test : AbsorptionTest P := .all fun s =>
    (HolderJetOn.priceTest.scaleRight (zero_le_one.trans (d.one_surge s))).scaleRight hb
  refine test.absorb ⟨_, init⟩ ?_ t
  -- Improve via physical equation.
  intro r hr hP
  refine ⟨r / 2, by linarith only [hr], ?_⟩
  replace hr := hr.le
  intro t'
  rw [d.moving_momentum hg]
  refine d.surge_prim (d.good_drive hg) (by spend [hb, hr]) (fun s => ?_) t'
  have rate := (d.hr.rate s i).order (d.hk.2.trans (by decide))
  exact ((h.forcing s i).sub ((transpose_E rate).clm_apply (hP s))).weaken
    (by spend [hb, hr, d.one_surge s])

/-- The increment sent to projection by the next Picard step is cheap. -/
theorem source (hg : Good Z) (t i) :
    d.E (slice (d.N (d.take Z) Z t) i) (B * d.surge t) :=
  ((h.physical hg t i).sub ((d.D_E t i).clm_apply (h.raw t i))).weaken
    (by spend [h.nonneg, d.one_surge t])

/-- Add back the (tiny) slip to an approximate projection, to get a
new velocity increment with contracted budgets. -/
theorem contract [KernelTheory] [KernelLaw p] {M Y : Field}
    (hs : ∀ t i, d.Seed (slice (M t) i))
    (hm : ∀ t i, d.E (slice (M t) i) (B * d.surge t))
    (u : ∀ t, Ultra d.c d.k (M t) (p.x 50 * B))
    (v : ∀ t, Ultra d.c d.k (Y t) (p.x 50 * B))
    (he : ∀ t i, d.E (slice (Y t) i - d.P t i (slice (M t) i)) (B / p.a 895)) :
    d.Air (Y + d.slip Z) (B / 2) := by
  have hb := h.nonneg
  have hy t := tame_velocity (hs t)
    ((u t).weaken (by spend [hb, d.one_surge t]))
    ((v t).weaken (by spend [hb, d.one_surge t]))
    (hm t) (fun i => (he t i).weaken (by spend [hb, d.one_surge t]))
  have sr t i := (d.J_E t i).clm_apply (h.raw t i)
  refine ⟨by positivity, ?_, ?_⟩
  · intro t i
    exact ((hy t i).1.add (sr t i)).weaken (by spend [hb, d.one_surge t])
  · intro t i
    refine via ((hy t i).2.add (d.β_E.smul (sr t i))) (by spend [hb, d.one_surge t]) ?_
    intro x
    dsimp only [Pi.smul_apply', slice, Pi.add_apply, slip]
    rw [smul_add]

end Air
end Desk

/-! ### Picard march -/

namespace Desk

variable (d : Desk p)

/-- Partial sum; projection residual modulo an outstanding increment
`R`. One (crude) price for both packet prices and tolerance. -/
structure Part (g K Z R : Field) (m : ℕ) (C : ℝ) : Prop where
  momentum : d.Pack m K C C
  velocity : d.Pack m Z C C
  tight : d.Tight K
  wide : d.Wide Z
  dynamic : d.Dynamic g K Z
  error (t i) : d.E
    (slice (d.U Z t + R t) i - d.P t i (slice (d.N K Z t) i))
    (C / p.x 48)

/-- Increment to be used at the next step. -/
structure Tail (R : Field) (m : ℕ) (C B : ℝ) : Prop where
  packet : d.Pack m R C C
  wide : d.Wide R
  air : d.Air R B

/-- State of the march after several steps. -/
def EnRoute (g : Field) (m : ℕ) (C B : ℝ) : Prop :=
  ∃ K Z R, d.Part g K Z R m C ∧ d.Tail R m C B

variable {d} {g K Z R : Field} {m m' : ℕ} {C C' B : ℝ}

theorem Tail.relax (h : d.Tail R m C B) (hm : m ≤ m') (hc : C ≤ C') :
    d.Tail R m' C' B :=
  ⟨h.packet.grow hm hc hc, h.wide, h.air⟩

variable [p.Ready]

theorem Part.relax (h : d.Part g K Z R m C) (hm : m ≤ m') (hc : C ≤ C') :
    d.Part g K Z R m' C' :=
  ⟨h.momentum.grow hm hc hc, h.velocity.grow hm hc hc, h.tight, h.wide, h.dynamic,
    fun t i => (h.error t i).weaken (by spend [hc, h.momentum.nonneg])⟩

theorem Part.seed (h : d.Part g K Z R m C) (t i) :
    d.Seed (slice (d.N K Z t) i) :=
  (h.tight.N Z).seed (d.good_N h.momentum.good h.velocity.good) t i

variable [KernelTheory]

theorem Part.add {g' K' Z' R'} (h : d.Part g K Z R m C) (j : d.Part g' K' Z' R' m C') :
    d.Part (g + g') (K + K') (Z + Z') (R + R') m (C + C') := by
  refine ⟨h.momentum.add j.momentum, h.velocity.add j.velocity,
    h.tight.add j.tight, h.wide.add j.wide, h.dynamic.add j.dynamic
      h.velocity.good j.velocity.good, ?_⟩
  intro t i
  rw [d.N_add, d.U_add]
  change d.E (_ - d.P t i (slice (d.N K Z t) i + slice (d.N K' Z' t) i)) _
  rw [P_add (h.seed t i) (j.seed t i), add_div]
  refine via ((h.error t i).add (j.error t i)) le_rfl ?_
  intro x
  simp only [slice, Pi.add_apply, Pi.sub_apply]
  abel

/-! ### One step -/

variable [KernelLaw p]

/-- Given an increment (`K,Z`), realize a projection step with
controlled residual. `R` will be the next increment of velocity. -/
private theorem send
    (hk : d.Pack m K C C) (ht : d.Tight K)
    (hz : d.Tail Z m C B) (hd : d.Dynamic g K Z)
    (hm : m ≤ 100 * p.M) (hc : C ≤ p.x 40 * B)
    (hs : ∀ t i, d.E (slice (d.N K Z t) i) (B * d.surge t)) :
    ∃ R, d.Part g K Z (R - Z) (m + 3 * toe p) (p.a 888 * C) ∧
      d.Tail R (m + 3 * toe p) (p.a 888 * C) (B / 2) := by
  have h := toe_le p
  have hn := hk.nonneg
  have hb := hz.air.nonneg
  have hs' := ht.N Z
  have hp := hk.N hz.packet (by omega)
  obtain ⟨v, hv⟩ := hp.mimic hs' (by omega)
  have hm' : m ≤ m + 3 * toe p := Nat.le_add_right ..
  have hi : C ≤ p.a 888 * C := by spend [hn]
  refine ⟨v + d.slip Z,
    ⟨hk.grow hm' hi hi, hz.packet.grow hm' hi hi, ht, hz.wide, hd, ?_⟩, ?_, ?_, ?_⟩
  · intro t i
    have e : d.U Z t + (v + d.slip Z - Z) t = v t := by
      simp only [d.U_eq, Pi.add_apply, Pi.sub_apply]
      abel
    rw [e]
    exact (hv.error t i).weaken (by spend [hn])
  · exact Pack.relax (hv.packet.add (hz.packet.slip (by omega))) (by spend [hn]) (by spend [hn])
  · exact Wide.add hv.zoned (d.tight_slip Z).wide
  · exact hz.air.contract (hs'.seed hp.good) hs
      (fun t => (hp.ultra t).weaken (by spend [hc, hb, hn]))
      (fun t => (hv.packet.ultra t).weaken (by spend [hc, hb, hn]))
      (fun t i => (hv.error t i).weaken (by spend [hc, hb, hn]))

variable {b q : ℝ}

private theorem start (h : d.Request g m b q) :
    d.EnRoute g (m + 4 * toe p) (p.a 890 * q) (p.a 890 * b / 2) := by
  have hb := h.term.nonneg
  have hq := h.term.qc_nonneg
  have hs := h.size
  have hz : d.Tail 0 m q (p.a 890 * b) :=
    ⟨Pack.relax Packet.zero hq hq, .zero, Air.zero (by spend [hb])⟩
  have hk : d.kick 0 = 0 := by
    funext t z
    simp [kick, cross_zero_left]
  have hd : d.Dynamic g g 0 := by rw [Dynamic, hk, prim_zero, add_zero]
  have bound (t i) : d.E (slice (d.N g 0 t) i) (p.a 890 * b * d.surge t) := by
    refine via ((transpose_E (d.O_E t i)).clm_apply (h.term.section_cost (by omega) t i))
      (by spend [hb, d.one_surge t]) ?_
    intro x
    simp [slice, N, mom]
  obtain ⟨R, hp, hr⟩ := send (h.term.relax h.floor le_rfl) h.tight hz hd
    (by omega) (by spend [h.ceiling, hb, hq]) bound
  rw [sub_zero] at hp
  exact ⟨_, _, R, hp.relax (by omega) (by spend [hq]), hr.relax (by omega) (by spend [hq])⟩

private theorem next (h : d.EnRoute g m C B) (hm : m ≤ 10 * p.M) (hc : C ≤ p.x 35 * B) :
    d.EnRoute g (m + 4 * toe p) (p.a 890 * C) (B / 2) := by
  obtain ⟨K, Z, R, hp, hr⟩ := h
  have hb := hr.air.nonneg
  have hn := hr.packet.nonneg
  have ht := toe_le p
  -- Allocate the tail to velocity. Return its momentum increment.
  have hk : d.Pack (m + toe p) (d.take R) (p.a 887 * C) (p.a 887 * C) := by
    have ha := sub_nonneg.mpr d.ha.2
    apply Pack.relax ((hr.packet.kick (by omega)).prim d.law d.ha.2) <;> spend [ha, hn, d.short]
  have hd : d.Dynamic 0 (d.take R) R := (zero_add _).symm
  obtain ⟨W, hj, hw⟩ := send hk hr.wide.kick.prim
    (hr.relax (by omega) (by spend [hn])) hd (by omega)
    (by spend [hc, hb, hn]) (hr.air.source hr.packet.good)
  have hp' := (hp.relax (by omega) le_rfl).add hj
  rw [add_zero, add_sub_cancel] at hp'
  exact ⟨_, _, W, hp'.relax (by omega) (by spend [hn]),
    hw.relax (by omega) (by spend [hn])⟩

/-! ### Iteration -/

section
variable (p)
omit [KernelTheory] [KernelLaw p]

private theorem degree {n} (hn : n ≤ p.N) : (n + 1) * (4 * toe p) ≤ p.M :=
  (Nat.mul_le_mul (by omega) (by omega)).trans (toes p)

private theorem growth {n} (hn : n ≤ p.N) : p.a 890 ^ (n + 1) ≤ p.x 2 := by
  refine (pow_le_pow_left₀ (by spend []) (show p.a 890 ≤ p.V by spend []) _).trans ?_
  rw [CostBounds.Ready.x_eq, ← Real.log_le_iff_le_exp (pow_pos p.V_pos _),
      Real.log_pow, CostBounds.Ready.log_V]
  have : (n : ℝ) ≤ p.N := by exact_mod_cast hn
  push_cast
  spend [this]

private theorem decay : p.x 1.175 ≤ 2 ^ (p.N + 1) := by
  rw [CostBounds.Ready.x_eq, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  have hb : 1 / 2 ≤ Real.log 2 :=
    le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))
  push_cast
  spend [hb]

private theorem overlap {n} (hn : n ≤ p.N) (hb : 0 ≤ b)
    (hc : q ≤ p.x 28 * b) :
    p.a 890 ^ (n + 1) * q ≤ p.x 35 * (p.a 890 * b / 2 ^ (n + 1)) := by
  have hg : (2 : ℝ) ^ (n + 1) ≤ p.a 890 ^ (n + 1) :=
    pow_le_pow_left₀ (by norm_num) (by spend []) _
  have ht : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  spend [hg, ht, hb, hc, growth p hn]

end

private theorem march (h : d.Request g m b q) {n} (hn : n ≤ p.N) :
    d.EnRoute g (m + (n + 1) * (4 * toe p))
      (p.a 890 ^ (n + 1) * q) (p.a 890 * b / 2 ^ (n + 1)) := by
  induction n with
  | zero => simpa using start h
  | succ n ih =>
    have hn' := (Nat.le_succ _).trans hn
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ', mul_assoc, pow_succ (2 : ℝ), ← div_div]
    exact next (ih hn') (by have := degree p hn'; have := h.size; omega)
      (overlap p hn' h.term.nonneg h.ceiling)

/-- Approximate Euler return with satisfactory degree, QC, and
model residual. Both packet prices here are on the QC budget.
A separate bootstrap using coercivity of the active problem
will recover the stronger weighted sharp price. -/
theorem rough (h : d.Request g m b q) :
    ∃ K Z, d.Reply g K Z (m + p.M) (p.x 5 * q) (p.x 5 * q) (b / p.x 1.17) := by
  obtain ⟨K, Z, R, hp, hr⟩ := march h le_rfl
  have hp' := hp.relax (Nat.add_le_add_left (degree p le_rfl) m)
    (mul_le_mul_of_nonneg_right
      ((growth p le_rfl).trans (show p.x 2 ≤ p.x 5 by spend [])) h.term.qc_nonneg)
  refine ⟨K, Z, hp'.momentum, hp'.velocity, hp.tight, hp.wide, ?_, hp.dynamic⟩
  intro t i
  refine via ((hp'.error t i).sub (hr.air.raw t i))
    (by spend [d.surge_le t, d.one_surge t, h.term.nonneg, h.term.qc_nonneg, h.ceiling, decay p]) ?_
  intro x
  simp only [slice, Pi.sub_apply, Pi.add_apply]
  abel

end Desk

/-!
## Recover sharp packet prices

Finish the Euler return in flat coordinates.
For each test we get a weakly perturbed pointwise evolution through
the full section cost, now using values, the tame projection estimate,
and a nilpotence at principal order. This reduces the sharp packet
price in the bootstrap trial. Then absorb starting from `rough`.
-/

namespace Desk

/-! ### Principal operator -/

/-- Horizontal part, for label vectors. -/
def side : Mat 3 3 := 1 - Analysis.VectorCalculus.outer (unitVec 2) (unitVec 2)

theorem side_eq (v) : side v = v - v 2 • unitVec 2 := by
  simp [side]

theorem side_norm : ‖side‖ ≤ 1 + 1 := by
  unfold side
  refine (norm_sub_le ..).trans (add_le_add (by simp) ?_)
  exact (norm_outer_le ..).trans (by simp)

theorem side_cross {v w : R3} (hv : v 2 = 0) (hw : w 2 = 0) :
    side (cross v w) = 0 := by
  have h : cross (unitVec 2) (cross v w) = 0 := by
    simp [cross_cross_right, hv, hw]
  have he (x : R3) : side x = cross (cross (unitVec 2) x) (unitVec 2) := by
    rw [side_eq, cross_cross_left, dot_self, dot_unitVec_right, norm_unitVec,
      one_pow, one_smul]
  rw [he, h, cross_zero_left]

variable (d : Desk p)

/-- Pointwise leading part of the momentum slope as operator on momentum.
The orthogonal projector is what survives of the Leray projector
at pure-normal frequencies. -/
def topSlope (t : ℝ) (i : Ang) (x v : R3) :=
  cross (d.r.O t (x, i) (d.tangent t i x (transp (d.r.O t (x, i)) v))) (d.f.η (x, i))

variable [p.Ready]

/-- Vertical output; vertical input makes no contribution. -/
theorem triangle (t i x v) :
    side (d.topSlope t i x v) = 0 ∧ d.topSlope t i x v = d.topSlope t i x (side v) := by
  unfold topSlope
  by_cases hx : x ∈ cabins d.c 0
  · have hb := ne_zero_of_eq_one (d.β_one hx)
    refine ⟨side_cross (d.tangent_hor t i hb _) (d.hr.horizontal _), ?_⟩
    rw [side_eq, map_sub, map_smul, map_sub, map_smul,
      show transp (d.r.O t (x, i)) (unitVec 2) = d.normal t i x from rfl,
      d.tangent_normal t i hb, smul_zero, sub_zero]
  · simp [d.hr.eta_lives x hx, cross_zero_right]

theorem top_cost {b} (t i) (v : R3 → R3) (h : d.E (fun x => side (v x)) b) :
    d.E (fun x => d.topSlope t i x (v x)) (p.a 888 * b) := by
  have ht := (d.tangent_E t i).clm_apply ((transpose_E (d.O_E t i)).clm_apply h)
  exact via (cross_E ((d.O_E t i).clm_apply ht) (d.η_E i)) (by spend [nn h])
    fun x => (d.triangle ..).2

/-! ### Reading improvement -/

variable {d} [KernelTheory] [KernelLaw p]

namespace Reading

variable {n : ℕ} {H L Y Q : Field}
variable (h : d.Reading n H L Y Q)
include h

section
omit [KernelTheory] [KernelLaw p]

omit [p.Ready] in
private theorem seed (t i) : d.Seed (slice (d.mom L t) i) :=
  h.tight.mom.seed (d.good_mom h.good) t i

private theorem placed_E (t i) :
    d.E (slice (d.mom L t) i) (p.a 887) :=
  ((transpose_E (d.O_E t i)).clm_apply (h.mom t i)).weaken (by spend [])

private theorem slope_true (t i) :
    d.E (slice (Q t - d.kick Y t) i) (p.G ^ (-0.004 : ℝ)) := by
  have δ := cross_E ((d.O_E t i).clm_apply (h.vel t i)) (d.δη_E i)
  refine via ((h.slope t i).sub δ) (by spend []) ?_
  intro x
  simp only [slice, Pi.sub_apply, kick, kickM, cross_sub_right]
  abel

end

variable (hv : ∀ t y, ‖L t y‖ ≤ 4 * p.G ^ (-0.001 : ℝ))
include hv

private theorem principal (t i) :
    d.E (fun x => Q t (x, i) - d.topSlope t i x (L t (x, i))) (p.G ^ (-0.0008 : ℝ)) := by
  have val (x) : ‖d.mom L t (x, i)‖ ≤ p.G ^ (-0.0009 : ℝ) :=
    ((transp (d.r.O t (x, i))).le_of_opNorm_le
      (value (transpose_E (d.O_E t i)) x) (L t (x, i))).trans
      (by spend [hv t (x, i)])
  have ht := tame (h.seed t)
    ((h.input t).weaken (by spend [])) ((h.output t).weaken (by spend []))
    (fun j => (h.placed_E t j).weaken (by spend []))
    (fun j => (h.projection t j).weaken (by spend []))
    i val
  have η := cross_E ((d.O_E t i).clm_apply ht) (d.η_E i)
  refine via ((h.slope_true t i).add η) (by spend []) ?_
  intro x
  simp only [topSlope, slice, Pi.sub_apply, kick, Desk.mom]
  by_cases hx : x ∈ cabins d.c 0
  · rw [d.β_one hx, one_smul, map_sub, cross_sub_left, sub_add_sub_cancel]
  · simp only [d.hr.eta_lives x hx, cross_zero_right, add_zero]

private theorem side_momentum (t i) :
    d.E (fun x => side (L t (x, i))) (p.G ^ (-0.0007 : ℝ)) := by
  have hs (s) : d.E (fun x => side (Q s (x, i))) (p.G ^ (-0.00079 : ℝ)) := by
    refine via ((h.principal hv s i).map side) (by spend [side_norm]) ?_
    intro x
    rw [map_sub, (d.triangle ..).1, sub_zero]
  exact ((h.schedule.map side).cost ((h.start t i).map side) hs).weaken
    (by spend [side_norm])

theorem improved_l (t i) :
    d.E (slice (L t) i) (p.G ^ (-0.0006 : ℝ)) := by
  have hs (s) : d.E (slice (Q s) i) (p.G ^ (-0.00065 : ℝ)) :=
    via ((h.principal hv s i).add
      (d.top_cost s i (slice (L s) i) (h.side_momentum hv s i)))
      (by spend []) fun _ => (sub_add_cancel _ _).symm
  exact (h.schedule.cost (h.start t i) hs).weaken (by spend [])

theorem improved_y (t i) :
    d.E (slice (Y t) i) (p.G ^ (-0.0005 : ℝ)) :=
  (raw (h.seed t i) ((transpose_E (d.O_E t i)).clm_apply (h.improved_l hv t i))
    (h.projection t i)).weaken (by spend [])

end Reading

/-! ### Absorb -/

variable {g K Z : Field} {m : ℕ} {b q : ℝ}

theorem Trial.improved (h : d.Trial g K Z m q) :
    d.Pack m K (1 / 2) q ∧ d.Pack m Z (1 / 2) q := by
  constructor
  · refine h.momentum.pass h.tight.calm (by norm_num) ?_
    intro n hn t i
    exact ((h.read hn).improved_l (h.values hn) t i).weaken (by spend [])
  · refine h.velocity.pass h.wide.calm (by norm_num) ?_
    intro n hn t i
    exact ((h.read hn).improved_y (h.values hn) t i).weaken (by spend [])

section
omit [p.Ready] [KernelTheory] [KernelLaw p]

private theorem Pack.unit {r} (h : d.Pack m K r q) (hr : 0 < r) :
    d.Pack m (r⁻¹ • K) 1 (r⁻¹ * q) := by
  have := h.scale r⁻¹
  rwa [abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'] at this

private theorem Pack.unscale {r} (hr : 0 < r) (h : d.Pack m (r⁻¹ • K) (1 / 2) (r⁻¹ * q)) :
    d.Pack m K (r / 2) q := by
  have := h.scale r
  rwa [smul_inv_smul₀ hr.ne', abs_of_pos hr, mul_inv_cancel_left₀ hr.ne', mul_one_div] at this

private theorem price : AbsorptionTest (fun r => d.Pack m K r q) where
  mono h hr := h.relax hr le_rfl
  of_gt h := (h _ (lt_add_one _)).reprice
    ((AbsorptionTest.bound 0).of_gt fun _ hr => (h _ hr).nonneg)
    (fun t => (Priced.priceTest d.law).of_gt fun _ hr => (h _ hr).priced t)

end

/-- Euler return through packets. -/
theorem returns (d : Desk p) : d.Returns := by
  intro g m b q h ha
  obtain ⟨K, Z, j⟩ := rough h
  suffices d.Pack (m + p.M) K (p.a 905 * b) (p.x 5 * q) ∧
      d.Pack (m + p.M) Z (p.a 905 * b) (p.x 5 * q) from
    ⟨K, Z, { j with momentum := this.1, velocity := this.2 }⟩
  refine (price.both price).absorb ⟨_, j.momentum, j.velocity⟩ ?_
  intro r hr hj
  have hb := h.term.nonneg
  have hq := h.term.qc_nonneg
  have hp : 0 < r := lt_of_le_of_lt (by spend [hb]) hr
  replace hr := hr.le
  have ht : d.Trial (r⁻¹ • g) (r⁻¹ • K) (r⁻¹ • Z) (m + p.M) (r⁻¹ * (p.x 5 * q)) := by
    have a := j.fits.scale r⁻¹
    have g' := h.term.scale r⁻¹
    rw [abs_of_pos (inv_pos.mpr hp)] at a g'
    refine {
      momentum := hj.1.unit hp
      velocity := hj.2.unit hp
      tight := j.tight.smul _
      wide := j.wide.smul _
      fits := a.weaken (by spend [hr, hp, hb])
      dynamic := j.dynamic.smul _
      size := by have := h.size; omega
      bound := by spend [hb, hq, h.ceiling, hp, hr]
      term := g'.grow (Nat.le_add_right ..) (by spend [hr, hp, hb]) (by spend [hp, hq])
      source := h.tight.smul _
      license := ?_ }
    rcases ha with ha|⟨hl, hm, hc, coerces⟩
    · exact .inl ha
    · exact .inr ⟨hl, by omega, by spend [hc, hp, hb, hq, hr], coerces⟩
  exact ⟨_, half_lt_self hp, ht.improved.1.unscale hp, ht.improved.2.unscale hp⟩

end Desk
end PressureFeedback.ChamberPackets.RB

end

end OAI.MathematicalPhysics.NavierStokes
