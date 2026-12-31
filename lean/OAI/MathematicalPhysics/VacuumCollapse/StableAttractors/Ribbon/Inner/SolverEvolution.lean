module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverConstraint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverDepth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.Spot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems

/-!
# Invariant ball

Using the source estimates on a trial, bound the next state given by
the three carrier solves (TT, gauge, tension), defect recovery, and edge
step. This maps the ball strictly inside itself.

The specification `Delivery` keeps track of
PDE and trace success too, for recovery in Settlement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance

open ER Filter Topology

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {q : ℋ (P → State)} {x : ℋ (X 4)} {j : ℕ}

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "d" => (T.s.dep x)
local notation "W" => (T.s.W R x)
local notation "rc" => (T.s.rc x)

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "lo" => (T.s.lo)
local notation "dtLo" => (T.s.dt lo)

/-! ## Negligibility

Measured in the same fused class. Multipliers can be any non-negligible
real budget. Iteration with a power gain produces negligibility.
-/

/-- Negligible relative to a, at one spot. -/
def Ash (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (f : ℋ (P → CirclePt → E)) (a : ℋ ℝ) : Prop :=
  ∀ ⦃r : ℋ ℝ⦄, ¬ T.K.Negl r → (Fuse T p x).J f (a*r)

lemma negl_base {K : Scale} {r : ℋ ℝ} (h : ¬ K.Negl r) :
    ∃ n : ℕ, K.g.Dom (K.val ^ (-(n : ℤ))) r := by
  obtain ⟨e, he⟩ := Scale.not_negl_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (-e)
  exact ⟨n, by dominance only [he, hn]⟩

namespace Ash

variable {f r : ℋ (P → CirclePt → E)} {a : ℋ ℝ}

lemma congr (h : Ash T p x f a) (he : (A).Around fun z => r z.1 z.2 = f z.1 z.2) :
    Ash T p x r a :=
  fun _ hk => (h hk).congr he

lemma add (h : Ash T p x f a) (hr : Ash T p x r a) :
    Ash T p x (fun v z => f v z + r v z) a :=
  fun _ hk => (h hk).add (hr hk)

lemma sub (h : Ash T p x f a) (hr : Ash T p x r a) :
    Ash T p x (fun v z => f v z - r v z) a :=
  fun _ hk => (h hk).sub (hr hk)

lemma stash (h : Ash T p x f a) (v : T.Valid) {k : ℋ ℝ} (hk : ¬ T.K.Negl k) (n : ℕ) :
    (A).J f (a * (k * ℓ^n)) :=
  h (by dominance only [hk, v.sep])

end Ash

lemma Spot.fuse_ash (S : Spot T p g b q x j)
    {f : ℋ (P → CirclePt → E)} {r : ℋ (ℕ → X 4 → ℝ)} {a : ℋ ℝ}
    (h : ∀ n, T.H p f (r n))
    (hr : ∀ n, T.K.g.Dom (r n x * rc^j) (a * T.K.val ^ (-(n : ℤ)))) :
    Ash T p x f a := by
  intro k hk
  obtain ⟨n, hn⟩ := negl_base hk
  exact (fuse_h S.valid S.mem (h n) j).mono (by dominance only [hr n, hn])

/-! ## Negligible carrier and trace -/

/-- Negligible relative to the purse, everywhere on the tube. -/
def Gone (T : Test ι) (p : ℋ P) (f : ℋ (P → CirclePt → E)) : Prop :=
  ∀ (x : ℋ (X 4)), T.In x → ∀ j, Ash T p x f (purse T x j)

variable (T p) in
/-- Negligible initial data relative to `dt`. -/
def Trace (f : ℋ (P → X 3 × ℝ → E)) : Prop :=
  ∀ n : ℕ, T.BdryAng p f lo (fun _ => dtLo * T.K.val ^ (-(n : ℤ)))

namespace Trace

variable {f f' : ℋ (P → X 3 × ℝ → E)}

lemma add (h : Trace T p f) (h' : Trace T p f') :
    Trace T p (fun v z => f v z + f' v z) :=
  fun n y hy t j => (h n y hy t j).add (h' n y hy t j)

lemma clm (h : Trace T p f) (L : E →L[ℝ] G) :
    Trace T p (fun v z => L (f v z)) :=
  fun n y hy t j => (h n y hy t j).clm L

lemma equal (h : Trace T p f) (he : ∀ [Cur] v z, f' v z = f v z) :
    Trace T p f' := by
  have e : @f' = @f := by funext; exact he _ _
  exact e.symm ▸ h

end Trace

def insert (t : ℝ) (z : X 3 × ℝ) : CirclePt := (Fin.snoc z.1 t, z.2)

/-! ## Specification for solved carrier equations -/

/-- Field y solves a paraxial system (with initial data and source;
negligible tolerances), fitting a carrier bound. -/
structure Delivery (T : Test ι) (p : ℋ P) (L : ℋ (P → Lead E))
    (start : ℋ (P → X 3 × ℝ → E)) (src y : ℋ (P → CirclePt → E)) (e l : ℝ) : Prop where
  size : T.H p y (carrier T e l)
  initial : Trace T p (fun v z => y v (insert T.s.lo z) - start v z)
  equation : Gone T p (fun v z => (L v).apply T.s (y v) z - src v z)

section
variable {src y y' : ℋ (P → CirclePt → E)} {L : ℋ (P → Lead E)}
  {u u' : ℋ (P → X 3 × ℝ → E)} {e e' l l' : ℝ}

lemma Delivery.add_homogeneous (h : Delivery T p L u 0 y e l)
    (h' : Delivery T p L u' src y' e' l')
    (hr : ∀ x : ℋ (X 4), T.In x → T.K.g.Dom (carrier T e' l' x) (carrier T e l x)) :
    Delivery T p L (fun v z => u v z + u' v z) src (fun v z => y v z + y' v z) e l where
  size := h_add h.size (h_mono h'.size hr)
  initial := (h.initial.add h'.initial).equal (fun _ _ => add_sub_add_comm ..)
  equation x hx j := by
    apply ((h.equation x hx j).add (h'.equation x hx j)).congr
    evt [(h_iff.mp h.size x hx j).cat 2,
      (h_iff.mp h'.size x hx j).cat 2] with a c
    filter_upwards [a, c] with z a c
    rw [Lead.apply_add _ _ a c, Pi.zero_apply, Pi.zero_apply, sub_zero, add_sub_assoc]

lemma trace_scale (v : T.Valid) (hr : T.K.g.Dom (ℓ ^ e * R ^ l) 1)
    (h : ∀ n : ℕ, T.BdryAng p u lo (fun x => carrier T e l x * T.K.val ^ (-(n : ℤ)))) :
    Trace T p u := by
  intro n y hy t j
  refine (h n y hy t j).mono ?_
  let x : ℋ (X 4) := Fin.snoc y lo
  change T.K.g.Dom
    (dtLo * ℓ ^ e * T.taper (x 0) * R ^ l * T.K.val ^ (-(n : ℤ)) * (T.s.rc x * T.s.rh x)^j)
    (dtLo * T.K.val ^ (-(n : ℤ)) * (T.s.rc x * T.s.rh x)^j)
  dominance only [hr, v.sep, taper v (x 0)]

/-- Apply the linear solver. Requires the source cost ℓ⁻² times
the carrier radius. Pays a further factor R^100 over that radius
for the solution. -/
lemma Crew.delivery [Fintype ι] [FiniteDimensional ℝ E] (k : Crew T p g b q)
    (hr : T.K.g.Dom (ℓ ^ e * R ^ l) 1)
    (h : T.Ready p L) (hf : T.Forward (L p) (carrier T e l))
    (hu : T.BdryAng p u lo (carrier T e l))
    (flip : ∀ [Cur] w y t, u w (y, t + Real.pi) = -u w (y, t))
    (clean : ∀ [Cur] w, Clean (q w) → Cyc.Per (src w))
    (osc : ∀ [Cur] w, Cyc.osc (src w) = src w)
    (hs : ∀ ⦃x : ℋ (X 4)⦄ ⦃j⦄, Spot T p g b q x j →
      (Fuse T p x).J src (purse T x j * ℓ ^ (e-2) * R ^ l)) :
    Delivery T p L u src (fun w => (L w).solve T.s (u w) (src w)) e (l+100) := by
  have per : Ev (∀ w, Cyc.Per (src w)) :=
    k.clean.mono fun h w => clean w (h w)
  have src_h : T.H p src (fun x => carrier T e l x / ℓ^2) := by
    apply h_iff.mpr
    intro x hx j
    have he := core_osc k.valid hx j (a := carrier T e l x / ℓ^2)
      ((hs (k.spot hx j)).mono (by dominance +defeq only [carrier_rate T x j e l, k.valid.sep])) per
    simpa only [osc] using he
  obtain ⟨size, tr, eqn⟩ := h.solve k.valid (axial k.valid e l).1 hf
    (Ev.all (Eventually.of_forall fun w => (anti (flip w)).1))
    (per.mono fun a => Eventually.of_forall a) hu src_h
  have start [Cur] (w) := Cyc.osc_eq_self (anti (flip w)).2
  simp only [osc] at eqn
  simp only [start] at tr
  constructor
  · refine h_mono size ?_
    intro x _
    unfold carrier
    dominance only [k.valid.sep]
  · exact trace_scale k.valid hr tr
  · intro x hx j
    refine (k.spot hx j).fuse_ash eqn fun n => ?_
    dominance +defeq only [hr, carrier_rate T x j e l, k.valid.sep]

end

/-! ## The three solves -/

/-- Phase on the initial boundary. -/
abbrev Face (T : Test ι) (p : ℋ P) (y : ℋ (X 3)) : Phase P ι (X 3) (Fin 3) where
  g := T.K.g
  p := p
  x := y
  w := T.w T.s.lo
  c := Fin.init (T.s.core T.R)
  ang := 1

local notation "q₁" => (nextState T g b q)

namespace Crew
variable [fι : Fintype ι] (k : Crew T p g b q)
include fι k

/-- The homogeneous positive TT harmonic. -/
lemma plus_delivery :
    Delivery T p (fun v => (g v).ttLead T.s) (fun v => plusIn T.s (b v)) 0
      (fun v => chiefWave T.s (g v) (b v)) 1.5 (10^9) where
  size := k.chief_h
  initial := by
    apply trace_scale k.valid (e := 1.5) (l := 10^8) (by dominance only [k.valid.sep])
    intro n y hy t j
    have hc : (Face T p y).Base
      (fun v a => (g v).chief T.s (b v) (Fin.snoc a lo) - dtLo • (b v).b a) _ := k.positive.2.1 n y hy j
    have hp := ((Face T p y).harmonic .refl).1
    refine ((Gauge.Sym.mul (hp t) (hc.lift t)).mono ?_).congr ?_
    · dominance only
    evt []
    exact Eventually.of_forall fun _ => (mul_sub ..).symm
  equation x hx j := by
    intro _ _
    refine Phase.J.zero.congr ?_
    evt [(k.positive.2.2 x hx).lift] with h
    filter_upwards [h] with z hz
    exact (sub_zero _).trans (hz z.2.2)

/-- The remainder: forced equation with negative harmonic at start. -/
lemma minus_delivery :
    Delivery T p (fun v => (g v).ttLead T.s) (fun v => minusIn T.s (b v))
      (fun v => ttSrc T.s (g v) (q v))
      (fun v => minusWave T.s (g v) (b v) (q v)) 2.5 (10^20 + 100) := by
  refine k.delivery ?_ k.ready_tt (k.forward_tt _ _) ?_ ?_ ?_ (fun _ => Cyc.osc_osc _) ?_
  · dominance only [k.valid.sep]
  · intro y hy t j
    have hc : (Face T p y).Base (fun v a => dtLo • (b v).minus a) _ :=
      incoming_scale k.incoming.minus y hy j
    have hp := ((Face T p y).harmonic .refl).2
    refine (Gauge.Sym.mul (hp t) (hc.lift t)).mono ?_
    unfold carrier
    dominance +defeq only [k.valid.sep]
  · intros
    rw [minusIn, minusIn, ph_flip', neg_mul]
  · exact fun _ h => h.tt_src_per _ _
  · intro x j S
    rw [show (2.5 : ℝ) - 2 = 0.5 by norm_num]
    exact S.tt_src

lemma tt_delivery :
    Delivery T p (fun v => (g v).ttLead T.s)
      (fun v z => plusIn T.s (b v) z + minusIn T.s (b v) z)
      (fun v => ttSrc T.s (g v) (q v))
      (fun v => ttStep T.s (g v) (b v) (q v)) 1.5 (10^9) :=
  k.plus_delivery.add_homogeneous k.minus_delivery (by
    intro x _
    unfold carrier
    dominance only [k.valid.sep])

lemma gauge_delivery :
    Delivery T p (fun v => (g v).gaugeLead T.s) (fun v => gaugeIn T.s (b v))
      (fun v => gaugeSrc T.s (g v) (q v))
      (fun v => gaugeStep T.s (g v) (b v) (q v)) 1.5 (2*10^9 + 100) := by
  refine k.delivery ?_ (readyGauge k.geometry.toGeo k.valid)
    (forward k.valid k.geometry.gauge _ _) ?_ ?_ ?_ (fun _ => Cyc.osc_osc _) ?_
  · dominance only [k.valid.sep]
  · intro y hy t j
    have hc : (Face T p y).Base (fun v a => dtLo • (b v).a a) _ :=
      incoming_scale k.incoming.a y hy j
    have hp := ((Face T p y).harmonic .refl).1
    apply Gauge.Sym.pi
    intro i
    have hs := Gauge.Sym.mul (hp t) ((hc.lift t).clm (.proj i))
    refine ((hs.clm Complex.reCLM).mono ?_).congr ?_
    · unfold carrier
      dominance +defeq only [k.valid.sep]
    evt []
    apply Eventually.of_forall
    intro z
    simp only [gaugeIn, Incoming.gauge, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      mul_smul_comm, map_smul, Complex.reCLM_apply]
  · intro _ v y t
    funext i
    simp only [gaugeIn, Incoming.gauge, Pi.smul_apply, Pi.neg_apply, ph_flip, neg_mul,
      Complex.neg_re, smul_neg]
  · exact fun _ h => h.gauge_src_per _ _
  · intro x j S
    rw [show (1.5 : ℝ) - 2 = -0.5 by norm_num]
    exact S.gauge_src

lemma c_delivery :
    Delivery T p (fun v => ((g v).linC T.s).lead) 0
      (fun v => cSrc T.s (g v) (q v))
      (fun v => (q₁ v).c) 1.5 (2*10^10 + 100) := by
  refine k.delivery ?_ (readyC k.geometry.toGeo k.valid)
    (forward' k.valid k.geometry.c _ _) ?_ ?_ ?_ (fun _ => Cyc.osc_osc _) ?_
  · dominance only [k.valid.sep]
  · exact fun _ _ _ _ => Gauge.Sym.zero
  · exact fun _ _ _ => neg_zero.symm
  · exact fun _ h => h.c_src_per _ _
  · intro x j S
    rw [show (1.5 : ℝ) - 2 = -0.5 by norm_num]
    exact S.c_src

end Crew

local notation "gain" => (T.s.R0 ^ (-0.02 : ℝ))

/-! ## Edge step estimates

We apply Lin's `step` with RHS y and weight `outer`. The softened
output weights fit p,η with gain (going to `inner`). The returned
correction to y already fits with gain, and so does `ySrc` thanks to
the metric estimates.
-/

lemma edge_size (v : T.Valid) : T.EdgeSize (edge T 1.8 (10^15)) where
  axial := (axial v _ _).2
  near {x y} _ _ h := by
    have hz : ordinary.Dom (x - y) 1 := by dominance only [v.sep, h]
    have hd : T.K.g.Dom (T.s.dt (x 3)) (T.s.dt (y 3)) :=
      v.depth_near (hz.coord 3) v.good.m_bound
    have ht := v.taper_near (x 0) (y 0) (by
      evt [h]
      exact (norm_le_pi_norm (x-y) 0).trans h)
    unfold edge
    dominance +defeq only [v.sep, taper v (x 0), taper v (y 0), hd, ht,
      Span.ev_dt_pos T.s (x 3), Span.ev_dt_pos T.s (y 3)]

lemma cut_ee (v : Ten ℝ) : cut 0 v = pureEE (v s(0, 0)) := by
  funext i
  by_cases h : i = s(0, 0)
  · subst i; simp [cut_apply, band, pureEE]
  · rw [pureEE, Pi.single_eq_of_ne h, cut_apply, band, ite_eq_right h]
    split <;> rfl

lemma cut_nn {v : Ten ℝ} (h : v s(3, 3) = 0) : cut 2 v = 0 := by
  funext i
  rw [cut_apply, band]
  split
  · rfl
  · split
    · subst i; exact h
    · rfl

/-- Transverse first order coefficient doesn't couple ee to nn. -/
lemma Kit.tangential (k : Kit T p g b) :
    T.Tangential p gr (fun v => (g v).linM T.s) := by
  intro x hx
  have S := k.site hx
  evt [S.regular_base, S.frmInv_cat 1] with h hf
  filter_upwards [h, hf] with z h hf
  intro i
  apply ContinuousLinearMap.ext
  intro v
  change cut 2 (asCLM ((g z.1).bm T.s z.2 (tx i)) (cut 0 v)) = 0
  rw [coe_asCLM (Tube.bm_linear ..), cut_ee]
  have hc := h.point.bm'_transverse hf (h.put.of_le (by decide)) i 0 (v s(0, 0))
  rw [show pureEE 0 = 0 from map_zero pureL, Tube.bm'_zero] at hc
  exact cut_nn hc

local notation "V" => (T.s.V R x)
local notation "outer" => (edge T 1.8 (10^15))
local notation "inner" => (edge T 1.6 (10^16))

lemma Crew.y_rhs (k : Crew T p g b q) :
    T.Rhs p gr (fun v => (q v).y) outer :=
  k.y_bound

namespace Spot
variable (S : Spot T p g b q x j)
include S

lemma soft_factor :
    T.K.g.Dom (outer x * (R/d)^100 * rc^j * (R/d)) (gain * inner x * rc^j) := by
  dominance only [edge_rate T x j 1.6 (10^16), edge_rate T x j 1.8 (10^15),
    S.valid.sep, S.budget, S.twice]

variable [Fintype ι]

lemma gain_p (i : IdS) :
    (A).Base (fun v y => (q₁ v).p y i) (gain * inner x / W ^ band i * rc^j) := by
  let a : Fin 3 := ⟨band i, Nat.lt_succ_of_le (band_le i)⟩
  have h : (A).Base (fun v y => cut a ((q₁ v).p y))
      (outer x * (R/d)^100 / W ^ band i * rc^j) :=
    (S.wave_m.step S.valid S.tangential (edge_size S.valid) S.y_rhs).1 a x S.mem j
  have hc := Gauge.Sym.clm h (entry i)
  simp only [entry, ContinuousLinearMap.proj_apply, cut_apply, show a.val = band i from rfl,
    ite_true] at hc
  exact hc.mono (by dominance only [S.soft_factor, S.budget])

lemma gain_eta :
    T.J p (fun v => (q₁ v).η) x (x 3) (T.s.slow R x) (gain * inner x * rc^j) := by
  have h := (S.wave_m.step S.valid S.tangential (edge_size S.valid) S.y_rhs).2.1 x S.mem j
  have hm := S.geo.unscale S.valid S.mem
  exact (hm.smul h).mono (by dominance +defeq only [S.soft_factor])

lemma gain_src (i : Fin 3) :
    (A).Base (fun v y => cut i (ySrc T.s (g v) (q v) y))
      (gain * yRadius T i x * rc^j) := by
  apply Gauge.Sym.pi
  intro a
  simp only [cut_apply]
  by_cases he : i.val = band a
  · simp only [ite_eq_left he]
    refine Gauge.Sym.mono (S.y_edge a) ?_
    rw [← he]
    unfold yRadius
    have hi : 2 - i.val ≤ 2 := Nat.sub_le ..
    have hw : T.K.g.Dom (W^(2-i.val)) (V^(2-i.val) * (R/d)^2) := by
      dominance +defeq only [hi, S.valid.W_to_V S.at_time, S.budget, S.valid.V x]
    dominance +defeq only [hw, S.valid.sep, S.valid.d_size S.at_time, S.twice,
      edge_rate T x j 1.8 (10^15), S.valid.V x]
  · simp only [ite_eq_right he]
    exact .zero

lemma gain_y (i : Fin 3) :
    (A).Base (fun v y => cut i ((q₁ v).y y)) (gain * yRadius T i x * rc^j) := by
  have h := (S.wave_m.step S.valid S.tangential (edge_size S.valid) S.y_rhs).2.2.1 i x S.mem j
  refine (Gauge.Sym.sub (S.gain_src i) (h.mono ?_)).congr ?_
  · unfold yRadius
    dominance +defeq only [S.valid.sep]
  evt []
  exact Eventually.of_forall fun _ => map_sub (cut i) _ _

end Spot

/-! ## Invariance -/

lemma gained {f : ℋ (P → CirclePt → E)} {e l e' l' : ℝ}
    (h : T.H p f (carrier T e l))
    (hr : T.K.g.Dom (ℓ ^ e * R ^ l) (gain * ℓ ^ e' * R ^ l')) :
    T.H p f (fun y => gain * carrier T e' l' y) := by
  refine h_mono h ?_
  intro _ _
  unfold carrier
  dominance only [hr]

/-- Strict invariance of the trial ball. -/
theorem Crew.step_close [Fintype ι] (k : Crew T p g b q) :
    Close T p q₁ (center T g b) gain where
  h := by
    refine h_sub (h_add (h_add (gained (h_clm k.tt_delivery.size onlyTTL) ?_)
      (gained (h_clm k.gauge_delivery.size onlyGaugeL) ?_))
      (gained (h_clm k.next_defect onlyDefectL) ?_))
      (gained (h_clm k.chief_h onlyTTL) ?_) <;> dominance only [k.valid.sep]
  tt := by
    simp only [center, initial, tt_onlyTT, nextState, tt_step, ttStep, Pi.add_apply,
      add_sub_cancel_left]
    exact gained k.minus_delivery.size (by dominance only [k.valid.sep])
  defect := by
    simp only [center, initial, defect_onlyTT, sub_zero, nextState, defect_step]
    exact gained k.next_defect (by dominance only [k.valid.sep])
  nn := by
    simp only [center, initial, nn_defect, defect_onlyTT, Pi.zero_apply, sub_zero, nextState, defect_step]
    exact gained k.next_nn (by dominance only [k.valid.sep])
  p i := by
    simp only [center, initial, Pi.zero_apply, sub_zero]
    exact fun _ hx j => (k.spot hx j).gain_p i
  η := by
    simp only [center, initial, Pi.zero_apply, sub_zero]
    exact fun _ hx j => (k.spot hx j).gain_eta
  c := by
    simp only [center, initial, Pi.zero_apply, sub_zero]
    exact gained k.c_delivery.size (by dominance only [k.valid.sep])
  y i := by
    simp only [center, initial, Pi.zero_apply, map_zero, sub_zero]
    exact fun _ hx j => (k.spot hx j).gain_y i

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
