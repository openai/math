module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Sale
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
public import OAI.Analysis.AsymptoticField.IncidentVelocity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Sheet
import OAI.Analysis.AsymptoticField.SkewCorrection

/-!
# The RI transaction office: algebra

Towards the desk solver. Given a World, supply the laws `Office`
for receipts and budgets used by the analytic engine. Here the
linearity and purse-building parts; the other file (Continuity)
handles continuity (also needed to finalize the pose purse by
checking closedness of some constraints).

Geometry is used sparingly here, e.g., to have a compact marker
for vorticity in an open workspace with regular motion.
-/

open OAI.Analysis.AsymptoticField AnalyticBall
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set Filter Topology
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

/-!
## Elementary receipt calculations

Linearity of the force readout and vertical launch term.
-/

section
variable [Scale]

lemma vertical_add (a b) : vertical (a + b) = vertical a + vertical b :=
  funext fun _ => add_smul ..

lemma vertical_zero : vertical 0 = 0 :=
  funext fun _ => zero_smul 𝓡 _

lemma vertical_smul (c : 𝓡) (a) : vertical (c • a) = c • vertical a :=
  funext fun x => smul_assoc c (a x) (asymptoticUnitVec (2 : Fin 3))

variable [Params] {d : ProbeBudget}

lemma read_add (c : d.Climate) {f g α β p q} (hf : RegularOn f d.D) (hg : RegularOn g d.D) :
    d.read (f + g) (α + β) (p + q) = d.read f α p + d.read g β q := by
  unfold ProbeBudget.read
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_add, ← indicator_add']
  apply indicator_congr
  exact fun _ hp => MovingDomain.curlY_add (hf.regAt (c.ribbon.move.nhds hp))
    (hg.regAt (c.ribbon.move.nhds hp))

lemma read_smul {f α p} (a : 𝓡) :
    d.read (a • f) (a • α) (a • p) = a • d.read f α p := by
  unfold ProbeBudget.read
  refine Prod.ext ?_ rfl
  refine Eq.trans ?_ (indicator_const_smul _ a (MovingDomain.curlY d.Y f))
  exact indicator_congr fun _ _ => MovingDomain.curlY_const_smul f a

lemma read_congr (c : d.Climate) {f g α p} (h : EqOn f g d.D) :
    d.read f α p = d.read g α p :=
  Prod.ext (indicator_congr fun _ hp => MovingDomain.curlY_congr .rfl
    (h.eventuallyEq_of_mem (c.ribbon.move.nhds hp))) rfl

end

namespace ProbeBudget.Bureau

/-!
## Office: linearity

Read receipts only under the regularity hypotheses. For example,
validity lets us combine currents, hence induced velocity reads; the
induced velocity is visible by the physical-space Biot–Savart theory
(trivial aperture condition here: regular on the whole space).
-/

section
variable [Scale]

section

variable {X R : Type} [AddCommGroup X] [Module 𝓡 X] [AddCommGroup R] [Module 𝓡 R]

/-- Relative linearity for receipts (only combining regular/valid inputs). -/
structure Accounting (P : X → Prop) (f : X → R) : Prop where
  origin : P 0
  scale {x} : P x → ∀ c : 𝓡, P (c • x)
  add {x y} : P x → P y → f (x + y) = f x + f y
  smul (c : 𝓡) {x} : P x → f (c • x) = c • f x

variable {P : X → Prop} {f : X → R}

lemma Accounting.zero (h : Accounting P f) : f 0 = 0 := by
  simpa only [zero_smul] using h.smul 0 h.origin

lemma Accounting.sub (h : Accounting P f) {x y} (hx : P x) (hy : P y) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, ← neg_one_smul 𝓡 y, h.add hx (h.scale hy _), h.smul _ hy, neg_one_smul,
    sub_eq_add_neg]

end

variable [Params] {d : ProbeBudget}

section Stress
variable (c : d.Climate)
include c

lemma force : Accounting (fun f => RegularOn f d.D) d.raw where
  origin := .const _
  scale hf a := (RegularOn.const a).smul hf
  add hf hg := by rw [raw, raw, raw, ← read_add c hf hg, add_zero, add_zero]
  smul a _ _ := by rw [raw, raw, ← read_smul, smul_zero, smul_zero]

lemma force_eq {f g} (h : EqOn f g d.D) : d.raw f = d.raw g :=
  read_congr c h

lemma negative_force_add {S T} (h : RegularOn S d.D) (k : RegularOn T d.D) :
    EqOn (-MovingDomain.sdivY d.Y (S + T))
      (-MovingDomain.sdivY d.Y S + -MovingDomain.sdivY d.Y T) d.D :=
  fun _ hp =>
    (congrArg Neg.neg (MovingDomain.sdivY_add (h.regAt (c.move.nhds hp))
      (k.regAt (c.move.nhds hp)))).trans
      (neg_add ..)

lemma stress_linear : Accounting (fun S => RegularOn S d.D) d.stress where
  origin := .const _
  scale h a := (RegularOn.const a).smul h
  add h k := (force_eq c (negative_force_add c h k)).trans
    ((force c).add (c.move.reg_sdivY h).neg (c.move.reg_sdivY k).neg)
  smul a S h := by
    refine Eq.trans (force_eq c ?_) ((force c).smul a (c.move.reg_sdivY h).neg)
    exact fun _ _ => (congrArg Neg.neg (MovingDomain.sdivY_const_smul S a)).trans (smul_neg ..).symm

lemma stress_eq {S T} (h : EqOn S T d.D) : d.stress S = d.stress T :=
  force_eq c fun _ hp => congrArg Neg.neg
    (MovingDomain.sdivY_congr .rfl (h.eventuallyEq_of_mem (c.move.nhds hp)))

lemma pressure {f : ST → 𝓡} (hf : RegularOn f d.D) :
    d.stress (fun p => f p • (1 : AsymptoticMatrix3)) = 0 := by
  have e : d.raw (MovingDomain.gradY d.Y f) = 0 :=
    Prod.ext (indicator_eq_zero'.mpr
      (disjoint_left.mpr fun _ hn hp => hn (c.move.curl_gradY hf hp))) rfl
  have a := (force c).smul (-1) (c.move.reg_gradY hf)
  rw [neg_one_smul, e, smul_zero] at a
  refine Eq.trans (force_eq c ?_) a
  exact fun _ hp => congrArg Neg.neg
    ((MovingDomain.sdivY_smul_clock (k := fun _ => 1)
      (hf.regAt (c.move.nhds hp))).trans (Matrix.one_mulVec _))

lemma stress_deviator {S} (h : RegularOn S d.D) :
    d.stress (deviator ∘ S) = d.stress S := by
  have hr : RegularOn (fun p => (S p).trace / 3) d.D := by
    simp only [div_eq_mul_inv]
    exact h.trace.mul (.const _)
  exact ((stress_linear c).sub h (hr.smul (.const 1))).trans (by rw [pressure c hr, sub_zero])

end Stress

variable [HarmonicTransfer.Return.Baseline]

lemma prestress (h : d.World) : MovingDomain.HasLineExtensionBound d.L d.circleS := by
  by_cases e : d.tier = .E
  · obtain ⟨_, _, _, _, hc⟩ := h.circle e
    exact hc.hasLineExtensionBound_stress
  rw [(h.no_circle e).2]
  exact (LineExtensionBound.zero _).filed

lemma circle (h : d.World) : RegularOn d.circleS d.D :=
  (prestress h).reg h.toClimate.sheet

section Defect

variable (h : d.World)

include h

lemma spec {x r} (hx : d.Cost x r) : d.Spec x :=
  have ok := h.toClimate.sheet
  ⟨hx.raw.loan.reg ok, hx.rough.loan.reg ok, hx.body.loan.reg ok⟩

lemma mix {x} (hx : d.Spec x) : RegularOn (d.combined x) d.D :=
  hx.S.add ((RegularOn.const x.X).smul (circle h))

lemma debt : Accounting d.Spec d.σ where
  origin := ⟨.const _, .const _, .const _⟩
  scale hx a :=
    ⟨(RegularOn.const a).smul hx.f, (RegularOn.const a).smul hx.S, (RegularOn.const a).smul hx.T⟩
  add {x y} hx hy := by
    have m : d.combined (x + y) = d.combined x + d.combined y := by
      change x.S + y.S + (x.X + y.X) • _ = _
      rw [add_smul, add_add_add_comm]
      rfl
    let s := stress_linear h.toClimate
    unfold σ
    rw [add_add_add_comm (_ + d.stress _) (d.stress x.T), add_add_add_comm (d.read x.f ..),
      ← s.add (mix h hx) (mix h hy), ← read_add h.toClimate hx.f hy.f, ← s.add hx.T hy.T, m]
    rfl
  smul a x hx := by
    have m : d.combined (a • x) = a • d.combined x :=
      show a • x.S + (a • x.X) • d.circleS = a • (_ + _) by rw [smul_add, smul_assoc]
    let s := stress_linear h.toClimate
    unfold σ
    rw [smul_add, smul_add, ← s.smul a (mix h hx), ← read_smul,
      ← s.smul a hx.T, m]
    rfl

end Defect

variable [NearlyInternal.ColKernelTheory]

section
omit [HarmonicTransfer.Return.Baseline]

variable [VJet.ColFunctions] {x y : Pose}

lemma valid_zero (c : d.Climate) : d.Valid 0 := by
  refine ⟨?_, ?_, Repinning.Pin.zero⟩
  · change MovingDomain.Current _ _ _ _ (d.incident 0)
    unfold incident
    rw [Repinning.Pack.incident_zero]
    exact Current.zero c.move c.layout.inlage.slice
  · change MovingDomain.Starts _ _ _ _ (vertical 0)
    rw [vertical_zero]
    exact Launch.zero (c.move.place _)

lemma valid_add (hx : d.Valid x) (hy : d.Valid y) : d.Valid (x + y) := by
  refine ⟨?_, ?_, hx.pin.add hy.pin⟩
  · change MovingDomain.Current _ _ _ _ (d.incident (x.b + y.b))
    unfold incident
    rw [Repinning.Pack.incident_add]
    exact hx.current.add hy.current
  · change MovingDomain.Starts _ _ _ _ (vertical (x.p + y.p))
    rw [vertical_add]
    exact hx.start.add hy.start

lemma valid_smul (hx : d.Valid x) (a : 𝓡) : d.Valid (a • x) := by
  refine ⟨?_, ?_, hx.pin.smul a⟩
  · change MovingDomain.Current _ _ _ _ (d.incident (a • x.b))
    unfold incident
    rw [Repinning.Pack.incident_smul]
    exact hx.current.smul a
  · change MovingDomain.Starts _ _ _ _ (vertical (a • x.p))
    rw [vertical_smul]
    exact hx.start.smul a

lemma valid_sub (hx : d.Valid x) (hy : d.Valid y) : d.Valid (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul 𝓡 y]
  exact valid_add hx (valid_smul hy _)

end

variable (h : d.World)
include h

lemma spin : MovingDomain.HasLineExtensionBound d.L d.circleV ∧
    MovingDomain.Delta d.D d.K d.Y d.circleV 0 (-MovingDomain.sdivY d.Y d.circleS) := by
  by_cases e : d.tier = .E
  · obtain ⟨_, _, _, _, hc⟩ := h.circle e
    exact ⟨hc.loan.filed, hc.change⟩
  rw [(h.no_circle e).1, (h.no_circle e).2,
    show MovingDomain.sdivY d.Y 0 = 0 from funext fun _ => MovingDomain.sdivY_const _, neg_zero]
  exact ⟨(LineExtensionBound.zero _).filed, .zero h.move h.layout.inlage.slice⟩

variable {x y : Pose}

/-- Remove the circle credit (zero incident). -/
lemma credit (hx : d.Valid x) :
    MovingDomain.Current d.D d.K d.Y (x.v - x.α • d.circleV) (d.incident x.b) := by
  have h' : MovingDomain.Current d.D d.K d.Y (x.v - x.α • d.circleV) (d.incident x.b - x.α • 0) :=
    hx.current.sub ((spin h).2.toCurrent.smul x.α)
  rwa [smul_zero, sub_zero] at h'

lemma visible (hx : d.Valid x) : Repinning.Visible (d.selfField x) :=
  .of_regular fun t _ => (RegularOn.const _).smul ((credit h hx).velocity t).regular_glow

lemma self_add (hx : d.Valid x) (hy : d.Valid y) :
    d.selfField (x + y) = d.selfField x + d.selfField y := by
  have hg : MovingDomain.glow _ _ ((x.v - x.α • d.circleV) + (y.v - y.α • d.circleV)) = _ :=
    (credit h hx).glow_add (credit h hy)
  funext t a
  change d.fade t • MovingDomain.glow _ _ (x.v + y.v - (x.α + y.α) • d.circleV) _ = _
  rw [add_smul, add_sub_add_comm, hg, Pi.add_apply, smul_add]
  rfl

lemma self_smul (hx : d.Valid x) (c : 𝓡) :
    d.selfField (c • x) = c • d.selfField x := by
  funext t a
  have hg : MovingDomain.glow _ _ (c • (x.v - x.α • d.circleV)) (t, a) = _ :=
    (credit h hx).glow_smul (fun _ => c) _
  change d.fade t • MovingDomain.glow _ _ (c • x.v - (c • x.α) • d.circleV) _ = _
  rw [smul_assoc, ← smul_sub, hg, smul_comm]
  rfl

variable [VJet.ColFunctions] [HarmFrame]

lemma response : Accounting d.Valid d.ρ where
  origin := valid_zero h.toClimate
  scale := valid_smul
  add {x y} hx hy := by
    let c := h.toClimate
    unfold ρ
    change d.read _ _ (_, Repinning.request (x.b + y.b) - _) = _
    rw [self_add h hx hy, Repinning.request_add, Repinning.emit_add (visible h hx) (visible h hy),
      add_sub_add_comm,
      ← read_add c (c.move.reg_recoil hx.current.reg) (c.move.reg_recoil hy.current.reg)]
    exact read_congr c fun _ hp => MovingDomain.recoil_add (hx.current.regAt hp) (hy.current.regAt hp)
  smul a x hx := by
    let c := h.toClimate
    unfold ρ
    change d.read _ _ (_, Repinning.request (a • x.b) - _) = _
    rw [self_smul h hx, Repinning.request_smul, Repinning.emit_smul (visible h hx),
      ← smul_sub, ← read_smul]
    exact read_congr c fun _ _ => MovingDomain.recoil_const_smul x.v a
end

/-!
## Office: budgets

We assemble the budgets using `Sealed` constraints over more primitive
purses like Sheet.purse (Loan), mixing discounts, products and restriction.
The last couple of conditions for pose budgets (launch datum, Valid)
need continuity of differential operators and will be imposed later.
-/

variable [Scale]

open AnalyticGauge

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {S T : MovingDomain.Sheet X}

lemma uniform {u : ℕ → X → Y} {x} (h : (Sheet.purse S Y).Lim u x) :
    TendstoUniformlyOn u x atTop S.dom :=
  uniform_of_lim fun _ he => (h _ he).mono fun n hn _
    hp => LineExtensionBound.bound (f := u n - x) hn hp

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Purse.Sealed.out
    {K : Set X} (h : K ⊆ S.dom) :
    Sealed (Sheet.purse S Y) (fun f _ => EqOn f 0 K) :=
  .pred (fun _ _ => rfl)
    (fun _ _ hf hg p hp => by rw [Pi.add_apply, hf hp, hg hp, Pi.zero_apply, add_zero])
    (fun _ hf _ p hp => by rw [Pi.smul_apply, hf hp, Pi.zero_apply, smul_zero])
    (fun _ _ _ _ hl hu p hp => tendsto_nhds_unique_of_eventuallyEq
      ((uniform hl).tendsto_at (h hp)) tendsto_const_nhds (.of_forall fun n => hu n hp))

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Purse.Sealed.inside
    (K : Set X) :
    Sealed (Sheet.purse S Y) (fun f _ => MovingDomain.Inside S.dom K f) :=
  (Asymptotic.Purse.Sealed.out (K := S.dom \ K) sdiff_subset).iff fun _ _ =>
    MovingDomain.inside_iff.trans ⟨fun h _ hx => h _ hx.1 hx.2, fun h _ hx hn => h ⟨hx, hn⟩⟩

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Purse.Sealed.discounted
    (h : T.dom ⊆ S.dom) {C : ℝ} (hC : 0 ≤ C) :
    Sealed (Sheet.purse S Y) (fun f r => MovingDomain.LineExtensionBound T f (C * r)) where
  toLaws := ((Sheet.good T Y).discount hC).toLaws
  lim _ hl hu := LineExtensionBound.close (.of_forall hu)
    ((uniform hl).mono h) tendsto_const_nhds

end

variable [Params] {d : ProbeBudget}

lemma sealStars (h : d.Climate) : Sealed
    (Sheet.purse d.L.sheet AsymptoticVector3) (fun f _ => d.Starry f) :=
  .pred (fun _ _ => .const _) (fun _ _ hf hg s hs => (hf s hs).add (hg s hs))
    (fun _ hf a s hs => .smul_base (.const a) (hf s hs))
    (fun _ _ _ _ hl hu s hs => Lit.closed (h.fit hs).stable
      (fun n => hu n s hs) ((uniform hl).mono (h.fit hs).sub))

lemma goodSpeed (h : d.Climate) : (table d.D d.Speed).Good :=
  (sealStars h).upgrade (b := d.Speed) (Sheet.good d.L.sheet _)
    (C := d.tier.speed) (Real.exp_pos _).le
    (fun _ _ => ⟨fun hv => ⟨hv.loan, hv.lit⟩, fun hv => ⟨hv.1, hv.2⟩⟩)

lemma goodRaw (h : d.Climate) : (table d.D d.Raw).Good := by
  have e : Sealed (Sheet.purse d.L.sheet AsymptoticVector3) (fun f r =>
      ∀ t ∈ d.U, t ∉ d.late → MovingDomain.LineExtensionBound (d.L.day t) f (d.tier.tiny * r)) :=
    .all fun t => .all fun _ => .all fun _ =>
      Asymptotic.Purse.Sealed.discounted (T := (d.L.day t).sheet)
        (fun _ hp => hp.1) (inv_nonneg.mpr (Real.exp_pos _).le)
  exact Sealed.enhance (b := d.Raw) (Sheet.good d.L.sheet _)
    (.and (Asymptotic.Purse.Sealed.inside d.K) (.and e (sealStars h))) fun _ _ =>
      ⟨fun hf => ⟨hf.loan, hf.inside, hf.early, hf.lit⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

lemma goodBody : (table d.D d.Body).Good := by
  have e : Sealed (Sheet.purse d.L.sheet AsymptoticMatrix3) (fun f r =>
      (d.tier = .P → MovingDomain.LineExtensionBound d.paid f r) ∧ (d.tier ≠ .P → EqOn f 0 d.D)) :=
    .and (.all fun _ => (Asymptotic.Purse.Sealed.discounted
      (T := d.paid.sheet) (fun _ hp => hp.1) zero_le_one).iff
      (fun _ _ => by rw [one_mul]))
      (.all fun _ => Asymptotic.Purse.Sealed.out subset_rfl)
  exact Sealed.enhance (b := d.Body) (Sheet.good d.L.sheet _)
    (.and (Asymptotic.Purse.Sealed.inside d.floor) e) fun _ _ =>
      ⟨fun hf => ⟨hf.loan, hf.inside, hf.tall, hf.zero⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

def coefficient (d : ProbeBudget) := (std 𝓡).restrict d.Alpha

lemma firmAlpha : (coefficient d).Firm := by
  have e : Sealed (std 𝓡) (fun x _ => d.tier ≠ .E → x = 0) :=
    .all fun _ => .pred rfl (fun _ _ h k => by rw [h, k, add_zero])
      (fun _ h _ => by rw [h, smul_zero])
      (fun _ _ _ _ hl hu =>
        tendsto_nhds_unique_of_eventuallyEq (std_lim.mp hl) tendsto_const_nhds (.of_forall hu))
  exact (((firm_std _).enhance e (fun _ _ => Iff.rfl)).discount (C := weight)
    (Real.exp_pos _).le).repack
    (fun _ _ => ⟨fun hx => ⟨hx.size, hx.zero⟩, fun hx => ⟨hx.1, hx.2⟩⟩) (fun _ => Iff.rfl)

/-! The rough budget couples stress to circle coefficient.
Start with the two purses independently; then cut down by the
weighted pointwise test and extra sizes/supports for the stress. -/

/-- Unrestricted pair: sheets for stress, coefficient purse for circle. -/
def parallel (d : ProbeBudget) := (Sheet.purse d.L.sheet AsymptoticMatrix3).prod (coefficient d)

/-- The same, with all coupling conditions. -/
def coupled (d : ProbeBudget) := (parallel d).restrict fun x => d.Rough x.1 x.2

lemma sealPoint {p} (hp : p ∈ d.D) {C : ℝ} (hC : 0 ≤ C) :
    Sealed (parallel d) (fun x r => ‖deviator (x.1 p + x.2 • d.circleS p)‖ ≤ C * r) := by
  let f : Stress × 𝓡 →ₗ[𝓡] AsymptoticMatrix3 :=
    { toFun := fun x => deviator (x.1 p + x.2 • d.circleS p)
      map_add' := fun x y => by
        rw [Prod.fst_add, Pi.add_apply, Prod.snd_add, add_smul, add_add_add_comm, deviator_add]
      map_smul' := fun c x => by
        rw [Prod.smul_fst, Pi.smul_apply, Prod.smul_snd, smul_assoc, ← smul_add, deviator_smul]
        rfl }
  refine ⟨((laws_std AsymptoticMatrix3).discount hC).pull f, ?_⟩
  intro u x r _ hl hu
  obtain ⟨hs, hx⟩ := lim_prod hl
  exact le_of_tendsto (deviatorCLM.continuous.continuousAt.tendsto.comp
    (((uniform hs).tendsto_at hp).add ((firmAlpha.tends hx).smul_const (d.circleS p)))).norm
    (.of_forall hu)

lemma goodRough : (coupled d).Good := by
  have e : Sealed (parallel d) (fun x r =>
      MovingDomain.Inside d.D d.K x.1 ∧
      (d.tier ≠ .E → MovingDomain.Inside d.D d.roof x.1) ∧
      (d.tier = .E → ∀ p ∈ d.D, p.1 ≤ d.pier →
        ‖deviator (x.1 p + x.2 • d.circleS p)‖ ≤ (weight / d.depth p.1 ^ 4) * r) ∧
      (d.tier = .P → MovingDomain.LineExtensionBound d.L x.1 (refinement * r))) := by
    refine .and (.fst (Asymptotic.Purse.Sealed.inside _))
      (.and (.all fun _ => .fst (Asymptotic.Purse.Sealed.inside _)) (.and ?_ ?_))
    · exact .all fun _ => .all fun _ => .all fun hp => .all fun _ =>
        sealPoint hp (div_nonneg (Real.exp_pos _).le (by positivity))
    · exact .all fun _ => .fst (Asymptotic.Purse.Sealed.discounted
        (T := d.L.sheet) subset_rfl (Real.exp_pos _).le)
  exact e.enhance ((Sheet.good d.L.sheet _).prod firmAlpha.toGood) fun _ _ =>
    ⟨fun hf => ⟨⟨hf.loan, hf.alpha⟩, hf.inside, hf.late, hf.weighted, hf.small⟩,
     fun ⟨⟨b, a⟩, i, l, w, s⟩ => ⟨a, b, i, l, w, s⟩⟩

lemma roughLaws : Laws (fun S => d.Rough S 0) :=
  ((goodRough (d := d)).toLaws.pull (LinearMap.inl 𝓡 Stress 𝓡))

/-! The defect purse is now a (reordered) product. -/

variable [HarmonicTransfer.Return.Baseline]

lemma pack_ball {x r} :
    (Repinning.packPurse d.dial d.tier.repin 1 1).B x r ↔
      Repinning.Fee d.dial x (d.tier.repin * r) r r := by
  change Repinning.Fee _ _ _ (1 * r) (1 * r) ↔ _
  rw [one_mul]

lemma defect [Repinning.Purses] (h : d.Climate) : d.defect.Good := by
  let p : Defect →ₗ[𝓡] Vec × (Stress × 𝓡) × Stress × Repinning.Pack :=
    ⟨⟨fun x => (x.f, (x.S, x.X), x.T, x.b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have fee : (Repinning.packPurse d.dial d.tier.repin 1 1).Good :=
    Repinning.Purses.pack h.timing.dial (Real.exp_pos _).le zero_le_one zero_le_one
  refine repack (((goodRaw h).prod
    ((goodRough (d := d)).prod ((goodBody (d := d)).prod fee))).pull p ?_) ?_ ?_
  · rintro ⟨f, ⟨s, x⟩, t, b⟩; exact ⟨(f, s, t, x, b), rfl⟩
  · exact fun _ _ =>
      ⟨fun hx => ⟨hx.raw, hx.rough, hx.body, pack_ball.mpr hx.fee⟩,
       fun ⟨f, r, b, p⟩ => ⟨f, r, b, pack_ball.mp p⟩⟩
  · exact fun _ =>
      ⟨fun h => ⟨h.f, ⟨h.S, h.X⟩, h.T, h.b⟩, fun ⟨f, ⟨s, x⟩, t, b⟩ => ⟨f, s, t, x, b⟩⟩

end ProbeBudget.Bureau
end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
