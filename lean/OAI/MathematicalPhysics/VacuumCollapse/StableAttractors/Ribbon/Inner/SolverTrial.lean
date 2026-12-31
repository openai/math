module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverFusion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverAxis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverDepth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Inputs for trial estimates

We put together
* the weights on a trial state ball (depth, localization, hierarchy),
* positive TT mode via the circular paraxial solver,
* fused estimates on trial fields, in ordinary and boosted frame,
* some common coefficient bounds and linear mapping properties,
* preservation of exact mean-free and periodicity conditions.

`Crew` packages a trial state and the required data. A `Spot` is in addition
a point x in the tube and localization exponent j; it remembers these
throughout the estimates. It upgrades a `Site`, inheriting in particular
all the symbol calculus developed for the background.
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

variable (T p g b q) in
structure Crew : Prop extends Kit T p g b, Trial T p g b q

variable (T p g b q x) in
structure Spot (j : ℕ) : Prop extends Crew T p g b q, Site T p g x

lemma Kit.site (k : Kit T p g b) (hx : T.In x) : Site T p g x :=
  ⟨⟨k.geometry.toGeo, hx⟩, k.valid⟩

lemma Crew.spot (k : Crew T p g b q) (hx : T.In x) (j : ℕ) : Spot T p g b q x j :=
  { k, k.site hx with }

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "d" => (T.s.dep x)
local notation "W" => (T.s.W R x)
local notation "F" => (fee T)
local notation "rc" => (T.s.rc x)

/-! ## Common budgets

`D` carries the depth-weight, taper and localization; `D₂ e` takes taper
twice and the depth-weight to the power e, for mean fields. `Pu` is an
allowance for the metric mean, deliberately overpaying with D instead of
D₂. `B₀` is the carrier radius. `B` allows a bigger soft factor (needed
for the boosted change of the “nn” entry). -/

section
open scoped Price
variable (T x j)

def purse : ℋ ℝ :=
  T.s.dt (x 3) * T.taper (x 0) * rc ^ j

def double (e : ℝ) : ℋ ℝ :=
  T.s.dt (x 3) ^ e * T.taper (x 0) ^ 2 * rc ^ j

@[price_unfold] def pRad : ℋ ℝ :=
  purse T x j * ℓ * R ^ (10 ^ 16 : ℝ)

@[price_unfold] def hRad : ℋ ℝ :=
  purse T x j * ℓ ^ (1.5 : ℝ) * R ^ (10 ^ 10 : ℝ)

@[price_unfold] def hBoost : ℋ ℝ :=
  purse T x j * ℓ ^ (1.5 : ℝ) * R ^ (10 ^ 12 : ℝ)

end

local notation "D" => (purse T x j)
local notation "D₂" => (double T x j)
local notation "Pu" => (pRad T x j)
local notation "B₀" => (hRad T x j)
local notation "B" => (hBoost T x j)

lemma taper (v : T.Valid) (u : ℋ ℝ) :
    Ev (0 < T.taper u) ∧ T.K.g.Dom (T.taper u) 1 := by
  have hp : Ev (0 < T.taper u) := by
    evt [v.taper_mag, v.ℓ_pos] with h hp
    exact lt_of_lt_of_le (by positivity) (h u).1
  have hb : Ev (T.taper u ≤ 1) := by
    evt [v.taper_mag] with h; exact (h u).2
  exact ⟨hp, by dominance only [hp, hb]⟩

/-- Full pricing of depth, localization, taper factors. -/
lemma purse_aux (v : T.Valid) (hx : T.In x) :
    Ev (0 < d) ∧ T.K.g.Dom d 1 ∧
    Ev (0 < T.s.dt (x 3)) ∧ T.K.g.Dom (T.s.dt (x 3)) (d ^ (10 ^ 10 : ℝ)) ∧
    Ev (0 < T.taper (x 0)) ∧ T.K.g.Dom (T.taper (x 0)) 1 ∧
    Ev (0 < rc) ∧ T.K.g.Dom rc 1 := by
  obtain ⟨dp, dd⟩ := v.d_size hx.time
  obtain ⟨mt, m⟩ := v.dt_size hx.time
  obtain ⟨tp, t⟩ := taper v (x 0)
  obtain ⟨rp, r, _⟩ := v.rc hx
  exact ⟨dp, dd, mt, m, tp, t, rp, r⟩

namespace Spot

variable (S : Spot T p g b q x j)
include S

/-- Compact packet for many dominance calls. -/
lemma budget :
    Site.Basics T x ∧ Ev (0 < D) ∧ T.K.g.Dom D (d ^ 1000) := by
  refine ⟨S.basic, ?_⟩
  unfold purse
  constructor <;> dominance +defeq only [purse_aux S.valid S.mem]

lemma twice :
    Ev (0 < D₂ 1.6) ∧ T.K.g.Dom (D₂ 1.6) D ∧
    Ev (0 < D₂ 1.8) ∧ T.K.g.Dom (D₂ 1.8) (D₂ 1.6 * d ^ 1000) ∧
    Ev (0 < D₂ 1.9) ∧ T.K.g.Dom (D₂ 1.9) (D₂ 1.8 * d ^ 1000) ∧
    T.K.g.Dom (D ^ 2) (D₂ 1.9 * d ^ 1000) := by
  unfold purse double
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dominance +defeq only [purse_aux S.valid S.mem]

end Spot

variable (T x j) in
lemma carrier_rate (e l : ℝ) :
    Ev (carrier T e l x * rc ^ j = D * ℓ ^ e * R ^ l) := by
  evt []
  unfold purse carrier
  ring

variable (T x j) in
lemma edge_rate (e l : ℝ) :
    Ev (edge T e l x * rc ^ j = D₂ e * ℓ * R ^ l) := by
  evt []
  unfold double edge
  ring

/-! ## Positive TT mode and initial data -/

lemma axial (v : T.Valid) (e l : ℝ) : Axial (carrier T e l) ∧ Axial (edge T e l) := by
  unfold carrier edge
  constructor
  all_goals
    refine Ev.forall_iff.mpr fun x => ?_
    evt [(taper v (x 0)).1, Span.ev_dt_pos T.s (x 3), v.ℓ_pos, v.R_pos] with ht hd hp hr
    exact ⟨by positivity, rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma forward (v : T.Valid) {L : ℋ (Lead E)}
    (h : T.Forward L (fun x => T.s.dt (x 3))) (e l : ℝ) :
    T.Forward L (carrier T e l) := by
  intro u r t hr ht hrt
  refine (h hr ht hrt).trans ?_
  change T.K.g.Dom (T.s.dt t / T.s.dt r)
    ((T.s.dt t * ℓ^e * T.taper u * R^l) / (T.s.dt r * ℓ^e * T.taper u * R^l))
  dominance only [taper v u, v.ℓ_pos, v.R_pos]

lemma forward' (v : T.Valid) {L : ℋ (Lead E)}
    (h : T.Forward L (fun x => T.s.dt (x 3) ^ (0.8 : ℝ))) (e l : ℝ) :
    T.Forward L (carrier T e l) := by
  apply forward v
  intro u r t hr ht hrt
  refine (h hr ht hrt).trans ?_
  change T.K.g.Dom (T.s.dt t ^ (0.8 : ℝ) / T.s.dt r ^ (0.8 : ℝ)) (T.s.dt t / T.s.dt r)
  dominance only [v.good.dt_mono hrt, Span.ev_dt_pos T.s r, Span.ev_dt_pos T.s t]

lemma incoming_scale {f : ℋ (P → X 3 → E)} {e : ℝ}
    (h : T.Bdry p f T.s.lo (T.inRad e)) :
    T.Bdry p (fun v y => T.s.dt T.s.lo • f v y) T.s.lo (carrier T e (10^8)) := by
  intro y hy j
  have hf := h y hy j
  have hd : T.K.g.Dom (T.s.dt T.s.lo) (T.s.dt T.s.lo) := .refl
  refine (Gauge.Sym.smul (.const hd) hf).mono ?_
  apply Gauge.Dom.of_le
  evt []
  have hi : (Fin.snoc y T.s.lo : X 4) 3 = T.s.lo := Fin.snoc_last ..
  simp only [carrier, Test.inRad, hi, Real.norm_eq_abs]
  apply le_of_eq
  congr 1
  ring

lemma ph_flip (t : ℝ) : ph (t + Real.pi) = -ph t := by
  simp only [ph, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one]

lemma ph_flip' (t : ℝ) : ph (-(t + Real.pi)) = -ph (-t) := by
  rw [← show -(t+Real.pi)+Real.pi=-t by ring, ph_flip, neg_neg]

lemma ph_norm (t : ℝ) : ‖ph t‖ = 1 := by
  simp [ph, Complex.norm_exp]

lemma ph_deriv (t : ℝ) : HasDerivAt ph (Complex.I * ph t) t := by
  rw [mul_comm]
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using! h

lemma anti {Y : Type} {f : Y × ℝ → E}
    (h : ∀ y t, f (y, t + Real.pi) = -f (y, t)) :
    Cyc.Per f ∧ Cyc.mean f = 0 := by
  have hp : Cyc.Per f := by
    intro y t
    rw [two_mul, ← add_assoc, h, h, neg_neg]
  have : IsAddTorsionFree E := .of_isTorsionFree ℝ E
  refine ⟨hp, funext fun y => neg_eq_self.mp ?_⟩
  rw [← neg_one_smul ℝ, ← Cyc.mean_smul]
  refine (Cyc.mean_congr ?_).trans (Cyc.mean_shift (hp.at_x y) Real.pi)
  intro t
  rw [add_comm, h, neg_one_smul]

namespace Phase

variable {Y κ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ]
    (C : Phase P ι Y κ)

lemma harmonic (h : C.g.Dom (1 : ℋ ℝ) C.ang) :
    C.J (fun _ z => ph z.2) 1 ∧ C.J (fun _ z => ph (-z.2)) 1 := by
  have hd (t : ℋ ℝ) : C.g.Drift ⊤ (fun z : P × Y × ℝ => z.2.2)
      (C.atAngle t).pt (C.atAngle t).cost 1 Mask.simple.left := by
    refine .of_linear ((ContinuousLinearMap.snd ℝ Y ℝ).comp (.snd ℝ P (Y × ℝ))) ?_
    rintro (i|(i|_))
    · exact Gauge.Dom.zero
    · exact Gauge.Dom.zero
    · change C.g.Dom (1 : ℋ ℝ) (1 * C.ang)
      simpa using h
  constructor
  · intro t
    refine (hd t).phase.congr ?_
    exact Ev.all (Eventually.of_forall fun _ => congrArg Complex.exp (mul_comm ..))
  · intro t
    refine (hd t).neg.phase.congr ?_
    exact Ev.all (Eventually.of_forall fun _ => congrArg Complex.exp (mul_comm ..))

end Phase

namespace Kit

variable (k : Kit T p g b)
include k

lemma forward_tt (e l : ℝ) :
    T.Forward ((g p).ttLead T.s) (carrier T e l) :=
  forward k.valid (fun h h' _ => k.geometry.tt h h') e l

variable [Fintype ι]

lemma ready_tt :
    T.Ready p (fun v => (g v).ttLead T.s) :=
  readyTT k.geometry.toGeo k.valid

/-- Paraxial solver for the positive incoming TT harmonic. -/
lemma positive :
    T.Mode p (fun v => (g v).chief T.s (b v)) (carrier T 1.5 (10^9)) ∧
    (∀ n : ℕ, T.Bdry p
      (fun v y => (g v).chief T.s (b v) (Fin.snoc y T.s.lo) - T.s.dt T.s.lo • (b v).b y)
      T.s.lo (fun y => carrier T 1.5 (10^8) y * T.K.val ^ (-(n : ℤ)))) ∧
    ∀ x' : ℋ (X 4), T.In x' →
      (Fuse T p x').Here (fun z => ∀ t, ((g z.1).ttLead T.s).apply T.s
        (chiefWave T.s (g z.1) (b z.1)) (z.2, t) = 0) := by
  obtain ⟨hm, hi, he⟩ := k.ready_tt.chief k.valid (circular k.geometry.toGeo) k.valid.lo
    (axial k.valid 1.5 (10^8)).1 (.inl ⟨Ev.all rfl, k.forward_tt _ _⟩) (incoming_scale k.incoming.b)
  refine ⟨?_, hi, he⟩
  intro x hx j
  refine (hm x hx j).mono ?_
  unfold carrier
  dominance only [k.valid.sep]

lemma chief_h :
    T.H p (fun v => chiefWave T.s (g v) (b v)) (carrier T 1.5 (10^9)) := by
  apply h_iff.mpr
  intro x hx j t
  have hc : (Core T p x).Base (fun v => (g v).chief T.s (b v)) _ := k.positive.1 x hx j
  have hp := ((Core T p x).harmonic .refl).1
  refine (Gauge.Sym.mul (hp t) (hc.lift t)).mono ?_
  dominance only

end Kit

/-! ### Slot projections

These CLMs coerce definitionally to the projection data, convenient
for estimates (as opposed to `asCLM`, convenient in definitions so
as not to depend on proofs).
-/

abbrev bundle {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E]
    {f : E → G} (h : IsLinearMap ℝ f) : E →L[ℝ] G :=
  (IsLinearMap.mk' f h).toContinuousLinearMap

abbrev ttL := bundle tt_linear
abbrev gaugeL := bundle gauge_linear
abbrev defectL := bundle defect_linear
abbrev onlyTTL := bundle onlyTT_linear
abbrev onlyGaugeL := bundle onlyGauge_linear
abbrev onlyDefectL := bundle onlyDefect_linear

abbrev entry (i : IdS) : Ten ℝ →L[ℝ] ℝ := .proj i

lemma nn_defect (v : Ten ℝ) : v s(3, 3) = defect v 3 := by
  unfold defect
  rw [ite_eq_right (by decide)]

lemma chief_flip (s : Span) (g : Tube) (b : Incoming) (y : X 4) (t : ℝ) :
    chiefWave s g b (y, t+Real.pi) = -chiefWave s g b (y, t) := by
  simp only [chiefWave, ph_flip, neg_mul]

lemma chief_cont (s : Span) (g : Tube) (b : Incoming) (y : X 4) :
    Continuous (fun t => chiefWave s g b (y, t)) := by
  dsimp only [chiefWave]
  exact (continuous_iff_continuousAt.mpr fun t => (ph_deriv t).continuousAt).mul continuous_const

lemma initial_clean (s : Span) (g : Tube) (b : Incoming) :
    Clean (initial s g b) := by
  obtain ⟨hp, hm⟩ := anti (f := (initial s g b).h) (fun y t => by
    simp only [initial, chief_flip, onlyTT_linear.map_neg])
  obtain ⟨cp, cm⟩ := anti (f := (initial s g b).c) (fun _ _ => (neg_zero).symm)
  exact ⟨hp, hm, cp, cm⟩

/-! ## Absolute bounds on trial fields -/

section
variable {f g₁ : ℋ (P → CirclePt → E)} {a c : ℋ (X 4 → ℝ)}

lemma h_mono (h : T.H p f a)
    (hc : ∀ x : ℋ (X 4), T.In x → T.K.g.Dom (a x) (c x)) :
    T.H p f c := by
  intro x hx t j
  exact (h x hx t j).mono (by dominance only [hc x hx])

lemma h_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : T.H p f a) (L : E →L[ℝ] G) :
    T.H p (fun v z => L (f v z)) a :=
  fun x hx t j => (h x hx t j).clm L

lemma h_add (hf : T.H p f a) (hg : T.H p g₁ a) :
    T.H p (fun v z => f v z + g₁ v z) a :=
  fun x hx t j => (hf x hx t j).add (hg x hx t j)

lemma h_sub (hf : T.H p f a) (hg : T.H p g₁ a) :
    T.H p (fun v z => f v z - g₁ v z) a :=
  fun x hx t j => (hf x hx t j).sub (hg x hx t j)

end

namespace Crew
variable (k : Crew T p g b q)
include k

lemma h_per : Ev (∀ v, Cyc.Per (q v).h) :=
  k.clean.mono fun h v => (h v).per

lemma h_mean : Ev (∀ v, Cyc.mean (q v).h = 0) :=
  k.clean.mono fun h v => (h v).mean

lemma c_mean : Ev (∀ v, Cyc.mean (q v).c = 0) :=
  k.clean.mono fun h v => (h v).c_mean

lemma h_bound [Fintype ι] : T.H p (fun v => (q v).h) (carrier T 1.5 (10^10)) := by
  have hm : T.H p (fun v => (center T g b v).h) (fun y => 1 * carrier T 1.5 (10^10) y) := by
    refine h_mono (h_clm k.chief_h onlyTTL) ?_
    intro x _
    unfold carrier
    dominance only [k.valid.sep]
  simpa only [sub_add_cancel, one_mul] using h_add k.close.h hm

lemma tt_bound :
    T.H p (fun v z => tt ((q v).h z) - chiefWave T.s (g v) (b v) z)
      (carrier T 2.5 (10^22)) := by
  simpa only [center, initial, tt_onlyTT, one_mul] using k.close.tt

lemma defect_bound :
    T.H p (fun v z => defect ((q v).h z)) (carrier T 2.5 (10^11)) := by
  simpa only [center, initial, defect_onlyTT, sub_zero, one_mul] using k.close.defect

lemma nn_bound :
    T.H p (fun v z => (q v).h z s(3, 3)) (carrier T 3.5 (10^12)) := by
  simpa only [center, initial, nn_defect, defect_onlyTT, Pi.zero_apply, sub_zero, one_mul]
    using k.close.nn

lemma c_bound : T.H p (fun v => (q v).c) (carrier T 1.5 (10^11)) := by
  simpa only [center, initial, Pi.zero_apply, sub_zero, one_mul] using k.close.c

lemma p_bound (i) :
    T.Edg p (fun v y => (q v).p y i)
      (fun y => edge T 1.6 (10^16) y / (T.s.W R y) ^ band i) := by
  simpa only [one_mul, center, initial, Pi.zero_apply, sub_zero] using k.close.p i

lemma eta_bound :
    T.Slow p (fun v => (q v).η) (edge T 1.6 (10^16)) := by
  simpa only [one_mul, center, initial, Pi.zero_apply, sub_zero] using k.close.η

lemma y_bound (i) :
    T.Edg p (fun v y => cut i ((q v).y y)) (yRadius T i) := by
  simpa only [one_mul, center, initial, Pi.zero_apply, map_zero, sub_zero] using k.close.y i

end Crew

/-! ## Fused estimates -/

namespace Spot

variable (S : Spot T p g b q x j)
include S

lemma fuse {f : ℋ (P → CirclePt → E)} {e l : ℝ}
    (h : T.H p f (carrier T e l)) : (A).J f (D * ℓ ^ e * R ^ l) :=
  (fuse_h S.valid S.mem h j).mono (by dominance only [carrier_rate T x j e l])

lemma chiefWave_bound [Fintype ι] :
    (A).J (fun v => chiefWave T.s (g v) (b v)) (D * ℓ ^ (1.5 : ℝ) * R ^ (10 ^ 9 : ℝ)) :=
  S.fuse S.chief_h

lemma h [Fintype ι] : (A).J (fun v => (q v).h) B₀ :=
  S.fuse S.h_bound

lemma h_defect :
    (A).J (fun v z => defect ((q v).h z)) (D * ℓ ^ (2.5 : ℝ) * R ^ (10 ^ 11 : ℝ)) :=
  S.fuse S.defect_bound

lemma h_nn :
    (A).J (fun v z => (q v).h z s(3, 3)) (D * ℓ ^ (3.5 : ℝ) * R ^ (10 ^ 12 : ℝ)) :=
  S.fuse S.nn_bound

lemma tt_error :
    (A).J (fun v z => tt ((q v).h z) - chiefWave T.s (g v) (b v) z)
      (D * ℓ ^ (2.5 : ℝ) * R ^ (10 ^ 22 : ℝ)) :=
  S.fuse S.tt_bound

lemma c : (A).J (fun v => (q v).c) (D * ℓ ^ (1.5 : ℝ) * R ^ (10 ^ 11 : ℝ)) :=
  S.fuse S.c_bound

lemma p_deep (i) :
    (A).Base (fun v y => (q v).p y i) (D₂ 1.6 * ℓ * R ^ (10 ^ 16 : ℝ) / W ^ band i) := by
  refine (S.p_bound i x S.mem j).mono ?_
  dominance only [edge_rate T x j 1.6 (10^16)]

lemma p_i (i) :
    (A).Base (fun v y => (q v).p y i) (Pu / W ^ band i) :=
  (S.p_deep i).mono (by dominance only [S.twice, S.basic])

lemma mean_metric :
    (A).Base (fun v => (q v).p) Pu :=
  Gauge.Sym.pi fun i => (S.p_i i).mono (by dominance only [S.basic])

lemma total [Fintype ι] :
    (A).J (fun v => (q v).total) Pu :=
  S.mean_metric.lift.add (S.h.mono (by dominance only [S.budget]))

lemma eta_deep :
    (A).Base (fun v => (q v).η) (D₂ 1.6 * ℓ * R ^ (10 ^ 16 : ℝ)) := by
  refine ((S.eta_bound x S.mem j).mono ?_).cost ?_
  · dominance only [edge_rate T x j 1.6 (10^16)]
  · rintro (i|i)
    · exact .refl
    · exact (S.valid.caps S.mem.time i).2.2.2.1

lemma eta : (A).Base (fun v => (q v).η) Pu :=
  S.eta_deep.mono (by dominance only [S.twice, S.basic])

end Spot

/-! ## Change of frame

Each index carries a boost weight; here are the rules for changing
estimates between frames. -/

def wage (w : ℝ) : IdS → ℝ :=
  Sym2.lift ⟨fun i k => Boost.wt w i * Boost.wt w k, fun _ _ => mul_comm ..⟩

lemma boost_entry (w : ℝ) (h : Ten ℝ) (i : IdS) :
    inFrame (Boost.frame w) h i = wage w i * h i := by
  induction i using Sym2.ind
  exact Boost.tensor ..

lemma wage_ee (w : ℝ) : wage w s(0, 0) = w⁻¹ * w⁻¹ := rfl
lemma wage_nn (w : ℝ) : wage w s(3, 3) = w * w := rfl
lemma wage_pair (w : ℝ) (i k : Fin 4) : wage w s(i, k) = Boost.wt w i * Boost.wt w k := rfl

lemma band_le (i : IdS) : band i ≤ 2 := by
  unfold band
  split_ifs <;> decide

lemma band_ne (i : IdS) (h : i ≠ s(0, 0)) : 1 ≤ band i := by
  rw [band, ite_eq_right h]
  split <;> decide

local notation "boost" => (inFrame (Boost.frame W))
local notation "boostD" => (gradFrame (Boost.frame W))
local notation "w₁" => (Boost.wt W)
local notation "w₂" => (wage W)

namespace Site
variable (S : Site T p g x)
include S

lemma wage_pos (i : IdS) : Ev (0 < w₂ i) := by
  induction i using Sym2.ind with
  | _ i k =>
    evt [(S.wt_price i).1, (S.wt_price k).1] with hi hk
    exact mul_pos hi hk

omit S in
lemma off_corner {k : Fin 4} {i : IdS} (h : i ≠ s(k, k)) : ∃ a b, a ≠ k ∧ i = s(a, b) := by
  induction i using Sym2.ind with
  | _ a b =>
    by_cases ha : a = k
    · subst a
      exact ⟨b, k, fun hb => h (by rw [hb]), Sym2.eq_swap⟩
    exact ⟨a, b, ha, rfl⟩

lemma wage_price (i : IdS) :
    Ev (0 < w₂ i) ∧ T.K.g.Dom (w₂ i) (W ^ band i) ∧
      T.K.g.Dom (w₂ i)⁻¹ (W ^ (2 - band i)) := by
  refine ⟨S.wage_pos i, ?_⟩
  by_cases he : i = s(0, 0)
  · subst i
    simp only [wage_ee, band, ↓reduceIte, Nat.sub_zero]
    constructor <;> dominance only [S.basic]
  by_cases hn : i = s(3, 3)
  · subst i
    simp only [wage_nn, band, ite_eq_right he, ↓reduceIte, Nat.sub_self]
    constructor <;> dominance only [S.basic]
  simp only [band, ite_eq_right he, ite_eq_right hn, pow_one, show 2-1 = 1 from rfl]
  constructor
  · obtain ⟨a, b, h, rfl⟩ := off_corner hn
    simp only [wage_pair]
    dominance only [S.wt_not_large a h, S.wt_price b]
  · obtain ⟨a, b, h, rfl⟩ := off_corner he
    simp only [wage_pair]
    dominance only [S.wt_not_small a h, S.wt_price b, S.basic]

variable {a : ℋ ℝ} {f : ℋ (P → CirclePt → Ten ℝ)}

omit S in
lemma boosted (h : ∀ i, (A).J (fun v z => f v z i) (a / w₂ i)) :
    (A).J (fun v z => boost (f v z)) a := by
  refine Phase.J.arr fun i => ?_
  simp only [boost_entry]
  exact ((h i).scale (w₂ i)).mono (by dominance only)

lemma unboost (h : (A).J (fun v z => boost (f v z)) a) (i : IdS) :
    (A).J (fun v z => f v z i) (a / w₂ i) := by
  refine (((h.slot i).scale (w₂ i)⁻¹).mono (by dominance only)).equal ?_
  evt [S.wage_pos i] with hi
  intro v z
  rw [boost_entry, smul_eq_mul, inv_mul_cancel_left₀ hi.ne']

variable [Fintype ι]

lemma grad_boost (hf : (A).J (fun v z => boost (f v z)) a) {r : ℋ ℝ} (h : (A).J f r) :
    (A).J (fun v z => boostD ((g v).eD T.s (f v) z)) (a * R^4 * W) := by
  refine Phase.J.arr fun i => ?_
  refine (((S.eD_weight hf i).scale (w₁ i)).mono (by dominance only [S.wt_price i])).congr ?_
  evt [h.cat 1] with hc
  filter_upwards [hc] with z hz
  rw [Boost.grad]
  exact congrArg _ (eD_clm T.s _ hz (bundle (inFrame_linear _)) i).symm

end Site

/-! ## Split off the pure ee field of the mean -/

abbrev pureL : ℝ →L[ℝ] Ten ℝ := .single ℝ (fun _ : IdS => ℝ) s(0, 0)

abbrev State.pe (q : State) (y : X 4) : Ten ℝ :=
  pureEE (q.p y s(0, 0))

abbrev State.rest (q : State) (y : X 4) : Ten ℝ :=
  q.p y - q.pe y

namespace Spot
variable (S : Spot T p g b q x j)
include S

lemma pe : (A).Base (fun v => (q v).pe) Pu :=
  (S.mean_metric.clm (entry s(0, 0))).clm pureL

lemma rest : (A).Base (fun v => (q v).rest) (Pu / W) := by
  apply Gauge.Sym.pi
  intro i
  simp only [State.rest, State.pe, Pi.sub_apply]
  by_cases hi : i = s(0, 0)
  · simp only [hi, pureEE_ee, sub_self]
    exact Gauge.Sym.zero
  · simp only [pureEE, Pi.single_eq_of_ne hi, sub_zero]
    exact (S.p_i i).mono (by dominance only [S.basic, band_ne i hi])

lemma boost_p :
    (A).J (fun v z => boost ((q v).p z.1)) Pu := by
  refine Site.boosted fun i => ?_
  exact (S.p_i i).lift.mono (by dominance only [S.wage_price i, S.basic])

lemma boost_pe :
    (A).J (fun v z => boost ((q v).pe z.1)) (Pu / W^2) := by
  refine Site.boosted fun i => ?_
  by_cases hi : i = s(0, 0)
  · subst i
    refine (S.pe.lift.slot s(0, 0)).mono ?_
    simp only [wage_ee]
    dominance only [S.basic]
  · simp only [State.pe, pureEE, Pi.single_eq_of_ne hi]
    exact Phase.J.zero

variable [Fintype ι]

lemma h_n (i : Fin 4) :
    (A).J (fun v z => (q v).h z s(3, i)) (B / w₂ s(3, i)) := by
  by_cases hi : i = 0
  · subst i
    refine (S.h.slot _).mono ?_
    simp only [wage_pair, Boost.wt, ↓reduceIte, show (3 : Fin 4) ≠ 0 by decide]
    dominance only [S.budget]
  by_cases hi' : i = 3
  · subst i
    exact S.h_nn.mono (by simp only [wage_nn]; dominance only [S.budget])
  · have hj := S.h_defect.slot i
    simp only [defect, ite_eq_right hi] at hj
    exact hj.mono (by
      simp only [wage_pair]
      dominance only [S.wt_price 3, S.wt_price i, S.wt_not_large i hi', S.budget])

lemma boost_h :
    (A).J (fun v z => boost ((q v).h z)) B := by
  refine Site.boosted fun i => ?_
  by_cases h : 3 ∈ i
  · obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp h
    exact S.h_n k
  refine (S.h.slot i).mono ?_
  induction i using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb⟩ := not_or.mp (mt Sym2.mem_iff.mpr h)
    simp only [wage_pair]
    dominance only [S.wt_price a, S.wt_price b, S.wt_not_large _ (Ne.symm ha),
      S.wt_not_large _ (Ne.symm hb), S.budget]

lemma boost_total :
    (A).J (fun v z => boost ((q v).total z)) Pu :=
  (S.boost_p.add (S.boost_h.mono (by dominance only [S.budget]))).equal
    (Ev.all fun _ _ => (inFrame_linear _).map_add _ _)

/-- Derivative in either frame of total, h, p, or pe is estimated via
`S.grad_boost`, `S.eD_bound`, and `S.eD_base` applied to the above estimates. -/
lemma grad_total :
    (A).J (fun v z => boostD ((g v).eD T.s (q v).total z)) (Pu * R^4 * W) :=
  S.grad_boost S.boost_total S.total

lemma grad_h :
    (A).J (fun v z => boostD ((g v).eD T.s (q v).h z)) (B * R^4 * W) :=
  S.grad_boost S.boost_h S.h

end Spot

/-! ## Mean-free derivatives -/

lemma mean_linear [CompleteSpace E] (s : Span) (y : X 4) {f : CirclePt → E}
    (hp : Cyc.Per f) (hm : Cyc.mean f = 0) (hf : ∀ t, CAt 2 f (y, t))
    (L : Fin 4 → E →L[ℝ] E) :
    Cyc.mean (fun z => ∑ i, L i (cov s i f z)) y = 0 := by
  let U : Lin E := ⟨0, fun _ => L, 0⟩
  have he := U.mean_circle s hp y hf
  rw [hm] at he
  replace he := he.trans (U.apply_zero _)
  refine (Cyc.mean_congr ?_).trans he
  intro t
  rw [lin_circle _ _ (hf t)]
  simp [U]

lemma eD_cont (s : Span) (g : Tube) (y : X 4) {f : CirclePt → E}
    (hf : ∀ t, CAt 2 f (y, t)) :
    Continuous (fun t => g.eD s f (y, t)) :=
  continuous_pi fun k =>
    continuous_finsetSum _ fun i _ => (continuous_const (y := g.djFrame s y i k)).smul
      (Phase.continuous_line fun t => cat_cov s i (hf t))

lemma mean_eD [CompleteSpace E] (s : Span) (g : Tube) (y : X 4) {f : CirclePt → E}
    (hp : Cyc.Per f) (hm : Cyc.mean f = 0) (hf : ∀ t, CAt 2 f (y, t)) :
    Cyc.mean (g.eD s f) y = 0 := by
  funext k
  refine (Cyc.mean_clm (eD_cont s g y hf) (.proj k)).symm.trans
    ((Cyc.mean_congr fun _ => ?_).trans
      (mean_linear s y hp hm hf (fun i => g.djFrame s y i k • ContinuousLinearMap.id ℝ E)))
  rfl

/-! ## Comparing two small fields

Metric perturbations, either in the frame or after boost, live in a
tiny ball so that the smooth coefficient estimates of `Site` apply.
We often compare two; e.g. the full perturbation and its mean.
-/

namespace Site

variable {u v : ℋ (P → CirclePt → Ten ℝ)} {a : ℋ ℝ}

structure Link (S : Site T p g x) (u v : ℋ (P → CirclePt → Ten ℝ)) (a : ℋ ℝ) :
    Prop where
  pair (t : ℋ ℝ) : S.Compare (S.sky t)
    (fork (fun z => u z.1 z.2) (fun z => v z.1 z.2)) a

namespace Link
variable {S : Site T p g x} (L : S.Link u v a)
include L

lemma left (t : ℋ ℝ) : S.Profile (S.sky t) (fun z => u z.1 z.2) :=
  (L.pair t).has false

lemma frame : (A).J (fun w z => Uframe (u w z)) 1 :=
  fun t => (L.pair t).uframe.single false

lemma frame_gap : (A).J (fun w z => Uframe (u w z) - Uframe (v w z)) a :=
  fun t => (L.pair t).uframe.gap.thin (by dominance only)

lemma valid :
    (A).Around fun z => (g z.1).ValidMetric z.2.1 (u z.1 z.2) :=
  Phase.around_iff.mpr fun t => (L.left t).valid

lemma tension_gap :
    (A).J (fun w z => (g w).tensionPot z.1 (u w z) - (g w).tensionPot z.1 (v w z))
      (F ^ 10 * (a/d)) :=
  fun t => ((L.pair t).pay.tensionPot (L.pair t).p'.gap).gap

lemma bm_gap (i) :
    (A).J (fun w z => (g w).bmDiff T.s z.1 (u w z) i - (g w).bmDiff T.s z.1 (v w z) i)
      (F ^ 50 * (a/d)) := by
  simp only [Tube.bmDiff, sub_sub_sub_cancel_right]
  exact fun t => ((L.pair t).bm' i).gap

lemma ν'_gap :
    (A).J (fun w z => (g w).ν' z.1 (u w z) - (g w).ν' z.1 (v w z))
      (F ^ 4 * a) :=
  fun t => (L.pair t).ν'.gap

omit L in
lemma bm (L : S.Link u (fun _ _ => 0) a) (i) :
    (A).J (fun w z => (g w).bmDiff T.s z.1 (u w z) i) (F ^ 50 * (a/d)) := by
  simpa only [Tube.bmDiff, Tube.bm'_zero, sub_self, sub_zero] using L.bm_gap i

end Link
end Site

namespace Spot

variable (S : Spot T p g b q x j)
include S

variable {u v : ℋ (P → CirclePt → Ten ℝ)} {a : ℋ ℝ}

lemma profile_of (hu : (A).J u Pu) (t : ℋ ℝ) :
    S.Profile (S.sky t) (fun z => u z.1 z.2) :=
  ⟨(hu t).thin (by dominance only [S.budget]), by dominance! only [(hu t).val, S.budget]⟩

lemma link (hu : (A).J u Pu) (hv : (A).J v Pu)
    (h : (A).J (fun w z => u w z - v w z) a) :
    S.Link u v a :=
  ⟨fun t => (S.profile_of hu t).compare (S.profile_of hv t) (h t)⟩

lemma link_zero (hu : (A).J u Pu) :
    S.Link u (fun _ _ => 0) Pu :=
  ⟨fun t => (S.profile_of hu t).vsZero (hu t)⟩

lemma p_zero :
    S.Link (fun w z => (q w).p z.1) (fun _ _ => 0) Pu :=
  S.link_zero S.mean_metric.lift

lemma pe_zero :
    S.Link (fun w z => (q w).pe z.1) (fun _ _ => 0) Pu :=
  S.link_zero S.pe.lift

lemma p_pe :
    S.Link (fun w z => (q w).p z.1) (fun w z => (q w).pe z.1) (Pu / W) :=
  S.link S.mean_metric.lift S.pe.lift S.rest.lift

lemma boost_pe_zero :
    S.Link (fun w z => boost ((q w).pe z.1)) (fun _ _ => 0) (Pu / W^2) :=
  ⟨fun t => (S.profile_of (S.boost_pe.mono (by dominance only [S.basic])) t).vsZero
    (S.boost_pe t)⟩

variable [Fintype ι]

lemma total_zero :
    S.Link (fun w => (q w).total) (fun _ _ => 0) Pu :=
  S.link_zero S.total

lemma total_p :
    S.Link (fun w => (q w).total) (fun w z => (q w).p z.1) B₀ :=
  S.link S.total S.mean_metric.lift (S.h.equal (Ev.all fun _ _ => add_sub_cancel_left ..))

lemma boost_total_zero :
    S.Link (fun w z => boost ((q w).total z)) (fun _ _ => 0) Pu :=
  S.link_zero S.boost_total

lemma ν'_full :
    (A).J (fun w z => (g w).ν' z.1 ((q w).total z)) (F^4) :=
  fun t => (S.total_zero.left t).ν'

lemma ν'_change :
    (A).J (fun w z => (g w).ν' z.1 ((q w).total z) - (g w).ν z.1) (F^4 * Pu) := by
  simpa only [Tube.ν'_zero] using S.total_zero.ν'_gap

lemma ν'_inv :
    ((A).Around fun z => (g z.1).ν' z.2.1 ((q z.1).total z.2) ≠ 0) ∧
    (A).J (fun w z => ((g w).ν' z.1 ((q w).total z))⁻¹) F := by
  have h (t : ℋ ℝ) := (S.total_zero.left t).norm (S.total t)
    (by dominance only [S.budget])
  exact ⟨Phase.around_iff.mpr (fun t => (h t).1), fun t => (h t).2⟩

lemma valid_metric :
    (A).Around fun z => (g z.1).ValidMetric z.2.1 ((q z.1).total z.2) :=
  S.total_zero.valid

end Spot

/-! ## Carrier mapping bound for lead operators

Immediate for the lead on the full metric from the paraxial estimate,
then by inclusion-projection also for the block leads. -/

section

variable (T p) in
def LeadCost (L : ℋ (P → Lead E)) : Prop :=
  ∀ ⦃f : ℋ (P → CirclePt → E)⦄ ⦃a : ℋ (X 4 → ℝ)⦄, T.H p f a →
    T.H p (fun v => (L v).apply T.s (f v)) (fun y => a y * R ^ 100 / ℓ ^ 2)

lemma leadCost [Fintype ι] [FiniteDimensional ℝ E] {L : ℋ (P → Lin E)}
    (v : T.Valid) (hL : T.Wave p L) : LeadCost T p (fun w => (L w).lead) := by
  intro f a hf
  obtain ⟨hc, hr⟩ := hL.parax v hf
  replace hr := h_mono hr (c := fun y => a y * R ^ 100 / ℓ ^ 2)
    (by intro _ _; dominance only [v.sep])
  simpa only [sub_sub_cancel] using h_sub hc hr

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (pr : E →L[ℝ] G) (inj : G →L[ℝ] E)

lemma apply_block_inj (hi : ∀ v, pr (inj v) = v) (s : Span) (L : Lead E)
    {f : CirclePt → G} {z : CirclePt} (hf : CAt 2 f z) :
    pr (L.apply s (fun y => inj (f y)) z) = (L.block pr inj).apply s f z := by
  rw [L.apply_block s pr inj (hf.clm inj)]
  rw [pd_clm _ _ (hf.lower (by decide)).diff1]
  simp only [hi, sub_self, map_zero, smul_zero, add_zero]

lemma LeadCost.block {L : ℋ (P → Lead E)}
    (hL : LeadCost T p L) (hi : ∀ v, pr (inj v) = v) :
    LeadCost T p (fun w => (L w).block pr inj) := by
  intro f a hf
  apply h_iff.mpr
  intro y hy j
  refine ((h_iff.mp (hL (h_clm hf inj)) y hy j).clm pr).congr ?_
  evt [(h_iff.mp hf y hy j).cat 2] with hc
  exact hc.mono fun _ h => (apply_block_inj pr inj hi _ _ h).symm

end

namespace Kit
variable (k : Kit T p g b)
include k

lemma wave_m : T.Wave p (fun v => (g v).linM T.s) :=
  waveM k.geometry.toGeo k.valid

lemma wave_c : T.Wave p (fun v => (g v).linC T.s) :=
  waveC k.geometry.toGeo k.valid

variable [Fintype ι]

lemma lead_m : LeadCost T p (fun v => (g v).metricLead T.s) :=
  leadCost k.valid (L := fun v => (g v).linM T.s) k.wave_m

lemma lead_tt : LeadCost T p (fun v => (g v).ttLead T.s) :=
  k.lead_m.block _ _ (by intro _; rw [tt_asCLM, onlyTT_asCLM, tt_onlyTT])

lemma lead_gauge : LeadCost T p (fun v => (g v).gaugeLead T.s) :=
  k.lead_m.block _ _ (by intro _; rw [gauge_asCLM, onlyGauge_asCLM, gauge_onlyGauge])

lemma lead_c : LeadCost T p (fun v => ((g v).linC T.s).lead) :=
  leadCost k.valid k.wave_c

end Kit

/-! ## Exact invariants of a step -/

section

section
variable (s : Span) (g : Tube) (b : Incoming) (q : State) (z : CirclePt)

lemma tt_step : tt ((step s g b q).h z) = ttStep s g b q z := by
  simp only [step, tt_linear.map_add, tt_onlyTT, tt_onlyGauge, tt_onlyDefect,
    add_zero]

lemma gauge_step : gauge ((step s g b q).h z) = gaugeStep s g b q z := by
  simp only [step, gauge_linear.map_add, gauge_onlyTT, gauge_onlyGauge, gauge_onlyDefect,
    zero_add, add_zero]

lemma defect_step : defect ((step s g b q).h z) = defectStep s g q z := by
  simp only [step, defect_linear.map_add, defect_onlyTT, defect_onlyGauge, defect_onlyDefect,
    zero_add]

end

-- If the CLM projections have zero totalized mean so do the
-- projections of the totalized mean (check the nonzero case).

lemma proj_mean_zero [CompleteSpace E] (L : Ten ℝ →L[ℝ] E)
    {f : CirclePt → Ten ℝ} {u : CirclePt → E} (h : ∀ z, L (f z) = u z)
    {y : X 4} (hu : Cyc.mean u y = 0) :
    L (Cyc.mean f y) = L 0 := by
  by_cases h0 : Cyc.mean f y = 0
  · rw [h0]
  rw [← Cyc.mean_clm_int (Cyc.intAt_of_ne h0) L, map_zero]
  exact (Cyc.mean_congr fun _ => h _).trans hu

namespace Clean

variable {q : State} (h : Clean q) (s : Span) (g : Tube) (b : Incoming)
include h

lemma tt_src_per : Cyc.Per (ttSrc s g q) := by
  apply Cyc.Per.osc
  have hp : Cyc.Per (fun z => tt (q.h z)) := fun y t => congrArg _ (h.per y t)
  intro y t
  simp only [(g.ttLead s).per_apply s hp y t, g.per_met s h.per y t]

lemma gauge_src_per : Cyc.Per (gaugeSrc s g q) := by
  apply Cyc.Per.osc
  have hp : Cyc.Per (fun z => gauge (q.h z)) := fun y t => congrArg _ (h.per y t)
  intro y t
  simp only [(g.gaugeLead s).per_apply s hp y t, g.per_met s h.per y t]

lemma c_src_per : Cyc.Per (cSrc s g q) := by
  apply Cyc.Per.osc
  intro y t
  simp only [(g.linC s).lead.per_apply s h.c_per y t, g.per_cw s h.per h.c_per y t]

lemma defect_src_per : Cyc.Per (defectSrc s g q) := by
  apply Cyc.Per.osc
  have hp : Cyc.Per (fun z => defect (q.h z)) := fun y t => congrArg _ (h.per y t)
  intro y t
  simp only [hp.pd (.inr ()) y t, g.per_con s h.per h.c_per y t]

lemma next : Clean (step s g b q) := by
  obtain ⟨hc, hm⟩ := Test.solve_exact ((g.linC s).lead) s 0 (cSrc s g q)
  obtain ⟨hp, ha⟩ := anti (chief_flip s g b)
  have ht : Cyc.Per (ttStep s g b q) := fun y t =>
    congrArg₂ (· + ·) (hp y t) ((Test.solve_exact _ _ _ _).1 y t)
  have hg : Cyc.Per (gaugeStep s g b q) :=
    (Test.solve_exact _ _ _ _).1
  have hd : Cyc.Per (defectStep s g q) :=
    (h.defect_src_per s g).prim.osc
  refine ⟨?_, ?_, hc, funext hm⟩
  · intro y t
    simp only [step, ht y t, hg y t, hd y t]
  funext y
  apply ten_ext
  · have hz : Cyc.mean (ttStep s g b q) y = 0 :=
      Cyc.mean_add_eq_zero (chief_cont ..) (congrFun ha y) ((Test.solve_exact _ _ _ _).2 y)
    exact proj_mean_zero ttL (tt_step s g b q) hz
  · exact proj_mean_zero gaugeL (gauge_step s g b q) ((Test.solve_exact _ _ _ _).2 y)
  · exact proj_mean_zero defectL (defect_step s g b q) (congrFun (Cyc.mean_osc _) y)

end Clean
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
