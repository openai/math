module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Two-parameter coupling (ECouple)

Exact chain rule at a sufficiently regular epoch/block. State
variation treats scale independently. Parameter derivatives pass
through sensors. Compute first and then mixed derivatives, using
insensitivity of linearized C to the f-slot to resolve the
nonlinear constraint-feedback setting. This produces the mixed
constraint feedback in the Hessian formula `crossF`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open ER Filter Topology

@[expose] public section

variable [Epoch]

/-- Scale increment at parameter q for two first variations. -/
def pairAmp (s : Fin 2 → XState) (q : X 2) : ℤ → ℝ :=
  q 0 • (s 0).M + q 1 • (s 1).M

/-- First derivatives from a pair of states;
mixed = linearized residual on the metric mixed variation
plus Hessian on these states (scale mixed variation is zero). -/
structure CoupleRule [Cur] (g : X 2 → TenF) (s : Fin 2 → XState) : Prop where
  first (i : Fin 2) (y) : y ∈ wedge 50 → ∀ᶠ x in 𝓝 y,
    pd i (fun q => (lawPlus (station.law .inner) (pairAmp s q)).F (g q) x) 0 =
    varF (s i).h (s i).M x

  mixed (y) : y ∈ wedge 50 → ∀ᶠ x in 𝓝 y,
    pds [0, 1] (fun q => (lawPlus (station.law .inner) (pairAmp s q)).F (g q) x) 0 =
    varF (fun y => pds [0, 1] (fun q => g q y) 0) 0 x + crossF (s 0) (s 1) x

end

open scoped Accelerate FastAdditive

-- begin internal

namespace Coupling

open Set

/-! ## Joint regularity and partials -/

section calculus
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

abbrev Joint (n : ℕ) (u : X 2 → X 4 → E) (x : X 4) : Prop :=
  CAt n (Function.uncurry u) (0, x)

/-- Parameter partials of a field, evaluated at parameter zero. -/
def wd (w : List (Fin 2)) (u : X 2 → X 4 → E) (x : X 4) : E :=
  pds w (fun q => u q x) 0

variable {n : ℕ} {u : X 2 → X 4 → E} {φ : E → F} {x : X 4}

lemma Joint.param (h : Joint n u x) (m : ℕ) (hm : m ≤ n) :
    CAt m (fun q => u q x) 0 :=
  h.sliceR [] hm

lemma Joint.near (h : Joint n u x) : ∀ᶠ y in 𝓝 x, Joint n u y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.ev_nat

lemma Joint.first (h : Joint 4 u x) (hφ : CAt ⊤ φ (u 0 x)) (i : Fin 2) :
    wd [i] (fun q y => φ (u q y)) x = fderiv ℝ φ (u 0 x) (wd [i] u x) :=
  pd_chain i (f := fun q => u q x) (hφ.diff le_top) (h.param 1 (by decide)).diff1

lemma Joint.mixed (h : Joint 4 u x) (hφ : CAt ⊤ φ (u 0 x)) :
    wd [0, 1] (fun q y => φ (u q y)) x =
      fderiv ℝ φ (u 0 x) (wd [0, 1] u x) +
      fderiv ℝ (fderiv ℝ φ) (u 0 x) (wd [0] u x) (wd [1] u x) := by
  let v q := u q x
  have hv : CAt (2 : ℕ) v 0 := h.param 2 (by decide)
  have hφ : CAt (2 : ℕ) φ (v 0) := hφ.lower le_top
  have e : pd 1 (fun q => φ (v q)) =ᶠ[𝓝 0] fun q => fderiv ℝ φ (v q) (pd 1 v q) :=
    (hv.ev_nat.and (hv.continuousAt.eventually hφ.ev_nat)).mono fun _ ⟨a, b⟩ =>
      pd_chain 1 (b.diff (by decide)) (a.diff (by decide))
  have dφ := (hφ.fderiv_c (l := 1) le_rfl).diff1
  have dv := hv.diff (by decide)
  change pd 0 (pd 1 (fun q => φ (v q))) 0 = _
  rw [pd_congr 0 e, pd_eval 0 (A := fun q => fderiv ℝ φ (v q)) (dφ.comp _ dv)
    (hv.pd 1 (l := 1) le_rfl).diff1, pd_chain 0 dφ dv]
  exact add_comm _ _

variable {ι : Type} [Fintype ι] {v : X 2 → X 4 → ι → ℝ} {w : List (Fin 2)}

lemma Joint.reg (h : Joint n v x) (d : List (Fin 4)) (j : ι) (hk : 4 + d.length ≤ n) :
    Joint 4 (fun q y => pds d (v q) y j) x :=
  CAt.pi_iff.mp (h.pds_joint (l := (4 : ℕ)) d (by exact_mod_cast hk)) j

lemma Joint.slot (h : Joint 6 v x) (d : List (Fin 4)) (j : ι)
    (hw : w.length ≤ 4) (hd : d.length ≤ 2)
    {v' : X 4 → ι → ℝ} (e : wd w v =ᶠ[𝓝 x] v') :
    pds w (fun q => pds d (v q) x j) 0 = pds d v' x j := by
  have le := Nat.add_le_add hw hd
  rw [pds_apply _ (f := fun q => pds d (v q) x) (h.sliceR d le), ← pds_congr _ e]
  exact congrFun (pds_mixed h w d le).symm j

end calculus

def input (g : TenF) (a : AuxF) (f : TenF) : X 4 → Inp ℝ :=
  (Frozen.mk a 0 f).input g

section
variable {g : X 2 → TenF} {a : X 2 → AuxF} {f : X 2 → TenF} {x : X 4}

lemma input_joint (hg : Joint 6 g x) (ha : Joint 6 a x) (hf : Joint 4 f x) :
    Joint 4 (fun q => input (g q) (a q) (f q)) x := by
  refine CAt.pi_iff.mpr ?_
  rintro (j | ⟨i, j⟩ | ⟨i, k, j⟩ | d)
  · exact hg.reg [] j (by simp)
  · exact hg.reg [i] j (by simp)
  · exact hg.reg [i, k] j le_rfl
  cases d with
  | a j => exact ha.reg [] j (by simp)
  | da i j => exact ha.reg [i] j (by simp)
  | lam => exact contDiffAt_const (c := (0 : ℝ))
  | f j => exact CAt.pi_iff.mp hf j

lemma input_partial (hg : Joint 6 g x) (ha : Joint 6 a x) (hf : Joint 4 f x)
    {w : List (Fin 2)} (hw : w.length ≤ 4)
    {g' : TenF} {a' : AuxF} (eg : wd w g =ᶠ[𝓝 x] g') (ea : wd w a = a') :
    wd w (fun q => input (g q) (a q) (f q)) x = input g' a' (wd w f) x := by
  subst a'
  funext d
  unfold wd
  rw [← pds_apply _ ((input_joint hg ha hf).param _ hw)]
  rcases d with (j | ⟨i, j⟩ | ⟨i, k, j⟩ | d)
  · exact hg.slot [] j hw (by simp) eg
  · exact hg.slot [i] j hw (by simp) eg
  · exact hg.slot [i, k] j hw (by simp) eg
  cases d with
  | a j => exact ha.slot [] j hw (by simp) .rfl
  | da i j => exact ha.slot [i] j hw (by simp) .rfl
  | lam => exact pds_zero w
  | f j => exact pds_apply w (hf.param _ hw) j

end

/-! ## Two-parameter metric variations -/

section
open scoped Tactic.Generic
variable [Epoch]
abbrev Stat [Cur] : Law := station.law .inner

/-- One-block facts. -/
class Block [Cur] : Prop where
  tune : TunedAt
  gauge : ReadParam Δ readPatch gaugeMap
  gaugeExact : ExactFIR Δ readPatch gaugeMap
  ic : ReadParam Δ readPatch law.ic
  icExact : ExactFIR Δ readPatch law.ic
  lam : Stat.base.lam = 0
  cap : Stat.cap = 0
  f : Stat.base.f = 0
  good (x) : (jetStar x).Good
  base : COn (6 : ℕ) Stat.base.a (wedge 50)
  patch : readPatch ⊆ wedge 50

omit [Epoch] in
lemma block : Usually (Ev Block) := by
  generic e =>
    have t := demand% tunedFIR
    have hw := (demand% wedges).ev_subset_work (levEv 50)
    have hm := (demand% patchBase).wedge
    have good := (demand% Fill.nominal).actual.temporal
    have base : Ev (COn (6 : ℕ) Stat.base.a (Cyl.tube 1)) :=
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => t.station.base.uc x hx _ le_top
    evt [t.now, t.gauge.param_exact, t.gauge.exact, t.ic.param_exact, t.ic.exact,
      t.station.lam, t.station.cap, t.station.f, good, hw, hm, base]
      with ht g ge i ie l c f temporal w m base
    exact ⟨ht, g, ge, i, ie, l, c, f, fun x => Inp.good_of_temporal (temporal x),
      fun x hx => base x (w hx).1, m _ (levN 50)⟩

variable [Cur]

/-- The plot of metrics. -/
structure Plot where
  g : X 2 → TenF
  s : Fin 2 → XState
  zero : g 0 = gStar
  joint (x) : x ∈ wedge 50 → Joint 6 g x
  first (x) : x ∈ wedge 50 → ∀ i, wd [i] g =ᶠ[𝓝 x] (s i).h

namespace Plot
variable (P : Plot)

/-- Law with explicit scale increment. Then:
* kick = corresponding auxiliary-field increment;
* a, f = auxiliary field and f-slot from the full settings;
* j = full jet, C = constraint;
* h = mixed partial of the metric.

`Here` bundles local hypotheses, also usable near any point of wedge 50
(including on the reading patch). -/
def probe (q : X 2) := lawPlus Stat (pairAmp P.s q)

def kick (q : X 2) := scaleAux (pairAmp P.s q)

def freeze (q : X 2) := (P.probe q).freeze (P.g q)

def a (q : X 2) := (P.freeze q).a

def f (q : X 2) := (P.freeze q).f

def j (q : X 2) := input (P.g q) (P.a q) (P.f q)

def C (q : X 2) (x : X 4) := Inp.localC (P.j q x)

def h : TenF := wd [0, 1] P.g

/-- Local regularity and first variation data. -/
structure Here (x : X 4) : Prop where
  base : CAt (6 : ℕ) Stat.base.a x
  joint : Joint 6 P.g x
  first (i) : wd [i] P.g =ᶠ[𝓝 x] (P.s i).h

/-! ## Explicit scale variation -/

lemma kick_eq : P.kick = fun q => q 0 • scaleAux (P.s 0).M + q 1 • scaleAux (P.s 1).M := by
  funext q
  rw [kick, pairAmp, scaleAux_add, scaleAux_smul, scaleAux_smul]

lemma kick_joint (x) : Joint 6 P.kick x := by
  rw [P.kick_eq]
  have term (i : Fin 2) : Joint 6 (fun q => q i • scaleAux (P.s i).M) x := by
    have l : CAt (6 : ℕ) (fun z : X 2 × X 4 => z.1 i) (0, x) :=
      CAt.pi_iff.mp contDiffAt_fst i
    have r := CAt.lower (l := (6 : ℕ)) (x := x) (scaleAux_smooth (P.s i).M).contDiffAt le_top
    exact l.smul (r.chain (f := Prod.snd) contDiffAt_snd)
  exact (term 0).add (term 1)

lemma kick_pd (x) (i : Fin 2) (q : X 2) :
    pd i (fun q => P.kick q x) q = scaleAux (P.s i).M x := by
  rw [P.kick_eq]
  let r k := scaleAux (P.s k).M x
  let term (k : Fin 2) : X 2 →L[ℝ] Aux ℝ :=
    .smulRight (ContinuousLinearMap.proj k : X 2 →L[ℝ] ℝ) (r k)
  let L := term 0 + term 1
  change pd i L q = _
  rw [pd, L.fderiv]
  change axis (X 2) i 0 • r 0 + axis (X 2) i 1 • r 1 = r i
  fin_cases i <;> simp [axis_apply]

lemma kick_mixed : wd [0, 1] P.kick = 0 := by
  funext x
  change pd 0 (pd 1 (fun q => P.kick q x)) 0 = 0
  rw [funext (P.kick_pd x 1), pd_const]

lemma probe_zero : P.probe 0 = Stat := by
  simp only [probe, lawPlus, pairAmp, Pi.zero_apply, zero_smul, add_zero, scaleAux_zero]

variable [Block]
variable {x : X 4}

lemma near (hx : x ∈ wedge 50) : ∀ᶠ y in 𝓝 x, P.Here y := by
  filter_upwards [(Block.base x hx).ev_nat, (P.joint x hx).near,
    eventually_all.mpr (fun i => (P.first x hx i).eventually_nhds)]
    with y a b c using ⟨a, b, c⟩

lemma patch (hx : x ∈ readPatch) : P.Here x :=
  (P.near (Block.patch hx)).self_of_nhds

/-! ## Law identities -/

lemma a_eq : P.a = fun q => Stat.base.a + (gaugeMap (P.g q) + P.kick q) := by
  funext q
  rw [Block.tune.gaugeMap_eq, add_comm _ (P.kick q), ← add_assoc]
  rfl

lemma f_eq : P.f = fun q => -law.ic (P.C q) := by
  funext q
  rw [Block.tune.ic]
  change Stat.base.f + Stat.cap (P.g q) - Stat.ic (P.C q) = _
  rw [Block.f, Block.cap, Pi.zero_apply, add_zero, zero_sub]

lemma lam (q) : (P.freeze q).lam = 0 := by
  funext y
  change Stat.base.lam y * _ = 0
  rw [Block.lam, Pi.zero_apply, zero_mul]

lemma j_eq (q) : P.j q = (P.freeze q).input (P.g q) := by
  rw [j, input, ← P.lam q]
  rfl

lemma j_zero : P.j 0 = jetStar := by
  rw [P.j_eq, freeze, P.probe_zero, P.zero, jetStar, Block.tune.frozen]

lemma residual : (fun q => (P.probe q).F (P.g q)) = fun q x => Inp.localF (P.j q x) := by
  funext q
  rw [P.j_eq]; rfl

/-! ## Joint smoothness

To get this for the whole jet, first do the constraint: it doesn't
depend on the f-slot, so may as well set this slot to zero.
-/

lemma gauge_joint (x) : Joint 6 (fun q => gaugeMap (P.g q)) x :=
  Block.gauge.cAt (u := P.g) (fun _ hy => (P.patch hy.1).joint)

lemma a_joint (hx : P.Here x) : Joint 6 P.a x := by
  rw [P.a_eq]
  exact (hx.base.chain (f := Prod.snd) (x := (0, x)) contDiffAt_snd).add
    ((P.gauge_joint x).add (P.kick_joint x))

omit [Epoch] [Cur] [Block] in
lemma input_C_joint {g : X 2 → TenF} {a : X 2 → AuxF} (f : X 2 → TenF)
    (hg : Joint 6 g x) (ha : Joint 6 a x) (d : Mat.det (unpack (g 0 x)) ≠ 0) :
    Joint 4 (fun q x => Inp.localC (input (g q) (a q) (f q) x)) x := by
  let k q := input (g q) (a q) 0
  have hk : Joint 4 k x := input_joint hg ha (f := fun _ => 0) contDiffAt_const
  exact ((Inp.localC_cAt (j := k 0 x) d).lower le_top).chain (f := Function.uncurry k) hk

lemma C_joint (hx : P.Here x) : Joint 4 P.C x :=
  input_C_joint P.f hx.joint (P.a_joint hx) (by rw [P.zero]; exact (Block.good x).1)

lemma f_joint (x) : Joint 4 P.f x := by
  rw [P.f_eq]
  exact (Block.ic.cAt (u := P.C) (x := x) (fun _ hy => P.C_joint (P.patch hy.1))).neg

lemma j_joint (hx : P.Here x) : Joint 4 P.j x :=
  input_joint hx.joint (P.a_joint hx) (P.f_joint x)

lemma j_good (x) : (P.j 0 x).Good := by
  rw [P.j_zero]
  exact Block.good x

/-! ## Channel partials -/

variable {w : List (Fin 2)}

lemma a_deriv (hw : w.length ≤ 6) (hn : w ≠ []) :
    wd w P.a = gaugeMap (wd w P.g) + wd w P.kick := by
  rw [P.a_eq]
  funext x
  change pds w (fun q => Stat.base.a x + (gaugeMap (P.g q) x + P.kick q x)) 0 =
    gaugeMap (wd w P.g) x + pds w (fun q => P.kick q x) 0
  have g := (P.gauge_joint x).param _ hw
  have k := (P.kick_joint x).param _ hw
  have s : CAt w.length (fun q => gaugeMap (P.g q) x + P.kick q x) 0 := g.add k
  rw [pds_add w contDiffAt_const s, pds_add w g k, pds_const_of_ne_nil _ hn, zero_add]
  exact congrArg (· + _) (Block.gauge.pds (u := P.g) (x := x) w (fun _ hy =>
    (P.patch hy.1).joint.lower (Nat.cast_le.mpr hw))).self_of_nhds

lemma f_deriv (hw : w.length ≤ 4) :
    wd w P.f = -law.ic (wd w P.C) := by
  rw [P.f_eq]
  funext x
  change pds w (fun q => -law.ic (P.C q) x) 0 = -law.ic _ x
  rw [pds_neg]
  exact congrArg Neg.neg (Block.ic.pds (u := P.C) (x := x) w (fun _ hy =>
    (P.C_joint (P.patch hy.1)).lower (Nat.cast_le.mpr hw))).self_of_nhds

/-- Linear constraint independent of the f-slot variation u. Thus in
the partials of j, we may find the C output (and hence the f-slot)
from knowledge of all *other* slots. At second order of course we add
the Hessian term on the first variations as well. -/
lemma localC_ident (v : TenF) (M : ℤ → ℝ) (u : TenF) (x : X 4) :
    fderiv ℝ Inp.localC (jetStar x) (input v (varA v M) u x) = varC v M x :=
  Inp.fderiv_localC (Block.good x).1 _

lemma localF_ident (v : TenF) (M : ℤ → ℝ) (x : X 4) :
    fderiv ℝ Inp.localF (jetStar x) (varJet v M x) = varF v M x :=
  Inp.fderiv_localF (Block.good x) _

/-! ## First variations -/

section
variable (i : Fin 2)

lemma a_first : wd [i] P.a = varA (P.s i).h (P.s i).M := by
  rw [P.a_deriv (by simp) (by simp)]
  exact congrArg₂ (· + ·)
    (Block.gaugeExact.congr (fun _ hx => ((P.patch hx).first i).eq_of_nhds))
    (funext fun x => P.kick_pd x i 0)

lemma j_first_aux (hx : P.Here x) : wd [i] P.j x =
    input (P.s i).h (varA (P.s i).h (P.s i).M) (wd [i] P.f) x :=
  input_partial hx.joint (P.a_joint hx) (P.f_joint x) (by simp)
    (hx.first i) (P.a_first i)

lemma C_first (hx : P.Here x) : wd [i] P.C x = varC (P.s i).h (P.s i).M x := by
  unfold C
  rw [(P.j_joint hx).first (Inp.localC_cAt (P.j_good x).1), P.j_zero, P.j_first_aux i hx,
    localC_ident]

lemma f_first : wd [i] P.f = (varFreeze (P.s i).h (P.s i).M).f := by
  rw [P.f_deriv (by simp)]
  exact congrArg Neg.neg (Block.icExact.congr (fun _ hx => P.C_first i (P.patch hx)))

lemma j_first (hx : P.Here x) : wd [i] P.j x = varJet (P.s i).h (P.s i).M x := by
  rw [P.j_first_aux i hx, P.f_first]; rfl

lemma F_first (hx : P.Here x) : wd [i] (fun q => (P.probe q).F (P.g q)) x =
    varF (P.s i).h (P.s i).M x := by
  rw [P.residual,
    (P.j_joint hx).first (Inp.localF_cAt (P.j_good x)), P.j_zero, P.j_first i hx, localF_ident]
end

/-! ## Mixed variation -/

lemma a_mixed : wd [0, 1] P.a = varA P.h 0 := by
  rw [P.a_deriv (by simp) (by simp), P.kick_mixed, varA, scaleAux_zero]; rfl

lemma j_mixed_aux (hx : P.Here x) : wd [0, 1] P.j x =
    input P.h (varA P.h 0) (wd [0, 1] P.f) x :=
  input_partial hx.joint (P.a_joint hx) (P.f_joint x) (by simp) .rfl P.a_mixed

lemma mixed_varC (hx : P.Here x) :
    fderiv ℝ Inp.localC (P.j 0 x) (wd [0, 1] P.j x) = varC P.h 0 x := by
  rw [P.j_zero, P.j_mixed_aux hx, localC_ident]

lemma C_mixed (hx : P.Here x) : wd [0, 1] P.C x =
    varC P.h 0 x + crossC (P.s 0) (P.s 1) x := by
  unfold C
  rw [(P.j_joint hx).mixed (Inp.localC_cAt (P.j_good x).1),
    P.mixed_varC hx, P.j_zero, P.j_first 0 hx, P.j_first 1 hx]
  rfl

lemma varC_cont : ContinuousOn (varC P.h 0) readPatch := by
  have e : EqOn (varC P.h 0) (fun x => fderiv ℝ Inp.localC (P.j 0 x) (wd [0, 1] P.j x))
      readPatch := fun _ hx => (P.mixed_varC (P.patch hx)).symm
  refine ContinuousOn.congr ?_ e
  intro x hx
  have j := P.j_joint (P.patch hx)
  have j₀ : ContinuousAt (P.j 0) x := (j.sliceL [] le_rfl).continuousAt
  have dj : ContinuousAt (wd [0, 1] P.j) x := (j.sliceL (m := 2) [0, 1] le_rfl).continuousAt
  have d := ((Inp.localC_cAt (P.j_good x).1).fderiv_c (l := 0) le_top).continuousAt
  exact ((d.comp j₀).clm_apply dj).continuousWithinAt

lemma f_mixed : wd [0, 1] P.f = (varFreeze P.h 0).f + (crossFreeze (P.s 0) (P.s 1)).f := by
  have t : ContinuousOn (wd [0, 1] P.C) readPatch := fun _ hx =>
    ((P.C_joint (P.patch hx)).sliceL (m := 2) [0, 1] le_rfl).continuousAt.continuousWithinAt
  have e : EqOn (crossC (P.s 0) (P.s 1)) (wd [0, 1] P.C - varC P.h 0) readPatch := by
    intro x hx
    rw [Pi.sub_apply, P.C_mixed (P.patch hx), add_sub_cancel_left]
  change _ = -law.ic (varC P.h 0) + -law.ic (crossC _ _)
  rw [P.f_deriv (by simp), Block.icExact.congr e, Block.icExact.sub t P.varC_cont,
    ← neg_add, add_sub_cancel]

omit [Epoch] [Cur] [Block] in
lemma input_add_f (g : TenF) (a : AuxF) (u v : TenF) (x : X 4) :
    input g a (u+v) x = input g a u x + input 0 0 v x := by
  simp only [input, Frozen.input, Frozen.data, grad4_zero, hes4_zero]
  funext i
  cases i with
  | data d =>
    cases d
    case f => rfl
    all_goals exact (add_zero _).symm
  | _ => exact (add_zero _).symm

lemma j_mixed (hx : P.Here x) : wd [0, 1] P.j x =
    varJet P.h 0 x + (crossFreeze (P.s 0) (P.s 1)).input 0 x := by
  rw [P.j_mixed_aux hx, P.f_mixed, input_add_f]; rfl

lemma F_mixed (hx : P.Here x) : wd [0, 1] (fun q => (P.probe q).F (P.g q)) x =
    varF P.h 0 x + crossF (P.s 0) (P.s 1) x := by
  rw [P.residual,
    (P.j_joint hx).mixed (Inp.localF_cAt (P.j_good x)),
    P.j_zero, P.j_mixed hx, P.j_first 0 hx, P.j_first 1 hx, map_add, localF_ident,
    Inp.fderiv_localF (Block.good x), add_assoc]
  exact congrArg (varF P.h 0 x + ·) (add_comm _ _)

lemma rule : CoupleRule P.g P.s :=
  ⟨fun i _ hx => (P.near hx).mono fun _ hy => P.F_first i hy,
    fun _ hx => (P.near hx).mono fun _ hy => P.F_mixed hy⟩

end Plot

end

end Coupling

-- end internal

open Coupling -- internal

/-- Mixed variation of feedback at nominal, varying scale independently
and linearly. For parameter plot through the exact nominal metric with
first variations specified on the wedge (as germs), gives the exact
derivatives of residual. -/
public theorem couple : Usually (Ev (∀ (g : X 2 → TenF) (s : Fin 2 → XState),
    g 0 = gStar →
    (∀ i y, y ∈ wedge 50 → ∀ᶠ x in 𝓝 y, (s i).h x = pd i (fun q => g q x) 0) →
    (∀ x ∈ wedge 50, CAt 6 (Function.uncurry g) (0, x)) →
    CoupleRule g s)) := /-impl-/ by
  refine block.mono fun b => b.mono fun hb g s z e j => ?_
  exact Plot.rule ⟨g, s, z, j, fun x hx i => (e i x hx).mono fun _ h => h.symm⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
