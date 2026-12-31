module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail.Select
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic

/-!
# Escape tail: transfer and PDE form

For the high temporal tail argument (cf. ADS `yescape`). Roles of nested
cutoffs, outer to inner (see also `Select`):

* `lease 5`: later, for extending coefficient fields;
* `lease 4`: to transfer operators (`port`);
* `lease 2`: to transfer the tail vector (`raft`);
* `lease 1`: intermediate for `Residual.localize`;
* `lease 0`: inner localization (`blind`, `jamb`);
* `mesh`: innermost; its square is incorporated in our test operator.

We can transfer even the equations with a temporal derivative (on
either side) without losing order-zero terms, thanks to support
separation and the smallness of the undifferentiated residual.

* `to_port`: reduction to one chart — we need to prove that the
  indicated form can't be too negative. `force` has form negligible
  by the equations; it's the other term (`owe` with the patch and
  positivity corrections) that has significantly positive form by
  our selection of the patch.
* `ship_impulse`: symbol calculus for transfers of smooth ΨDOs;
  commutator with a test operator times the temporal derivative gives
  `kick` of the transferred principal symbol.
* `local_bridge`: even the wall crossing term we expect from the
  non-smooth transfer will allow further localization for halo selection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RM.Matcalc

open RM Micro Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Years
variable {I J : Type}

/-! ## Torus time derivative -/

def drum : TM I I := (8 : ℂ)⁻¹ • torDiffOp 0

lemma drum_dag [LocalSobAPI] : (drum (I := I))† = -drum := by
  simp [drum, MatOp.dag_smul, dag_torDiffOp, map_ofNat]

lemma left_drum (a : MSym 4 I J) :
    torLeft a ⊚ drum = torLeft (fun z => (-Complex.I * tick z.2) • a z) := by
  rw [drum, MatOp.mul_smul, torLeft_mul_diff, ← left_smul]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_smul]
  congr 1
  unfold tick; push_cast; ring

section
variable {b : Budget}

lemma silk_tick : Silk b 1 (fun z => tick z.2) := by
  refine (Silk.time.const_smul (-1/8 : ℝ)).congr (.of_forall ?_)
  intro; funext z; rw [tick, smul_eq_mul]; ring

variable [Fintype I]

lemma lead_drum [LocalSobAPI] : Lead b 1 (drum (I := I)) := by
  classical
  have e := left_drum (scalar (I := I) (fun z => (1 : V 4 → ℝ) z.1))
  rw [scalar_view (1 : V 4 → ℝ), view_one, MatOp.one_mul] at e
  rw [e]
  exact ((silk_tick.scalar.const_smul (-Complex.I)).congr (.of_forall (by
    intro
    funext z
    simp [scalar, mul_smul]))).lead

lemma flight_drum [Request] [Design] [Scene] [LocalSobAPI] :
    Flight 1 1 (drum (I := I)) :=
  .of_all zero_le_one le_rfl lead_drum.elev

end

/-! ## Pullbacks and cutoffs -/

section

variable [Period]

abbrev Route (I : Type) := MatOp (CIdx × I) (Modes I)

/-- U: transfer for operators. -/
def port (s : Patch) : Route I := s.pull (lease 4)

/-- V: transfer for vectors; crops further. -/
def raft (s : Patch) : Route I := s.pull (lease 2)

def buoy (s : Patch) : Route I := (8 : ℂ)⁻¹ • s.pull (s.cutDeriv 0 (lease 4))

def ship (s : Patch) (A : COp I J) : TM I J := port s ⊚ A ⊚ (port s)†

lemma pull_scale (s : Patch) (f : V 4 → ℝ) (a : ℝ) :
    s.pull (I := I) (fun x => f x * a) = (a : ℂ) • s.pull f := by
  ext j i
  have e : s.pullFn (fun x => f x * a) (cmode i.1) =
      (a : ℂ) • s.pullFn f (cmode i.1) := by
    funext x
    simp only [Pi.smul_apply, Patch.pullFn, Complex.coe_smul, smul_smul]
    congr 1
    ring
  simp only [Patch.pull, MatOp.smul_get, e, map_smul, Pi.smul_apply, smul_mul_assoc]

end

def tent (i) (x : V 4) := lease i (intoCube x)
def blind : TM I I := view (tent 0)
def jamb [Period] (s : Patch) : COp I I := meter (rent s 0)

section
variable [LocalGeoAPI]

lemma lease_small {i x} (h : lease i x ≠ 0) : ‖x‖ < rim i :=
  lt_of_not_ge (fun he => h ((lease_term i).outer he))

lemma lease_cut (i) : CubeCut (lease i) :=
  ⟨fun _ h => (lease_term i).outer ((rim_sixth i).le.trans (by linarith)),
    (lease_term i).cd.continuous⟩

lemma tent_eq (i) {x} (hx : ‖x‖ ≤ 1/6) : tent i x = lease i x := by
  rw [tent, intoCube_eq (by linarith)]

lemma coeff_tent [LocalSobAPI] (i) (b) : TorCoeff b 1 (tent i) :=
  coeff_cube (lease_bump ..)

lemma time_half (s : Patch) (x) : pd 0 s.half x = 0 := by
  let v : V 4 := Pi.single 0 1
  let f (t : ℝ) := x + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hf0 : f 0 = x := by simp [f]
  have e : s.half ∘ f = fun _ => s.half x := by
    funext t
    have ee : space (f t) = space x := by
      funext i; simp [space, f, v]
    simp only [Function.comp_apply, Patch.half, ee]
  have h := (s.contDiff_half.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hf
  rw [hf0, e] at h
  exact h.unique (hasDerivAt_const ..)

lemma cut_skip (s : Patch) {x} (hx : lease 2 x ≠ 0) : s.cutDeriv 0 (lease 4) x = 0 := by
  have e : (lease 4 * s.half) =ᶠ[𝓝 x] s.half := by
    filter_upwards [lease_keep (show 2 < 4 by decide) hx] with y hy
    rw [Pi.mul_apply, hy, one_mul]
  rw [Patch.cutDeriv, pd, e.fderiv_eq, ← pd, time_half, zero_div]

variable [Period] [LocalSobAPI] [Fintype I]

lemma drum_port (s : Patch) :
    drum (I := I) ⊚ port s = port s ⊚ frameOp 0 + buoy s := by
  unfold drum port buoy
  rw [MatOp.smul_mul, s.diff_pull (lease_cut 4).supp
    ((lease_term 4).cd.of_le (by simp)), smul_add, Fin.sum_univ_succ]
  simp only [Patch.cot, Patch.block, Matrix.of_apply, vecT_zero, vecT_succ,
    Pi.zero_apply, pull_scale, MatOp.smul_mul]
  norm_num [smul_smul]

lemma port_raft (s : Patch) :
    (port (I := I) s)† ⊚ raft s = crop s := by
  rw [port, raft, s.dag_pull (lease_cut 4) (lease_cut 2), crop, meter_eq]
  change scalarOp (fun y => (rent s 4 y * rent s 2 y : ℝ)) = _
  congr 1
  funext y
  by_cases h : rent s 2 y = 0
  · rw [h, mul_zero]
  · rw [rent_keep s (show 2 < 4 by decide) h, one_mul]

lemma lives_raft [BaseAPI] (s : Patch) {x : CField I} (hx : Fits 1 x) :
    Lives (raft s x) (fun y => ‖y‖ ≤ rim 2) := by
  refine ⟨_, s.rep_pull (lease_cut 2) (CRep.to_fn hx), ?_⟩
  intro y hy
  exact (lease_small (fun h => hy (by simp [Patch.pullFn, h]))).le

end

section

variable [Request] [Design] [Scene] [LocalSobAPI] [Fintype I]
variable (s : Hy Patch)

lemma flight_pull {d : Hy (V 4 → ℝ)} (hd : Bump coarse 1 d) :
    Flight 0 0 (s.pull (I := I) d) := by
  refine .of_all le_rfl le_rfl fun r => ?_
  rw [add_zero]
  exact Patch.omb_pull_temp s hd r

variable [LocalGeoAPI]

lemma flight_port : Flight 0 0 (port (I := I) s) :=
  flight_pull s (lease_bump ..)

lemma flight_raft : Flight 0 0 (raft (I := I) s) :=
  flight_pull s (lease_bump ..)

lemma flight_ship [Fintype J] {A : Hy (COp I J)} (h : Flight 0 0 A) :
    Flight 0 0 (ship s A) := by
  simpa only [ship, add_zero] using (flight_port s).mul (h.mul (flight_port s).dag)

lemma flight_blind : Flight 0 0 (blind (I := I)) :=
  flight_view (coeff_tent ..)

omit [Fintype I] in
lemma bump_cut : Bump coarse 1 (s.cutDeriv 0 (lease 4)) :=
  Patch.bump_cutDeriv s (lease_bump ..) _

lemma flight_buoy : Flight 0 0 (buoy (I := I) s) :=
  (flight_pull s (bump_cut s)).smul (by price [])

lemma buoy_raft : Ev ((buoy (I := I) s)† ⊚ raft s = 0) := by
  filter_upwards [(bump_cut s).cubeCut] with _ hc
  have e : (fun y => s.weight (s.cutDeriv 0 (lease 4)) y * s.weight (lease 2) y) = 0 := by
    funext y
    simp only [Patch.weight, Pi.zero_apply]
    split
    · by_cases h : lease 2 (s.focus y) = 0
      · rw [h, mul_zero]
      · rw [cut_skip s h, zero_mul]
    · rw [zero_mul]
  rw [buoy, raft, MatOp.dag_smul, MatOp.smul_mul, s.dag_pull hc (lease_cut 2)]
  change _ • meter _ = _
  rw [e, map_zero, smul_zero]

lemma blind_port : Ev (blind ⊚ port (I := I) s = port s ⊚ jamb s) := by
  have ha := coeff_tent 0 coarse
  have hb := coeff_rent s 0 coarse
  filter_upwards [ha.per, ha.cd 0, hb.per, hb.cm 0] with _ hp hf hq hg
  rw [blind, view, port, jamb, meter_eq, s.scalar_pull (lease_cut 4) hp hf.continuous,
    s.pull_scalar (lease_cut 4) hq hg.continuous]
  congr 1
  funext x
  by_cases h : lease 4 x = 0
  · rw [h, zero_mul, zero_mul]
  have hx := (lease_small h).trans (rim_sixth _)
  rw [rent, wt_pt s _ (by linarith), tent_eq _ hx.le]

variable [BaseAPI]

lemma catch_drum :
    Ev ((port (I := I) s)† ⊚ drum ⊚ raft s = frameOp 0 ⊚ crop s) := by
  have ha : Ev ((port (I := I) s)† ⊚ drum =
      frameOp 0 ⊚ (port s)† - (buoy s)†) := by
    refine .of_forall ?_
    intro
    have e := congrArg (fun T => T†) (drum_port (I := I) s)
    simp only [MatOp.dag_mul, MatOp.dag_add, drum_dag, dag_frameOp] at e
    matcalc [e]
  have hb : Ev ((port (I := I) s)† ⊚ raft s = crop s) := .of_forall (port_raft _)
  matcalc [ha, hb, buoy_raft (I := I) s] using [(flight_port (I := I) s).swift,
    (flight_raft (I := I) s).swift, (flight_buoy (I := I) s).swift,
    (Flight.frame0 (I := I)).swift, (flight_drum (I := I)).swift]

end

/-! ## Clearing a cutoff

We test with an operator supported on output. To test a residual on
input we want to remove a localizing multiplier: the double commutator
with that multiplier lets us do this with a two-order gain.
-/

def kink (A B : TM I I) := A ⊚ B - B ⊚ A

section

variable [Request] [Design] [Scene] [LocalGeoAPI] [LocalSobAPI] [Fintype I]

omit [Request] [Design] [Scene] [LocalGeoAPI] [Fintype I] in
lemma blind_symm : (blind (I := I))† = blind := view_dag _

variable {a : Hy (MSym 4 I I)}

lemma twice (ha : Silk coarse 0 a) :
    Elev coarse (-2) (kink blind (kink blind (torLeft a))) := by
  classical
  let b : MSym 4 I I := scalar (fun z => tent 0 z.1)
  have hb : Silk coarse 0 b := (Silk.posOnly (coeff_tent ..)).scalar
  rw [blind, ← scalar_view]
  have h := hb.comm_lead ha (.of_forall fun z => scalar_comm ..)
  exact (h.comm_elev hb (.of_forall (scalar_comm _))).of_le (by norm_num)

lemma clear (ha : Silk coarse 0 a) (hab : Ev (blind ⊚ torLeft a = torLeft a))
    {x : Hy (FSeq 4 I)} (hx : Nimble x) (hlo : Dust (-2) x) (hi : Dust 0 (blind x)) :
    Dust 0 (torLeft a x) := by
  have f := ha.elev.flight le_rfl
  have h : Dust 0 (kink blind (kink blind (torLeft a)) x) :=
    hlo.ap (show Cost (-2) 0 _ from by simpa only [zero_add] using! twice ha 0)
  have h₁ : Dust 0 (torLeft a (blind x)) := hi.ap (f.basic (by norm_num))
  have fb := flight_blind (I := I)
  have h₂ : Dust 0 (torLeft a (blind (blind x))) :=
    (hi.ap (fb.basic (by norm_num))).ap (f.basic (by norm_num))
  refine (((h.add h₁).add h₁).sub h₂).congr ?_
  unfold kink
  matcalc [hab] using [f.swift, fb.swift, hx]

end

def tester [Period] [DecidableEq I] (P : Pen) (s : Patch) : TM I I :=
  torLeft (scalar (probe P s))

section

variable [Request] [Design] [Scene] [Span] [LocalGeoAPI] [LocalSobAPI]
variable [Fintype I] [DecidableEq I] {P : Hy Pen} (s : Hy Patch)

lemma flight_tester (hp : Policy P) :
    Flight 0 0 (tester (I := I) P s) :=
  (silk_probe hp s).scalar.elev.flight le_rfl

lemma tester_drum (hp : Policy P) :
    Flight 0 0 (kink (tester (I := I) P s) drum) :=
  ((lead_drum.comm_elev (silk_probe hp s).scalar (.of_forall (scalar_comm _))).of_le
    (by norm_num)).flight le_rfl

lemma blind_tester (hp : Policy P) : Ev (blind ⊚ tester (I := I) P s = tester P s) := by
  have h := (silk_probe hp s).scalar (I := I)
  filter_upwards [h.per, h.cd 0, screen_of (coeff_tent 0 coarse)] with _ hf hc hs
  rw [blind, tester, hs.left hf (fun p => memLp_tvol
      (hc.continuous.comp (continuous_id.prodMk continuous_const)) _)]
  congr 1
  funext z
  rcases le_total (1/8) ‖intoCube z.1‖ with hx | hx
  · simp [scalar, probe, petal_zero hx]
  · rw [tent, (lease_term 0).inner (hx.trans (eighth_lip 0).le), one_smul]

end

/-!
## The PDE form

Write A, S, F for the Hessian part, skew term and time-derivative
coefficient. Assume both placements of the derivative are small,
with localizer. Pair with a test operator Q applied to the (single)
vector on which we have these hypotheses. The resulting vanishing
form involves commutators as well as a multiple of F itself.
-/

section

variable [Request] [Design]

def rPDE (A S F : TM I I) :=
  A ⊚ drum + S + ((D : ℂ) + 1) • F
def lPDE (A S F : TM I I) :=
  drum ⊚ A + S + (D : ℂ) • F

def force (A S F Q : TM I I) :=
  kink Q A ⊚ drum + kink Q S + ((D : ℂ) + 1) • kink Q F +
    (2 * (D : ℂ) + 1) • (F ⊚ Q)

variable [Scene]

structure Passing (A S F : Hy (TM I I)) (x : Hy (FSeq 4 I)) : Prop where
  drift : Drift x
  am : Flight 0 0 A
  sm : Flight 0 0 S
  fm : Flight 0 0 F
  ad : Ev (A† = A)
  sd : Ev (S† = -S)
  fd : Ev (F† = F)
  base : Dust 0 (A x)
  right : Dust 0 (blind (rPDE A S F x))
  left : Dust 0 (blind (lPDE A S F x))

namespace Passing
open scoped RM.Charge Ultra.Auction

variable [Fintype I] [LocalSobAPI]
variable {A S F : Hy (TM I I)} {x : Hy (FSeq 4 I)}

lemma force_eq (h : Passing A S F x) {Q : Hy (TM I I)} (hq : Swift Q) :
    Ev (force A S F Q =
      Q ⊚ rPDE A S F + (lPDE A S F)† ⊚ Q - A ⊚ kink Q drum) := by
  unfold force rPDE lPDE kink
  simp only [← Complex.ofReal_natCast]
  matcalc [h.ad, h.sd, h.fd, drum_dag (I := I)]
    using [hq, h.am.swift, h.sm.swift, h.fm.swift, (flight_drum (I := I)).swift]

lemma rm (h : Passing A S F x) : Flight 1 1 (rPDE A S F) := by
  unfold rPDE
  charge [h.am, h.sm, h.fm, flight_drum (I := I)] <;> price []

lemma lm (h : Passing A S F x) : Flight 1 1 (lPDE A S F) := by
  unfold lPDE
  charge [h.am, h.sm, h.fm, flight_drum (I := I)] <;> price []

variable [Span] [LocalGeoAPI] [DecidableEq I]

omit [Fintype I] [LocalSobAPI] [Span] [LocalGeoAPI] [DecidableEq I] in
private lemma sum_three {a b c z : Hy ℂ}
    (ha : ‖a‖ ≺[coarse] 1) (hb : ‖b‖ ≺[coarse] 1) (hc : ‖c‖ ≺[coarse] 1)
    (e : Ev (z = a + b - c)) : z.re ≺[coarse] 1 := by
  have g : Ev (|z.re| ≤ ‖a‖ + ‖b‖ + ‖c‖) := by
    filter_upwards [e] with _ h
    rw [h]
    exact (Complex.abs_re_le_norm _).trans
      ((norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl))
  aprice [g, ha, hb, hc]

lemma vanishes (h : Passing A S F x) {P : Hy Pen} (hp : Policy P) (s : Hy Patch) :
    form (force A S F (tester P s)) x ≺[coarse] 1 := by
  have hu := h.drift.nimble
  have hq := flight_tester (I := I) s hp
  have hb := blind_tester (I := I) s hp
  have hg := tester_drum (I := I) s hp
  have e : Ev (
      pair x (force A S F (tester P s) x) =
      pair x (tester P s (rPDE A S F x)) +
      pair (blind (lPDE A S F x)) (tester P s x) -
      pair (A x) (kink (tester P s) drum x)) := by
    matcalc [h.force_eq hq.swift, hb, h.ad, blind_symm (I := I)]
      using [hu, hq.swift, hg.swift, h.am.swift, h.rm.swift, h.lm.swift,
        (flight_blind (I := I)).swift]
  have hr : Dust (-2) (rPDE A S F x) := by charge [h.rm, h.drift.dust] <;> norm_num
  have hx : Dust 0 (tester P s (rPDE A S F x)) :=
    clear (silk_probe hp s).scalar hb (h.rm.swift.ap hu) hr h.right
  have h₁ := hx.pair_right (h.drift.tier.mono (by norm_num))
  have h₂ := (h.left.mono (neg_zero.le)).pair (h.drift.ap hq).tier
  have h₃ := (h.base.mono (neg_zero.le)).pair (h.drift.ap hg).tier
  exact sum_three h₁ h₂ h₃ e

end Passing

/-! ## Transfer of the equations -/

variable [LocalGeoAPI] [LocalSobAPI] [RoughAPI] [Fintype I]
variable {s : Hy Patch} {z : Hy (CField I)}

section

variable (s)

omit [LocalSobAPI] [RoughAPI] [Fintype I] in
lemma repeat_rent {i j} (h : i < j) :
    Ev (∀ y, (rent s i y : ℂ) * rent s j y = rent s i y) := by
  refine .of_forall fun y => ?_
  by_cases g : rent s i y = 0
  · simp [g]
  · simp [rent_keep _ h g]

omit [LocalSobAPI] [Fintype I] in
lemma mask_rent (i) : Mask (fun y => rent s i y) :=
  (coeff_rent s i coarse).ofReal

omit [LocalSobAPI] in
lemma flight_jamb : Flight 0 0 (jamb (I := I) s) := (mask_rent s 0).flight

omit [RoughAPI] in
lemma ship_dag [Fintype J] {A : Hy (COp I J)} (ha : Swift A) :
    Ev ((ship s A)† = ship s A†) := by
  unfold ship
  matcalc using [ha, (flight_port (I := I) s).swift, (flight_port (I := J) s).swift]

omit [RoughAPI] in
lemma back : Ev ((port (I := I) s)† ⊚ raft s = crop s) := .of_forall (port_raft _)

variable {A : Hy (COp I I)}

omit [RoughAPI] in
lemma ship_raft (ha : Swift A) (hz : Nimble z) :
    Ev (ship s A (raft s z) = port s (A (crop s z))) := by
  unfold ship
  matcalc [back (I := I) s] using [ha, hz, (flight_port (I := I) s).swift,
    (flight_raft (I := I) s).swift]

lemma form_ship (ha : Swift A) (hz : Nimble z) :
    Ev (form (ship s A) (raft s z) = form A (crop s z)) := by
  have hp := (flight_port (I := I) s).swift
  have hv := (flight_raft (I := I) s).swift
  have hc := (flight_crop (I := I) s).swift
  filter_upwards [ship_raft s ha hz, hp.dag.law (hv.ap hz) (ha.ap (hc.ap hz)),
    hp.dag.mul_ap hv hz] with _ e h g
  rw [port_raft] at g
  rw [MatOp.dag_dag, ← g] at h
  rw [form, form, e, ← h]

lemma carry {x : Hy (CField I)} (hx : Nimble x) (hd : Dust 0 (jamb s x)) :
    Dust 0 (blind (port s x)) := by
  have hp := flight_port (I := I) s
  refine (hd.ap (hp.basic (by norm_num))).congr ?_
  filter_upwards [blind_port (I := I) s, flight_blind.swift.mul_ap hp.swift hx,
    hp.swift.mul_ap (flight_jamb s).swift hx] with _ e h g
  rw [← g, ← h, e]

end

variable [BaseAPI] [Fintype J] {B : Hy (Nib I J)}

omit [LocalGeoAPI] [LocalSobAPI] [RoughAPI] [BaseAPI] in
lemma cyl_ad (hb : Nib.OK B) : Ev (B.A† = B.A) := by
  filter_upwards [hb.vac_dag, hb.herm] with _ h g
  rw [Nib.A, MatOp.dag_add, h, dag_matrixOp, funext g]

lemma right_raft (hb : Nib.OK B) (hz : Nimble z) (s : Hy Patch) :
    Ev (rPDE (ship s B.A) (ship s B.skew) (ship s B.Mt) (raft s z) =
      port s (B.rightOp (crop s z))) := by
  unfold ship rPDE Nib.rightOp
  matcalc [catch_drum (I := I) s, back (I := I) s] using [
    (flight_drum (I := I)).swift, hz, (Flight.frame0 (I := I)).swift,
    (flight_port (I := I) s).swift, (flight_raft (I := I) s).swift,
    (flight_crop (I := I) s).swift, hb.A_hover.flight.swift,
    hb.skew_hover.flight.swift, hb.Mt_hover.flight.swift]

lemma left_raft (hb : Nib.OK B) (hz : Nimble z) (s : Hy Patch) :
    Ev (lPDE (ship s B.A) (ship s B.skew) (ship s B.Mt) (raft s z) =
      port s (B.leftOp (crop s z)) + buoy s (B.A (crop s z))) := by
  have e : Ev (drum (I := I) ⊚ port s = port s ⊚ frameOp 0 + buoy s) :=
    .of_forall (drum_port _)
  unfold ship lPDE Nib.leftOp
  matcalc [e, back (I := I) s] using [
    (flight_drum (I := I)).swift, hz, (Flight.frame0 (I := I)).swift,
    (flight_port (I := I) s).swift, (flight_raft (I := I) s).swift,
    (flight_buoy (I := I) s).swift, (flight_crop (I := I) s).swift,
    hb.A_hover.flight.swift, hb.skew_hover.flight.swift, hb.Mt_hover.flight.swift]

variable [Span]

omit [LocalSobAPI] in
lemma cropped (hb : Nib.OK B) (hs : Ev (Active s)) (hz : Residual B z) :
    Dust 0 (B.A (crop s z)) ∧ Dust 0 (jamb s (B.rightOp (crop s z))) ∧
    Dust 0 (jamb s (B.leftOp (crop s z))) := by
  have h := hz.localize hb (mask_rent s 2) (mask_rent s 1) (mask_rent s 0)
    (hs.mono fun h => h.inside 2) (repeat_rent s (by decide)) (repeat_rent s (by decide))
  simpa only [Nib.right_eq, Nib.left_eq] using! h

lemma passing (hb : Nib.OK B) (hs : Ev (Active s)) (hz : Residual B z) :
    Passing (ship s B.A) (ship s B.skew) (ship s B.Mt) (raft s z) := by
  have ha := hb.A_hover.flight
  have hk := hb.skew_hover.flight
  have hf := hb.Mt_hover.flight
  have gd : Drift z := ⟨hz.nimble, hz.tier, hz.dust⟩
  have hc := (flight_crop s).swift.ap hz.nimble
  obtain ⟨hd, hr, hl⟩ := cropped hb hs hz
  refine ⟨gd.ap (flight_raft s), flight_ship s ha, flight_ship s hk, flight_ship s hf,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ship_dag s ha.swift, cyl_ad hb] with _ e h; rw [e, h]
  · filter_upwards [ship_dag s hk.swift] with _ e
    have h : B.skew† = -B.skew := by simp [Nib.skew, MatOp.dag_sub, MatOp.dag_dag]
    rw [e, h, ship, ship, MatOp.neg_mul, MatOp.mul_neg]
  · filter_upwards [ship_dag s hf.swift, hb.Mt_dag] with _ e h; rw [e, h]
  · exact (hd.ap ((flight_port s).basic (by norm_num))).congr
      (MC.rev (ship_raft s ha.swift hz.nimble))
  · refine (carry s (hb.right_hover.flight.swift.ap hc) hr).congr ?_
    filter_upwards [right_raft hb hz.nimble s] with _ h; rw [h]
  · have g := carry s (hb.left_hover.flight.swift.ap hc) hl
    have u := hd.ap ((flight_buoy s).basic (by norm_num))
    refine (g.add (u.ap (flight_blind.basic (by norm_num)))).congr ?_
    filter_upwards [left_raft hb hz.nimble s] with _ h; rw [h, map_add]

/-! ## Conclusion -/

variable [DecidableEq I] [SymbolAPI] [SymbolAlg]
variable [Sparse] [Pace] [GoodSpan] [Timing] {P : Hy Pen}

lemma to_port (hb : Nib.OK B) (hp : Policy P)
    (hz : Residual B z) (h : ¬ Moot (gate target z)) :
    ∃ s : Hy Patch, Ev (Active s) ∧ ∃ x : Hy (FSeq 4 I),
      Drift x ∧ Ev (Lives x (fun y => ‖y‖ ≤ rim 2)) ∧ Dust 0 (ship s B.A x) ∧
      Lit (-form (force (ship s B.A) (ship s B.skew) (ship s B.Mt) (tester P s)
        - ship s (owe B P s)) x) := by
  obtain ⟨s, hs, hfee⟩ := select hb hp hz h
  have hpde := passing hb hs hz
  refine ⟨s, hs, raft s z, hpde.drift, hz.nimble.fits.mono (lives_raft s), hpde.base, ?_⟩
  simp only [form_sub]
  have e := form_ship s (Flight.smooth (principal_owe hb hp s).smooth le_rfl).swift hz.nimble
  constructor <;> price [hpde.vanishes hp s, e, hfee.1, hfee.2]

end

/-!
# Unpacking smooth cargo

Now we look ahead to expanding `force` itself. For the *smooth* parts,
we have ordinary principal symbol calculus after transfer.
-/

/-- Position component of the `wind` due to the commutator. -/
def stepX (q : PS 4 → ℝ) (i : Fin 4) (z : PS 4) := -tick z.2 * pξ i q z

def stepP (q : PS 4 → ℝ) (i : Fin 4) (z : PS 4) := tick z.2 * px i q z

variable {b : Budget}

protected lemma Silk.stepX {q : Hy (PS 4 → ℝ)} (h : Silk b 0 q) (i) :
    Silk b 0 (stepX q i) := by
  have t : Silk b 1 (fun z => -tick z.2) := by
    simpa using silk_tick.const_smul (-1 : ℝ)
  simpa only [zero_sub, add_neg_cancel] using! t.mul (h.pξ i)

protected lemma Silk.stepP {q : Hy (PS 4 → ℝ)} (h : Silk b 0 q) (i) :
    Silk b 1 (stepP q i) := by
  simpa only [add_zero] using! silk_tick.mul (h.px i)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def kick (q : PS 4 → ℝ) (a : PS 4 → E) (z : PS 4) :=
  (∑ i, stepX q i z • px i a z) + ∑ i, stepP q i z • pξ i a z

lemma kick_eq (q : PS 4 → ℝ) (a : PS 4 → E) (z) :
    kick q a z = fderiv ℝ a z ((fun i => stepX q i z), (fun i => stepP q i z)) := by
  simp only [kick, px, pξ, ← map_smul, ← map_sum, ← map_add]
  congr 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

protected lemma Silk.kick {q : Hy (PS 4 → ℝ)} {a : Hy (PS 4 → E)}
    (hq : Silk b 0 q) (ha : Silk b 0 a) : Silk b 0 (kick q a) :=
  Silk.add
    (Silk.sum fun i _ => by simpa only [add_zero] using (hq.stepX i).smul (ha.px i))
    (Silk.sum fun i _ => by
      simpa only [zero_sub, add_neg_cancel] using (hq.stepP i).smul (ha.pξ i))

end

/-- Scalar quantization on a given component type. -/
def quill [DecidableEq I] (q : PS 4 → ℝ) : TM I I := torLeft (scalar q)

/-- Rectangular commutator. -/
def shear [DecidableEq I] [DecidableEq J] (q : PS 4 → ℝ) (T : TM I J) :=
  quill q ⊚ T - T ⊚ quill q

variable [Fintype I] [Fintype J]

section

omit [Fintype I] [Fintype J] in
private lemma time_factor (r t : ℝ) (x : Matrix J I ℂ) :
    (-Complex.I * t) • -Complex.I • r • x = (-t * r) • x := by
  have e : -Complex.I * t * -Complex.I = (-t : ℝ) := by
    push_cast
    linear_combination (t : ℂ) * Complex.I_mul_I
  rw [smul_smul, e, Complex.coe_smul, smul_smul]

lemma deriv_scalar [DecidableEq I]
    {q : PS 4 → ℝ} {z} (h : DifferentiableAt ℝ q z) (v) :
    fderiv ℝ (scalar (I := I) q) z v = fderiv ℝ q z v • 1 := by
  simpa using! DFunLike.congr_fun
    (h.hasFDerivAt.smul_const (1 : Matrix I I ℂ)).fderiv v

lemma drum_first [DecidableEq J]
    {q : PS 4 → ℝ} {z} (h : DifferentiableAt ℝ q z) (a : MSym 4 I J) :
    (-Complex.I * tick z.2) • first (scalar q) a z =
      ∑ i, stepX q i z • px i a z := by
  simp only [first, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum,
    pξ, deriv_scalar h, Matrix.smul_mul, Matrix.one_mul, time_factor, stepX]

variable [DecidableEq I] [DecidableEq J]

lemma drum_kick {q : PS 4 → ℝ} (h : Differentiable ℝ q) (a : MSym 4 I J) :
    torLeft (first (scalar q) a - first a (scalar q)) ⊚ drum = torLeft (kick q a) := by
  rw [left_drum]
  congr 1
  funext z
  rw [Pi.sub_apply, smul_sub, drum_first (h z), kick, sub_eq_add_neg]
  simp only [first, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum,
    px, deriv_scalar (h z), Matrix.mul_smul, Matrix.mul_one, time_factor, stepP]
  simp only [neg_mul, neg_smul, Finset.sum_neg_distrib, neg_neg]

lemma rectangular (q : PS 4 → ℝ) (a : MSym 4 I J) (z) :
    scalar q z * a z = a z * scalar q z := by
  simp [scalar]

variable [LocalSobAPI] {q : Hy (PS 4 → ℝ)} {a : Hy (MSym 4 I J)} {m : ℝ}

lemma shear_err (hq : Silk b 0 q) (ha : Silk b m a) :
    Elev b (m-2) (shear q (torLeft a) -
      torLeft (first (scalar q) a - first a (scalar q))) := by
  have h := hq.scalar.prod_err ha
  have g := ha.prod_err hq.scalar
  rw [zero_add] at h
  rw [add_zero] at g
  refine (h.sub g).congr (.of_forall ?_)
  intro
  unfold prodErr shear quill
  rw [left_sub, funext (rectangular q a)]
  abel

protected lemma Silk.shear (hq : Silk b 0 q) (ha : Silk b m a) :
    Elev b (m-1) (shear q (torLeft a)) := by
  have h := hq.scalar.first ha
  have g := ha.first hq.scalar
  rw [zero_add] at h
  rw [add_zero] at g
  exact (((shear_err hq ha).of_le (by linarith)).add (h.sub g).elev).congr
    (.of_forall (sub_add_cancel ..))

lemma silk_impulse (hq : Silk b 0 q) (ha : Silk b m a) :
    Elev b (m-1) (shear q (torLeft a) ⊚ drum - torLeft (kick q a)) := by
  refine (((shear_err hq ha).mul lead_drum.elev).of_le (by linarith)).congr ?_
  filter_upwards [hq.cd 1] with _ h
  rw [MatOp.sub_mul, drum_kick (h.differentiable (by simp))]

end

/-! ## Ship symbols -/

section

variable [Period]

/-- Full symbol of transfer. -/
def flag (s : Patch) (T : COp I J) :=
  s.pullSym (lease 4) (lease 4) T

end

/-- Principal symbol, more suitable for calculation. -/
def bill (s : Patch) (a : FSym I J) :=
  s.toTor (lease 4 * lease 4) (cutLow a)

section

variable [HPeriod] [LocalGeoAPI] [BealsAPI]
variable {T : Hy (COp I J)} {a : Hy (FSym I J)} {q : Hy (PS 4 → ℝ)}
variable (s : Hy Patch)

lemma fly_flag (h : Smooth b 1 0 T) : Ev (ship s T = torLeft (flag s T)) :=
  h.pull_eq (lease_bump ..) (lease_bump ..) s

lemma silk_flag (h : Smooth b 1 0 T) : Silk b 0 (flag s T) :=
  .of_iso (h.pullSym (lease_bump ..) (lease_bump ..) s) le_rfl

lemma ship_shear [DecidableEq I] [DecidableEq J] [LocalSobAPI]
    (hq : Silk b 0 q) (h : Smooth b 1 0 T) :
    Elev b (-1) (shear q (ship s T)) := by
  refine ((hq.shear (silk_flag s h)).of_le (by norm_num)).congr ?_
  filter_upwards [fly_flag s h] with _ e; rw [e]

variable [SymbolAPI]

omit [BealsAPI] in
lemma bill_gap (h : Principal b 1 0 T a) : Silk b (-1) (flag s T - bill s a) := by
  have g := h.pull (lease_bump 4 _) (lease_bump 4 _) s
  rw [zero_sub] at g
  exact .of_iso g (by norm_num)

lemma silk_bill (h : Principal b 1 0 T a) : Silk b 0 (bill s a) := by
  refine ((silk_flag s h.smooth).sub ((bill_gap s h).of_le (by norm_num))).congr ?_
  exact .of_forall (funext fun _ => (sub_sub_cancel ..).symm)

lemma ship_gap (h : Principal b 1 0 T a) :
    Elev b (-1) (ship s T - torLeft (bill s a)) := by
  refine (bill_gap s h).elev.congr ?_
  filter_upwards [fly_flag s h.smooth] with _ e; rw [e, left_sub]

lemma ship_impulse [DecidableEq I] [DecidableEq J] [LocalSobAPI]
    (hq : Silk b 0 q) (h : Principal b 1 0 T a) :
    Elev b (-1) (shear q (ship s T) ⊚ drum - torLeft (kick q (bill s a))) := by
  have hl := silk_impulse hq (silk_bill s h)
  rw [zero_sub] at hl
  have hg := hq.shear (bill_gap s h)
  refine (hl.add ((hg.mul lead_drum.elev).of_le (by norm_num))).congr ?_
  filter_upwards [fly_flag s h.smooth] with _ e
  rw [e, left_sub]
  unfold shear
  matcalc

end

section

omit [Fintype I] [Fintype J]

lemma tick_freq (s : Patch) (x p : V 4) : (s.freq x *ᵥ p) 0 = -tick p := by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succ]
  simp only [Patch.freq, Patch.block, Matrix.of_apply, vecT_zero, vecT_succ, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, tick]
  ring

/-- The only frequencies that will matter. -/
def High (p : V 4) := 4 < |tick p|

lemma High.ne {p} (hp : High p) : tick p ≠ 0 :=
  abs_pos.mp ((by norm_num : (0 : ℝ) < 4).trans hp)

lemma high_open : IsOpen {p | High p} :=
  isOpen_lt continuous_const (by unfold tick; fun_prop)

lemma High.norm {p} (hp : High p) (s : Patch) (x) :
    1 < ‖s.freq x *ᵥ p‖ := by
  apply lt_of_lt_of_le _ (norm_le_pi_norm _ 0)
  rw [tick_freq, norm_neg, Real.norm_eq_abs]
  exact (by norm_num : (1 : ℝ) < 4).trans hp

lemma High.freqCap {p} (hp : High p) (s : Patch) (x) :
    freqCap (s.freq x *ᵥ p) = 1 := by
  rw [RM.freqCap]
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le]
  unfold dotProduct
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ 0))
  rw [tick_freq, neg_mul_neg, ← sq, ← sq_abs]
  exact (by norm_num : (1 : ℝ) + 8 ≤ 4^2).trans
    (pow_le_pow_left₀ (by norm_num) hp.le 2)

lemma bill_near [LocalGeoAPI] (s : Patch) (a : FSym I J) {z : PS 4}
    (hx : ‖z.1‖ ≤ rim 2) (hp : High z.2) : bill s a =ᶠ[𝓝 z] s.inChart a := by
  have hr := hx.trans_lt (rim_lip (show 2 < 4 by decide))
  filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hr),
    continuous_snd.continuousAt.eventually (high_open.mem_nhds hp)] with y hy hg
  change ‖y.1‖ < lip 4 at hy
  change High y.2 at hg
  have hy' := hy.trans ((lip_rim 4).trans (rim_sixth 4))
  simp only [bill, Patch.toTor, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
  rw [intoCube_eq (by linarith), (lease_term 4).inner hy.le, one_mul, one_smul]
  simp only [Patch.inChart, cutLow, hg.freqCap, one_smul]

end

/-! ## Commutator algebra and locality -/

section
omit [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

lemma shear_add (q : PS 4 → ℝ) (A B : TM I J) :
    shear q (A + B) = shear q A + shear q B := by
  unfold shear; matcalc
lemma shear_sub (q : PS 4 → ℝ) (A B : TM I J) :
    shear q (A - B) = shear q A - shear q B := by
  unfold shear; matcalc

end

section
variable [Request] [Design] [Scene] {K : Type} [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable {A : Hy (TM J K)} {B : Hy (TM I J)} {q : Hy (PS 4 → ℝ)}

lemma flight_quill (hq : Silk coarse 0 q) : Flight 0 0 (quill (I := I) q) :=
  hq.scalar.elev.flight le_rfl

lemma shear_prod (hq : Silk coarse 0 q) (ha : Swift A) (hb : Swift B) :
    Ev (shear q (A ⊚ B) = shear q A ⊚ B + A ⊚ shear q B) := by
  unfold shear
  matcalc using [ha, hb, (flight_quill (I := I) hq).swift,
    (flight_quill (I := J) hq).swift, (flight_quill (I := K) hq).swift]

lemma shear_level (hq : Silk coarse 0 q) (ha : Flight 0 0 A) (hb : Flight 0 0 B)
    (ha' : Flight (-1) 0 (shear q A)) (hb' : Flight (-1) 0 (shear q B)) :
    Flight (-1) 0 (shear q (A ⊚ B)) := by
  refine Flight.congr ?_ (MC.rev (shear_prod hq ha.swift hb.swift))
  exact .add (by simpa only [add_zero] using ha'.mul hb)
    (by simpa only [zero_add] using ha.mul hb')

end

variable [Request] [Design] [Scene]

namespace Local
section

omit [Fintype I] [Fintype J]
variable {A B : Hy (TM I I)}

lemma congr (h : Local A) (e : Ev (A = B)) : Local B :=
  ⟨h.flight.congr e, fun hf => (h.comm hf).congr (by filter_upwards [e] with _ g; rw [g])⟩

lemma zero : Local (I := I) (J := I) 0 :=
  ⟨.zero, fun _ => Flight.zero.congr (by matcalc)⟩

lemma add (ha : Local A) (hb : Local B) : Local (A + B) :=
  ⟨ha.flight.add hb.flight, fun hf => ((ha.comm hf).add (hb.comm hf)).congr (by matcalc)⟩

lemma smul (ha : Local A) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Local (c • A) :=
  ⟨ha.flight.smul hc, fun hf => ((ha.comm hf).smul hc).congr (by matcalc)⟩

lemma sum {ι : Type} {l : Finset ι} {a : Hy (ι → TM I I)}
    (h : ∀ i ∈ l, Local (a i)) : Local (∑ i ∈ l, a i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end

lemma mul {A B : Hy (TM I I)} (ha : Local A) (hb : Local B) : Local (A ⊚ B) := by
  refine ⟨by simpa only [add_zero] using ha.flight.mul hb.flight, ?_⟩
  intro f hf
  have h := ha.flight.mul (hb.comm hf)
  have g := (ha.comm hf).mul hb.flight
  rw [zero_add, zero_add] at h
  rw [add_zero, add_zero] at g
  refine (h.add g).congr ?_
  matcalc using [ha.flight.swift, hb.flight.swift, (flight_view (I := I) hf).swift]

end Local

variable [LocalSobAPI]

lemma local_left {a : Hy (MSym 4 I I)} (ha : Silk coarse 0 a) : Local (torLeft a) := by
  classical
  refine ⟨ha.elev.flight le_rfl, ?_⟩
  intro f hf
  simp only [← scalar_view]
  exact ((ha.comm_lead (Silk.posOnly hf).scalar
    (.of_forall fun z => (scalar_comm ..).symm)).elev.of_le (by norm_num)).flight (by norm_num)

variable [LocalGeoAPI]

def bridge (X : TM I I) := crossing X ⊚ drum

omit [Request] [Design] [Scene] in
lemma Lead.bridge {X : Hy (TM I I)} {m} (h : Lead b m X) : Elev b m (bridge X) :=
  (h.cross.mul lead_drum.elev).of_le (by linarith)

lemma local_bridge {a : Hy (MSym 4 I I)} (ha : Silk coarse 0 a) :
    Local (bridge (torLeft a)) := by
  classical
  refine ⟨ha.lead.bridge.flight le_rfl, ?_⟩
  intro f hf
  have hx := (Silk.posOnly hf).scalar (I := I)
  have u := (ha.comm_lead hx (.of_forall fun z => (scalar_comm ..).symm)).bridge
  have v := ha.lead.cross.mul (lead_drum.comm_elev hx (.of_forall (scalar_comm _)))
  simp only [scalar_view] at u v
  norm_num at u v
  refine ((u.sub v).congr ?_).flight (by norm_num)
  have es : Ev (shutter (I := I) ⊚ view f = view f ⊚ shutter) :=
    (screen_of hf).mono fun h => curtain_half.toScreen.comm h
  have eb : Ev (view (I := I) (bar 3) ⊚ view f = view f ⊚ view (bar 3)) :=
    (screen_of hf).mono fun h => (screen_bar _).comm h
  unfold bridge crossing spill
  matcalc [es, eb] using [ha.ready, (elev_view (I := I) hf).ready, ready_shutter (I := I),
    curtain_bar.ready (I := I), (lead_drum (I := I) (b := coarse)).elev.ready]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail
