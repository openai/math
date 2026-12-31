module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge.Coefficients
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIBuildK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# The pump perturbation of the raw Hessian

Split cost, covariance, and the order-transmission decomposition.
Part of ADS xlocal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open scoped Ultra.Grow
open CEFE Ultra

section
variable [Request] [Design] [Scene] [RoughAPI]

section

/-! ## Uniform bounds on split coefficients -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Request] [Design] [Scene] [RoughAPI] in
lemma cylI : Cm S3 ∞ (fun q => ESU.I₀ (0, q)) :=
  I₀_cm.comp (cd_const.prodMk (sph.reg _ _).id)

lemma smooth_post [CompleteSpace E] {F : Tcr × Phase → E} (h : ContDiff ℝ ∞ F)
    {f : Hy (ESU → Phase)} (hf : Coeff .base kitSize f) :
    Coeff .base 1 (fun p => F (ESU.I₀ p, f p)) ∧
    Coeff .base kitSize (fun p => F (ESU.I₀ p, f p) - F (ESU.I₀ p, 0)) := by
  let x : Hy (ESU → Tcr × Phase) := fun p => (ESU.I₀ p, (kitSize⁻¹ • f) p)
  have hx : Coeff .base 1 x := (Coeff.of_spatial cylI).prodMk hf.normalize
  let g : Hy (Tcr × Phase → Tcr × Phase) := fun z => (z.1, kitSize • z.2)
  let k (z : Tcr × Phase) := (z.1, (0 : Phase))
  have jets (p : Hy ESU) :
      AllJetAt .base 1 (fun z => F (g z)) (x p) ∧
      AllJetAt .base kitSize (fun z => F (g z) - F (k z)) (x p) := by
    have hj := AllJetAt.id (hx.val p)
    have hc : AllJetAt .base kitSize (fun _ => kitSize) (x p) := .const (by ugrow [])
    have hr : AllJetAt .base kitSize (fun z => kitSize • z.2) (x p) := by
      simpa only [mul_one] using hc.smul hj.snd
    have hg : AllJetAt .base 1 g (x p) := hj.fst.prodMk (hr.mono (by ugrow [kitSize_small]))
    have hk : AllJetAt .base 1 k (x p) := hj.fst.prodMk .zero
    have hd : AllJetAt .base kitSize (fun z => g z - k z) (x p) := by
      simp only [g, k, Prod.mk_sub_mk, sub_self, sub_zero]
      exact AllJetAt.zero.prodMk hr
    obtain ⟨q, hq⟩ := exists_near_of_compactSpace p.2
    have hi := hq.map_nhds cylI.continuous.continuousAt
    have ng : Ultra.Near (𝓝 (ESU.I₀ (0,q), 0)) (g (x p)) :=
      hi.prodMk (by rw [near_nhds_iff]; simp only [dist_zero_right]; ugrow [kitSize_small, hr.val])
    exact ⟨hg.comp_left (.of_near h.contDiffAt ng),
      hd.comp_sub_of_near hg hk h.contDiffAt ng (hi.prodMk (.const _))⟩
  have eq : Ev (∀ p, g (x p) = (ESU.I₀ p, f p)) :=
    hf.recover.mono fun he p => Prod.ext rfl (congrFun he p)
  exact ⟨(hx.postcomp (fun p => (jets p).1)).congr
    (eq.mono fun he => funext fun p => by rw [he]), (hx.postcomp (fun p => (jets p).2)).congr
    (eq.mono fun he => funext fun p => by rw [he])⟩

end

variable [BaseAPI] [SeamAPI]

lemma twoSided {A : Hy ℝ} {f : Hy (ESU → ℂ)} (g : Hy (Bool → ESU → ℂ))
    (hc : ∀ s, Coeff .base A (g s))
    (he : Ev (∀ s p, onSide s p → f p = g s p)) : TwoSided A f := by
  have split : Ev (f = fun p => if 0 ≤ ESU.z p then g true p else g false p) :=
    he.mono fun h => funext fun p => by
      split
      · exact h true p (by assumption)
      · exact h false p (lt_of_not_ge (by assumption))
  constructor
  · filter_upwards [split, (hc true).per, (hc false).per] with i h hp hn
    rw [h]
    intro p
    dsimp only
    rw [hp p, hn p]
    rfl
  · filter_upwards [split, (hc true).cont, (hc false).cont] with i h hp hn
    rw [h]
    exact memLp_if hp hn _
  · intro p
    obtain ⟨s, hs⟩ : ∃ s, Ev (onSide s p) :=
      (ev_or.mp (.of_forall (le_or_gt 0 (ESU.z p)))).elim (fun h => ⟨true, h⟩) (fun h => ⟨false,h⟩)
    have eq : Ev (‖f p‖ = ‖g s p‖) := by filter_upwards [he, hs] with i h hi using congrArg _ (h s p hi)
    ugrow [eq, (hc s).val p]
  · exact fun s => ⟨_, hc s, he.mono fun h => h s⟩
  · intro I _
    apply (Sewn.scalar_match (k := 0) hc ((hc true).sub (hc false))
      (.of_forall fun p => by rw [pow_zero, one_smul])).rough.congr
    exact split.mono fun h => by rw [h]

end

section

variable [StagePt]

def wing (s : Bool) (p : ESU) := if s then pump p else -(pullPhase .wall pump p)
def stamp (s : Bool) : ℝ := if s then 1 else -1

lemma wing_neg (p) : (wing false p).a = otherConn pump p := by
  change -((-1 : ℝ) • otherConn pump p) = _
  rw [neg_one_smul, neg_neg]

lemma wing_solder (s p) : (wing s p).solder = splitSolder s p := by
  cases s
  · exact congrArg (fun a => legsMat (legs (ESU.A₀ + a))) (wing_neg p)
  · rfl

lemma wing_eq (s p) (h : onSide s p) :
    wing s p = sideSign p • doublePhase pump p ∧ sideSign p = stamp s := by
  unfold sideSign doublePhase Reflection.doubled
  cases s
  · rw [ite_eq_right (not_le_of_gt h), ite_eq_right (not_le_of_gt h), neg_one_smul]
    exact ⟨rfl,rfl⟩
  · change 0 ≤ ESU.z p at h
    rw [ite_eq_left h, ite_eq_left h, one_smul]
    exact ⟨rfl,rfl⟩

lemma split_eq (s p) (h : onSide s p) : splitBase s p = baseMatrix p := by
  rw [baseMatrix, ← (wing_eq s p h).1]
  rfl

end

section
variable [Request] [Design] [Scene] [Stage] [StageOK] [StageSmall]

lemma wing_coeff [ReflectionAPI] [SeamAPI] [RoughAPI] (s : Bool) :
    Coeff .base kitSize (wing s) := by
  have hp : Coeff .base kitSize pump := by
    constructor
    · exact StageOK.background.mono (·.per)
    · exact fun _ => StageOK.background.mono (fun h => h.smooth.of_le (by exact_mod_cast le_top))
    · intro l p
      ugrow [(StageSmall.small l).mono (fun h => h p)]
  cases s
  · let h := ReflectionAPI.viaPhase_unit .wall
    have hc : Coeff .base kitSize (fun p => Pack.phase (pump (ESU.mirror p))) :=
      hp.mirror.map Pack.phase.toLinearMap.toContinuousLinearMap
    change Coeff .base kitSize (fun p => -viaPhase .wall p.2 (pump (ESU.mirror p)))
    refine Coeff.neg ?_
    have cost := Coeff.sum (s := Finset.univ) (fun i _ =>
      (hc.apply i).smul (Coeff.of_spatial (h.smooth (Pack.vector Pack.phase i))))
    simp only [mul_one] at cost
    refine cost.congr (.of_forall (funext fun p => ?_))
    let l := (h.lin p.2).mk' _
    change _ = l _
    conv_rhs => rw [← Pack.sum_vector Pack.phase (pump (ESU.mirror p)), map_sum]
    exact Finset.sum_congr rfl fun _ _ => (map_smul l _ _).symm
  · exact hp

variable [ReflectionAPI] [SeamAPI] [RoughAPI] [RawKit] [RawBasic]

lemma split_coeff (s : Bool) : Coeff .base kitSize (splitBase s) :=
  (smooth_post RawBasic.baseCell_smooth (wing_coeff s)).2.congr
    (.of_forall (funext fun p => by
      change splitBase s p - baseCell 0 p = _
      rw [RawBasic.baseCell_zero, sub_zero]))

public theorem cookRawCost [PairingAPI] [BaseAPI] [Pencil.API] : RawCost where
  splitBase_coeff := split_coeff
  splitBase_eq := .of_forall split_eq
  base i j := twoSided _ (fun s => (split_coeff s).entry i j) (.of_forall fun s p h => by rw [split_eq s p h])
  tri a i j := by
    let F (x : Tcr × Phase) := AtI.triCell x.1 x.2.solder a i j
    have h : ContDiff ℝ ∞ F := by
      have hf : ContDiff ℝ ∞ (fun x : Tcr × Phase => (x.1,x.2.solder)) :=
        contDiff_fst.prodMk (PairingAPI.solder_smooth.comp contDiff_snd)
      simpa only [Function.comp_def] using
        (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp Pencil.API.triCell_smooth a) i) j).comp
          hf
    refine twoSided (fun s p => stamp s * F (ESU.I₀ p, wing s p)) (fun s => ?_)
      (.of_forall fun s p h => ?_)
    · simpa only [mul_one] using (Coeff.const_std (stamp s : ℂ)).mul (smooth_post h (wing_coeff s)).1
    · rw [RawBasic.triCoeff_eq, (wing_eq s p h).2, ← splitSolder_eq h, ← wing_solder]; rfl
  quart a b i j := by
    let F (x : Tcr × Phase) := AtI.quartCell x.1 a b i j
    have h : ContDiff ℝ ∞ F := by
      have hf : ContDiff ℝ ∞ (fun x : Tcr × Phase => x.1) := contDiff_fst
      simpa only [Function.comp_def] using (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
        (contDiff_pi.mp Pencil.API.quartCell_smooth a) b) i) j).comp hf
    exact twoSided _ (fun s => (smooth_post h (wing_coeff s)).1)
      (.of_forall fun _ p _ => RawBasic.quartCoeff_eq p a b i j)

end

/-! ## Symmetry -/

open Micro MeasureTheory

section
variable [Period] [StagePt] [RawKit]

variable [BaseAPI] [RawBasic] [CoeffLiving] [MirrorOK]

lemma symmetries (hp : Background pump) (h : MMaps 1 1 projectPhase) :
    kAdd† = kAdd ∧ cbarMat kAdd = kAdd ∧
      ∀ r, kAdd ⊚ reflectState r = reflectState r ⊚ kAdd := by
  have hm := CoeffLiving.base_memLp hp
  have m := mmaps_matrixOp hm
  have d : MMaps 1 1 (projectPhase†) := by simpa using h.dag
  unfold kAdd
  refine ⟨?_, ?_, fun r => ?_⟩
  · have e : (fun p => (baseMatrix p)ᴴ) = baseMatrix :=
      funext fun _ => RawBasic.baseCell_adj ..
    rw [MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_dag, dag_matrixOp, e, d.mul_assoc m h]
  · rw [cbarMat_plain, barMat_mul (.of_mmaps d (m.mul h)), barMat_mul (.of_mmaps m h),
      barMat_matrixOp, ← cbarMat_plain, ← cbarMat_plain, ← dag_cbarMat, RawBasic.phase_bar]
    congr 3
    exact funext fun _ => Matrix.ext fun _ _ => RawBasic.baseCell_real ..
  · have mid : matrixOp baseMatrix ⊚ reflectPhase r = reflectPhase r ⊚ matrixOp baseMatrix := by
      apply MatOp.ext_col
      intro i
      have per := CoeffLiving.base_per hp
      have l := (MirrorOK.phase.rep r (CRep.wave i)).mat per hm
      have k := MirrorOK.phase.rep r ((CRep.wave i).mat per hm)
      rw [MatOp.mul_col, MatOp.mul_col, ← MatOp.ap_unit, ← MatOp.ap_unit, ← l.coeff_eq, ← k.coeff_eq]
      have hz : ∀ᵐ p ∂cylVol, ESU.z p ≠ 0 :=
        (ae_mono cylVol_le) (show ∀ᵐ p ∂volESU, ESU.z p ≠ 0 by simpa [ae_iff] using SlabLaw.vol_wall)
      exact coeff_congr (hz.mono fun p hn => by
        dsimp only
        rw [mulVec_mulVec, mulVec_mulVec, CoeffLiving.base_reflect hp r hn])
    have comm := RawBasic.phase_reflect r
    have top := congrArg MatOp.dag comm
    rw [MatOp.dag_mul, MatOp.dag_mul, MirrorOK.phase.dag, MirrorOK.state.dag] at top
    have s := (MirrorOK.state.mbd r).maps
    have p := (MirrorOK.phase.mbd r).maps
    rw [d.mul_assoc (m.mul h) s, m.mul_assoc h s, comm, ← m.mul_assoc p h,
      mid, p.mul_assoc m h, ← d.mul_assoc p (m.mul h), ← top, s.mul_assoc d (m.mul h)]

end

abbrev Tail := Ix.b ⊕ Ix.c ⊕ Ix.F

set_option backward.isDefEq.respectTransparency.types false in
lemma tail_mass [StagePt] [PairingAPI] (s p) (i j : Tail) :
    splitBase s p (.inr i) (.inr j) =
    (Pencil.mass p.2 (splitSolder s p) - Pencil.mass p.2 1) (.inr i) (.inr j) := by
  change baseCell (wing s p) p _ _ = _
  rw [base_apply, hess_tail _ _ (tail_a i) (tail_a j), wing_solder, Matrix.sub_apply,
    mass_apply p, mass_apply p, mul_sub, Complex.ofReal_sub]

section

variable [Request] [Design] [Scene] [RawKit]

lemma principal [Stage] [RawCost] [SymbolAPI] [KitSym] [Primitive]
    [KitPencil] [Pencil.API] [PairingAPI] [ExtractionGloss] (s : Bool) :
    Principal .base kitSize 0 (kAddSide s) (subSym symK s) := by
  have h := ExtractionGloss.phase
  have c := h.dag.mul (((RawCost.splitBase_coeff s).principal_matrixOp).mul h)
  simp only [one_mul, mul_one, zero_add] at c
  refine c.congr (.of_forall rfl) (.of_forall fun p ζ _ => ?_)
  simp only [subSym, splitSym, emptySym, Pi.sub_apply, KitPencil.phase0, KitPencil.k]
  rw [Pencil.API.K_sub, ← Matrix.mul_assoc]
  exact sand _ (tail_mass s p)

variable [RoughAPI] [ExtractionCost]

lemma maps_phase : Ev (MMaps 1 1 projectPhase) := by
  have h := ExtractionCost.phase.shift.bound 0
  simp only [zero_add, Lane.wt_zero] at h
  exact h.maps

lemma deep [Stage] [StageOK] [CoeffLiving] [RawCost] [GalaxyAPI] [SeamAPI] :
    Deep kAdd := by
  have db : Deep (matrixOp baseMatrix) := deep_matrixOp
    (StageOK.background.mono fun h => (CoeffLiving.base_memLp h).mono_exponent le_top)
  have rc := RawCost.splitBase_coeff
  have rb₀ : Rough .base kitSize 0 .T .T (matrixOp baseMatrix) := by
    apply (Sewn.matrix_match (k := 0) rc ((rc true).sub (rc false))
      (.of_forall fun p => by rw [pow_zero, one_smul])).rough.congr
    refine Ev.of_forall (congrArg _ (funext fun p => ?_))
    split
    · exact split_eq true p (by assumption)
    · exact split_eq false p (lt_of_not_ge (by assumption))
  have rb : Rough coarse 1 0 .T .T (matrixOp baseMatrix) :=
    (rb₀.mono (by ugrow [kitSize_small])).mono_budget (Budget.base_le _)
  have r := ExtractionCost.phase.mono_budget (Budget.base_le coarse)
  have d := ExtractionCost.phase_deep
  have m := rb.mul r
  simp only [one_mul] at m
  exact (d.dag₀ maps_phase).mul (db.mul d rb r) r.dag m

end

/-! ## Fresco

Split the matrix into four blocks; each connection slot pays
for one missing order of transmission. The other-other block sees
only the solder, hence pays both orders by wall matching.
-/

abbrev BlockMat := Matrix Ix.Phase Ix.Phase ℂ

def block (u v : Bool) (m : BlockMat) : BlockMat :=
  Matrix.of fun i j => if u = i.isLeft ∧ v = j.isLeft then m i j else 0

/-- Read all components if u=false, only connections if u=true. -/
def veil (u : Bool) (i : CIdx × Ix.Phase) : ℂ :=
  if u = true ∧ i.2.isLeft = false then 0 else 1

section
variable [Period]

lemma masked (f : ESU → BlockMat) (u v : Bool) (q p)
    (h : ¬(u = q.2.isLeft ∧ v = p.2.isLeft)) :
    (matrixOp (fun x => block u v (f x))).get q p = 0 := by
  rw [matrixOp, Modes.mop_get]
  simp only [block, of_apply, ite_eq_right h, zero_mul]
  exact congrFun (map_zero _) _

lemma veil_left (f : ESU → BlockMat) (u v : Bool) :
    let m := matrixOp (fun x => block u v (f x))
    (MatOp.diag (veil u))† ⊚ m = m := by
  dsimp only
  refine MatOp.ext fun q p => ?_
  rw [MatOp.dag_diag, MatOp.diag_mul_get]
  by_cases h : u = q.2.isLeft ∧ v = p.2.isLeft
  · have e : veil u q = 1 := by unfold veil; rw [ite_eq_right]; simp [h.1]
    simp [e]
  · rw [masked f u v q p h, mul_zero]

lemma veil_right (f : ESU → BlockMat) (u v : Bool) :
    let m := matrixOp (fun x => block u v (f x))
    m ⊚ MatOp.diag (veil v) = m := by
  dsimp only
  refine MatOp.ext fun q p => ?_
  rw [MatOp.mul_diag_get]
  by_cases h : u = q.2.isLeft ∧ v = p.2.isLeft
  · have e : veil v p = 1 := by unfold veil; rw [ite_eq_right]; simp [h.2]
    rw [e, mul_one]
  · rw [masked f u v q p h, zero_mul]

variable [RawKit]

def accept (u : Bool) := MatOp.diag (veil u) ⊚ projectPhase

def chunk (u v : Bool) (f : ESU → BlockMat) :=
  (accept u)† ⊚ matrixOp (fun x => block u v (f x)) ⊚ accept v

lemma chunk_plain (u v) (f) :
    chunk u v f =
      projectPhase† ⊚ matrixOp (fun x => block u v (f x)) ⊚ projectPhase := by
  rw [chunk, accept, accept, ← MatOp.mul_diag_assoc, veil_right, MatOp.dag_mul,
    MatOp.dag_diag, MatOp.mul_diag_assoc, ← MatOp.diag_mul_assoc, ← MatOp.dag_diag, veil_left]

set_option backward.isDefEq.respectTransparency.types false in
lemma four (f) :
    chunk false false f + chunk true false f + chunk false true f + chunk true true f =
      projectPhase† ⊚ matrixOp f ⊚ projectPhase := by
  simp only [chunk_plain, ← MatOp.mul_add, ← MatOp.add_mul, ← map_add]
  congr 3
  refine funext fun p => Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [block]

end

set_option backward.isDefEq.respectTransparency.types false in
def pad : Matrix Ix.Phase Ix.a ℂ :=
  .of fun i j => if i = .inl j then 1 else 0

set_option backward.isDefEq.respectTransparency.types false in
lemma accept_true [Period] [RawKit] [BaseAPI] :
    accept true = matrixOp (fun _ => pad) ⊚ projectConn := by
  rw [matrixOp_const]
  refine MatOp.ext ?_
  rintro ⟨k,i⟩ p
  rw [accept, MatOp.diag_mul_get, MatOp.mmul_mul_get]
  cases i
  · simp [pad, veil]
    rename_i a
    rw [Finset.sum_eq_single a (fun b _ ne => ite_eq_right (fun e => ne (Sum.inl.inj e.symm))) (by simp), ite_eq_left rfl]
    rfl
  · simp [pad, veil]

section

variable [Request] [Design] [Scene] [RawKit] [RoughAPI]

lemma fee [BaseAPI] [ExtractionCost] (u : Bool) :
    Smooth .base 1 (- (u.toNat : ℝ)) (accept u) := by
  cases u
  · simpa only [Bool.toNat_false, Nat.cast_zero, neg_zero] using!
      ExtractionCost.phase_smooth.congr (.of_forall (show projectPhase = accept false by
        have e : veil false = 1 := funext fun _ => rfl
        rw [accept, e, MatOp.diag_one, MatOp.one_mul]))
  · have h : Smooth .base 1 0 (matrixOp (fun _ => pad)) := (Coeff.const_std pad).smooth_matrixOp
    simpa only [one_mul, zero_add, Bool.toNat_true, Nat.cast_one] using!
      (h.mul ExtractionCost.conn_smooth).congr (.of_forall accept_true.symm)

end

section
variable [StagePt] [PairingAPI]

def part (u v s : Bool) (p : ESU) := block u v (splitBase s p)

omit [StagePt] in
lemma hess_single (p : ESU) {P Q : Phase} (e : P.a = Q.a) (x y : Phase)
    (h : x.a = 0 ∨ y.a = 0) : hess p P x y = hess p Q x y := by
  have z b : pairBracket b x.a y.a = 0 := by
    rcases h with h|h
    · rw [PairingAPI.pairBracket_comm, h, bracket_zero]
    · rw [h, bracket_zero]
  have s : P.solder = Q.solder := congrArg (fun a => legsMat (legs (ESU.A₀ + a))) e
  unfold hess
  rw [s, e, z, z]

lemma match_once [Period] (hp : Background pump)
    {u v : Bool} (h : u = false ∨ v = false) (p) (hz : ESU.z p = 0) :
    part u v true p = part u v false p := by
  have e : (wing true p).a = (wing false p).a := by rw [wing_neg]; exact hp.conn_eq p hz
  refine Matrix.ext fun i j => ?_
  simp only [part, block, of_apply]
  split
  · rename_i hs
    change baseCell (wing true p) p _ _ = baseCell (wing false p) p _ _
    rw [base_apply, base_apply, hess_single p e]
    have a (k : Ix.Phase) (hk : k.isLeft = false) : (Pack.vector Pack.phase k).a = 0 := by
      cases k
      · contradiction
      · exact tail_a _
    exact h.imp (fun t => a i (hs.1.symm.trans t)) (fun t => a j (hs.2.symm.trans t))
  · rfl

lemma match_derivative [Pencil.API]
    (ht : Cm ESU 1 (splitSolder true)) (hf : Cm ESU 1 (splitSolder false))
    (i : Fin 4) (p : ESU)
    (he : splitSolder true p = splitSolder false p)
    (hd : frD ESU ESU.frame i (splitSolder true) p = frD ESU ESU.frame i (splitSolder false) p) :
    frD ESU ESU.frame i (part false false true) p = frD ESU ESU.frame i (part false false false) p := by
  let g (x : Tcr × Mat 4 4) := Pencil.Ambient.mass x.1 x.2 - Pencil.Ambient.mass x.1 1
  let F := block false false ∘ g
  have hg : ContDiff ℝ ∞ g := by
    have hh := Pencil.API.mass_smooth
    have h : ContDiff ℝ ∞ (fun x : Tcr × Mat 4 4 => (x.1, (1 : Mat 4 4))) :=
      contDiff_fst.prodMk contDiff_const
    simpa only [Function.comp_def] using hh.sub (hh.comp h)
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [F, Function.comp_apply, block, of_apply]
    split
    · exact contDiff_pi.mp (contDiff_pi.mp hg i) j
    · exact contDiff_const
  have df := hF.differentiable (by simp)
  have eq (s) : part false false s = fun p => F (ESU.I₀ p, splitSolder s p) := by
    refine funext fun p => Matrix.ext fun i j => ?_
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · exact tail_mass _ _ _ _
  have hI : CmAt ESU 1 ESU.I₀ p := I₀_cm.cmAt
  rw [eq, eq, frD_postcomp _ (hI.prodMk ht.cmAt) (df _),
    frD_postcomp _ (hI.prodMk hf.cmAt) (df _), frD_prodMk _ hI ht.cmAt,
    frD_prodMk _ hI hf.cmAt, he, hd]

end

section
variable [Request] [Design] [Scene] [Stage] [RawKit]
    [RoughAPI] [RawCost]

lemma part_coeff (u v s) : Coeff .base kitSize (part u v s) := by
  apply Coeff.matrix
  intro i j
  simp only [part, block, of_apply]
  split
  · exact (RawCost.splitBase_coeff s).entry i j
  · exact Coeff.zero

variable [StageOK] [StageCost] [PairingAPI] [Pencil.API] [DivisionAPI]

lemma match_power (u v : Bool) :
    ∃ g : Hy (ESU → BlockMat), Coeff .base kitSize g ∧
      Ev (∀ p, part u v true p - part u v false p = ESU.z p ^ (2-u.toNat-v.toNat) • g p) := by
  let d : Hy (ESU → BlockMat) := fun p => part u v true p - part u v false p
  have cd : Coeff .base kitSize d := (part_coeff ..).sub (part_coeff ..)
  change ∃ g : Hy (ESU → BlockMat), Coeff _ _ g ∧ Ev (∀ p, d p = _ • g p)
  by_cases h : 2-u.toNat-v.toNat = 0
  · exact ⟨_, cd, .of_forall fun p => by rw [h, pow_zero, one_smul]⟩
  have hz : Ev (∀ p, ESU.z p = 0 → d p = 0) :=
    StageOK.background.mono fun hp p hz =>
      sub_eq_zero.mpr (match_once hp (by cases u <;> cases v <;> first | contradiction | simp) p hz)
  have c1 := cd.divideWall hz
  by_cases h1 : 2-u.toNat-v.toNat = 1
  · exact ⟨_, c1, hz.mono fun hz p => by rw [h1, pow_one, smul_wallDiv (hz p)]⟩
  obtain ⟨rfl,rfl⟩ : u = false ∧ v = false := by cases u <;> cases v <;> first | contradiction | simp
  have reg (s) : Ev (Cm ESU 1 (splitSolder s)) := by
    filter_upwards [(StageCost.solder s).cm 1] with i h
    simpa only [sub_add_cancel, Nat.cast_one] using h.add (cm_const (y := 1))
  have hz1 : Ev (∀ p, ESU.z p = 0 → wallDiv d p = 0) := by
    filter_upwards [hz, StageCost.solder_match, reg true, reg false, cd.cm 1,
      (part_coeff false false true).cm 1, (part_coeff false false false).cm 1] with i hi e ht hf hd ct cf
    rw [Nat.cast_one] at hd ct cf
    intro p hp
    refine wallDiv_eq_zero hd hi hp (fun j => ?_)
    unfold Ederiv d
    rw [frD_sub _ ct.cmAt cf.cmAt]
    exact sub_eq_zero.mpr (match_derivative ht hf j p (e [] (by simp) p hp) (e [j] (by simp) p hp))
  refine ⟨_, c1.divideWall hz1, ?_⟩
  filter_upwards [hz,hz1] with i hz hz1
  intro p
  simp only [Bool.toNat_false, Nat.sub_zero, sq, mul_smul, smul_wallDiv (hz1 p), smul_wallDiv (hz p)]

variable [ExtractionCost] [BaseAPI]

lemma piece (u v) :
    Fresco .base kitSize (chunk u v baseMatrix) (fun s => chunk u v (splitBase s)) := by
  obtain ⟨g,c,h⟩ := match_power u v
  have lt (s : Bool) : s.toNat ≤ 1 := by cases s <;> decide
  have f := Fresco.piece (lt u) (lt v) (fee u).dag (fee v) (part_coeff u v) c h
  simp only [one_mul, mul_one] at f
  refine f.congr (.of_forall ?_) (.of_forall rfl)
  intro i
  unfold chunk part
  apply congrArg (fun f : ESU → BlockMat => (accept u)† ⊚ matrixOp f ⊚ accept v)
  refine funext fun p => ?_
  rw [split_eq _ _ ?_]
  by_cases hp : 0 ≤ ESU.z p
  · rw [decide_eq_true hp]
    exact hp
  · rw [decide_eq_false hp]
    exact lt_of_not_ge hp

lemma fresco : Fresco .base kitSize kAdd kAddSide :=
  ((((piece false false).add (piece true false)).add (piece false true)).add (piece true true)).congr
    (.of_forall (four _)) (.of_forall (funext fun _ => four _))

public theorem cookBuildK [KitSym] [SymbolAPI] [Primitive] [KitPencil]
    [ExtractionGloss] [CoeffLiving] [GalaxyAPI] [SeamAPI] [RawBasic] [MirrorOK] : BuildK := by
  have h := (StageOK.background.and maps_phase).mono fun h => symmetries h.1 h.2
  exact ⟨h.mono (·.1), fun r => h.mono (·.2.2 r), h.mono (·.2.1), deep, fresco, principal⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Bridge.cookRawCost SmoothBranching.ADS.Action.Bridge.cookBuildK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge
