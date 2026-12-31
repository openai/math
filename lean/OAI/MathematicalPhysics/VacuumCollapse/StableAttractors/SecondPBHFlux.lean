module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelClearWedge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeakerAdj -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.FlatAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Flux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI

-- internal

/-!
# The flux identity for adjoint PBH

We do the flux calculation twice:

* to prove an exact echo law for the distributional potentials;
* on the axis-cutoff tests of the theorem, yielding cancellation up to
  a cutoff error.

To deduce the echo law and to bound that error, we transfer tests modulo
divergence.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

section
namespace Flux
open ER Filter Set Weak MeasureTheory
open scoped ContDiff Topology Accelerate Quick

/-!
## Contravariant stress densities

`up` raises stress indices and includes the density factor; `raise`
likewise on covectors. Divergence takes the constant-principal-part
form `div`, with coefficient `conn`.
-/

local notation "mat" => unpackCLM
def clock : V →L[ℝ] ℝ := -(ContinuousLinearMap.proj 0)
abbrev weight (x : V) := Real.exp (2 * clock x)

abbrev detOK (t : T) := (mat t).det ≠ 0

abbrev met (g : TenF) := ER.tensor (physical clock g)

structure Nice (g : TenF) (x : V) : Prop where
  smooth : CAt ⊤ g x
  det : detOK (g x)

def up (t : T) := (mat t).dens • (pullSym (mat t).inv).toContinuousLinearMap
def down (t : T) := (mat t).dens⁻¹ • (pullSym (mat t)).toContinuousLinearMap
def raise (t : T) : V →L[ℝ] V := (mat t).dens • (mat t).inv.clm

/-- Full sum against an unpacked tensor. -/
def contract : T →L[ℝ] T →L[ℝ] ℝ :=
  let p (i j : I) : T →L[ℝ] ℝ := ContinuousLinearMap.proj s(i, j)
  ∑ i, ∑ j, (p i j).smulRight (p i j)

def gamma (p : T × (I → T)) : I → T :=
  Raw.gamma (invTen p.1) (Raw.physD p.1 p.2 (grad4 clock 0))

def connJet (p : T × (I → T)) : G :=
  ContinuousLinearMap.pi fun k => contract (gamma p k)

def conn (g : TenF) (x : V) : G := connJet (g x, grad4 g x)

theorem contract_apply (a b : T) :
    contract a b = ∑ i, ∑ j, mat a i j * mat b i j := by
  simp only [contract, sum_apply]
  rfl

section
open scoped TensRing
variable {t : T} {x : V} {g : TenF}

theorem up_apply (t f : T) : up t f = (mat t).dens • pullSym (mat t).inv f := rfl

theorem up_down (h : detOK t) (f : T) : up t (down t f) = f := by
  change up t ((mat t).dens⁻¹ • pullSym (mat t) f) = f
  rw [up_apply, map_smul, pullSym_inv h, smul_inv_smul₀ (Mat.dens_pos h).ne']

/-! ### Regularity -/

theorem mat_reg : CAt ⊤ mat t := (mat).contDiff.contDiffAt

theorem up_reg (h : detOK t) : CAt ⊤ up t :=
  (mat_reg.dens h).smul (mat_reg.matInv h).pullSym

theorem down_reg (h : detOK t) : CAt ⊤ down t :=
  ((mat_reg.dens h).inv (Mat.dens_pos h).ne').smul mat_reg.pullSym

theorem raise_reg (h : detOK t) : CAt ⊤ raise t :=
  (mat_reg.dens h).smul ((mat_reg.matInv h).clm Mat.clmEquiv.toContinuousLinearMap)

theorem gamma_reg {p : T × (I → T)} (h : detOK p.1) : CAt ⊤ gamma p := by
  have hm : CAt ⊤ (fun q => (mat q.1).inv) p :=
    (mat_reg.chain contDiffAt_fst).matInv h
  have hd (i) : CAt ⊤ (fun q => Raw.physD q.1 q.2 (grad4 clock 0) i) p :=
    (CAt.pi_iff.mp contDiffAt_snd i).add ((CAt.const (2 * grad4 clock 0 i)).smul contDiffAt_fst)
  refine CAt.pi_iff.mpr fun k => ?_
  simp only [gamma, Raw.gamma, invTen_unpack]
  exact CAt.pack (CAt.mat_iff.mpr fun i j => ContDiffAt.sum fun l _ =>
    (hm.entry k l).mul (((hd i).unpack.entry j l).sub
      ((CAt.const (half : ℝ)).mul ((hd l).unpack.entry i j))))

theorem connJet_reg {p : T × (I → T)} (h : detOK p.1) : CAt ⊤ connJet p := by
  exact .of_columns fun i => CAt.pi_iff.mpr fun j =>
    ((CAt.pi_iff.mp (gamma_reg h) j).clm contract).clm_apply (CAt.const (axis T i))

theorem clock_reg (x : V) : CAt ⊤ clock x := clock.contDiff.contDiffAt

theorem weight_reg (x : V) : CAt ⊤ weight x :=
  ((CAt.const (2 : ℝ)).mul (clock_reg x)).exp

theorem Nice.metric (hg : Nice g x) : MetricAt ⊤ (met g) x :=
  physical_metricAt hg.smooth hg.det (clock_reg x)

theorem conn_cAt {k : ℕ∞} (hg : CAt (k+1) g x) (h : detOK (g x)) : CAt k (conn g) x :=
  CAt.chain (f := fun y => (g y, grad4 g y)) (g := connJet)
    (CAt.lower (connJet_reg h) le_top)
    ((hg.lower le_self_add).prodMk (CAt.pi_iff.mpr fun i => hg.pd i le_rfl))

/-! ### Divergence formula -/

theorem conn_apply (hg : Nice g x) (f : T) (i : I) :
    conn g x f i = ∑ j, ∑ k, christ (met g) x i j k * mat f j k := by
  have he : grad4 clock 0 = grad4 clock x := by
    funext k
    simp only [grad4, pd, clock.fderiv]
  have hm : mat (gamma (g x, grad4 g x) i) = christ (met g) x i := by
    rw [gamma, he]
    exact unpack_gammaPhys (hg.smooth.lower le_top) hg.det ((clock_reg x).lower le_top) i
  change contract (gamma _ i) f = _
  rw [contract_apply, hm]

theorem met_eq (g : TenF) (x) : met g x = weight x • mat (g x) := rfl

theorem dens_met (g : TenF) (x) :
    (met g x).dens = weight x ^ 2 * (mat (g x)).dens := by
  rw [met_eq, Mat.dens, Mat.dens, Mat.det_smul, abs_mul, Real.sqrt_mul (abs_nonneg _),
    show weight x ^ 4 = (weight x ^ 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]

def lift (g f : TenF) (x : V) := up (g x) (f x)

variable {f : TenF}

theorem Nice.lift_reg (hg : Nice g x) (hf : CAt ⊤ f x) : CAt ⊤ (lift g f) x :=
  ((up_reg hg.det).chain hg.smooth).clm_apply hf

theorem lift_mat (g f : TenF) (x : V) :
    (met g x).dens • (met g x).inv.mm ((ER.tensor f x).mm (met g x).inv) =
      tensor (lift g f) x := by
  have hs : ((mat (g x)).inv).Symm := (unpack_symm _).inv
  change _ = unpack (lift g f x)
  rw [lift, up_apply, unpack_smul, unpack_pullSym,
    Mat.pull, hs.tp_eq, dens_met, met_eq, Mat.inv_smul,
    Mat.mm_smul, Mat.smul_mm, Mat.mm_smul, smul_smul, smul_smul]
  have hw : weight x ≠ 0 := (Real.exp_pos _).ne'
  congr 1
  field_simp

theorem raise_mv (g : TenF) (v : V) (x : V) :
    raise (g x) (weight x • v) = (met g x).dens • (met g x).inv.mv v := by
  change (mat _).dens • (mat (g x)).inv.mv _ = _
  rw [dens_met, met_eq, Mat.inv_smul, Mat.smul_mv, Mat.mv_smul, smul_smul, smul_smul]
  have hw : weight x ≠ 0 := (Real.exp_pos _).ne'
  congr 1
  field_simp

theorem Nice.div_lift (hg : Nice g x) (hf : CAt ⊤ f x) :
    div (conn g) (lift g f) x = raise (g x) (divPhys clock g f x) := by
  rw [divPhys_eq_div2 (hg.smooth.lower le_top) hg.det ((clock_reg x).lower le_top),
    raise_mv]
  funext i
  rw [div, Pi.add_apply, Finset.sum_apply, conn_apply hg]
  have h := dens_div2_raise (hg.metric.lower le_top) (hf.tensor.lower le_top) i
  simp only [lift_mat, pd_tensor] at h
  exact h.symm

/-! ### The stress pairing and Lie identity -/

/-- Twice the coordinate pairing. -/
def β : V →L[ℝ] V →L[ℝ] ℝ := (2 : ℝ) • dotCLM I
theorem β_apply (a b : V) : β a b = 2 * ∑ i, a i * b i := rfl

theorem raiseBoth_pull (t f : T) :
    Raw.raiseBoth (invTen t) f = pullSym (mat t).inv f := by
  simp only [Raw.raiseBoth, invTen_unpack, pullSym_apply, unpackCLM_apply]
  congr 1
  funext i j
  unfold Mat.pull Mat.mm Mat.tp
  tens_ring [(unpack_symm t).inv]

/-- Coefficient test for the stress pairing. -/
def checkStress (g f : TenF) (x : V) : T →L[ℝ] ℝ :=
  weight x • contract (lift g f x)

theorem checkStress_eq (g f : TenF) (x) (w : T) :
    checkStress g f x w =
      Real.exp (-2 * x 0) * (mat (g x)).dens * Raw.pair (invTen (g x)) w (f x) := by
  rw [checkStress, smul_apply, smul_eq_mul, Raw.pair_comm, Raw.pair, raiseBoth_pull,
    mul_assoc, neg_mul, ← mul_neg]
  rw [lift, up_apply, map_smul, smul_apply, contract_apply]
  rfl

def cov (g : TenF) (v : VecF) (x : V) := (met g x).mv (v x)

variable {v : VecF}
theorem row_apply (i : I) (t : T) (j : I) : row i t j = mat t i j := rfl

theorem check_J (hg : Nice g x) (hv : CAt 1 v x) :
    checkStress g f x (JPhys clock g v x) =
      -β (conn g x (lift g f x)) (cov g v x) +
        ∑ i, β (row i (lift g f x)) (pd i (cov g v) x) := by
  have he : mat (weight x • JPhys clock g v x) = StableAttractors.lie v (met g) x :=
    JPhys_eq_lie (hg.smooth.lower le_top) ((clock_reg x).lower le_top) v
  rw [checkStress, smul_apply, ← map_smul, contract_apply, he]
  simp only [β_apply, row_apply, conn_apply hg]
  unfold cov
  tens_ring [← Killing.strain_lie (hg.metric.lower le_top) hv,
    show (mat (lift g f x)).Symm from unpack_symm (lift g f x)]

end

/-! ### Integration by parts -/

def Zone (D : Set V) (g : TenF) := ∀ x ∈ D, Nice g x
def lower (g F : TenF) (x) := down (g x) (F x)

namespace Zone
variable {D : Set V} {g f F : TenF}
variable (h : Zone D g)
include h

theorem subset {U} (hs : U ⊆ D) : Zone U g := fun _ hx => h _ (hs hx)

theorem conn_smooth : COn ⊤ (conn g) D :=
  fun _ hx => conn_cAt (h _ hx).smooth (h _ hx).det

theorem clm_smooth : COn ⊤ (fun x => (met g x).clm) D :=
  fun _ hx => (h _ hx).metric.reg.clm Mat.clmEquiv.toContinuousLinearMap

theorem lift_test (hf : Test D f) : Test D (lift g f) :=
  hf.apply fun _ hx => (up_reg (h _ hx).det).chain (h _ hx).smooth

theorem lower_test (hF : Test D F) : Test D (lower g F) :=
  hF.apply fun _ hx => (down_reg (h _ hx).det).chain (h _ hx).smooth

theorem lift_lower (hF : Test D F) : lift g (lower g F) = F :=
  test_ext (h.lift_test (h.lower_test hF)) hF (fun _ hx => up_down (h _ hx).det _)

theorem check_test (hf : Test D f) : Test D (checkStress g f) :=
  ((h.lift_test hf).clm contract).smul fun _ _ => weight_reg _

/-- Smooth version of the flux identity. -/
theorem ibp (hf : Test D f) {a : VecF} (ha : COn ⊤ a D) :
    ∫ x, checkStress g f x (JPhys clock g a x) =
      ∫ x, -β (div (conn g) (lift g f) x) (cov g a x) := by
  have hF := h.lift_test hf
  have hr i := hF.clm (row i)
  have ht {x} : CAt ⊤ (lift g f) x := hF.smooth.contDiffAt
  refine Eq.trans ?_ ((by_parts_sum volume β
    (fun x => -β (conn g x (lift g f x)) (cov g a x)) (g := fun _ => cov g a)
    (fun i => (hr i).compact) (fun _ => inter_subset_left)
    (fun i _ _ => (ht.clm (row i)).lower le_top)
    (fun i _ hx =>
      have hy := (hr i).supp hx
      CAt.lower ((h.clm_smooth _ hy).clm_apply (ha _ hy)) le_top)).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hz : lift g f x = 0
    · simp [checkStress, hz]
    · exact check_J (h _ (hF.mem hz)) ((ha _ (hF.mem hz)).lower le_top)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pd_clm _ (row _) (ht.diff le_top), div, map_add, map_sum, add_apply, sum_apply]
    abel

end Zone

/-!
## The potentials as distributions

From now on work with the metric of a station, and the distributional
Lie derivative hypothesis. `Echo` packages these data. `A` pairs with
the potentials after lowering; `B` contracts the retarded unstable
coefficient with the functionals.
-/

open Kernel Wedge PBH
variable {c : Source.Config} {s : Station c} {D : Drum} {ι : Type} [Fintype ι]

structure Echo (s : Station c) (D : Drum) (ι : Type) [Fintype ι] where
  deck : s.Deck D
  l : ι → s.U →L[ℝ] ℝ
  r : ι → ι → ℝ
  echo : ∀ j b, l j (s.orbit.act b) = ∑ i, r i j * l i b
  v : ι → 𝒲 VecF
  valid : ∀ i, WOn (v i) s.clear
  lie : ∀ i, WEqOn (s.adjointField (l i)) (JPhys clock s.orbit.pull (v i)) s.clear
  outside : ∀ i, WEqOn (v i) 0 (s.clear ∩ {x | 0 < s.airGap x})

local notation "g" => s.orbit.pull
local notation "exterior" => Set.ofPred (fun x => 0 < s.airGap x)

theorem zone : Zone s.clear g := by
  intro x hx
  have ht : TemporalAt ⊤ s.glass x := (interior_subset hx).2.2
  exact ⟨cAt_tensor_iff.mp ht.smooth, ht.eventually_temporal.self_of_nhds.lorentz.det⟩

variable (h : Echo s D ι)
namespace Echo

def A (i) (d : VecF) := opPair (cov g (h.v i)) (fun x => (-β) (d x))

def B (i) (f : TenF) := h.l i (s.orbit.retU (s.labFromStress f))

theorem action (i) : Action s.clear (h.A i) :=
  ((h.valid i).valid.op zone.clm_smooth).opAction.pull (-β)

theorem ext (i) {d} (hd : Test (s.clear ∩ exterior) d) : h.A i d = 0 := by
  have he : WEqOn (cov g (h.v i)) 0 (s.clear ∩ exterior) := by
    intro x hx
    have hw := (h.outside i x hx).op
      ((isOpen_interior.eventually_mem hx.1).mono (fun _ hy => zone.clm_smooth _ hy))
    simp only [Pi.zero_apply, map_zero] at hw
    exact hw
  rw [A, he.opPair_eq (hd.clm (-β)), opPair_fixed (0 : VecF)]
  simp

variable [c.Ready]

theorem stress (i) {f} (hf : Test s.clear f) :
    h.B i f = opPair (s.adjointField (h.l i)) (checkStress g f) := by
  rw [B, ← h.deck.good.adjoints.pairing hf (h.l i)]
  unfold opPair stressPair
  simp only [checkStress_eq]
  rfl

/-- The distributional flux identity. -/
theorem pair (i) {f} (hf : Test s.clear f) :
    h.B i f = h.A i (div (conn g) (lift g f)) := by
  rw [h.stress i hf, (h.lie i).opPair_eq (zone.check_test hf)]
  exact congrArg (fun r : 𝒲 ℝ => wlim r)
    (by funext n; exact zone.ibp hf (h.valid i).valid.smooth)

theorem pair_lower {F} (hF : Test s.clear F) (i) :
    h.A i (div (conn g) F) = h.B i (lower g F) := by
  rw [h.pair i (zone.lower_test hF), zone.lift_lower hF]

end Echo

/-!
### Echo

An echo defect on vectors vanishes on divergences by the flux identity,
since everything in the density formalism is periodic (`up`, `down`,
`conn`), while `B` already satisfies the echo law on stresses. Thus by
propagation the defect vanishes.
-/

local notation "z" => X.cons (-s.L) (0 : X 3)
local notation "tr" => shift (-s.L)

theorem test_tr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set V}
    {f : V → E} (hf : Test U f) (ht : ∀ x, x + z ∈ U → x ∈ U) :
    Test U (tr f) :=
  ⟨hf.smooth.comp (contDiff_id.add contDiff_const),
   hf.compact.comp_homeomorph (Homeomorph.addRight z),
   fun x hx => ht x (hf.supp (tsupport_comp_subset_preimage f (continuous_add_const z) hx))⟩

section
variable [c.Ready] (H : s.Deck D)
include H

theorem clear_tr (x) : x + z ∈ s.clear → x ∈ s.clear := by
  simpa using (H.good.adjoints.clear_shift (-1) x).mp

theorem exterior_tr (x) : x + z ∈ exterior → x ∈ exterior := by
  simp only [mem_ofPred_eq, Cyl.Periodic.neg H.good.airGap_periodic x, imp_self]

theorem period : Cyl.Periodic g (-s.L) := Cyl.Periodic.neg H.pull_periodic

theorem tr_div (F) : tr (div (conn g) F) = div (conn g) (tr F) := by
  funext x
  have hd (i) (f : TenF) : pd i (tr f) x = pd i f (x+z) :=
    congrFun (pd_comp_add_right i f z) x
  have hp : grad4 g (x+z) = grad4 g x := by
    funext i
    rw [grad4, ← hd, show tr g = g from funext (period H)]
    rfl
  rw [shift, div, div, conn, period H, hp]
  simp only [hd]
  rfl

theorem tr_lower (F) : tr (lower g F) = lower g (tr F) := by
  funext x
  rw [shift, lower, period H]
  rfl

end

variable [c.Ready]

theorem reach (H : s.Good) : Reach s.clear exterior where
  zoneOpen := isOpen_interior
  exteriorOpen := H.airGap_outer_open
  core := H.airGap_connected.isPreconnected.subset_closure
    (fun _ hx => ⟨H.clear_inside hx, (show s.airGap _ < 0 from hx).not_gt⟩)
    (fun _ hx => H.airGap_closure_inside (le_of_not_gt hx.2))
  abuts := by
    obtain ⟨x, _, hne, he⟩ := H.airGap_nonsingleton 0 Cyl.focus
    exact ⟨x, ⟨H.clear_airGap he.le hne, he.le.not_gt⟩, H.airGap_closure_outside he.ge⟩

theorem Echo.stress_echo (j) {f} (hf : Test s.clear f) :
    h.B j f = ∑ i, h.r i j * h.B i (tr f) := by
  rw [B, ← h.deck.good.adjoints.ret_echo hf]
  exact h.echo j _

theorem Echo.vector_echo (j) {d} (hd : Test s.clear d) :
    h.A j d = ∑ i, h.r i j * h.A i (tr d) := by
  let P a := Test s.clear a ∧ h.A j a = ∑ i, h.r i j * h.A i (tr a)
  refine (propagate (A := P) (reach h.deck.good) zone.conn_smooth ?_ ?_ ?_ hd).2
  · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨ha.add hb, ?_⟩
    have e : tr (a+b) = tr a + tr b := rfl
    rw [(h.action j).add ha hb, ea, eb]
    simp only [e, (h.action _).add (test_tr ha (clear_tr h.deck)) (test_tr hb (clear_tr h.deck)),
      mul_add, Finset.sum_add_distrib]
  · intro F hF
    refine ⟨test_div zone.conn_smooth hF, ?_⟩
    rw [h.pair_lower hF, h.stress_echo _ (zone.lower_test hF)]
    simp only [tr_lower h.deck, tr_div h.deck, h.pair_lower (test_tr hF (clear_tr h.deck))]
  · intro a ha
    refine ⟨ha.mono inter_subset_left, ?_⟩
    have ht := test_tr ha fun _ hx =>
      ⟨clear_tr h.deck _ hx.1, exterior_tr h.deck _ hx.2⟩
    simp only [h.ext _ ha, h.ext _ ht, mul_zero, Finset.sum_const_zero]

/-! ## Cutoff calculation -/

theorem punct_of_kept {k : ℝ} {x} (hx : 1 ≤ k * rad D x) : x ∈ D.punct := by
  apply (rad_pos_iff D x).mp
  refine lt_of_le_of_ne (len_nonneg _) (Ne.symm ?_)
  intro he
  rw [he, mul_zero] at hx
  exact not_le_of_gt zero_lt_one hx

def cut {E : Type} [SMul ℝ E] (D : Drum) (k : ℝ) (u : V → E) := fun x => keep D k x • u x

theorem cut_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V → E} (hu : Test D.wedge u) (k : ℝ) : Test (arena D) (cut D k u) := by
  have hf := hu.smul (fun _ _ => keep_smooth D k _ trivial)
  refine ⟨hf.smooth, hf.compact, fun x hx => ⟨hf.supp hx, punct_of_kept (k := k) ?_⟩⟩
  exact le_of_not_gt fun hn =>
    (notMem_tsupport_iff_eventuallyEq.mpr (keep_zero hn)) (tsupport_smul_subset_left _ _ hx)

theorem annular {k : ℝ} {x j} (hx : x ∈ tsupport (pd j (keep D k))) :
    k * rad D x ∈ Icc 1 2 := by
  have hh (a) (he : keep D k =ᶠ[𝓝 x] fun _ => a) :=
    (notMem_tsupport_iff_eventuallyEq.mpr
      (he.eventuallyEq_nhds.mono fun y hy => (pd_congr j hy).trans (pd_const ..))) hx
  exact ⟨le_of_not_gt fun h => hh 0 (keep_zero h), le_of_not_gt fun h => hh 1 (keep_one h)⟩

/-- One summand of the cutoff error. -/
def fringe (g' : TenF) (D : Drum) (k : ℝ) (f : TenF) (j : I) :=
  fun x => row j (up (g' x) (pd j (keep D k) x • f x))

theorem fringe_test (H : s.Deck D) (k : ℝ) {f} (hf : Test D.wedge f) (j) :
    Test (arena D ∩ {x | k * rad D x ∈ Icc 1 2}) (fringe g D k f j) := by
  have hm := hf.smul (fun _ _ => (keep_smooth D k _ trivial).pd j le_top)
  refine ((zone.subset (inter_subset_left.trans H.clear_punct)).lift_test
    ⟨hm.smooth, hm.compact, fun x hx => ?_⟩).clm (row j)
  have hc := annular (tsupport_smul_subset_left _ _ hx)
  exact ⟨⟨hm.supp hx, punct_of_kept hc.1⟩, hc⟩

omit [c.Ready] in
theorem div_cut (k : ℝ) {f : TenF} {x} (hg : Nice g x) (hf : CAt ⊤ f x) :
    div (conn g) (lift g (cut D k f)) x =
      raise (g x) (keep D k x • divPhys clock g f x) + ∑ j, fringe g D k f j x := by
  have he : lift g (cut D k f) = fun y => keep D k y • lift g f y :=
    funext fun y => map_smul (up _) _ _
  rw [he, map_smul, ← hg.div_lift hf, div, div, smul_add, Finset.smul_sum]
  have hc := keep_smooth D k x trivial
  simp only [pd_smul _ (hc.diff le_top) ((hg.lift_reg hf).diff le_top)]
  simp only [fringe, lift, map_add, map_smul, Finset.sum_add_distrib]
  abel

omit [c.Ready] in
theorem arena_tr (H : s.Deck D) (x) (hx : x + z ∈ arena D) : x ∈ arena D := by
  refine ⟨(D.wedge_echo x (Cyl.Periodic.neg H.nest.echo)).mp hx.1, ?_⟩
  simpa [Drum.punct] using hx.2

namespace Echo

theorem same {a b} (ha : Test (arena D) a) (hb : Test (arena D) b)
    (he : ∀ x ∈ arena D, x ∉ exterior → a =ᶠ[𝓝 x] b) (i) :
    h.A i a = h.A i b := by
  have hc := ha.sub hb
  rw [← sub_eq_zero, ← (h.action i).toTestLinear.sub (ha.mono h.deck.clear_punct)
    (hb.mono h.deck.clear_punct)]
  refine h.ext i ⟨hc.smooth, hc.compact, fun x hx => ⟨h.deck.clear_punct (hc.supp hx), ?_⟩⟩
  by_contra hn
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    ((he x (hc.supp hx) hn).mono fun _ => sub_eq_zero.mpr)) hx

/-- The exact flux cancellation at a fixed cutoff. -/
theorem cancel (k) (f : ι → TenF) (d : ι → VecF)
    (hf : ∀ i, Test D.wedge (f i)) (hd : ∀ i, Test D.wedge (d i))
    (hdiv : ∀ i x, x ∈ arena D → x ∉ exterior → ∀ᶠ y in 𝓝 x,
      divPhys clock g (f i) y = d i y - ∑ j, h.r i j • tr (d j) y) :
    ∑ i, h.B i (cut D k (f i)) = ∑ i, ∑ j, h.A i (fringe g D k (f i) j) := by
  let a i x := raise (g x) (cut D k (d i) x)
  have hs := h.deck.clear_punct
  have hu := zone.subset hs
  have ha i : Test (arena D) (a i) :=
    (cut_test (hd i) k).apply fun _ hx => (raise_reg (hu _ hx).det).chain (hu _ hx).smooth
  have ht j := test_tr (ha j) (arena_tr h.deck)
  have hp y : keep D k (y + z) = keep D k y := by simp [keep, rad, Drum.rel]
  have step i : h.B i (cut D k (f i)) =
      h.A i (a i) - ∑ j, h.r i j * h.A i (tr (a j)) +
        ∑ j, h.A i (fringe g D k (f i) j) := by
    have L := (h.action i).toTestLinear.mono hs
    have he j := (fringe_test h.deck k (hf i) j).mono inter_subset_left
    have hb j := (ht j).const_smul (h.r i j)
    have hE := Test.sum (s := Finset.univ) fun j _ => he j
    have hB := Test.sum (s := Finset.univ) fun j _ => hb j
    have hsub := (ha i).sub hB
    have hc := cut_test (hf i) k
    -- By flux, it suffices to check the density identity near
    -- nonpositive gap; then expand by linearity.
    rw [h.pair i (hc.mono hs),
      h.same (test_div hu.conn_smooth (hu.lift_test hc)) (hsub.add hE) ?_,
      L.add hsub hE, L.sub (ha i) hB, L.sum (fun j _ => hb j), L.sum (fun j _ => he j)]
    · simp only [L.smul (ht _), smul_eq_mul]
    intro x hx hn
    filter_upwards [hdiv i x hx hn, isOpen_interior.eventually_mem (hs hx)] with y hy hyD
    rw [div_cut k (zone y hyD) (hf i).smooth.contDiffAt, hy]
    simp only [a, cut, shift, hp, period h.deck y, smul_sub, Finset.smul_sum, map_sub, map_sum,
      map_smul, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_comm (keep D k y) (h.r i _)]
  simp_rw [step, h.vector_echo _ ((ha _).mono hs)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm, sub_self, zero_add]

end Echo

/-! ## Removing the cutoff

Two errors: retarded output on the inner part of the stress; and
potential applied to the fringe. Both are negligible on any infinite
scale `K` when we use its inverse for the cutoff radius.
-/

variable {K : Scale}

section
variable (H : s.Deck D)
include H

theorem det_ok {x} (hx : x ∈ D.wedge) : detOK (g x) := (H.temporal hx).lorentz.det

theorem rock : Rock D g := rock_metric H [] (by decide)

theorem solid : Solid D (conn g) where
  rock :=
    have hg : Rock D (grad4 g) := Rock.pi fun i => rock_metric H [i] (by simp)
    ((rock H).prodMk hg).post H.nest.sound (fun _ hx => connJet_reg (det_ok H hx))
  reg x hx := by
    have hp : 2 ≤ 8 * c.N := by cases ‹c.Ready›; omega
    exact conn_cAt (cAt_tensor_iff.mp
      ((H.good.glass_temporal hx.1.1).smooth.lower (by exact_mod_cast hp))) (det_ok H hx)

theorem lower_rock : Rock D (fun x => down (g x)) :=
  (rock H).post H.nest.sound (fun _ hx => down_reg (det_ok H hx))

theorem fringe_tiny {f} (hf : Flat D f) (K : Scale) (j) :
    ZTiny K D (fringe g D K.val f j) :=
  let p (t : T) := (row j).comp (up t)
  (hf.pd_keep K j).app ((rock H).post (p := p) H.nest.sound
    fun _ hx => contDiffAt_const.clm_comp (up_reg (det_ok H hx)))

end

namespace Echo

omit [c.Ready] in
/-- Apply an ordinary distribution bound on a fixed compact of the
clear region (so away from the axis). -/
theorem residual {U : Set V} (hU : IsCompact U) (hs : U ⊆ s.clear)
    {e : ℋ VecF} (he : Ev (Test U e)) (ht : ZTiny K D e) (i) :
    K.Negl (h.A i e) := by
  obtain ⟨m, C, _, hb⟩ := (h.action i).bd hU hs
  intro b
  have hh : Ev (∀ w : List I, w.length ≤ m → ∀ x, ‖pds w e x‖ ≤ |K.val ^ b|) :=
    Ev.forall_words fun w _ => Ev.forall_iff.mpr fun x =>
      (ht.negl w x (b-1) b (sub_one_lt _)).mono fun hx => hx.trans (le_abs_self _)
  refine .of_dom (.of_ordinary ⟨C, ?_⟩)
  evt [he, hh]
  exact hb he ⟨he.smooth.of_le (WithTop.coe_le_coe.mpr le_top), hh⟩ ()

theorem output {f : ℋ TenF} (hf : ZTiny K D f) (i) : K.Negl (h.B i f) :=
  fun b => Scale.Bd.of_dom (((hf.flux h.deck) b).dom.clm (h.l i))

theorem fringe_negl {f} (hf : Flat D f) (K : Scale) (i j) :
    K.Negl (h.A i (fringe g D K.val f j)) := by
  obtain ⟨F, e, U, hU, hs, hFt, het, hF, he, heq⟩ := tiny_transfer h.deck.nest.sound
    (solid h.deck) (fringe_tiny h.deck hf K j)
    (Ev.all fun x hx => ((fringe_test h.deck _ hf.test j).supp hx).2)
  have sub := h.deck.clear_punct
  replace hs := hs.trans sub
  refine ((h.output (hFt.app (lower_rock h.deck)) i).add
    (h.residual hU hs he het i)).congr ?_
  evt [hF, he, heq]
  replace hF := hF.mono sub
  rw [← heq, (h.action i).add (test_div zone.conn_smooth hF) (he.mono hs), h.pair_lower hF]
  rfl

theorem cut_negl {f} (hf : Flat D f) (K : Scale) (i) :
    K.Negl (h.B i f - h.B i (cut D K.val f)) := by
  have ht : ZTiny K D (f - cut D K.val f) := hf.cut K
  refine (h.output ht i).congr ?_
  evt [ht.flat] with hf'
  have hc : Flat D (cut D K.val f) := hf.keep_smul _
  rw [B, B, B, eq_sub_iff_add_eq, ← map_add, ← flux_add h.deck hf' hc, sub_add_cancel]

end Echo

end Flux
end

-- end internal

public section

namespace Station

open Filter Topology
open ER Weak

variable {c : Source.Config} {s : Station c} {ι : Type} [Fintype ι]

/-- A conserved test modulo echo differences pairs to zero with the
sequence of functionals. In the application the index set has two
elements (real and imaginary parts). The Lie generators from beat
rigidity live only away from the singular line, while the stress tests
are allowed to reach it. -/
theorem flux_zero [c.Ready] {E : Wedge.Drum} (hE : s.Deck E)
    (l : ι → s.U →L[ℝ] ℝ) (r : ι → ι → ℝ)
    (he : ∀ j b, l j (s.orbit.act b) = ∑ i, r i j * l i b)
    (hv : ∀ i, ∃ v : 𝒲 VecF, WOn v s.clear ∧
      (∀ x ∈ s.clear, WEq (s.adjointField (l i)) (JPhys (fun y => -y 0) s.orbit.pull v) x) ∧
      (∀ x ∈ s.clear, 0 < s.airGap x → WEq v 0 x))
    (f : ι → TenF) (d : ι → VecF)
    (hf : ∀ i, Test E.wedge (f i))
    (hf0 : ∀ i w t, pds w (f i) (E.axis t) = 0)
    (hd : ∀ i, Test E.wedge (d i))
    (hdiv : ∀ i x, x ∈ E.wedge → x ∈ E.punct → s.airGap x ≤ 0 → ∀ᶠ y in 𝓝 x,
      divPhys (fun z => -z 0) s.orbit.pull (f i) y =
        d i y - ∑ j, r i j • shift (-s.L) (d j) y) :
    ∑ i, l i (s.orbit.retU (s.labFromStress (f i))) = 0 := /-impl-/ by
  choose v hvalid heq hout using hv
  let h : Flux.Echo s E ι :=
    ⟨hE, l, r, he, v, hvalid, heq, fun i x hx => hout i x hx.1 hx.2⟩
  have flat i : PBH.Flat E (f i) :=
    ⟨fun _ _ => (hf i).smooth.contDiffAt, hf0 i, (hf i).compact, (hf i).supp⟩
  have cut k := h.cancel k f d hf hd
    (fun i x hx hn => hdiv i x hx.1 hx.2 (le_of_not_gt hn))
  let K := Ep.K
  have h₁ : K.Negl (∑ i, h.B i (Flux.cut E K.val (f i))) := by
    simp only [cut]
    exact .fsum fun i => .fsum (h.fringe_negl (flat i) K i)
  have h₂ : K.Negl (∑ i, h.B i (f i) - ∑ i, h.B i (Flux.cut E K.val (f i))) := by
    simp only [← Finset.sum_sub_distrib]
    exact .fsum fun i => h.cut_negl (flat i) K i
  change ∑ i, h.B i (f i) = 0
  by_contra hn
  exact (K.const_mag hn).2.not_negl ((h₂.add h₁).congr (Ev.all (sub_add_cancel ..)))

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
