module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Helm.Companion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Service
public import OAI.Analysis.AsymptoticField.IncidentVelocity
public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-!
# Computing the vorticity and querying the kernel

One slice (all pitches). Through-aperture calculus via the clear
pure pane. Section bounds for vorticity use different rates for
horizontal/vertical derivatives and different values for
horizontal/vertical components of the momentum.

Then forcing velocity across the hole; then regularity/analytic
dependence for families of calls.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open SmoothRepresentative Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise MatRules

variable [Scale]
open Geo LaunchLabels Sig Filter
-- Use a fixed play context (address, grid, optics, etc.) even
-- where an individual lemma doesn't need all of it.
variable [p : Params] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}

namespace Ballast

/-! ## Aperture derivatives by value -/

omit p in
lemma window_iff {a c : ℝ} {x : AsymptoticVector3} :
    x ∈ window a c ↔ (‖x 0‖ ≤ a ∧ ‖x 1‖ ≤ a) ∧ ‖x 2‖ ≤ c := by
  simp [window, norm_asymptoticVector2]

section
variable {W : Set AsymptoticVector3} {Z : ℝ} {x : AsymptoticVector3}

lemma dirDerivWithin_window (h : Eyepiece b W Z) {f : VorticityClearance.Field I AsymptoticVector3}
    (g : Good b W Z f) {A C : ℝ} (k : ∀ σ, ∀ y ∈ W, f σ y ∈ window A C)
    {r : ℝ} (hr : 0 < r) {v : AsymptoticVector3} (hv : rod (r⁻¹) • v ∈ lineDirs Z)
    (σ) (hx : x ∈ W) :
    dirDerivWithin univ v (f σ) x ∈ window (r * A) (r * C) := by
  have L (i : Fin 3) {P} (e : ∀ τ, ∀ y ∈ W, ‖f τ y i‖ ≤ P) :
      ‖dirDerivWithin univ v (f σ) x i‖ ≤ r * P := by
    have t : Good b W Z (fun τ y => f τ y i) := by spool [g]
    have j := ((((h.book.rules t).improve ((norm_nonneg _).trans (e σ x hx)) e).jet
      σ x hx).cd hv).norm
    have fx := ((h.book.rules g).reg σ).regAt (h.width.region.isOpen.mem_nhds hx)
    rw [fx.cdr.dirDerivWithin_apply, dirDerivWithin_smul_dir,
      Pi.smul_apply, norm_smul, norm_rod (by positivity)] at j
    exact (inv_mul_le_iff₀ hr).mp j
  simp only [window_iff] at k ⊢
  exact ⟨⟨L _ (fun _ _ m => (k _ _ m).1.1), L _ (fun _ _ m => (k _ _ m).1.2)⟩,
    L _ (fun _ _ m => (k _ _ m).2)⟩

omit [Fintype I] [DecidableEq I] in
lemma ce2_line (h : Width b W Z) :
    rod Z⁻¹ • asymptoticUnitVec 2 ∈ lineDirs Z := by
  have hp : 0 < Z := (Real.exp_pos _).trans_le h.tall
  simpa [lineDirs, asymptoticUnitVec, norm_smul, norm_rod (inv_pos.mpr hp), Pi.norm_single] using
    inv_anti₀ (Real.exp_pos _) h.tall

lemma jacobian_good (h : Eyepiece b W Z) {f : VorticityClearance.Field I AsymptoticVector3}
    (g : Good b W Z f) :
    Good b W Z (fun σ => jacobianWithin univ (f σ)) := by
  unfold jacobianWithin
  spool [fun i => (h.book.rules g).cd (asymptoticUnitVec i)]

end

/-! ## Computing the source -/

wvariable HarmonicTransfer.FarApart AddressOK ReferenceMotion.Plate.OnScreen GridOK YardLaws Optics

omit p [Fintype I] [DecidableEq I] [FarApart] [Address] [Hall]
  [AddressOK] [Day] [JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [Encore] [Act] [GridOK] [YardLaws] [Optics] in
lemma Call.N_apply (d : Call I) (σ) {x} (hx : x ∈ workspace) :
    d.N σ x = StressInverse.vertical (d.o.p σ) x + d.m (σ, x) := by
  rw [Call.N, indicator_of_mem hx]
  rfl

namespace Loaded

variable {d : Call I} (h : Loaded b d) {x : AsymptoticVector3}
include h

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [Encore] [GridOK] [YardLaws] [Optics] in
lemma n_good : Good b workspace d.v.Z d.N := by
  have a := h.wax.good.mono .rfl (by trop) h.prices.wax
  have z : Good b workspace d.v.Z (fun σ => StressInverse.vertical (d.o.p σ)) := by
    unfold StressInverse.vertical
    spool [a]
  exact (z.add h.state.good).congr fun _ _ hy => d.N_apply _ hy

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] in
lemma n_regular (σ) : Regular (d.N σ) :=
  have m := spark_inset.regular_indicator work_open
    ((h.eye.book.rules h.state.good).reg σ) (h.state.inside σ)
  ((h.wax.seal σ).reg.smul (RegularOn.const _)).add m

section

omit [Encore] [GridOK]

lemma clear : ClearPane b workspace d.v.Z (fun _ => d.S) :=
  Helm.clear h.named (Helm.seaworthy h.afloat) h.date

lemma f_good : Good b workspace d.v.Z (fun _ => d.F) :=
  jacobian_good h.eye h.clear.good

lemma src_good : Good b workspace d.v.Z d.src := by
  change Good _ _ _ (fun σ y => d.F y *ᵥ (ccurl univ (d.N σ) y))
  unfold ccurl
  spool [h.f_good, fun i => (h.eye.book.rules h.n_good).cd (asymptoticUnitVec i)]

end

omit [FarApart] [Hall] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] [YardLaws] [Optics] in
lemma dark (σ) (hx : x ∉ sparkCore) : d.N σ x = StressInverse.vertical (d.o.p σ) x := by
  rw [Call.N, (h.state.inside σ).indicator.eq_zero trivial hx, add_zero]

omit [FarApart] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Optics] in
lemma src_zero (σ) (hn : x ∉ sparkCore) : d.src σ x = 0 := by
  have m : d.N σ =ᶠ[nhds x] StressInverse.vertical (d.o.p σ) :=
    mem_of_superset (closed_spark.isOpen_compl.mem_nhds hn) fun _ hy => h.dark σ hy
  have z : ccurl univ (StressInverse.vertical (d.o.p σ)) x = 0 :=
    by_contra fun ne => hn ((h.wax.seal σ).curl ne)
  rw [Call.src, ccurl_congr m, z, Matrix.mulVec_zero]

omit [FarApart] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Optics] in
lemma src_inside (σ) : MovingDomain.Inside workspace sparkCore (d.src σ) :=
  MovingDomain.inside_iff.mpr fun _ _ => h.src_zero σ

omit [FarApart] [Hall] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] [YardLaws] [Optics] in
lemma vertical_window (σ) (x) :
    StressInverse.vertical (d.o.p σ) x ∈ window 0 (rate 490) := by
  simpa [StressInverse.vertical, asymptoticUnitVec, window_iff] using ((h.wax.seal σ).jet x).norm

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [Encore] [GridOK] [YardLaws] [Optics] in
lemma N_cost (σ) (x) :
    d.N σ x ∈ window (margin / d.v.R ^ 4) (rate 490) := by
  refine window_add
    (window_mono (by trop [h.prices.pos]) le_rfl (h.vertical_window σ x)) ?_
  by_cases hx : x ∈ workspace
  · rw [indicator_of_mem hx]
    exact window_mono le_rfl (by trop [h.prices.deep]) (h.state.bound (σ, x) ⟨trivial, hx⟩)
  rw [indicator_of_notMem hx]
  exact window_zero (by trop [h.prices.pos]) (by trop)

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] in
lemma curl_cost (σ) (hx : x ∈ workspace) :
    ‖(scale d.v.R)⁻¹ *ᵥ ccurl univ (d.N σ) x‖ ≤ rate 490.5 / d.v.R := by
  have axis (i : Fin 3) (hi : i ≠ 2) :=
    window_iff.mp (dirDerivWithin_window h.eye h.n_good (fun _ _ _ => h.N_cost _ _)
      (Real.exp_pos (p.B 485)) (v := asymptoticUnitVec i) (by
        simp [asymptoticUnitVec, lineDirs, norm_smul, Pi.norm_single,
          norm_rod (inv_pos.mpr (Real.exp_pos _)), hi.symm, h.prices.zpos.le, rate])
      σ hx)
  have vert := window_iff.mp
    (dirDerivWithin_window h.eye h.n_good
      (fun _ _ _ => h.N_cost _ _) h.prices.zpos (ce2_line h.eye.width) σ hx)
  have a := axis 0 (by decide)
  have b := axis 1 (by decide)
  rw [norm_bwd h.prices.pos, norm_asymptoticVector2]
  simp [ccurl]
  constructor <;> trop [a, b, vert, h.prices.slim, h.prices.zpos, h.prices.deep]

omit [Encore] [GridOK] in
lemma src_cost (σ) (hx : x ∈ workspace) : ‖d.src σ x‖ ≤ rate 491 / d.v.R := by
  rw [Call.src]
  rw [← bar_unscale d.v.R (d.F x), ← Matrix.mulVec_mulVec]
  trop [h.curl_cost σ hx, h.bar (work_disk hx), h.prices.pos]

omit [FarApart] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Optics] in
lemma torque_inside (σ) : MovingDomain.Inside workspace sparkCore (d.torque σ) :=
  MovingDomain.inside_iff.mpr fun _ _ hn => by
    rw [Call.torque, h.src_zero σ hn, map_zero, Matrix.mulVec_zero]

/-! ## Through-aperture response -/

variable [NearlyInternal.ColKernelTheory]

lemma receipt :
    KernelReceipt b workspace d.v.Z (fun _ => d.S) sparkCore d.src NearlyInternal.cBs :=
  (h.eye.book.rules h.src_good).kernel h.clear spark_inset h.src_inside MovingDomain.door_cBs.cargo

lemma onDeck_good : Good b workspace d.v.Z d.onDeck := by
  have r := h.receipt.pull
  simp only [h.sea.denPush_eq] at r
  exact r

lemma watcher (hd : ∀ y ∈ sparkCore, (rate 380)⁻¹ ≤ ‖x - d.S y‖) (σ τ) :
    d.u σ x = d.u τ x := by
  have e := h.receipt.watcher (σ := τ) hd σ
  rw [h.sea.denPush_eq, h.sea.denPush_eq] at e
  exact e

lemma torque_good : Good b workspace d.v.Z d.torque := by
  change Good _ _ _ (fun σ y => (d.F y)ᵀ *ᵥ (d.onDeck σ y ⨯₃ d.src σ y))
  spool [h.f_good, h.onDeck_good, h.src_good]

lemma helm_good : Good b workspace d.v.Z d.helm := by
  have g : Good b workspace d.v.Z (fun σ y => (d.F y).adjugate *ᵥ d.onDeck σ y) := by
    spool [h.f_good, h.onDeck_good]
  exact g.congr fun σ y hy => by
    change (d.F y)⁻¹ *ᵥ d.onDeck σ y = _
    rw [inv_of_det_one (h.sea.vol y hy)]

end Loaded

/-! ## Comparison on sources (for restarting) -/

structure SameCore (d e : Call I) : Prop where
  pure : EqOn d.S e.S sparkCore
  seed : d.o.p = e.o.p
  state : EqOn d.m e.m (stage I)

namespace SameCore

variable {d e : Call I} (k : SameCore d e)
include k

omit [Fintype I] [DecidableEq I] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [Optics] in
lemma frame : EqOn d.F e.F sparkCore :=
  fun _ hx => jacobianWithin_congr (k.pure.eventuallyEq_of_mem (spark_open.mem_nhds hx))

omit [Fintype I] [DecidableEq I] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen] [Optics] in
lemma source (σ) : EqOn (d.src σ) (e.src σ) sparkCore := by
  intro x hx
  have en : d.N σ =ᶠ[nhds x] e.N σ := by
    filter_upwards [work_open.isOpen.mem_nhds (spark_work hx)] with y hy
    rw [d.N_apply _ hy, e.N_apply _ hy]
    rw [k.seed, k.state (show (σ, y) ∈ stage I from ⟨trivial, hy⟩)]
  exact congrArg₂ (· *ᵥ ·) (k.frame hx) (ccurl_congr en)

variable (h : Loaded b d) (g : Loaded b e)
include h g

omit [Optics] in
lemma velocity : d.u = e.u := by
  funext σ
  refine congrArg NearlyInternal.cBs ?_
  change MovingDomain.put workspace d.S (d.src σ) = MovingDomain.put workspace e.S (e.src σ)
  funext y
  by_cases hy : y ∈ d.S '' sparkCore
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [h.sea.put_apply (spark_work hx), k.pure hx, g.sea.put_apply (spark_work hx)]
    exact k.source σ hx
  · rw [(h.sea.inside_put (h.src_inside σ)).eq_zero trivial hy,
      (g.sea.inside_put (g.src_inside σ)).eq_zero trivial (k.pure.image_eq ▸ hy)]

omit [Optics] in
lemma torque (σ) : EqOn (d.torque σ) (e.torque σ) workspace := by
  intro x hx
  by_cases m : x ∈ sparkCore
  · change (d.F x)ᵀ *ᵥ (d.u σ (d.S x) ⨯₃ d.src σ x) =
      (e.F x)ᵀ *ᵥ (e.u σ (e.S x) ⨯₃ e.src σ x)
    rw [k.frame m, k.velocity h g, k.pure m, k.source σ m]
  rw [(h.torque_inside σ).eq_zero hx m, (g.torque_inside σ).eq_zero hx m]

end SameCore

/-!
## Filling across the hole

After taking one section there is a compact potential for the vorticity
used in the momentum solve. Build it using the wax extension and
the reset chart on the whole disk. This is for physical velocity estimates
and curl identities; the kernel **aperture** argument on the other hand
works on the original annular workspace, using only sources there.
-/

namespace Call

/-- The corresponding physical potential, in label coordinates. -/
def pot (d : Call I) (σ : Yaw I) : AsymptoticVector3 → AsymptoticVector3 :=
  fun x => ((d.F x)⁻¹)ᵀ *ᵥ d.N σ x

end Call

namespace Loaded

variable {d : Call I} (h : Loaded b d) (σ : Yaw I) {x : AsymptoticVector3}
include h

omit [FarApart] [AddressOK] [Encore] [GridOK] [YardLaws] [Optics] in
lemma pot_inside : MovingDomain.Inside Address.disk waxCore (d.pot σ) := by
  refine MovingDomain.inside_iff.mpr fun x _ hn => ?_
  have hs : x ∉ sparkCore := fun hx => hn
    ⟨PortEnvironment.Shelf.band (yard_band (by norm_num) (spark_work hx)), hx.2⟩
  have hp : d.o.p σ x = 0 := by_contra fun ne => hn ((h.wax.seal σ).inside ne)
  rw [Call.pot, h.dark σ hs, StressInverse.vertical, hp, zero_smul, Matrix.mulVec_zero]

omit [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] in
lemma pot_reg : RegularOn (d.pot σ) Address.disk :=
  have f := (h.full.reg.jacobianWithin_univ h.full.op.isOpen).matInv h.full.det
  f.transpose.mulVec ((h.n_regular σ).mono (subset_univ _))

omit [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] in
lemma pot_curl (hx : x ∈ Address.disk) :
    MovingDomain.curlAt d.S (d.pot σ) x = d.src σ x := by
  have a := h.full
  have n := a.nhds hx
  have p : d.N σ =ᶠ[nhds x]
      (fun y => (jacobianWithin univ d.S y)ᵀ *ᵥ d.pot σ y) := by
    filter_upwards [n] with y hy
    exact (mulVec_invT _ (a.det _ hy).isUnit _).symm
  unfold Call.src Call.F
  rw [ccurl_congr p, a.curl_pull ((h.pot_reg σ).regAt n) hx, mulVec_inv _ (a.det _ hx).isUnit]

lemma potential :
    ccurl univ (MovingDomain.put Address.disk d.S (d.pot σ)) =
      MovingDomain.put workspace d.S (d.src σ) := by
  have hi : MovingDomain.Inside Address.disk workspace (MovingDomain.curlAt d.S (d.pot σ)) := by
    refine MovingDomain.inside_iff.mpr fun x hx hn => ?_
    have hs : x ∉ sparkCore := fun q => hn (spark_work q)
    rw [h.pot_curl σ hx, h.src_zero σ hs]
  rw [h.full.ccurl_put wax_inset (h.pot_reg σ) (h.pot_inside σ),
    ← h.full.put_restrict work_open work_disk hi]
  exact h.sea.put_congr (fun _ _ => rfl) fun _ hx => h.pot_curl σ (work_disk hx)

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [Encore] [GridOK] [YardLaws] [Optics] in
private lemma pot_cost (x) (hx : x ∈ Address.disk) :
    ‖d.pot σ x‖ ≤ rate 492 / d.v.R ^ 2 := by
  rw [Call.pot, ← scale_inv_bar d.v.R, Matrix.transpose_mul, scale_symm,
    ← Matrix.mulVec_mulVec]
  have m := h.N_cost σ x
  trop [h.inv hx, m.1, m.2, h.prices.deep, norm_fwd h.prices.pos (d.N σ x)]

variable [NearlyInternal.ColKernelTheory]

structure Physical (d : Call I) (σ : Yaw I) : Prop where
  reg : Regular (d.u σ)
  speed (y) : ‖d.u σ y‖ ≤ rate 492 / d.v.R ^ 2
  curl : ccurl univ (d.u σ) = MovingDomain.put workspace d.S (d.src σ)
  div : cdiv univ (d.u σ) = 0

lemma field : Physical d σ := by
  have r := h.full.regular_put wax_inset (h.pot_reg σ) (h.pot_inside σ)
  have s := h.full.supp_put wax_inset (h.pot_inside σ)
  have leray : d.u σ = NearlyInternal.cLeray (MovingDomain.put Address.disk d.S (d.pot σ)) := by
    change NearlyInternal.cBs (MovingDomain.put workspace d.S (d.src σ)) = _
    rw [← h.potential, NearlyInternal.cBs_ccurl r s]
  constructor
  · rw [leray]
    exact NearlyInternal.cLeray_op.reg r s
  · rw [leray]
    exact NearlyInternal.cLeray_op.contraction r s
      (MovingDomain.put_norm_le (by trop [h.prices.pos]) (h.pot_cost σ))
  · rw [leray, NearlyInternal.ccurl_cLeray r s, h.potential]
  · rw [leray, NearlyInternal.cdiv_cLeray r s]

lemma grad (y) : ‖jacobianWithin univ (d.u σ) y‖ ≤ rate 491 / d.v.R := by
  have r := h.sea.regular_put spark_inset ((h.eye.book.rules h.src_good).reg σ) (h.src_inside σ)
  have s := h.sea.supp_put spark_inset (h.src_inside σ)
  have n : 0 ≤ rate 491 / d.v.R := by trop [h.prices.pos]
  rw [Matrix.norm_le_iff n]
  intro i j
  change ‖dirDerivWithin univ (asymptoticUnitVec j) (d.u σ) y i‖ ≤ _
  exact (norm_le_pi_norm _ _).trans
    ((NearlyInternal.dirDerivWithin_cBs_op j).contraction r s
      (MovingDomain.put_norm_le n (fun _ => h.src_cost σ)) y)

/-! ## Small cost for both Picard drives -/

lemma torque_small (hx : x ∈ workspace) :
    rebate⁻¹ • d.o.a • d.torque σ x ∈ purse d.v.R := by
  apply mem_purse h.prices.pos
  simp only [Call.torque, Call.onDeck, Function.comp_apply]
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← scale_symm,
    ← Matrix.transpose_mul]
  change ‖rebate⁻¹ • d.o.a • ((d.bar x)ᵀ *ᵥ _)‖ ≤ _
  trop [h.feedback, rebate_norm, h.bar (work_disk hx), h.src_cost σ hx,
    (h.field σ).speed (d.S x), h.prices.deep]

lemma helm_small (hx : x ∈ workspace) :
    rebate⁻¹ • d.helm σ x ∈ reach d.v.R := by
  apply mem_reach h.prices.pos
  simp only [Call.helm, Call.onDeck, Function.comp_apply]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_inv_rev]
  change ‖rebate⁻¹ • ((d.bar x)⁻¹ *ᵥ _)‖ ≤ _
  trop [rebate_norm, h.inv (work_disk hx), (h.field σ).speed (d.S x), h.prices.pos]

end Loaded

/-!
## Families through momentum calls

* Joint regularity: includes near-internality as needed for
  integration of histories.
* Dependence on analytic discs: even a query off-chart works if the
  query point tracks the sources well enough (relative condition).
-/

section Families

variable {P : Type} {P₀} [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]

/-- A regular family of pitch samples. -/
structure Survey (b : Banner I J) (U : Set P) (k : P → Call I) (σ : P → Yaw I) : Prop where
  op : OpenRep U
  load {p : P} : p ∈ U → Loaded b (k p)
  reg : RegularOn (fun x => (k x.1).S x.2) (U ×ˢ workspace)
  n : RegularOn (fun x => (k x.1).N (σ x.1) x.2) (U ×ˢ workspace)

namespace Survey

variable [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P] {U : Set P} {k : P → Call I} {σ : P → Yaw I}
variable (h : Survey b U k σ)
include h

omit [Encore] [GridOK] [Optics] [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P] in
lemma move : MovingDomain.Move (U ×ˢ workspace) (fun x => (k x.1).S x.2) where
  op := h.op.prod work_open
  reg := h.reg
  inj _ _ hx _ hy := (h.load hx.1).sea.inj hx.2 hy.2
  vol _ hx := (h.load hx.1).sea.vol _ hx.2
  det _ hx := (h.load hx.1).sea.det _ hx.2

omit [Encore] [GridOK] [Optics] [FiniteDimensional 𝓡 P] in
lemma src : RegularOn (fun x => (k x.1).src (σ x.1) x.2) (U ×ˢ workspace) :=
  h.move.reg_frame.mulVec (h.n.frame h.move.isOpen).axial

omit [FiniteDimensional 𝓡 P] [Optics] in
lemma lading : MovingDomain.Lading U (U ×ˢ workspace) (fun x => (k x.1).src (σ x.1) x.2) :=
  (Inlage.prod h.op work_open spark_inset).lading h.src
    (fun _ hx n => ⟨hx.1, (h.load hx.1).src_inside _ hx.2 n⟩)

omit [Encore] [GridOK] [Optics] [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P] in
lemma emit {x : P × AsymptoticVector3} (hx : x.1 ∈ U) :
    (k x.1).u (σ x.1) x.2 = MovingDomain.emitOp NearlyInternal.cBs (U ×ˢ workspace)
      (fun x => (k x.1).S x.2) (fun x => (k x.1).src (σ x.1) x.2) x := by
  change _ = NearlyInternal.cBs (MovingDomain.denPush (MovingDomain.fibre (U ×ˢ workspace) x.1)
    (k x.1).S ((k x.1).src (σ x.1))) x.2
  rw [MovingDomain.fibre_prod_of_mem hx, (h.load hx).sea.denPush_eq]
  rfl

variable [NearlyInternal.ColKernelTheory]

section

omit [Optics]

lemma u : RegularOn (fun x => (k x.1).u (σ x.1) x.2) (U ×ˢ univ) :=
  (COp.reg_emitOp NearlyInternal.cBs_op h.move.toTravel h.lading).congr (fun _ hx => h.emit hx.1)

lemma deck : RegularOn (fun x => (k x.1).onDeck (σ x.1) x.2) (U ×ˢ workspace) :=
  h.u.comp h.move.reg_along (fun _ hx => ⟨hx.1, trivial⟩)

lemma torque : RegularOn (fun x => (k x.1).torque (σ x.1) x.2) (U ×ˢ workspace) :=
  h.move.reg_frame.transpose.mulVec (h.deck.cross h.src)

lemma helm : RegularOn (fun x => (k x.1).helm (σ x.1) x.2) (U ×ˢ workspace) :=
  h.move.reg_inv.mulVec h.deck

end

end Survey
end Families

/-! ## Through time -/

omit [Hall] [AddressOK] [Day] [JoinedLayer.Page] [Material.Farm] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [Encore] [Act] [GridOK] [YardLaws] [Optics] in
lemma purse_norm {v : Voyage} (hv : Afloat v) {x} (hx : x ∈ purse v.R) : ‖x‖ ≤ 1 := by
  rw [norm_asymptoticVector3]
  trop [hx.1, hx.2, hv.deep]

structure Staged (b : Banner I J) (v : Voyage) (o : Order I)
    (m : Scroll I) : Prop extends Ready b v o where
  state : Funded spanT v.leg (stage I) (Charged b v.Z v.R) m

variable {v : Voyage}

namespace Staged

variable {o : Order I} {m : Scroll I} (h : Staged b v o m)
include h

omit [FarApart] [Hall] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] [YardLaws] [Optics] in
lemma load {t} (ht : t ∈ v.leg.J) : Loaded b (today v o m t) :=
  ⟨h.toReady, ht, h.state.spent ht⟩

omit [Hall] [AddressOK] [JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] in
lemma reg : RegularOn m (v.leg.J ×ˢ stage I) :=
  have eye := h.named.lens h.afloat.wax
  (h.state.tame h.afloat.time (stageRegion h.afloat.zpos)
    (fun _ g => tame_of_good eye g.good zero_le_one
      (fun _ hx => purse_norm h.afloat (g.bound _ hx)))).reg

omit [Encore] [GridOK] in
lemma survey :
    Survey b (v.leg.J ×ˢ univ) (today v o m ∘ Prod.fst) Prod.snd where
  op := h.afloat.time.op.prod .univ
  load ht := h.load ht.1
  reg := h.afloat.seaMove.reg.comp
    (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ hx => ⟨hx.1.1, hx.2⟩)
  n :=
    have eye := h.named.lens le_rfl
    have q := (eye.book.rules h.wax.good).joint
    (((q.comp (RegularOn.id.fst.snd.prod RegularOn.id.snd) (fun _ hx => ⟨hx.1.2, hx.2⟩)).smul
      (RegularOn.const (asymptoticUnitVec 2))).add
      (h.reg.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd))
        (fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩))).congr
      (fun _ hx => Call.N_apply _ _ hx.2)

end Staged

/-! ## Plotted calls -/

abbrev test (v : Voyage) (o : 𝓡 → Order I) (t d : 𝓡) (m : 𝓡 → State I)
    (z : 𝓡) : Call I :=
  ⟨v, o z, t + z * d, m z⟩

structure Line (b : Banner I J) (v : Voyage) (o : 𝓡 → Order I)
    (t d : 𝓡) (u : 𝓡 → State I) : Prop extends Trial b v o where
  date : t ∈ v.leg.J
  step : ‖d‖ ≤ spanT
  state : Lubric (stage I) (Charged b v.Z v.R) u

namespace Line

variable {o : 𝓡 → Order I} {t d : 𝓡} {m : 𝓡 → State I} (h : Line b v o t d m)
include h

local notation "k" => test v o t d m

omit [FarApart] [Hall] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] [YardLaws] [Optics] in
lemma load {z} (hz : ‖z‖ < 1) : Loaded b (k z) :=
  ⟨h.ready hz, (h.ready hz).afloat.time.move h.date h.step hz, h.state.mem hz⟩

omit [FarApart] [Hall] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] [YardLaws] [Optics] in
lemma afloat : Afloat v := (h.ready (z := 0) (by simp)).afloat

variable (σ : Yaw I) {x : AsymptoticVector3}

omit [Encore] [GridOK] [Optics] in
lemma s (hx : x ∈ workspace) : Disc (fun z => (k z).S x) := by
  change Disc (fun z => v.S (t + z * d, x))
  have s := Helm.seaworthy h.afloat
  simpa using (s.discs (x := (t, x)) ⟨h.date, hx⟩ (s.broad_date h.step)).disc

omit [Encore] [GridOK] [Optics] in
lemma frame (hx : x ∈ workspace) : Disc (fun z => (k z).F x) :=
  Disc.cjac (mem_of_superset (work_open.isOpen.mem_nhds hx) (fun _ hy => h.s hy))
    (fun _ hz => ((h.load hz).sea.reg.regAt (work_open.isOpen.mem_nhds hx)))

omit [FarApart] [Hall] [AddressOK] [JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Encore] [GridOK] [YardLaws] [Optics] in
lemma n (hx : x ∈ workspace) : Disc (fun z => (k z).N σ x) :=
  (((h.p σ _ hx).smul (.const _)).add (h.state.plot _ ⟨trivial, hx⟩)).congr
    (fun z _ => ((k z).N_apply σ hx).symm)

omit [Encore] [GridOK] in
lemma src (hx : x ∈ workspace) : Disc (fun z => (k z).src σ x) := by
  have hx' := work_open.isOpen.mem_nhds hx
  have j := Disc.cjac (f := fun z => (k z).N σ)
    (mem_of_superset hx' (fun _ hy => h.n σ hy))
    (fun _ hz => ((h.load hz).n_regular σ).regAt univ_mem)
  simp only [Call.src, ccurl_eq_axial]
  refine (h.frame hx).mulVec (Disc.pi fun i => ?_)
  simp_rw [axial_apply]
  exact (j.entry _ _).sub (j.entry _ _)

omit [Encore] [GridOK] in
lemma survey : Survey b {z | ‖z‖ < 1} k (fun _ => σ) where
  op := by simpa [Metric.ball] using OpenRep.ball (0 : 𝓡) 1
  load := h.load
  reg := Disc.joint work_open (fun _ hz => (h.load hz).sea.reg) (fun _ => h.s)
  n := Disc.joint work_open (fun _ hz => ((h.load hz).n_regular σ).mono (subset_univ _))
    (fun _ => h.n σ)

variable [NearlyInternal.ColKernelTheory]

lemma velocity {q} (g : Query v t d q) : Disc (fun z => (k z).u σ (q z)) := by
  have w := h.survey σ
  have oz : ‖(0 : 𝓡)‖ < 1 := by simp
  have step := h.load oz
  have r : RegularOn q {z | ‖z‖ < 1} :=
    (Disc.joint OpenRep.univ (fun z _ => RegularOn.const (q z)) (fun _ _ => g.disc)).comp
      (RegularOn.id.prod (.const (0 : 𝓡))) (fun _ hz => ⟨hz, trivial⟩)
  have c (y) (hy : y ∈ workspace) : BDisc (fun z => (k z).src σ y) (rate 491 / v.R) :=
    (h.src σ hy).bdisc fun _ hz => (h.load hz).src_cost σ hy
  refine (MovingDomain.door_cBs.cargo.bdisc_emit w.move.toTravel w.lading r
    (fun y hy => by rw [w.move.vol (0, y) ⟨oz, hy⟩, norm_one])
    (by trop [h.afloat.pos]) (show (0 : ℝ) ≤ 1 from zero_le_one) c ?_).disc.congr
      (fun z hz => (w.emit (x := (z, q z)) hz).symm)
  rintro y hy ⟨z, hz, ne⟩
  have hx := (h.load hz).src_inside σ hy ne
  constructor
  · refine (g.disc.sub (h.s hy)).bdisc fun u hu => ?_
    change ‖q u - v.S (t + _, y)‖ ≤ ‖q 0 - v.S (t + 0 * d, y)‖
    rw [zero_mul, add_zero]
    exact g.range hu y hx
  · change ‖q 0 - (k 0).S y‖ ^ 1 ≤ _
    have le : ‖(k 0).S y‖ ≤ 1 := step.clarity.size (work_disk hy)
    trop [le, g.unit oz]

lemma deck (hx : x ∈ workspace) : Disc (fun z => (k z).onDeck σ x) := by
  refine h.velocity σ (q := fun z => v.S (t + z * d, x)) ?_
  refine ⟨h.date, h.step, h.s hx, fun hz => (h.load hz).clarity.size (work_disk hx), ?_⟩
  intro z hz y hy
  rw [zero_mul, add_zero]
  have s := Helm.seaworthy h.afloat
  simpa using (s.pair h.date hx (spark_work hy) (s.broad_date h.step)).norm_le hz

lemma torque (hx : x ∈ workspace) : Disc (fun z => (k z).torque σ x) :=
  (h.frame hx).transpose.mulVec ((h.deck σ hx).cross (h.src σ hx))

lemma helm (hx : x ∈ workspace) : Disc (fun z => (k z).helm σ x) :=
  have i : Disc (fun z => ((k z).F x)⁻¹) :=
    (h.frame hx).adjugate.congr (fun _ hz => (inv_of_det_one ((h.load hz).sea.vol x hx)).symm)
  i.mulVec (h.deck σ hx)

end Line
end Ballast
end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
