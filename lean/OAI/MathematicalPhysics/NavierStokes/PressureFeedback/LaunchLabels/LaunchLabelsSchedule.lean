module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.Mark
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.Vacuum


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField HarmonicTransfer BufferedCylinder WindingPlacement Cadence Address Set
open Filter Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise


section

open Function (uncurry)
open Material

variable [Scale]

namespace View

/-- Pulled-back vorticity. -/
def ribbon (v : View) (z : 𝓡 × 𝓡) := ccurl univ (fun x => v.N (z, x))

abbrev band (v : View) (z : 𝓡 × AsymptoticVector3) := v.ribbon (z.1, 0) z.2

/-- The corrected variation impulse on the disk. -/
def circle (v : View) (z : 𝓡 × AsymptoticVector3) :=
  v.δN z + (v.slip z ⨯₃ v.band z)

variable {v w : View} {I : Set 𝓡} {t : 𝓡} {x : AsymptoticVector3} {z : 𝓡 × 𝓡}

/- Helpers for probing in the stress parameter. -/

private lemma probe {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : (𝓡 × 𝓡) × AsymptoticVector3 → X} (r : RegularAt f ((t, 0), x)) :
    RegularAt (fun p => f ((t, p.1), p.2)) (0, x) :=
  r.comp (f := fun p : 𝓡 × AsymptoticVector3 => ((t, p.1), p.2))
    (((RegularAt.const t).prod RegularAt.id.fst).prod RegularAt.id.snd)

private lemma dot_delta {f : (𝓡 × 𝓡) × AsymptoticVector3 → AsymptoticVector3}
    (r : RegularAt f ((t, 0), x)) :
    dirDerivWithin univ (1, 0) (fun p => dirDerivWithin univ ((0, 1), 0) f ((p.1, 0), p.2)) (t, x) =
      dirDerivWithin univ 1 (fun σ => dirDerivWithin univ ((1, 0), 0) f ((t, σ), x)) 0 := by
  rw [(stress_dirDerivWithin (r.cd _)).eqn, r.dirDerivWithin_comm]
  have d : HasRegularDerivAlongAt (t, x) (1, 0) (fun p => ((p.1, (0 : 𝓡)), p.2)) ((1, 0), 0) :=
    (HasRegularDerivAlongAt.id.fst.prod (.const 0)).prod HasRegularDerivAlongAt.id.snd
  exact (d.after _ (r.cd _)).eqn

private lemma u_variation (y : AsymptoticVector3) :
    dirDerivWithin univ 1 (fun σ => v.u (t, σ) y) 0 = v.L.b1 t y := by
  simp only [u, Raw.vel, one_smul, dirDerivWithin_const_add]
  rfl

variable [Params] [Address]

/-- Regular playback with volume preservation. -/
structure Rolling (v : View) (I : Set 𝓡) : Prop extends v.Showing I where
  det {z : _} {x : _} : z ∈ HyperfiniteJoining.scope I → x ∈ disk → (v.F z x).det = 1

namespace Rolling
variable (g : v.Rolling I)
include g

private lemma phys (ht : t ∈ I) (y : AsymptoticVector3) :
    HyperfiniteJoining.scope I ×ˢ univ ∈ 𝓝 ((t, 0), y) :=
  prod_mem_nhds (g.evolve.isOpen.mem_nhds (scope ht zero_tiny)) univ_mem

lemma curl (hz : z ∈ HyperfiniteJoining.scope I) (hx : x ∈ disk) :
    v.F z x *ᵥ v.ribbon z x = (v.L z).ω (v.Y (z, x)) := by
  rw [ribbon, (g.now hz).curl x hx, g.det hz hx, one_smul]

lemma frame_slip (ht : t ∈ I) (hx : x ∈ disk) :
    v.F (t, 0) x *ᵥ v.slip (t, x) = v.δY (t, x) := by
  exact mulVec_adj_cancel (g.det (scope ht zero_tiny) hx) _

variable [Hall] [AddressOK]

lemma joint_open : IsOpen (HyperfiniteJoining.scope I ×ˢ disk) :=
  g.evolve.isOpen.prod AddressOK.region.isOpen

lemma pos_nhd (ht : t ∈ I) (hx : x ∈ disk) : I ×ˢ disk ∈ 𝓝 (t, x) :=
  prod_mem_nhds (g.nhd ht) (disk_nhd hx)

lemma ribbon_reg : RegularOn (uncurry v.ribbon) (HyperfiniteJoining.scope I ×ˢ disk) :=
  (g.n.jacobianWithin_slice g.joint_open).axial

lemma band_reg : RegularOn v.band (I ×ˢ disk) := atstress zero_tiny g.ribbon_reg

lemma δY_reg : RegularOn v.δY (I ×ˢ disk) :=
  atstress zero_tiny (g.y.cds_univ g.joint_open [_])

lemma δN_reg : RegularOn v.δN (I ×ˢ disk) :=
  atstress zero_tiny (g.n.cds_univ g.joint_open [_])

lemma slip_reg : RegularOn v.slip (I ×ˢ disk) :=
  (atstress zero_tiny g.F_reg).adjugate.mulVec g.δY_reg

lemma circle_reg : RegularOn v.circle (I ×ˢ disk) :=
  g.δN_reg.add (g.slip_reg.cross g.band_reg)

/-! ## Curl of the corrected momentum -/

/-- The chart with stress as "time", undoing the chart variation:
there is then no spatial velocity. -/
lemma lab (ht : t ∈ I) (hx : x ∈ disk) :
    Change 0 (fun x => -v.slip (t, x)) (fun _ => 0)
      (fun σ x => v.Y ((t, σ), x)) x := by
  have r {x} (hx : x ∈ disk) := g.y.regAt (g.joint_nhd (scope ht zero_tiny) hx)
  refine ⟨?_, .const _, probe (r hx), ?_⟩
  · exact (slice (f := fun t x => v.slip (t, x))
      (g.slip_reg.regAt (g.pos_nhd ht hx))).neg
  · filter_upwards [disk_nhd hx] with y hy
    rw [rate_eq (f := fun σ x => v.Y ((t, σ), x)) (probe (r hy)),
      (stress_dirDerivWithin (r hy)).eqn,
        dirDerivWithin_neg_dir, ← jacobianWithin_mulVec, g.frame_slip ht hy]
    exact add_neg_cancel _

/-- Two-form rate is precisely curl of the corrected momentum. -/
lemma rate_ribbon (ht : t ∈ I) (hx : x ∈ disk) :
    rateTwo 0 (fun x => -v.slip (t, x)) (fun σ => v.ribbon (t, σ)) x =
      ccurl univ (fun x => v.circle (t, x)) x := by
  let N (σ : 𝓡) (x) := v.N ((t, σ), x)
  have n {x} (hx : x ∈ disk) := g.joint_nhd (scope ht zero_tiny) hx
  have p : RegularAt (uncurry N) (0, x) := probe (g.n.regAt (n hx))
  refine (vort_iff (g.lab ht hx).base
    (probe (g.ribbon_reg.regAt (n hx))) ((slice p).cdiv_ccurl)
    (slice (f := fun t x => v.circle (t, x)) (g.circle_reg.regAt (g.pos_nhd ht hx)))).mp ?_
  refine (p.cdat_ccurl 1).eqn.trans (ccurl_congr ?_)
  filter_upwards [disk_nhd hx] with y hy
  rw [circle, map_neg, LinearMap.neg_apply]
  have d : dirDerivWithin univ 1 (fun σ => uncurry N (σ, y)) 0 = v.δN (t, y) :=
    (stress_dirDerivWithin (g.n.regAt (n hy))).eqn
  rw [d, add_comm (v.δN _), neg_add_cancel_left]

/-- Curl of the corrected momentum gives the observed variation,
not the variation along a label. -/
lemma circle_curl (ht : t ∈ I) (hx : x ∈ disk) :
    v.F (t, 0) x *ᵥ ccurl univ (fun x => v.circle (t, x)) x =
      v.L.omega1 t (v.pos (t, x)) := by
  let W := fun σ => (v.L (t, σ)).ω
  have r : RegularAt (uncurry W) (0, v.pos (t, x)) :=
    probe (g.evolve.reg.fst.regAt (g.phys ht _))
  have d := g.det (scope ht zero_tiny) hx
  have dw : rateTwo 0 (fun _ => 0) W (v.pos (t, x)) = _ := calc
    _ = dirDerivWithin univ 1 (fun σ => W σ (v.pos (t, x))) 0 := by
      rw [rateTwo, dirDerivWithin_const, cdiv_const, zero_smul, add_zero, sub_zero,
        rate_eq r, dirDerivWithin_zero_dir, add_zero]
    _ = v.L.omega1 t (v.pos (t, x)) := rfl
  rw [← g.rate_ribbon ht hx,
    (g.lab ht hx).rateTwo_pull (d.trans_ne one_ne_zero) r, mulVec_adj_cancel d, dw]
  filter_upwards [prod_mem_nhds tiny_near (disk_nhd hx)] with p hp
  have z := scope ht hp.1
  dsimp only [W]
  rw [← g.curl z hp.2, adj_mulVec_cancel (g.det z hp.2)]

lemma band_const {a} (ha : a ∈ I) (ht : t ∈ I) (hx : x ∈ disk) :
    v.band (t, x) = v.band (a, x) :=
  ccurl_congr (eventually_of_mem (disk_nhd hx) fun _ hy => g.impulse hy ha ht)

lemma band_dot (ht : t ∈ I) (hx : x ∈ disk) :
    dirDerivWithin univ (1, 0) v.band (t, x) = 0 := by
  rw [← (g.band_reg.regAt (g.pos_nhd ht hx)).dirDerivWithin_left]
  exact (dirDerivWithin_congr_near
    (eventually_of_mem (g.nhd ht) fun _ h => g.band_const ht h hx) _).trans
    (dirDerivWithin_const ..)

/-! ## Time derivative of the corrected momentum -/

variable [NearlyInternal.ColKernelTheory]

lemma motion_dot (ht : t ∈ I) (hx : x ∈ disk) :
    dirDerivWithin univ (1, 0) v.δY (t, x) = v.L.b1 t (v.pos (t, x)) +
      dirDerivWithin univ (v.δY (t, x)) (v.u (t, 0)) (v.pos (t, x)) := by
  let U := fun σ => v.u (t, σ)
  have r : RegularAt (uncurry U) (0, v.pos (t, x)) :=
    probe (g.u_reg.regAt (g.phys ht _))
  have d := g.y.regAt (g.joint_nhd (scope ht zero_tiny) hx)
  rw [← u_variation, ← rate_eq (u := fun _ => v.δY (t, x)) r]
  refine (dot_delta d).trans ?_
  refine (dirDerivWithin_congr_near ?_ _).trans
    ((HasRegularDerivAlongAt.id.prod (stress_dirDerivWithin d)).after _ r).eqn
  filter_upwards [tiny_near] with σ hs
  exact (g.now (scope ht hs)).speed x hx

lemma frame_dot (ht : t ∈ I) (hx : x ∈ disk) :
    dirDerivWithin univ (1, 0) (fun z => v.F (z.1, 0) z.2) (t, x) =
      jacobianWithin univ (v.u (t, 0)) (v.pos (t, x)) * v.F (t, 0) x := by
  have d := (atstress zero_tiny g.F_reg).regAt (g.pos_nhd ht hx)
  refine (d.dirDerivWithin_left _).symm.trans ?_
  exact dirDerivWithin_of_hasDerivAt
    (((g.flow zero_tiny).jacobianWithin_deriv g.ord hx ht).hasDerivAt (g.nhd ht))

lemma slip_dot (ht : t ∈ I) (hx : x ∈ disk) :
    v.F (t, 0) x *ᵥ dirDerivWithin univ (1, 0) v.slip (t, x) = v.L.b1 t (v.pos (t, x)) := by
  have n := g.pos_nhd ht hx
  have e : v.δY =ᶠ[𝓝 (t, x)] fun z => v.F (z.1, 0) z.2 *ᵥ v.slip z :=
    eventually_of_mem n fun _ h => (g.frame_slip h.1 h.2).symm
  have d := ((atstress zero_tiny g.F_reg).regAt n).cdr.dirDerivWithin_mulVec
    (g.slip_reg.regAt n).cdr (1, 0)
  dsimp only [uncurry] at d
  rw [← dirDerivWithin_congr_near e, g.motion_dot ht hx, g.frame_dot ht hx] at d
  rw [← Matrix.mulVec_mulVec, g.frame_slip ht hx, jacobianWithin_mulVec, add_comm (v.L.b1 _ _)] at d
  exact add_left_cancel d.symm

omit [NearlyInternal.ColKernelTheory] in
lemma impulse_dot (ht : t ∈ I) (hx : x ∈ disk) :
    dirDerivWithin univ (1, 0) v.δN (t, x) = (v.F (t, 0) x)ᵀ *ᵥ
      (v.L.base t).force (v.pos (t, x)) := by
  let load := fun σ => (v.F (t, σ) x)ᵀ *ᵥ (v.L (t, σ)).force (v.Y ((t, σ), x))
  have n := g.joint_nhd (scope ht zero_tiny) hx
  have r : RegularAt load 0 := by
    have w : RegularAt (fun σ : 𝓡 => (t, σ)) 0 := (RegularAt.const t).prod .id
    have p := w.prod (.const x)
    exact ((g.F_reg.regAt n).transpose.comp (f := fun σ => ((t, σ), x)) p).mulVec
      ((g.evolve.reg_force.regAt (g.phys ht _)).comp
        (f := fun σ => ((t, σ), v.Y ((t, σ), x)))
        (w.prod ((g.y.regAt n).comp (f := fun σ => ((t, σ), x)) p)))
  refine (dot_delta (g.n.regAt n)).trans ?_
  have d := RegularAt.id.cdr.dirDerivWithin_smul r.cdr 1
  rw [dirDerivWithin_id_univ, one_smul, zero_smul, add_zero] at d
  refine (dirDerivWithin_congr_near ?_ _).trans d
  filter_upwards [tiny_near] with σ hs
  exact (g.now (scope ht hs)).dot x hx

/-- Evolution of the corrected momentum: the force and the
velocity-variation cross vorticity, pulled back as one-forms. -/
lemma circle_dot (ht : t ∈ I) (hx : x ∈ disk) :
    dirDerivWithin univ (1, 0) v.circle (t, x) = (v.F (t, 0) x)ᵀ *ᵥ
      ((v.L.b1 t (v.pos (t, x)) ⨯₃ (v.L.base t).ω (v.pos (t, x))) +
        (v.L.base t).force (v.pos (t, x))) := by
  have n := g.pos_nhd ht hx
  have a := g.slip_reg.regAt n
  have b := g.band_reg.regAt n
  have c : v.F (t, 0) x *ᵥ v.band (t, x) = (v.L.base t).ω (v.pos (t, x)) :=
    g.curl (scope ht zero_tiny) hx
  refine ((g.δN_reg.regAt n).cdr.dirDerivWithin_add (a.cross b).cdr (1, 0)).trans ?_
  rw [a.cdr.dirDerivWithin_cross b.cdr, g.band_dot ht hx, map_zero, add_zero, g.impulse_dot ht hx,
    ← c, ← g.slip_dot ht hx, Matrix.mulVec_add,
    cross_mulVec, mulVec_adj_cancel
      (by rw [Matrix.det_transpose]; exact g.det (scope ht zero_tiny) hx),
    add_comm]

end Rolling

variable [Hall] [AddressOK]

lemma Same.circle (e : v.Same w I) (o : I ∈ 𝓝 t) (hx : x ∈ disk) :
    v.circle (t, x) = w.circle (t, x) := by
  have a : v.band (t, x) = w.band (t, x) :=
    ccurl_congr (eventually_of_mem (disk_nhd hx)
      ((e (mem_of_mem_nhds o)).N _ zero_tiny))
  rw [View.circle, View.circle, a, e.δN o hx, e.slip o hx]

lemma Rolling.circle_line (g : v.Rolling I) (ht : t ∈ I) (h : v.Flat t) (hx : x ∈ disk) :
    ReferenceMotion.line (v.circle (t, x)) := by
  have r : RegularAt (v.impulse t) x :=
    (g.n.regAt (g.joint_nhd (scope ht zero_tiny) hx)).comp
      (f := fun x => ((t, 0), x)) ((RegularAt.const _).prod .id)
  have zero (i j : Fin 3) (hj : j ≠ 2) :
    dirDerivWithin univ (asymptoticUnitVec i) (v.impulse t) x j = 0 := by
    rw [← r.cdr.dirDerivWithin_apply]
    exact (dirDerivWithin_congr_near (eventually_of_mem (disk_nhd hx)
      fun _ hy => h.vertical _ hy j hj) _).trans (dirDerivWithin_const ..)
  have a : v.band (t, x) 2 = 0 := sub_eq_zero.mpr
    ((zero 0 1 (by decide)).trans (zero 1 0 (by decide)).symm)
  intro i hi
  rw [circle, Pi.add_apply, h.tangent x hx i hi, zero_add, cross_apply]
  fin_cases i <;> simp_all [h.slips x hx]

end View

/-! ## Jet estimates

Here we don't use the transverse or column bounds:
large fixed powers of the depth are acceptable.
-/

open ReferenceMotion (rough small)

variable [Params] [FarApart] {d : ℝ}

/-- Widths requested at output. -/
abbrev basket (d : ℝ) := Geo.cone d small⁻¹ rough⁻¹
private abbrev tax (d : ℝ) := cost * d ^ 10

omit [Scale] in
private lemma tax_ge (h : 1 ≤ d) : 1 ≤ tax d := by trop [h]

omit [FarApart] in
private lemma room (h : 1 ≤ d) {σ : 𝓡} {x : AsymptoticVector3}
    (hs : ‖σ‖ ≤ (tax d)⁻¹) (hx : ‖x‖ ≤ (tax d)⁻¹) :
    ((0, σ), x) ∈ angles d :=
  ⟨⟨mem_closedBall_self (by trop [h]), mem_closedBall_zero_iff.mpr (by trop [h, hs])⟩,
    by trop [h, hx], (norm_le_pi_norm _ _).trans (by trop [h, hx])⟩

omit [Scale] in
private lemma zero_ok {X : Type} [SeminormedAddCommGroup X] (h : 1 ≤ d) : ‖(0 : X)‖ ≤ (tax d)⁻¹ := by
  rw [norm_zero]
  exact inv_nonneg.mpr (zero_le_one.trans (tax_ge h))

private lemma inject (h : 1 ≤ d) (p) :
    PositiveOrderJetBound (basket d) (fun p => ((p.1, 0), p.2)) p (angles d) := by
  have z := room h (zero_ok h) (x := 0) (zero_ok h)
  have sub : basket d ⊆ closedBall (0 : 𝓡) rate⁻¹ ×ˢ rays d :=
    fun _ hv => ⟨mem_closedBall_zero_iff.mpr (hv.1.trans (by trop)),
      Geo.box_mono (one_pos.trans_le h) (by trop) hv.2⟩
  have j := PositiveOrderJetBound.id (x := p) (by exact ⟨z.1.1, z.2⟩) sub
  exact (j.fst.prod (.const _ z.1.2)).prod j.snd

/-- Spatial frame and parameter derivative, at the same coarse cost. -/
private lemma both (h : 1 ≤ d) {f : (𝓡 × 𝓡) × AsymptoticVector3 → AsymptoticVector3} {t x}
    (j : JetBound (angles d) f ((t, 0), x) (tax d)) :
    JetBound (basket d) (fun p => dirDerivWithin univ ((0, 1), 0) f ((p.1, 0), p.2))
      (t, x) (tax d ^ 2) ∧
    JetBound (basket d) (fun p => jacobianWithin univ (fun y => f ((p.1, 0), y)) p.2)
      (t, x) (tax d ^ 2) := by
  have a := one_pos.trans_le (tax_ge h)
  have jac := j.jacobianWithin_slice (inv_pos.mpr a) (fun _ hv => room h (zero_ok h) hv)
  have dir := j.dirDerivWithin_of_cost ((0, 1), 0) a fun _ hv => by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, smul_eq_mul, mul_one]
    exact room h hv.le (zero_ok h)
  rw [div_inv_eq_mul] at jac
  rw [pow_two]
  exact ⟨dir.comp (x := (t, x)) (f := fun p => ((p.1, 0), p.2)) (inject h _),
    jac.comp (x := (t, x)) (f := fun p => ((p.1, 0), p.2)) (inject h _)⟩

namespace View
variable {v : View} {t : 𝓡} {x : AsymptoticVector3}
variable (h : 1 ≤ d) (j : v.Focus d t x)
include h j

lemma Focus.y_jet : JetBound (basket d) v.pos (t, x) rough :=
  (j.position.comp (x := (t, x))
    (f := fun p => ((p.1, 0), p.2)) (inject h _)).mono (by trop)

private lemma frame_jet :
    JetBound (basket d) (fun p => v.F (p.1, 0) p.2) (t, x) (tax d ^ 2) :=
  (both h (j.position.mono (tax_ge h))).2

private lemma slip_jet :
    JetBound (basket d) v.slip (t, x) (tax d ^ 6) := by
  have r : JetBound (basket d) v.δY (t, x) (tax d ^ 2) :=
    (both h (j.position.mono (tax_ge h))).1
  exact ((frame_jet h j).adjugate.mulVec r).mono (by rw [← pow_mul, ← pow_add])

lemma Focus.circle_jet :
    JetBound (basket d) v.circle (t, x) (rough * d ^ 1000000) := by
  obtain ⟨n, m⟩ := both h j.impulse
  refine (n.add ((slip_jet h j).cross m.axial)).mono ?_
  trop [h]

/-- Recover the full jet of the background velocity variation
from `slip_dot`. -/
lemma Focus.credit_jet [Hall] [Address] [AddressOK] [NearlyInternal.ColKernelTheory] {I}
    (g : v.Rolling I) (ht : t ∈ I) (hx : x ∈ disk) :
    JetBound (basket d) (fun p => v.L.b1 p.1 (v.pos p)) (t, x) (rough * d ^ 1000000) := by
  have a := (slip_jet h j).dirDerivWithin_left_one (r := small⁻¹) (by trop)
    (fun _ hv => ⟨hv, Geo.zero_box (one_pos.trans_le h) (by trop)⟩)
  refine (((frame_jet h j).mulVec a).mono ?_).congr ?_
  · trop [h]
  · exact eventually_of_mem (g.pos_nhd ht hx)
      (fun _ l => (g.slip_dot l.1 l.2).symm)

end View
end


section

open Album JoinedLayer
open ReferenceMotion (Playhead rough stage front front_early)
open Material

namespace Bind

variable [Scale] [Address] [Album] {i : ℕ} {x : AsymptoticVector3} {t : 𝓡}

wvariable Day

/-! ## Static impulse -/

section

wvariable Hall

/-- Static base impulse on labels, from root launch. -/
def n : AsymptoticVector3 → AsymptoticVector3 := disk.indicator (origin.impulse rootTime)

lemma n_eq (hx : x ∈ disk) : n x = origin.impulse rootTime x :=
  indicator_of_mem hx _

section
wvariable AddressOK

lemma n_near (hx : x ∈ disk) : n =ᶠ[𝓝 x] origin.impulse rootTime :=
  eventually_of_mem (View.disk_nhd hx) fun _ h => n_eq h

end

wvariable Collection

lemma outer : OpenRep kᶜ := Collection.compact.cSet.openRep_compl

lemma cover (x : AsymptoticVector3) : x ∈ disk ∨ x ∈ kᶜ :=
  (Classical.em (x ∈ k)).imp_left (fun h => Collection.sub h)

lemma n_off (hx : x ∉ k) : n x = 0 := by
  by_cases h : x ∈ disk
  · exact (n_eq h).trans (Collection.support zero_tiny _ h hx).1
  · exact indicator_of_notMem h _

lemma n_line (x) : ReferenceMotion.line (n x) := by
  rcases cover x with h | h
  · rw [n_eq h]
    exact (Collection.programme.flat le_rfl).vertical _ h
  · rw [n_off h]
    exact fun _ _ => rfl

wvariable AddressOK GridOK Routes

lemma n_regular : Regular n := by
  have a : RegularOn (origin.impulse rootTime) disk :=
    (show_path le_rfl).n.comp ((RegularOn.const _).prod .id)
      fun _ h => ⟨scope (start_hours le_rfl) zero_tiny, h⟩
  have b : RegularOn n kᶜ := (RegularOn.const 0).congr fun _ h => n_off h
  exact ((a.congr (fun _ h => n_eq h)).union b AddressOK.region outer).mono fun x _ => cover x

lemma n_jet [Depth₁] [FarApart] (x) : JetBound (closedBall 0 rough⁻¹) n x rough := by
  rcases cover x with h | h
  · have j := Collection.programme.rates le_rfl _ (start_hours le_rfl) _ h
    rw [root_depth] at j
    exact ((j.initial_price.congr (n_near h)).mono_set
      (closedBall_subset_closedBall (by trop))).mono (by trop)
  · refine ((JetBound.const 0).congr (eventually_of_mem (outer.isOpen.mem_nhds h)
      fun _ hy => n_off hy)).mono ?_
    rw [norm_zero]
    exact (Real.exp_pos _).le

end

/-! ## The playback

Fill out the stage view with day-of data.
After the stage we will not need the fields specific to the disk.
-/

wvariable Farm Page

def rest : View where
  H := Page.v
  L := Page.layer
  Y z := Farm.Y (z.1.1, z.2)
  N := 0

open Classical in
def source (i : ℕ) (t : 𝓡) : View := if t ∈ front then view i else rest

def tape (i) := View.sample (source i)

omit [Address] in
lemma cue (i) (ht : t ∈ front) : source i t = view i := ite_eq_left ht

lemma same : (tape i).Same (view i) front :=
  fun _ ht => cue i ht ▸ View.reads (source i) _

/-- Playback in the requested format. -/
def play (i : ℕ) : Playhead where
  y := (tape i).pos
  layer := (tape i).L
  ambient := (tape i).H
  m := (univ ×ˢ disk).indicator (tape i).circle

lemma m_eq (hx : x ∈ disk) : (play i).m (t, x) = (tape i).circle (t, x) :=
  indicator_of_mem (show (t, x) ∈ univ ×ˢ disk from ⟨trivial, hx⟩) _

lemma frame : (play i).F = fun z => (tape i).F (z.1, 0) z.2 := rfl

lemma rear (i) {t} (ht : t ∉ front) : ReferenceMotion.Week.Sync
    (play i) ReferenceMotion.Week.today t ReferenceMotion.work := by
  have e : source i t = rest := ite_eq_right ht
  constructor
  · exact congrArg (fun v => v.H t) e
  · exact fun σ _ => congrArg (fun v => v.L (t, σ)) e
  · exact fun {x} _ => congrArg (fun v => v.pos (t, x)) e

wvariable AddressOK

lemma m_near (hx : x ∈ disk) : (play i).m =ᶠ[𝓝 (t, x)] (tape i).circle :=
  eventually_of_mem (prod_mem_nhds univ_mem (View.disk_nhd hx)) fun _ h => m_eq h.2

wvariable Collection FarApart

abbrev parkBand (i) := LaunchDepth.Track.suffixBand t1 i ∩ front

omit [AddressOK] in
lemma replay (hi : i ≤ t1.m) : (tape i).Same (tape 0) (parkBand i) :=
  fun _ h => (same h.2).trans
    ((Collection.programme.replay hi ⟨h.1, front_early h.2⟩).trans (same h.2).symm)

lemma m_replay (hi : i ≤ t1.m) : EqOn (play i).m (play 0).m ((parkBand i) ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  by_cases h : x ∈ disk
  · have o := (LaunchDepth.Track.open_suffixBand t1 i).inter front_open
    rw [m_eq h, m_eq h]
    exact (replay hi).circle (o.isOpen.mem_nhds ht) h
  · have e (j) : (play j).m (t, x) = 0 := indicator_of_notMem (fun a => h a.2) _
    rw [e, e]

variable [NearlyInternal.ColKernelTheory]
wvariable GridOK Routes

section
variable (hi : i ≤ t1.m)
include hi

lemma stage_stamp (ht : t ∈ stage i) :
    (tape i).Stamp k (origin.impulse rootTime) t :=
  (stamp hi (stage_hours ht)).congr (same ht.2)

lemma rolling : (tape i).Rolling (stage i) :=
  ⟨⟨(same.mono inter_subset_right).works
      ((Collection.programme.works hi).mono (stage_open i).isOpen stage_hours),
    ReferenceMotion.Week.stage_ord i⟩, fun h => (stage_stamp hi h.1).det (slot h)⟩

lemma n_agrees (ht : t ∈ stage i) (hx : x ∈ disk) :
    n =ᶠ[𝓝 x] (tape i).impulse t :=
  eventually_of_mem (View.disk_nhd hx) fun _ h =>
    (n_eq h).trans ((stage_stamp hi ht).impulse h).symm

/-! ## Compact support of momentum -/

lemma m_off (ht : t ∈ stage i) (hx : x ∉ k) : (play i).m (t, x) = 0 := by
  by_cases h : x ∈ disk
  · have u : (tape i).N =ᶠ[𝓝 ((t, 0), x)] fun _ => 0 :=
      eventually_of_mem (prod_mem_nhds
        ((rolling hi).evolve.isOpen.mem_nhds (scope ht zero_tiny))
        (inter_mem (View.disk_nhd h) (outer.isOpen.mem_nhds hx)))
        fun _ q => ((stage_stamp hi q.1.1).support (mem_ball_zero_iff.mp q.1.2) q.2.1 q.2.2).1
    have z : (tape i).band (t, x) = 0 := by
      have p : (tape i).impulse t =ᶠ[𝓝 x] fun _ => 0 :=
        (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually u
      exact (ccurl_congr p).trans (ccurl_const ..)
    rw [m_eq h, View.circle, z, map_zero, add_zero, View.δN,
      dirDerivWithin_congr_near u, dirDerivWithin_const]
  · exact indicator_of_notMem (fun a => h a.2) _

lemma m_reg : RegularOn (play i).m (stage i ×ˢ univ) := by
  have a : RegularOn (play i).m (stage i ×ˢ disk) :=
    (rolling hi).circle_reg.congr fun _ h => m_eq h.2
  have b : RegularOn (play i).m (stage i ×ˢ kᶜ) :=
    (RegularOn.const 0).congr fun _ h => m_off hi h.1 h.2
  exact (a.union b ((stage_open i).prod AddressOK.region)
    ((stage_open i).prod outer)).mono fun p h =>
      (cover p.2).imp (fun l => ⟨h.1, l⟩) (fun l => ⟨h.1, l⟩)

lemma m_line [ReferenceMotion.Days] (x) : ReferenceMotion.line ((play i).m (t1.start i, x)) := by
  have s := (ReferenceMotion.Days.card hi).launch_stage
  rcases cover x with h | h
  · rw [m_eq h]
    exact (rolling hi).circle_line s
      (same.flat (front_open.isOpen.mem_nhds s.2) (Collection.programme.flat hi)) h
  · rw [m_off hi s h]
    exact fun _ _ => rfl

/-! ## Stage estimates -/

lemma speed (ht : t ∈ stage i) (hx : x ∈ disk) :
    dirDerivWithin univ (1, 0) (play i).y (t, x) = (tape i).u (t, 0) ((play i).y (t, x)) := by
  have g := rolling hi
  have r : RegularAt (play i).y (t, x) := (g.chart_reg zero_tiny).regAt (g.pos_nhd ht hx)
  rw [← r.dirDerivWithin_left]
  exact dirDerivWithin_of_hasDerivAt (g.traceY ht zero_tiny hx)

lemma pair (ht : t ∈ stage i) (hx : x ∈ disk) {y} (hy : y ∈ disk) :
    ‖dirDerivWithin univ (1, 0) (play i).y (t, x) - dirDerivWithin univ (1, 0) (play i).y (t, y)‖ ≤
      rough * ‖(play i).y (t, x) - (play i).y (t, y)‖ := by
  rw [speed hi ht hx, speed hi ht hy]
  have p := (rolling hi).now (scope ht zero_tiny)
  exact (p.pair _ _ (p.cage _ hx) (p.cage _ hy)).trans
    (mul_le_mul_of_nonneg_right (by trop) (norm_nonneg _))

lemma ready [Depth₁] (ht : t ∈ stage i) (hx : x ∈ disk) :
    (play i).Ready (d₁ i t) (t, x) := by
  have g := rolling hi
  have d := Depth₁.line.one_le hi t
  have dn := zero_le_one.trans d
  have nonneg j := (fee_pos (one_pos.trans_le d) j).le
  have j := same.focus (front_open.isOpen.mem_nhds ht.2) hx
    (Collection.programme.rates hi t (stage_hours ht) x hx)
  refine ⟨j.y_jet d, ?_, ?_, (j.circle_jet d).congr (m_near hx), j.credit_jet d g ht hx⟩
  · rw [frame]
    exact fun u => (j.cols u).trans (mul_le_mul_of_nonneg_right (by trop) (nonneg _))
  rw [frame]
  intro u h w
  have r := ((atstress zero_tiny g.F_reg).regAt (g.pos_nhd ht hx)).mulVec
    (.const (asymptoticUnitVec w))
  dsimp only [Function.uncurry] at r
  rw [← r.dirDerivWithin_right]
  exact (j.transverse h w).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by trop) dn) (nonneg _))

end

/-! ## Output -/

wvariable Anchor FarmLaw

lemma steps (hi : i ≤ t1.m) : (play i).Steps (stage i) disk where
  evolve := by
    refine (rolling hi).evolve.congr (eqOn_refl ..) (fun p h => ?_) (eqOn_refl ..)
    rw [Page.weight, Collection.one _ h.1.2, mul_one]
  reg := (rolling hi).chart_reg zero_tiny
  speed _ h _ := speed hi h
  snap _ h := (path_snapshot hi (stage_hours h)).congr ReferenceMotion.Week.farm_region.isOpen
    (tiny_near.mono fun _ hs => (same h.2).L _ hs)
    (fun _ hx => (same h.2).pos (work_disk hx))
  cage _ h := ((rolling hi).now (scope h zero_tiny)).cage

wvariable Depth₁ ReferenceMotion.Days

lemma front_law (hi : i ≤ t1.m) : Playhead.FrontLaw i n k (play i) where
  steps := steps hi
  program := fun _ h => (same h.2).H.trans (Collection.programme.ambient hi (stage_hours h))
  one _ h := Collection.one _ h.2
  inj _ h := ((rolling hi).now (scope h zero_tiny)).inj
  det _ h _ := by
    rw [frame]
    exact (rolling hi).det (scope h zero_tiny)
  impulse t h x hx := by
    rw [frame, ccurl_congr (n_agrees hi h hx)]
    exact (rolling hi).curl (scope h zero_tiny) hx
  m_curl t h x hx := by
    have u : (fun x => (play i).m (t, x)) =ᶠ[𝓝 x] fun x => (tape i).circle (t, x) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (m_near hx)
    rw [frame, ccurl_congr u]
    exact (rolling hi).circle_curl h hx
  m_reg := m_reg hi
  m_inside _ h _ ne := by_contra fun hx => ne (m_off hi h hx)
  m_line := m_line hi
  m_dot t h x hx := by
    rw [frame, dirDerivWithin_congr_near (m_near hx)]
    exact (rolling hi).circle_dot h hx
  ready _ h _ := ready hi h
  pair _ h _ hx _ := pair hi h hx

def list : ReferenceMotion.Setlist := ⟨play, n, k⟩

lemma law : list.FrontLaw where
  compact := Collection.compact
  contains := work_parcel
  sub := Collection.sub
  reg := n_regular
  n_inside _ ne := by_contra fun hx => ne (n_off hx)
  n_line := n_line
  n_jet := n_jet
  each := front_law
  replay hi := ⟨fun _ h => (replay hi h).H, (replay hi).layer,
    fun _ h => (replay hi h.1).pos h.2⟩
  m_replay := m_replay
  actual := ⟨fun _ h => (same h.1.2).H.trans (Collection.ambient h),
    fun _ h => (same h.1.1.2).L _ (slot h) |>.trans (Collection.layer h)⟩
  anchor _ h := ((same (i := 0) (Or.inl le_rfl)).pos (work_disk h)).trans
    (park_chart (Nat.zero_le _) h)

end Bind

/-- The reference motion through each winding launch and its continuation. -/
public theorem preset [NearlyInternal.ColKernelTheory] :
    WStep (FarApart GridOK Routes Depth₁ AddressOK Collection Anchor
      FarmLaw Dates ReferenceMotion.Days Evolving Contained Story)
      (ReferenceMotion.Plate ReferenceMotion.Plate.OnScreen : Placard) := by
  filter_upwards
  intros
  let : ReferenceMotion.Plate := ⟨Bind.list⟩
  refine ⟨‹ReferenceMotion.Plate›, ReferenceMotion.Week.finish Bind.law Bind.rear, ⟨?_⟩⟩
  intro i hi x hx
  exact ((Bind.same (i := i) (ReferenceMotion.Days.card hi).launch_stage.2).pos hx).trans
    (Collection.programme.entry hi _ hx)

end

end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
