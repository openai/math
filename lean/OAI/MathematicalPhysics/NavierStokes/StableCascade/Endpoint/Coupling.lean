module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Voices
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.BetweenCellAndMaterialCoordinates
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Material

/-!
# Reproducing the measured interactions

The analogue of Paper IV eq:CA8, eq:CA9 and (before any moment
expansion) eq:CA-bilinear. Exact here, also for the variation.
Like our kernels the entries already absorb the factor 4π.

Two coordinate systems: material labels (the observation), and
booked cells (where marker data and variations are prescribed).
Points in a cell move relative to material labels, but for this
calculation we work at a fixed time. Their physical (i.e., aperture
space) placements are fixed under variation.

* `dK_eq`: under variation the kernel in labels sees a transport
  correction at each endpoint.
* `variation_eq`: on testing the source this cancels with the
  corresponding part of the test's own variation, leaving just
  a receiver-side bracket (and the clock rate term).
* `source_row`: physical velocity via duality against compact
  vorticity. Test by potential; explicit potential of a Hessian
  row uses the Biot–Savart kernel.
* `heard_eq`: pulling to the receiver cell cancels the remaining
  bracket; the receiver therefore senses precisely the source's
  physical emission.
* `couple`: hence our voices couple to the measurements.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer MaterialKernel Observer ChronologicalExpansion Filter
open Set Metric
open SensingAperture hiding buffer Sol center
open scoped FastNormed FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

section
variable [Scale]

open Function
open Motion (mat_zero affine_zero)
open Frozen (reg_hessian)
open Controls (jac_affine regular_affine pair_ne)

/-! ## Covariance under relabeling -/

lemma adj {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {x v : X} {f : X → AsymptoticMatrix3} {B : AsymptoticMatrix3}
    (hf : HasRegularDerivAlongAt x v f (f x * B)) (det : (f x).det = 1) (tr : B.trace = 0) :
    HasRegularDerivAlongAt x v (fun z => (f z).adjugate) (-(B * (f x).adjugate)) := by
  have g := hf.transpose
  rw [Matrix.transpose_mul] at g
  have k := g.adjugate_advect (by rwa [Matrix.trace_transpose])
    (by rw [Matrix.det_transpose, det]; exact one_ne_zero)
  simpa only [← Matrix.adjugate_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose] using k.transpose

def krow (m : Motion) (l : Fin 3) (t : 𝓡) (x y : AsymptoticVector3) := (m.K t x y).row l
def jrow (m : Motion) (l : Fin 3) (t : 𝓡) (x y : AsymptoticVector3) := (J m t x y).row l

namespace Run
variable [Params] [FarApart] {C : SimultaneousObservation.Params} {d : Run C}
  {t : 𝓡} {x y : AsymptoticVector3}

abbrev Jθ (d : Run C) (t : 𝓡) := jacobianWithin univ (pull d.m t)

namespace OK
variable (h : d.OK) (ht : t ∈ d.m.I)
include h ht

/-- Negative pull (`-θ`) is the label variation at fixed placement.
Indeed `θ` is the label field corresponding via `A` to the variation
of physical placement at fixed labels. -/
lemma still (hx : x ∈ a.domain) :
    HasRegularDerivAlongAt (0, x) (1, -pull d.m t x) (uncurry (d.m.affine t)) 0 := by
  have r : RegularAt (uncurry (d.m.affine t)) (0, x) :=
    (regular_affine h.controls (.const t) RegularOn.id.fst RegularOn.id.snd).regAt univ_mem
  refine ⟨r, (Material.rate_eq (u := -pull d.m t) r).trans ?_⟩
  have e : HasRegularDerivAlongAt 0 1 (fun s => d.m.affine t s x) (d.m.Y t x) := by
    unfold Motion.affine
    refine ((HasRegularDerivAlongAt.const _).add (HasRegularDerivAlongAt.id.smul (.const _))).of_eq ?_
    simp
  rw [e.eqn, Pi.neg_apply, dirDerivWithin_neg_dir, ← jacobianWithin_mulVec,
    jac_affine h.controls, mat_zero, pull,
    mulVec_adj_cancel (h.controls.det _ ht _ hx), add_neg_cancel]

/-- Differentiating spatially: the varying label Jacobian at a fixed
physical point picks up a right factor `Jθ`; hence its inverse picks
up a left factor `-Jθ`. -/
lemma fixed_adj (hx : x ∈ a.domain) :
    HasRegularDerivAlongAt (0, x) (1, -pull d.m t x) (fun q => (d.m.mat t q.1 q.2).adjugate)
      (-(d.Jθ t x * (d.m.mat t 0 x).adjugate)) := by
  let f := d.m.affine t
  let u := -pull d.m t
  have r : RegularAt (uncurry f) (0, x) := (h.still ht hx).reg
  have hm : d.m.mat t = fun s => jacobianWithin univ (f s) :=
    funext fun _ => funext fun _ => (jac_affine h.controls ..).symm
  have rp : RegularAt (pull d.m t) x :=
    Material.slice (f := pull d.m) (h.regular_pull.regAt univ_mem)
  have e : Material.rate 0 u f =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem ((test_open vpos).mem_nhds (center vpos)) fun _ hz =>
      (h.still ht (domain_wide hx hz)).eqn
  have e₀ : jacobianWithin univ (Material.rate 0 u f) x = 0 := by
    rw [jacobianWithin_congr e, jacobianWithin_const_univ]
  have en : jacobianWithin univ u x = -d.Jθ t x := by
    ext i j; exact congrFun (rp.cdr.dirDerivWithin_neg (asymptoticUnitVec j)) i
  refine adj (f := uncurry (d.m.mat t)) ?_
    (by simpa [uncurry, mat_zero] using h.controls.det _ ht _ hx)
    (h.mirrors.sol_pull _ (h.inTimes ht) _ hx)
  rw [hm]
  refine ⟨Material.spatial_jacobianWithin r,
    (Material.rate_jacobianWithin (u := u) rp.neg r).trans ?_⟩
  rw [e₀, en, zero_sub, mul_neg, neg_neg]
  rfl

lemma fixed_pair (g : Far a x y) :
    HasRegularDerivAlongAt (0, x, y) (1, -pull d.m t x, -pull d.m t y)
      (fun q => d.m.twoPoint t q.1 q.2.1 q.2.2)
      (-(d.Jθ t x * d.m.K t x y) + -(d.m.K t x y * (d.Jθ t y)ᵀ)) := by
  have i := HasRegularDerivAlongAt.id (x := ((0 : 𝓡), x, y)) (v := (1, -pull d.m t x, -pull d.m t y))
  have l := i.fst.prod i.snd.fst
  have r := i.fst.prod i.snd.snd
  have a₁ := (h.fixed_adj ht g.rx).comp (x := (0, x, y)) l
  have a₂ := (h.fixed_adj ht g.tx).comp (x := (0, x, y)) r
  have b := (((h.still ht g.rx).comp (x := (0, x, y)) l).sub
    ((h.still ht g.tx).comp (x := (0, x, y)) r)).after colHessian
    (reg_hessian.regAt (isOpen_ne.mem_nhds (pair_ne h.controls ht g.pairs)))
  rw [sub_self, dirDerivWithin_zero_dir] at b
  refine ((a₁.matMul b).matMul a₂.transpose).of_eq ?_
  simp only [mul_zero, add_zero, neg_mul, Matrix.transpose_neg, mul_neg,
    Matrix.transpose_mul, Motion.K, Motion.twoPoint, Matrix.mul_assoc, uncurry]

lemma dK_eq (g : Far a x y) :
    d.m.dK t x y =
      dirDerivWithin univ (pull d.m t x, 0) (uncurry (d.m.K t)) (x, y) - d.Jθ t x * d.m.K t x y +
      (dirDerivWithin univ (pull d.m t y) (d.m.K t x) y - d.m.K t x y * (d.Jθ t y)ᵀ) := by
  have b := h.fixed_pair ht g
  let v := pull d.m t x
  let w := pull d.m t y
  have pair := (h.venue.pair_K ht g).centerJet.reg
  have e := b.eqn
  rw [b.reg.dirDerivWithin_pair] at e
  change d.m.dK t x y + dirDerivWithin univ (-(v, w)) (uncurry (d.m.K t)) (x, y) = _ at e
  rw [dirDerivWithin_neg_dir, ← sub_eq_add_neg, sub_eq_iff_eq_add,
    dirDerivWithin_prod_dir, ← pair.dirDerivWithin_right] at e
  rw [e]
  abel

/-- Adding a bracket swallows the transport term in the second variable. -/
lemma row_covariance (g : Far a x y) (l) :
    (jrow d.m l t x + br (krow d.m l t x) (pull d.m t)) y =
      (curry (dirDerivWithin univ (pull d.m t x, 0) (fun p => (uncurry (d.m.K t) p).row l)) x -
        (∑ m, d.Jθ t x l m • krow d.m m t x) + d.m.clock t • krow d.m l t x) y := by
  have L := (h.venue.pair_K ht g).centerJet.reg
  have R := (h.venue.test_K ht g).centerJet.reg
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    jrow, Observer.J, Function.curry, br]
  unfold krow
  rw [h.dK_eq ht g, L.cdr.dirDerivWithin_row,
    jacobianWithin_mulVec univ (fun y => (d.m.K t x y).row l),
    R.cdr.dirDerivWithin_row]
  simp only [row_add, row_sub, row_smul, row_mul, Matrix.vecMul_transpose, Jθ]
  rw [Matrix.vecMul_eq_sum]
  simp only [Matrix.row]
  abel

end OK

/-! ## Emission -/

/-- Velocity contribution of a source packet. -/
def pulse (d : Run C) (j : Ultra C.ColIx) (t : 𝓡) (Z : Plume)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun l => d.c.H * source (d.T (d.c.tx j) t (krow d.m l t x)) Z

/-- Setup at a separated pair of markers. -/
structure Link (d : Run C) (p : Voices C) (i : Ultra C.Row) (j : Ultra C.ColIx) :
    Prop extends d.OK where
  actual : Actual d p
  choir : Choir d.m d.c.tx d.c.tx3 p.tx
  far : Far a (d.c.rx i) (d.c.tx j)

namespace Link
variable {p : Voices C} {i : Ultra C.Row} {j : Ultra C.ColIx}
  (h : d.Link p i j) (ht : t ∈ d.m.I)
include h ht

lemma base_eq (hx : x ∈ patch (d.c.rx i)) :
    voiceEmit d.m (p.tx j) t x = d.pulse j t (stem (d.r.tx j t)) x := by
  funext l
  have hv := ((h.venue.pair_K ht h.far).row l).right hx
  exact congrArg Prod.fst (h.actual.tx _ _ ht hv.toGrain)

lemma variation_eq (hx : x ∈ patch (d.c.rx i)) :
    let E := voiceEmit d.m (p.tx j) t
    dotVoiceEmit d.m (p.tx j) t x + br E (pull d.m t) x =
      d.pulse j t (tip (d.r.tx j t)) x + d.m.clock t • E x := by
  intro E
  funext l
  let k m := krow d.m m t x
  let b := br (k l) (pull d.m t)
  let s := p.tx j t
  let r := d.pulse j t (tip (d.r.tx j t)) x l
  have base := (((h.venue.pair_K ht h.far).row l).right hx).toGrain
  -- Split variation of voice into testing the bracket with θ, and testing varied data.
  have var : (s (k l)).2 = (s b).1 + r := by
    have e := congrArg Prod.fst (h.actual.tx _ _ ht
      ((h.tx j).tip_test (h.inTimes ht) base))
    change (s b).1 = _ at e
    rw [e]
    exact (congrArg Prod.snd (h.actual.tx _ _ ht base)).trans (mul_add _ _ _)
  -- Apply voice to row covariance equation at the source.
  have eq := congrArg Prod.fst (h.choir.congr j ht (fun _ hy =>
    h.row_covariance ht ((h.far.left hx).right hy) l))
  simp only [map_add, map_sub, map_sum, map_smul, Prod.fst_add, Prod.fst_sub, Prod.fst_sum] at eq
  change (s (jrow d.m l t x)).1 + (s b).1 =
    _ - (d.Jθ t x *ᵥ E x) l + d.m.clock t * (E x l) at eq
  -- Differentiate the emission in the receiver variable.
  have dif := h.choir.diff_emit j ht h.venue (h.far.left hx) (pull d.m t x) l
  rw [← dif] at eq
  rw [br, jacobianWithin_mulVec _ E]
  change (s (k l)).2 + (s (jrow d.m l t x)).1 + (_ - _) = r + _
  rw [var, add_comm _ r, add_assoc r, add_comm (s b).1, eq]
  simp only [Jθ, E, Pi.smul_apply, smul_eq_mul]
  abel

end Link
end Run

/-! ## Physical computation -/

open Deletion

section
variable {x y : AsymptoticVector3}

def potential (x d y : AsymptoticVector3) :=
  colForce (x - y) ⨯₃ d

lemma reg_potential (x d : AsymptoticVector3) :
    RegularOn (potential x d) {y | x - y ≠ 0} :=
  (reg_colForce ((RegularOn.const x).sub .id) (fun _ h => h)).cross (.const d)

lemma curl_potential (h : x - y ≠ 0) (d) :
    ccurl univ (potential x d) y = colHessian (x - y) *ᵥ d := by
  let w z := colForce (x - z)
  have dw (v) : HasRegularDerivAlongAt y v w (colHessian (x - y) *ᵥ v) := by
    simpa only [zero_sub, Matrix.mulVec_neg, neg_neg] using
      (((HasRegularDerivAlongAt.const (x := y) (v := v) x).sub HasRegularDerivAlongAt.id).colForce h)
  have jac : jacobianWithin univ w y = colHessian (x - y) :=
    Matrix.ext_of_mulVec_single fun _ => (jacobianWithin_mulVec ..).trans (dw _).eqn
  refine (Material.curl_cross (dw 0).reg (.const d)).trans ?_
  rw [(dw _).eqn, ← trace_jacobianWithin, jac, trace_colHessian]
  simp only [dirDerivWithin_const, cdiv_const, zero_smul, sub_zero]

variable [Params]

/-- Hessian row as source test on an affinely placed packet.
Pull back a potential, using curl covariance and independence
of the choice of potential. -/
lemma source_row {Y f Z : Plume} {A : AsymptoticMatrix3} (d : AsymptoticVector3)
    (r : Regular Y) (jac : ∀ v, jacobianWithin univ Y v = A)
    (ne : ∀ v ∈ buffer, x - Y v ≠ 0)
    (hz : Wick Z)
    (eq : ∀ v ∈ buffer, f v = A.adjugate *ᵥ colHessian (x - Y v) *ᵥ d)
    (hs : Spaceable (fun v => (A *ᵥ Z v) ⨯₃ colForce (x - Y v))) :
    source f Z = d ⬝ᵥ spaceIntegral (fun v => (A *ᵥ Z v) ⨯₃ colForce (x - Y v)) := by
  let w v := (jacobianWithin univ Y v)ᵀ *ᵥ potential x d (Y v)
  have rw' : RegularOn w buffer :=
    ((r.jacobianWithin_univ isOpen_univ).mono (subset_univ _)).transpose.mulVec
      ((reg_potential x d).comp (r.mono (subset_univ _)) (fun v => ne v))
  have c : EqOn (ccurl univ w) f buffer := by
    intro v hv
    have o : IsOpen {y | x - y ≠ 0} := isOpen_ne.preimage (by fun_prop)
    refine (ccurl_pull (r.regAt univ_mem)
      ((reg_potential x d).regAt (o.mem_nhds (ne v hv)))).trans ?_
    rw [jac, curl_potential (ne v hv), eq v hv]
  rw [source_potential hz rw' c]
  let L := dotProductBilin 𝓡 𝓡 d
  refine Eq.trans ?_ (spaceIntegral_clm hs L.toContinuousLinearMap)
  refine congrArg spaceIntegral (funext fun v => ?_)
  change w v ⬝ᵥ Z v = d ⬝ᵥ _
  rw [dotProduct_comm]
  unfold w potential
  rw [jac, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← triple_product_permutation]

end

namespace Run.Link
variable [Params] [FarApart] {C : SimultaneousObservation.Params} {d : Run C} {p : Voices C}
  {i : Ultra C.Row} {j : Ultra C.ColIx}
  {t : 𝓡} {u : AsymptoticVector3}
  (h : d.Link p i j) (ht : t ∈ times) (hu : u ∈ buffer)

local notation "X" => d.c.rx i
local notation "Y" => d.c.tx j
local notation "H" => d.c.H

include h ht hu

lemma pulse_formula {Z : Plume} (hz : Wick Z) :
    let x := d.μ X t u
    let A := (d.m.A t x).adjugate
    d.pulse j t Z x = H • (H ^ 3)⁻¹ •
      (A *ᵥ spaceIntegral (emitDensity d.c d.l i j t Z u)) := by
  intro x A
  let a₀ := d.c.point d.l X t u
  let b := d.c.point d.l Y t
  let L := d.c.frame d.l Y t
  have jac v : jacobianWithin univ b v = L := by
    unfold b
    rw [funext (d.c.point_eq d.l Y t)]
    simpa only [sub_zero] using jacobianWithin_affine L 0 (d.l.X t Y) v
  funext l
  -- Recover a component by testing with vector d₀ in physical space.
  let d₀ := (H ^ 3)⁻¹ • A.row l
  have k (v) (hv : v ∈ buffer) :
      d.T Y t (krow d.m l t x) v =
        L.adjugate *ᵥ colHessian (a₀ - b v) *ᵥ d₀ := by
    unfold d₀ A x
    rw [d.T_apply hv, krow, Motion.K, Motion.twoPoint, mat_zero, mat_zero,
      affine_zero, affine_zero, (h.rx i).place ht hu, (h.tx j).place ht hv,
      row_mul, row_mul, Matrix.vecMul_transpose, ← Matrix.mulVec_transpose,
      symm_colHessian, Matrix.mulVec_mulVec, ← (h.tx j).frame_inv ht hv,
      Matrix.inv_def, h.caps.det_frame h.valid (h.tx j).domain ht,
      Ring.inverse_eq_inv, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [pulse, source_row d₀ (d.c.point_regular d.l Y t) jac
    (fun _ => point_sub_ne h.caps h.valid i j ht hu) hz k
    (density_spaceable h.caps h.valid i j ht hz hu)]
  unfold d₀
  rw [smul_dotProduct]
  rfl

/-- After cell pull and multiplication by H this gives exactly the
velocity one marker emits at another, in cell coordinates and
measurement units. -/
lemma material {Z : Plume} (hz : Wick Z) :
    H • (d.T X t (d.pulse j t Z) u) = Deletion.emit d.c d.l i j t Z u := by
  rw [d.T_apply hu, h.pulse_formula ht hu hz,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← (h.rx i).frame_inv ht hu, smul_smul, smul_smul,
    show H * H * (H ^ 3)⁻¹ = H⁻¹ by field_simp [h.caps.H_ne]]
  rfl

/-! ## Coupling -/

omit hu

lemma beta_eq :
    let E := voiceEmit d.m (p.tx j) t
    let D := dotVoiceEmit d.m (p.tx j) t
    let W := d.r.tx j t
    EqOn (H • (d.read X t E + flick (d.read X t D)))
      (beta d.c d.l i j t W) tight := by
  intro E D W
  have z : Lit W := h.anchor.tx.lit (i := (j, t)) ⟨trivial, ht⟩
  have e : d.T X t E = d.T X t (d.pulse j t (stem W)) :=
    d.T_congr (fun _ hv => h.base_eq (h.inI ht) ((h.rx i).wide_μ ht hv))
  have g : d.T X t (D + br E (pull d.m t)) =
      d.T X t (d.pulse j t (tip W) + d.m.clock t • E) :=
    d.T_congr (fun _ hv => h.variation_eq (h.inI ht) ((h.rx i).wide_μ ht hv))
  intro v hv
  have b := tight_subset_buffer hv
  let em := Deletion.emit d.c d.l i j t
  have b₀ : H • d.T X t E v = em (stem W) v := by
    rw [e]; exact h.material ht b z.stem
  apply Prod.ext
  · change H • (d.T X t E v + 0) = _
    rwa [add_zero]
  · change H • (d.T X t (br E _) v + d.T X t D v) =
      em (tip W) v + d.l.clock t • em (stem W) v
    rw [add_comm, ← Pi.add_apply, ← map_add, g, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      smul_add, h.material ht b z.tip, smul_comm H, b₀, h.mirrors.clock ht]

lemma heard_eq :
    heard d.m (p.rx i) (p.tx j) t =
      play (d.r.ell i t) (d.r.rx i t) (beta d.c d.l i j t (d.r.tx j t)) := by
  have e := (h.choir.test_emit j (h.inI ht) h.venue h.far).toGrain
  have b := (h.choir.test_dot j (h.inI ht) h.venue h.far).toGrain
  have ge := (h.rx i).gas ht e
  let B := d.read X t (dotVoiceEmit d.m (p.tx j) t)
  have gb : Gas B := (h.rx i).gas ht b
  have gf : Gas (flick B) := ⟨air_const _, gb.stem⟩
  let W := d.r.rx i t
  have z : Lit W := h.anchor.rx.lit (i := (i, t)) ⟨trivial, ht⟩
  have lens := h.anchor.lens i t ht
  have var : play (d.r.ell i t) W (flick B) = (0, (play (d.r.ell i t) W B).1) := by
    have n : -flick (burn B W) = flick (-burn B W) :=
      both (neg_zero) rfl
    rw [play, burn_flick_left, n]
    exact lens.comm ((Torch.burn gb).lit z).neg
  rw [← play_local z (h.beta_eq ht), lens.play_smul z (ge.add gf),
    lens.play_add z ge gf, var, smul_add,
    heard, h.actual.rx _ _ (h.inI ht) e, h.actual.rx _ _ (h.inI ht) b]
  exact Prod.ext (by simp [W]) rfl

omit ht in
lemma coupling :
    HasCI d.m.t₀ d.m.t₁ (heard d.m (p.rx i) (p.tx j))
      (C.entry d.K i j, C.entry d.dK i j) := by
  have b := h.anchor.signal i j
  rw [← h.mirrors.start, ← h.mirrors.finish] at b
  exact b.congr fun _ ht => (h.heard_eq (h.inTimes (h.venue.interval.subset ht))).symm

end Run.Link
end

/-- Actual voices with the stated control reproduce measurements. -/
public theorem couple [Scale] [Params] [FarApart] {C} {d : Run C} {p : Voices C}
    (h : d.OK) (f : Actual d p) (g : Dynamics d p) : Coupled d p :=
  fun _ _ r => Run.Link.coupling ⟨h, f, g.tx, r⟩

end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
