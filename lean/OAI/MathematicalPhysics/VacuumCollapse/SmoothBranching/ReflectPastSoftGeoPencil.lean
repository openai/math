module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Matching
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Weighted formulas and pencils

We write formulas for `z • γ` and the connection times `z²`, affine
in first derivatives of the metric. Taking one more derivative gives
a formula for the entire lift times `z³`. These are stationary and
smooth in jets.

This also gives us control of straight metric pencils by division.
We identify linearized fields and conclude the basic theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace ADS.Soft.Geo
open scoped VacuumCollapse.Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

namespace Skin
open Geo.Extensions SmoothBranching.Extensions
open scoped PolyFamily VRing
open Recipe
local notation "Mat4" => Mat 4 4

/-! ## Stationarity -/

variable (s : Skin) {x : V 4}

lemma coord_foot (hx : x ∈ s.dom) :
    s.toCoord (s.showP (foot x)) = s.toCoord (s.showP x) := by
  rw [foot_eq, s.toCoord_shift hx]

lemma near_foot (hx : x ∈ s.dom) : s.Near (foot x) = s.Near x := by
  unfold Near
  rw [s.coord_foot hx]

lemma I_foot (x) : ESU.I₀ (s.showP (foot x)) = ESU.I₀ (s.showP x) := by
  rw [foot_eq, s.showP_shift]
  rfl

lemma normal_foot (x) : normal (s.showP (foot x)) = normal (s.showP x) := by
  rw [normal, I_foot]
  rfl

lemma solder_foot (hx : x ∈ s.dom) : s.solderAt (foot x) = s.solderAt x := by
  unfold solderAt coframeAt
  rw [s.coord_foot hx, s.normal_foot]

lemma scale_foot (hx : x ∈ s.dom) : s.scaleAt (foot x) = s.scaleAt x := by
  unfold scaleAt
  rw [s.solder_foot hx, s.normal_foot]

lemma source_foot (hx : x ∈ s.dom) : s.sourceAt (foot x) = s.sourceAt x := by
  unfold sourceAt
  rw [s.solder_foot hx, s.coord_foot hx, s.I_foot, s.jac_foot hx, s.z_foot]

def footL : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
   { toFun := foot
     map_add' x y := by rw [foot, foot, foot, ← tx_add, add_zero]; rfl
     map_smul' a x := by rw [foot, foot, ← tx_smul, mul_zero]; rfl }

lemma contDiff_foot {k : ℕ∞ω} : ContDiff ℝ k foot := footL.contDiff

/-! ## Differentiating a stationary formula -/

section
variable {A B E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def edForm (w : Frm E × Frm (Frm E)) : Two E :=
  d₁ fun i j => w.2 i j - sum4 fun k => ESU.gamma i j k • w.1 k

lemma linear_edForm : IsLinearMap ℝ (edForm (E := E)) := by
  unfold edForm
  poly_fam

/-- Exterior derivative reading a formula in (x, y), with Jacobian `D` of y.
First argument x stands for the foot, so its own Jacobian is foot projection. -/
def readD (f : V 4 × A → Frm E) (x : V 4) (a : A) (D : V 4 →L[ℝ] A) : Two E :=
  edForm (f (x, a), fun i =>
    let v := (s.toCoord (s.showP x)).col i
    fderiv ℝ f (x, a) (foot v, D v))

lemma cd_readD [FiniteDimensional ℝ E]
    {f : V 4 × A → Frm E} {x : B → V 4} {a : B → A} {d : B → V 4 →L[ℝ] A} {b : B}
    (hf : ContDiffAt ℝ ∞ f (x b, a b)) (hm : x b ∈ s.dom)
    (hx : ContDiffAt ℝ ∞ x b) (ha : ContDiffAt ℝ ∞ a b) (hd : ContDiffAt ℝ ∞ d b) :
    ContDiffAt ℝ ∞ (fun t => s.readD f (x t) (a t) (d t)) b := by
  have hi : ContDiffAt ℝ ∞ (fun t i =>
      let v := (s.toCoord (s.showP (x t))).col i
      fderiv ℝ f (x t, a t) (foot v, d t v)) b := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hv := (hx.then_geo (s.coordContDiffAt hm)).matrix_col i
    exact ((hx.prodMk ha).then_geo (hf.fderiv_right le_rfl)).clm_apply
      ((hv.then_geo contDiff_foot.contDiffAt).prodMk (hd.clm_apply hv))
  exact (((hx.prodMk ha).then_geo hf).prodMk hi).then_geo
    (linear_edForm.mk' _).toContinuousLinearMap.contDiff.contDiffAt

lemma readD_line (f : V 4 × A → Frm E) (x) (a) (D) (t : ℝ) :
    s.readD f x a (t • D) =
      (1-t) • s.readD f x a 0 + t • s.readD f x a D := by
  unfold readD
  rw [← linear_edForm.map_smul, ← linear_edForm.map_smul, ← linear_edForm.map_add]
  congr 1
  apply Prod.ext
  · simp; module
  funext i
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, ← map_smul, ← map_add]
  apply congrArg
  apply Prod.ext
  · simp; module
  · simp

lemma Ed_read {f : V 4 × A → Frm E} {u : ESU → Frm E} {a : V 4 → A} {D}
    (hx : x ∈ s.dom) (hu : CmAt ESU 1 u (s.showP x))
    (hf : ContDiffAt ℝ ∞ f (foot x, a x)) (ha : HasFDerivAt a D x)
    (he : ∀ᶠ y in 𝓝 x, u (s.showP y) = f (foot y, a y)) :
    Ed₁ u (s.showP x) = s.readD f (foot x) (a x) D := by
  change edForm (u (s.showP x), Ed u (s.showP x)) = _
  rw [readD, he.self_of_nhds, s.coord_foot hx]
  congr 2
  funext i
  rw [Ed, s.Ederiv_showP hx hu,
    (((hf.differentiableAt (by decide)).hasFDerivAt.comp x
      (footL.hasFDerivAt.prodMk ha)).congr_of_eventuallyEq (f₁ := u ∘ s.showP) he).fderiv]
  rfl

end

/-! ## Weighted algebra

Write
* e = frame
* w = z scale
* B = z gamma
* N = z² correctionP.

Connection form is z² times connection drop; curvature form uses
`B` and `dB` to read z³ times field.
-/

namespace Weight

def schouten (I : Tcr) (B : Frm LorAlg) : Frm (V 4) :=
  fun i => (B i - I.Ω • (ESU.A₀ i).γ).act I.n

def slot (I : Tcr) (e : Mat4) (w : Frm ℝ) (B : Frm LorAlg) : Frm TAlg :=
  fun i =>
    let z := I.Ω
    (z * w i, z^2 • (e.col i - ESU.leg i),
      z^2 • (regularP e i - (ESU.A₀ i).p) - schouten I B i,
      z • (B i - z • (ESU.A₀ i).γ))

def curvSlot (I : Tcr) (e : Mat4) (B : Frm LorAlg) (dB : Two LorAlg) : Two LorAlg :=
  I.Ω • dB - w11 (· • ·) I.n B + spinSquare B -
    I.Ω^2 • pWedge e (regularP e) + pWedge e (schouten I B)

poly_compile [schouten, slot, curvSlot]

lemma schouten_mul (I : Tcr) (γ) :
    schouten I (I.Ω • γ) = I.Ω • spinNum I.n γ := by vring

lemma slot_line (I : Tcr) (e w B B') (t : ℝ) :
    slot I e w ((1-t) • B + t • B') =
      (1-t) • slot I e w B + t • slot I e w B' := by vring

lemma slot_mul (I : Tcr) (e w γ u) (he : I.Ω • u = spinNum I.n γ) :
    slot I e (I.Ω • w) (I.Ω • γ) = I.Ω^2 • (connection e w γ u - ESU.A₀) := by
  unfold slot
  rw [schouten_mul, ← he]
  vring

lemma square_mul (z : ℝ) (γ) : spinSquare (z • γ) = z^2 • spinSquare γ := by vring

lemma curv_mul (I : Tcr) (e γ dγ u) (he : I.Ω • u = spinNum I.n γ) :
    curvSlot I e (I.Ω • γ) (w11 (· • ·) I.n γ + I.Ω • dγ) =
      I.Ω^2 • (dγ + spinSquare γ - pWedge e (regularP e) + pWedge e u) := by
  have hl : IsLinearMap ℝ (fun B : Frm LorAlg => w11 (· • ·) I.n B) := by poly_fam
  rw [curvSlot, square_mul, schouten_mul, ← he, (linear_pWedge _).map_smul,
    (linear_pWedge _).map_smul, hl.map_smul]
  module

end Weight

lemma Ed_mul [GeoExterior] {γ : ESU → Frm LorAlg} {p}
    (h : CmAt ESU 1 γ p) :
    Ed₁ (fun q => ESU.z q • γ q) p =
      w11 (· • ·) (normal p) (γ p) + ESU.z p • Ed₁ γ p := by
  have hz : Ed ESU.z p = normal p := funext fun i => Ederiv_z p i
  have e (z : ℝ) (d : Two LorAlg) : map₂ (z • ·) d = z • d := by vring
  rw [← hz, ← e]
  have ef : (fun q => ESU.z q • γ q) = (fun q i => ESU.z q • γ q i) := rfl
  rw [ef, Ed₁_bilinear (b := (· • ·)) (by poly_fam) (ESU.cm_z p) h]

/-! ## Formulas -/

abbrev J1 := Mat4 × Grad

def legsFn (q : V 4 × Mat4) : Frm (V 4) :=
  (s.solderAt q.1 q.2).col

/-- Weighted Lorentz form B. -/
def spinFn (q : V 4 × J1) : Frm LorAlg :=
  spin (s.solderAt q.1 q.2.1) (s.z q.1 • s.readD s.legsFn q.1 q.2.1 q.2.2) (s.scaleAt q.1 q.2.1)

def connFn (q : V 4 × J1) : Frm TAlg :=
  Weight.slot (ESU.I₀ (s.showP q.1)) (s.solderAt q.1 q.2.1) (s.scaleAt q.1 q.2.1) (s.spinFn q)

def phaseFn (q : V 4 × J2) : Phase :=
  let x := q.1
  let j := (q.2.1, q.2.2.1)
  let I := ESU.I₀ (s.showP x)
  pack I (s.z x • s.connFn (x, j))
    (Weight.curvSlot I (s.solderAt x j.1) (s.spinFn (x, j))
      (s.readD s.spinFn x j (q.2.2.1.prod q.2.2.2)))

section
variable [GeoExterior]

lemma cd_legsFn (hx : x ∈ s.dom) {g} (hg : s.Near x g) :
    ContDiffAt ℝ ∞ s.legsFn (x, g) :=
  (s.contDiffAt_solder hx hg).matrix_transpose

lemma cd_spinFn (hx : x ∈ s.dom) {j : J1} (hg : s.Near x j.1) :
    ContDiffAt ℝ ∞ s.spinFn (x, j) := by
  have c := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (x, j))
  have d := c.prodMk contDiffAt_snd.fst
  have e := (c.then_geo s.contDiff_z.contDiffAt).smul
    (s.cd_readD (s.cd_legsFn hx hg) hx c contDiffAt_snd.fst contDiffAt_snd.snd)
  exact ((d.then_geo (s.contDiffAt_solder hx hg)).prodMk
    (e.prodMk (d.then_geo (s.contDiffAt_scale hx hg)))).then_geo (cd_spin hg.det_solder _ _)

lemma cd_connFn (hx : x ∈ s.dom) {j : J1} (hg : s.Near x j.1) :
    ContDiffAt ℝ ∞ s.connFn (x, j) := by
  have h : ContDiff ℝ ∞ (fun q : _ × _ × _ × _ => Weight.slot q.1 q.2.1 q.2.2.1 q.2.2.2) := by poly_fam
  have c := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (x, j))
  have d := c.prodMk contDiffAt_snd.fst
  exact ((c.then_geo s.cd_I.contDiffAt).prodMk ((d.then_geo (s.contDiffAt_solder hx hg)).prodMk
    ((d.then_geo (s.contDiffAt_scale hx hg)).prodMk (s.cd_spinFn hx hg)))).then_geo h.contDiffAt

omit [GeoExterior] in
lemma cd_pair {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ContDiff ℝ ∞ (fun q : (E →L[ℝ] F) × (E →L[ℝ] G) => q.1.prod q.2) :=
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff

lemma cd_phaseFn (hx : x ∈ s.dom) {j : J2} (hg : s.Near x j.1) :
    ContDiffAt ℝ ∞ s.phaseFn (x, j) := by
  have hp : ContDiff ℝ ∞ (fun q : _ × _ × _ => Recipe.pack q.1 q.2.1 q.2.2) := by poly_fam
  have hf : ContDiff ℝ ∞ (fun q : _ × _ × _ × _ => Weight.curvSlot q.1 q.2.1 q.2.2.1 q.2.2.2) := by poly_fam
  have c := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (x, j))
  have d := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := (x, j))
  have b := d.fst.prodMk d.snd.fst
  have ce := (c.prodMk d.fst).then_geo (s.contDiffAt_solder hx hg)
  have cb := (c.prodMk b).then_geo (s.cd_spinFn hx hg)
  have ci := c.then_geo s.cd_I.contDiffAt
  have ca := (c.then_geo s.contDiff_z.contDiffAt).smul
    ((c.prodMk b).then_geo (s.cd_connFn hx hg))
  have cp := d.snd.then_geo (cd_pair (E := V 4) (F := Mat4) (G := Grad)).contDiffAt
  have cd := s.cd_readD (x := Prod.fst) (a := fun q : V 4 × J2 => (q.2.1, q.2.2.1))
    (b := (x, j)) (s.cd_spinFn hx hg) hx c b cp
  have cc := (ci.prodMk (ce.prodMk (cb.prodMk cd))).then_geo hf.contDiffAt
  have out := (ci.prodMk (ca.prodMk cc)).then_geo hp.contDiffAt
  dsimp only [Function.comp, Pi.smul_apply', Function.uncurry] at out
  exact out

end

lemma spinFn_line {g} (hg : s.Near x g) (D : Grad) (t : ℝ) :
    s.spinFn (x, g, t • D) = (1-t) • s.spinFn (x, g, 0) + t • s.spinFn (x, g, D) := by
  let q (A) := (s.z x • s.readD s.legsFn x g A, s.scaleAt x g)
  let L := Function.uncurry (spin (s.solderAt x g))
  have h : IsLinearMap ℝ L := linear_spin hg.det_solder
  change L (q (t • D)) = (1-t) • L (q 0) + t • L (q D)
  rw [← h.map_smul, ← h.map_smul, ← h.map_add]
  apply congrArg
  refine Prod.ext ?_ ?_
  · simp only [q, s.readD_line, Prod.fst_add, Prod.smul_fst]
    module
  · simp only [q, Prod.snd_add, Prod.smul_snd]
    module

lemma connFn_line {g} (hg : s.Near x g) (D : Grad) (t : ℝ) :
    s.connFn (x, g, t • D) = (1-t) • s.connFn (x, g, 0) + t • s.connFn (x, g, D) := by
  unfold connFn
  rw [s.spinFn_line hg, Weight.slot_line]

def conn0Fn (q : V 4 × Mat4) := s.connFn (q.1, q.2, 0)
def connDFn (q : V 4 × Mat4) := fderiv ℝ (fun D => s.connFn (q.1, q.2, D)) 0

section
variable [GeoExterior]

lemma cd_conn0Fn (hx : x ∈ s.dom) {g} (hg : s.Near x g) :
    ContDiffAt ℝ ∞ s.conn0Fn (x, g) :=
  (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)).then_geo (s.cd_connFn hx hg)

lemma cd_connDFn (hx : x ∈ s.dom) {g} (hg : s.Near x g) :
    ContDiffAt ℝ ∞ s.connDFn (x, g) := by
  refine ContDiffAt.fderiv (f := fun (q : V 4 × Mat4) D => s.connFn (q.1, q.2, D))
    ?_ contDiffAt_const (show ∞+1 ≤ ∞ from le_rfl)
  exact (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)).then_geo
    (s.cd_connFn hx hg)

lemma connFn_eq (hx : x ∈ s.dom) {g} (hg : s.Near x g) (D) :
    s.connFn (x, g, D) = s.conn0Fn (x, g) + s.connDFn (x, g) D := by
  let f (d) := s.connFn (x, g, d)
  have hd : ContDiffAt ℝ ∞ f 0 :=
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)).then_geo (s.cd_connFn hx hg)
  have hl := (hasDerivAt_id' (0:ℝ))
  have h₁ := ((hl.const_sub 1).smul_const (f 0)).add (hl.smul_const (f D))
  have hh : HasDerivAt (fun t : ℝ => t • D) D 0 := by simpa using hl.smul_const D
  have h₂ := (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)
  change f D = f 0 + fderiv ℝ f 0 D
  rw [h₂.unique (h₁.congr_of_eventuallyEq (Eventually.of_forall fun t => s.connFn_line hg D t))]
  module

end

/-! ## The formulas correctly compute the lift -/

def jet1 (g : V 4 → Mat4) (x : V 4) : J1 := (g x, fderiv ℝ g x)

namespace Seat
open Cartan Action.Adapter

variable {s} [ConformalAPI] [GeoExterior] {g r : V 4 → Mat4} (h : s.Seat g r x)
include h

omit [ConformalAPI] [GeoExterior] in
lemma near_foot' : s.Near (foot x) (g x) := by rw [s.near_foot h.mem]; exact h.near

omit [ConformalAPI] [GeoExterior] in
lemma solderFn_eq :
    s.solderAt (foot x) (g x) = frame (s.framed g) (s.showP x) := by
  rw [s.solder_foot h.mem, frame_framed h.mem]

omit [GeoExterior] in
lemma scaleFn_eq :
    s.scaleAt (foot x) (g x) = ESU.z (s.showP x) • scale (s.framed g) (s.showP x) := by
  rw [s.z_showP, h.z_scale, scaleAt, h.solderFn_eq, s.normal_foot]

lemma spinFn_eq :
    s.spinFn (foot x, jet1 g x) = ESU.z (s.showP x) • gamma (s.framed g) (s.showP x) := by
  have de := s.Ed_read h.mem (u := fun p => (frame (s.framed g) p).col)
    (h.regSpin.frame_cd.matrix_transpose.of_le (by decide))
    (s.cd_legsFn (s.mem_foot.mpr h.mem) h.near_foot')
    (h.smooth.differentiableAt (by decide)).hasFDerivAt
    (h.eventually.mono fun _ hy => congrArg Matrix.col hy.solderFn_eq.symm)
  simp only [spinFn, jet1]
  rw [← de, s.z_foot, ← s.z_showP, h.solderFn_eq, h.scaleFn_eq]
  exact (linear_spin h.close.det).map_smul _ (_, _)

lemma read_spinFn_eq :
    s.readD s.spinFn (foot x) (jet1 g x) ((jet g x).2.1.prod (jet g x).2.2) =
      w11 (· • ·) (normal (s.showP x)) (gamma (s.framed g) (s.showP x)) +
        ESU.z (s.showP x) • Ed₁ (gamma (s.framed g)) (s.showP x) := by
  have hc := h.regSpin.gamma_cd.of_le (show 1 ≤ _ by decide)
  rw [← Ed_mul hc]
  symm
  refine s.Ed_read h.mem ((ESU.cm_z _).smul hc)
    (s.cd_spinFn (s.mem_foot.mpr h.mem) h.near_foot') ?_
    (h.eventually.mono fun _ hy => hy.spinFn_eq.symm)
  exact (h.smooth.differentiableAt (by decide)).hasFDerivAt.prodMk
    ((h.smooth.fderiv_right (show 1+1 ≤ _ by decide)).differentiableAt one_ne_zero).hasFDerivAt

variable [RawAPI] [InitialAPI]

lemma z_correctionP :
    ESU.z (s.showP x) • correctionP (s.framed g) (s.showP x) =
    spinNum (normal (s.showP x)) (gamma (s.framed g) (s.showP x)) := by
  by_cases hz : ESU.z (s.showP x) = 0
  · rw [hz, zero_smul, h.test2 hz]
  · exact z_correctionP_off _ hz

lemma z_field :
    ESU.z (s.showP x) • field (s.framed g) (s.showP x) =
    spinCurv (conn (s.framed g)) (s.showP x) := by
  by_cases hz : ESU.z (s.showP x) = 0
  · rw [hz, zero_smul, h.test3 hz]
  · exact z_field_off _ hz

lemma connFn_weighted :
    s.connFn (foot x, jet1 g x) =
    ESU.z (s.showP x)^2 • (conn (s.framed g) (s.showP x) - ESU.A₀) := by
  rw [connFn, s.I_foot, h.spinFn_eq]
  rw [show (jet1 g x).1 = g x from rfl, h.scaleFn_eq, h.solderFn_eq]
  exact Weight.slot_mul _ _ _ _ _ h.z_correctionP

lemma connFn_value :
    s.z x ^ 2 • (s.rep g (s.showP x)).a =
    s.conn0Fn (foot x, g x) + s.connDFn (foot x, g x) (fderiv ℝ g x) := by
  rw [← s.connFn_eq (s.mem_foot.mpr h.mem) h.near_foot', ← s.z_showP]
  exact h.connFn_weighted.symm

lemma phaseFn_value :
    s.z x ^ 3 • s.rep g (s.showP x) = s.phaseFn (foot x, jet g x) := by
  have cv := Weight.curv_mul (ESU.I₀ (s.showP x)) (frame (s.framed g) (s.showP x)) _
    (Ed₁ (gamma (s.framed g)) (s.showP x)) _ h.z_correctionP
  change Weight.curvSlot _ _ (ESU.z (s.showP x) • _)
    (w11 _ (normal (s.showP x)) _ + ESU.z (s.showP x) • _) = ESU.z (s.showP x)^2 • _ at cv
  rw [← spinCurv_eq (h.regConn.conn_cd.of_le (by decide)), ← h.z_field,
    ← mul_smul, ← pow_succ] at cv
  dsimp only [phaseFn]
  rw [show ((jet g x).1, (jet g x).2.1) = jet1 g x from rfl, h.read_spinFn_eq,
    h.connFn_weighted, s.z_foot, ← s.z_showP, s.I_foot, h.spinFn_eq,
    show (jet g x).1 = g x from rfl, h.solderFn_eq, cv, ← mul_smul, ← pow_succ',
    rep, lift_pack]
  exact ((linear_pack _).map_smul _ (_, _)).symm

end Seat

/-! ## A joint division criterion -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma cd_div {a : ℝ × V 4} {f : ℝ × V 4 → E}
    (ha : a.2 ∈ s.dom)
    (hf : ∀ᶠ b in 𝓝 a, ContinuousAt (fun x => f (b.1, x)) b.2)
    (hg : ContDiffAt ℝ ∞ (fun b => s.z b.2 • f b) a) :
    ContDiffAt ℝ ∞ f a := by
  let Z (b : ℝ × V 4) := s.z b.2
  let g b := Z b • f b
  have hc : ContDiffAt ℝ ∞ Z a := contDiffAt_snd.then_geo s.contDiff_z.contDiffAt
  have he (b) : Z b = 0 → g b = 0 := by intro h; simp [g, h]
  have hd : ContDiffAt ℝ ∞ (Division.quot Z g) a := by
    by_cases hz : Z a = 0
    case neg => exact Division.contDiffAt_quot_of_ne hc hg hz
    refine Division.contDiffAt_quot le_rfl hc hg ?_ (Eventually.of_forall he)
    intro h
    apply s.deriv_z_ne ha hz
    have l := (hc.differentiableAt (by decide)).hasFDerivAt
    rw [h] at l
    exact (l.comp (f := fun y => (a.1, y)) a.2 ((hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id _))).fderiv
  apply hd.congr_of_eventuallyEq
  filter_upwards [hf, (hd.of_le zero_le).eventually (by decide),
    continuous_snd.continuousAt.eventually (s.isOpen_dom.eventually_mem ha)] with b hb hc' hm
  have hl : Tendsto (fun x => (b.1, x)) (𝓝 b.2) (𝓝 b) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  refine tendsto_nhds_unique_of_frequently_eq hb (hc'.continuousAt.tendsto.comp hl) ?_
  exact (s.frequently_off hm).mono fun x hx =>
    smul_right_injective _ hx (Division.smul_quot (he (b.1, x))).symm

lemma cd_div_pow {a : ℝ × V 4} {f : ℝ × V 4 → E}
    (ha : a.2 ∈ s.dom)
    (hf : ∀ᶠ b in 𝓝 a, ContinuousAt (fun x => f (b.1, x)) b.2)
    {n : ℕ} (hg : ContDiffAt ℝ ∞ (fun b => s.z b.2 ^ n • f b) a) :
    ContDiffAt ℝ ∞ f a := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    apply ih
    simp only [pow_succ', mul_smul] at hg
    exact s.cd_div ha
      (hf.mono fun _ hb => ((s.contDiff_z (k := ∞)).continuous.continuousAt.pow _).smul hb) hg

end

/-! ## Jet arithmetic -/

section
variable {g v : V 4 → Mat4}

lemma cd_jet (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (jet g) x := by
  have h := hg.fderiv_right (show ∞+1 ≤ ∞ from le_rfl)
  exact hg.prodMk (h.prodMk (h.fderiv_right le_rfl))

lemma jet_add (hg : ContDiffAt ℝ 2 g x) (hv : ContDiffAt ℝ 2 v x) :
    jet (g + v) x = jet g x + jet v x := by
  have e : fderiv ℝ (g + v) =ᶠ[𝓝 x] fderiv ℝ g + fderiv ℝ v := by
    filter_upwards [hg.eventually (by decide), hv.eventually (by decide)] with y h k
    exact fderiv_add (h.differentiableAt (by decide)) (k.differentiableAt (by decide))
  rw [jet, e.fderiv_eq, e.self_of_nhds, fderiv_add]
  · rfl
  · exact (hg.fderiv_right (show 1+1 ≤ _ from le_rfl)).differentiableAt one_ne_zero
  · exact (hv.fderiv_right (show 1+1 ≤ _ from le_rfl)).differentiableAt one_ne_zero

lemma jet_smul (t : ℝ) (g : V 4 → Mat4) (x) : jet (t • g) x = t • jet g x := by
  rw [jet, fderiv_const_smul_field (f := g) t,
    fderiv_const_smul_field (f := fderiv ℝ g) t]
  rfl

/-- Speed up scalar algebra with jets. -/
scoped instance instJetScalar : SMulWithZero ℝ J2 :=
  Module.toMulActionWithZero.toSMulWithZero

lemma jet_zero (x) : jet 0 x = 0 := by simpa only [zero_smul] using jet_smul 0 0 x

lemma jet_sub (hg : ContDiffAt ℝ 2 g x) (hv : ContDiffAt ℝ 2 v x) :
    jet (g - v) x = jet g x - jet v x := by
  rw [eq_sub_iff_add_eq, ← jet_add (g := g - v) (hg.sub hv) hv, sub_add_cancel]

end

/-! ## Straight pencils -/

open Cartan Action.Adapter

lemma tendsto_vertical {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {q : A × B} :
    Tendsto (fun b => (q.1, b)) (𝓝 q.2) (𝓝 q) :=
  (continuousAt_const.prodMk continuousAt_id).tendsto

lemma tendsto_slice {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (a : A) (b : B) :
    Tendsto (fun t => (t, b)) (𝓝 a) (𝓝 (a, b)) :=
  (continuousAt_id.prodMk continuousAt_const).tendsto

section
variable {A B E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma cdLine {a : A} {x : A → B} {g v : A → E} {t : A → ℝ} {p : B × E → F}
    (hx : ContDiffAt ℝ ∞ x a) (hg : ContDiffAt ℝ ∞ g a) (hv : ContDiffAt ℝ ∞ v a)
    (ht : ContDiffAt ℝ ∞ t a) (he : t a = 0) (hp : ContDiffAt ℝ ∞ p (x a, g a)) :
    ContDiffAt ℝ ∞ (fun q => p (x q, g q + t q • v q)) a :=
  (hx.prodMk (hg.add (ht.smul hv))).then_geo (by simpa [he])

lemma dLine {p : B × E → F} {x : B} {g : E} (v : E)
    (hp : ContDiffAt ℝ 1 p (x, g)) :
    HasDerivAt (fun t : ℝ => p (x, g + t • v)) (fderiv ℝ p (x, g) (0, v)) 0 := by
  have h : HasDerivAt (fun t : ℝ => g + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add g)
  exact (hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _
    ((hasDerivAt_const _ x).prodMk h) (by simp)

omit [NormedSpace ℝ A] in
lemma dLine_near {p : B × E → F} {x : A → B} {g v : A → E}
    {f : ℝ → A → F} {d : A → F} {z : A → ℝ} {a : A}
    (hf : ∀ᶠ y in 𝓝 a, HasDerivAt (fun t => f t y) (d y) 0)
    (he : ∀ᶠ q : ℝ × A in 𝓝 (0, a), z q.2 • f q.1 q.2 = p (x q.2, g q.2 + q.1 • v q.2))
    (hp : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 1 p (x y, g y)) :
    ∀ᶠ y in 𝓝 a, z y • d y = fderiv ℝ p (x y, g y) (0, v y) := by
  filter_upwards [hf, hp, (tendsto_vertical (q := ((0:ℝ), a))).eventually he.eventually_nhds]
    with y hf' hp' he'
  exact (hf'.const_smul _).unique ((dLine _ hp').congr_of_eventuallyEq
    ((tendsto_slice _ _).eventually he'))

end

namespace Pencil

variable {s} {g v : V 4 → Mat4} {r : ℝ → V 4 → Mat4}
variable (h : s.Pencil g v r x)
include h

lemma cd : ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => g q.2 + q.1 • v q.2) (0, x) :=
  (contDiffAt_snd.then_geo h.smooth).add (contDiffAt_fst.smul (contDiffAt_snd.then_geo h.var))

lemma seat : s.Seat g (r 0) x := by simpa using h.seats.self_of_nhds

variable [ConformalAPI] [GeoExterior] [RawAPI] [InitialAPI]

lemma formula : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x),
    s.z q.2 ^ 3 • s.rep (g + q.1 • v) (s.showP q.2) =
      s.phaseFn (foot q.2, jet g q.2 + q.1 • jet v q.2) := by
  have l : Tendsto Prod.snd (𝓝 ((0:ℝ), x)) (𝓝 x) := continuousAt_snd
  have b : 2 ≤ (∞ : ℕ∞ω) := by decide
  filter_upwards [h.seats, l.eventually ((h.smooth.of_le b).eventually (by decide)),
    l.eventually ((h.var.of_le b).eventually (by decide))] with q hs hg hv
  rw [hs.phaseFn_value, ← jet_smul, ← jet_add hg (v := q.1 • v) (contDiffAt_const.smul hv)]

lemma cd_rep : ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => s.rep (g + q.1 • v) (s.showP q.2)) (0, x) := by
  refine s.cd_div_pow h.mem ?_ (n := 3) ?_
  · exact h.seats.mono fun _ hs => hs.conclusion.cd.continuousAt.comp
      (s.chartAt hs.mem).show_cd.continuousAt
  have hc := (contDiffAt_snd (p := ((0:ℝ), x)) (n := ∞)).then_geo contDiff_foot.contDiffAt
  exact (cdLine hc ((contDiffAt_snd).then_geo (cd_jet h.smooth))
    ((contDiffAt_snd).then_geo (cd_jet h.var)) contDiffAt_fst rfl
    (s.cd_phaseFn (s.mem_foot.mpr h.mem) h.seat.near_foot')).congr_of_eventuallyEq h.formula

lemma derives_near : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t : ℝ => s.rep (g + t • v) (s.showP y))
    (s.lin g v (s.showP y)) 0 := by
  have hd := (h.cd_rep.of_le (show 1 ≤ _ by decide)).eventually (by decide)
  filter_upwards [tendsto_vertical (q := ((0:ℝ), x)) |>.eventually hd] with y hy
  rw [lin_def]
  exact (((contDiffAt_id.prodMk contDiffAt_const).then_geo hy).differentiableAt
    one_ne_zero).hasDerivAt

lemma lin_weight : ∀ᶠ y in 𝓝 x, s.z y ^ 3 • s.lin g v (s.showP y) =
    fderiv ℝ s.phaseFn (foot y, jet g y) (0, jet v y) := by
  refine dLine_near (f := fun t y => s.rep (g + t • v) (s.showP y)) h.derives_near h.formula ?_
  filter_upwards [h.seat.eventually] with y hs
  refine (s.cd_phaseFn (s.mem_foot.mpr hs.mem) (j := jet g y) ?_).of_le (by decide)
  rw [show (jet g y).1 = g y from rfl]
  exact hs.near_foot'

lemma cm_var : CmAt (line ×ᵐ ESU) ∞ (fun q => s.rep (g + q.1 • v) q.2) (0, s.showP x) := by
  have hx := s.chartAt h.mem
  have hf : CmAt (line ×ᵐ ESU) ∞ (fun q => (q.1, s.back q.2)) (0, s.showP x) :=
    (cdAt_fst ((cdAt_iff_contDiffAt line line).mpr contDiffAt_id)).cmAt.prodMk
      (hx.back_cd.comp_snd (M := line) (0, _)).cmAt
  apply (hf.postcomp (p := fun q : ℝ × V 4 => s.rep (g + q.1 • v) (s.showP q.2))
    (by simpa [hx.back] using h.cd_rep)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually ((ESU.cm_z (k := ∞) _).continuousAt.eventually_ne
    hx.off)] with q hq
  simp [s.showP_back hq]

lemma cd_lin : ContDiffAt ℝ ∞ (s.linIn g v) x := by
  unfold linIn Function.comp
  simp only [lin_def]
  let f (y : V 4) (t : ℝ) := s.rep (g + t • v) (s.showP y)
  change ContDiffAt ℝ ∞ (fun y => fderiv ℝ (f y) 0 1) x
  apply ContDiffAt.clm_apply _ contDiffAt_const
  have e := ((contDiffAt_snd (p := (x, (0:ℝ)))).prodMk contDiffAt_fst).then_geo h.cd_rep
  exact ContDiffAt.fderiv e contDiffAt_const le_rfl

lemma cm_lin : CmAt ESU ∞ (s.lin g v) (s.showP x) := by
  have hx := s.chartAt h.mem
  apply (hx.back_cd.cmAt.postcomp (p := s.linIn g v)
    (by rw [hx.back]; exact h.cd_lin)).congr_of_eventuallyEq
  filter_upwards [((ESU.cm_z (k := ∞) _).continuousAt.eventually_ne hx.off)] with q hq
  simp [linIn, s.showP_back hq]

lemma derives_at : HasDerivAt (fun t : ℝ => s.rep (g + t • v) (s.showP x))
    (s.lin g v (s.showP x)) 0 :=
  h.derives_near.self_of_nhds

end Pencil

/-! ## Differentiating the identities -/

section
variable {A B E : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma diffAt_zero_right {f : ℝ → A} {g : ℝ → B} {b}
    (hf : DifferentiableAt ℝ f 0) (hg : HasDerivAt g b 0) (hz : g 0 = 0)
    {p : A → B → E}
    (hp : DifferentiableAt ℝ (Function.uncurry p) (f 0, 0))
    (hl : ∀ x, IsLinearMap ℝ (p x)) :
    HasDerivAt (fun t => p (f t) (g t)) (p (f 0) b) 0 := by
  let L := fderiv ℝ (Function.uncurry p) (f 0, 0)
  let a := deriv f 0
  have H : HasDerivAt (fun t => p (f t) (g t)) (L (a, b)) 0 :=
    hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hf.hasDerivAt.prodMk hg) (by simp [hz])
  have H₁ : HasDerivAt (fun t => p (f t) 0) (L (a, 0)) 0 :=
    hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hf.hasDerivAt.prodMk (hasDerivAt_const _ _)) rfl
  have Hu (e : E) : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const e
  have Hv : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const b
  have H₂ : HasDerivAt (fun t : ℝ => p (f 0) (t • b)) (L (0, b)) 0 :=
    hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ _).prodMk Hv) (by simp)
  simp only [(hl _).map_zero] at H₁
  simp only [(hl _).map_smul] at H₂
  rw [show (a, b) = (a, (0:B)) + (0, b) by simp, map_add, H₁.unique (hasDerivAt_const _ _),
    H₂.unique (Hu _), zero_add] at H
  exact H

lemma via_linear [FiniteDimensional ℝ A] {f : ℝ → A} {a} {p : A → B}
    (hf : HasDerivAt f a 0) (hp : IsLinearMap ℝ p) :
    HasDerivAt (fun t => p (f t)) (p a) 0 :=
  (hp.mk' _).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf

end

lemma correction_diff {g : Mat4} (hg : g.det ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry correction) (g, 0) := by
  exact (cd_correction (k := 1) (contDiffAt_fst (p := (g, (0:Mat4)))) hg contDiffAt_snd).differentiableAt
    one_ne_zero

lemma linear_correction (g : Mat4) : IsLinearMap ℝ (correction g) := by
  unfold correction
  poly_fam

lemma solder_derivative {f : ℝ → Phase} {d} (hf : HasDerivAt f d 0) :
    HasDerivAt (fun t => (f t).solder) (legPart d.a) 0 := by
  have h := via_linear (p := Phase.a) hf (by poly_fam)
  exact via_linear (p := legPart) (h.const_add ESU.A₀) (by poly_fam)

lemma metric_derivative {f : ℝ → Phase} {d} (hf : HasDerivAt f d 0) :
    HasDerivAt (fun t => (f t).metric) (solderVar (f 0).solder (legPart d.a)) 0 := by
  have h := solder_derivative hf
  have k := (h.matrix_transpose.matrix_mul (hasDerivAt_const _ ESU.eta)).matrix_mul h
  rw [Matrix.mul_zero, add_zero] at k
  exact k

lemma lower_derivative {f : ℝ → Phase} {d} (hf : HasDerivAt f d 0) (hz : f 0 = 0) (J : Mat4) :
    HasDerivAt (fun t => lowerR ((f t).solder * J) (pull₂ J (f t).F))
      (lowerR J (pull₂ J d.F)) 0 := by
  let p (e : Mat4) (R : Two LorAlg) := lowerR (e * J) (pull₂ J R)
  have hc : ContDiff ℝ 1 (Function.uncurry p) := by unfold p; poly_fam
  have h := diffAt_zero_right (p := p) (solder_derivative hf).differentiableAt
    (via_linear (p := Phase.F) hf (by poly_fam)) (by rw [hz]; rfl)
    (hc.differentiable one_ne_zero _) (by unfold p; intro; poly_fam)
  unfold p at h
  rw [hz, show (0 : Phase).solder = 1 by vring, Matrix.one_mul] at h
  exact h

namespace Pencil
variable {s} {g v : V 4 → Mat4} {r : ℝ → V 4 → Mat4}

lemma seats_here (h : s.Pencil g v r x) :
    ∀ᶠ t in 𝓝 (0:ℝ), s.Seat (g + t • v) (r t) x :=
  (tendsto_slice _ _).eventually h.seats

variable [GeoExterior] [ConformalAPI] [InitialAPI] [RawAPI]

lemma solderVar_value (h : s.Pencil g v r x) (hz : 0 ≤ s.z x) :
    solderVar (s.rep g (s.showP x)).solder (legPart (s.lin g v (s.showP x)).a) =
    s.framed v (s.showP x) := by
  have h₁ := metric_derivative h.derives_at
  rw [zero_smul, add_zero] at h₁
  have h₂ : HasDerivAt (fun t : ℝ => s.framed g (s.showP x) + t • s.framed v (s.showP x))
    (s.framed v (s.showP x)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (s.framed v (s.showP x))).const_add
      (s.framed g (s.showP x))
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [h.seats_here] with t ht
  rw [ht.conclusion.metric hz]
  simp only [framed, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]

lemma weyl_derivative (h : s.Pencil s.bg v r x)
    (hz : 0 ≤ s.z x) (hr : r 0 x = 0) (hr' : HasDerivAt (fun t => r t x) 0 0) :
    HasDerivAt (fun t : ℝ => Coord.weyl (s.bg + t • v) x)
      (s.z x • lowerR (s.jac x) (pull₂ (s.jac x) (s.lin s.bg v (s.showP x)).F)) 0 := by
  have hl := lower_derivative h.derives_at
    (by rw [zero_smul, add_zero, s.rep_background h.mem]) (s.jac x)
  let m (t : ℝ) := (s.bg + t • v) x
  have dm : DifferentiableAt ℝ m 0 :=
    (differentiableAt_const _).add (differentiableAt_id.smul (differentiableAt_const _))
  have hd : (m 0).det ≠ 0 := by simpa [m] using h.seat.det hz
  have hc := (diffAt_zero_right dm hr' hr (p := correction)
    (correction_diff hd)
    linear_correction).const_smul (s.z x ^ 2 / 2)
  have d := (hl.const_smul (s.z x)).sub hc
  rw [(linear_correction _).map_zero, smul_zero, sub_zero] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [h.seats_here] with t ht
  exact eq_sub_of_add_eq (ht.conclusion.weyl hz).symm

end Pencil

/-! ## Variations -/

lemma eventually_joint (hx : x ∈ s.dom) {P : ℝ × ESU → Prop}
    (h : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x), P (q.1, s.showP q.2)) :
    ∀ᶠ q in 𝓝 (0, s.showP x), P q := by
  have hc := s.chartAt hx
  have t : Tendsto (fun q : ℝ × ESU => (q.1, s.back q.2))
      (𝓝 (0, s.showP x)) (𝓝 (0, x)) :=
    continuousAt_fst.tendsto.prodMk_nhds ((s.tendsto_back hx).comp continuousAt_snd)
  filter_upwards [t.eventually h, continuousAt_snd.eventually
    ((ESU.cm_z (k := ∞) _).continuousAt.eventually_ne hc.off)] with q hq ho
  simpa [s.showP_back ho] using hq

lemma source_diff [GeoExterior] (hx : x ∈ s.dom) {g} (hg : s.Near x g) (r : Mat4) :
    DifferentiableAt ℝ (Function.uncurry (s.sourceAt x)) (g, r) :=
  ((contDiffAt_const.prodMk contDiffAt_id).then_geo (s.contDiffAt_source hx hg r)).differentiableAt
    (by decide)

namespace Pencil
variable {s} {g v : V 4 → Mat4} {r : ℝ → V 4 → Mat4}
  [GeoExterior] [ConformalAPI] [InitialAPI] [RawAPI] [EdgeAPI] [Sweep.Gauge.WallFrameAPI]

lemma variation_of_deriv (h : s.Pencil g v r x) (hz : 0 ≤ s.z x)
    (hw : ∀ᶠ y in 𝓝 x, s.z y = 0 → v y = 0)
    {b : ESU → Phase} (hb : ∀ᶠ y in 𝓝 x, b (s.showP y) = s.rep g (s.showP y))
    {d} (hd : HasDerivAt (fun t => s.sourceAt x (g x + t • v x) (r t x)) d 0) :
    Variation b (fun t => s.rep (g + t • v)) (s.lin g v) (s.showP x) d where
  smooth := h.cm_var
  zero := by
    have hc : b =ᶠ[𝓝 (s.showP x)] s.rep g := (s.eventually_showP h.mem).mpr hb
    simpa using hc.symm
  derives := (s.eventually_showP h.mem).mpr h.derives_near
  good := s.eventually_joint h.mem (h.seats.mono fun _ hs => ⟨hs.conclusion.good, hs.conclusion.c_zero⟩)
  wall := by
    have t : Tendsto Prod.snd (𝓝 ((0:ℝ), x)) (𝓝 x) := continuousAt_snd
    apply s.eventually_joint h.mem
    filter_upwards [h.seats, t.eventually hb, t.eventually hw.eventually_nhds,
      t.eventually h.seat.eventually] with q hs hb' hw' hs' hq

    rw [hb']
    refine (hs.wall_match hs' ((s.z_showP q.2).symm.trans hq) ?_).1
    filter_upwards [hw'] with y hy hzy
    rw [Pi.add_apply, Pi.smul_apply, hy hzy, smul_zero, add_zero]
    exact fun _ _ _ _ => rfl
  slope := hd.congr_of_eventuallyEq (h.seats_here.mono fun _ ht => ht.conclusion.residual_eq hz)

lemma variation_gen (h : s.Pencil g v r x) (hz : 0 ≤ s.z x)
    (hw : ∀ᶠ y in 𝓝 x, s.z y = 0 → v y = 0) :
    Variation (s.rep g) (fun t => s.rep (g + t • v)) (s.lin g v) (s.showP x)
      (deriv (fun t => s.sourceAt x (g x + t • v x) (r t x)) 0) := by
  apply h.variation_of_deriv hz hw (Eventually.of_forall fun _ => rfl)
  let m (t : ℝ) := (g x + t • v x, r t x)
  have hm : ContDiffAt ℝ ∞ m 0 :=
    (contDiffAt_id.prodMk contDiffAt_const).then_geo (h.cd.prodMk h.resid)
  have hn : s.Near x (m 0).1 := by simpa [m] using h.near
  exact ((s.source_diff h.mem hn (r 0 x)).comp (f := m) 0
    (hm.differentiableAt (by decide))).hasDerivAt

lemma variation_at_bg (h : s.Pencil s.bg v r x) (hz : 0 ≤ s.z x)
    (hw : ∀ᶠ y in 𝓝 x, s.z y = 0 → v y = 0)
    (hr : r 0 x = 0) (hr' : HasDerivAt (fun t => r t x) 0 0) :
    Variation 0 (fun t => s.rep (s.bg + t • v)) (s.lin s.bg v) (s.showP x) 0 := by
  apply h.variation_of_deriv hz hw ((s.nhds_dom h.mem).mono fun _ hy => (s.rep_background hy).symm)
  let m (t : ℝ) := s.bg x + t • v x
  have hm : DifferentiableAt ℝ m 0 :=
    ((contDiffAt_id.prodMk contDiffAt_const).then_geo h.cd).differentiableAt (by decide)
  have hn : s.Near x (m 0) := by simpa [m] using h.near
  have hd := diffAt_zero_right hm hr' hr (s.source_diff h.mem hn 0) (s.linear_sourceAt x)
  rw [(s.linear_sourceAt x _).map_zero] at hd
  exact hd

end Pencil

/-! ## Linearized inversion -/

lemma Pencil.lin_twisted_eq [GeoExterior] [ConformalAPI] [CurvatureAPI]
    [InitialAPI] [RawAPI] [CovarianceAPI] [ReflectionAPI]
    {s : Skin} {g v r x} (h : s.Pencil g v r (twist x)) (hn : s.Near x (twisted g x)) :
    s.lin (twisted g) (twisted v) (s.showP x) = pullPhase .inversion (s.lin g v) (s.showP x) := by
  have h' := h.twist_chart hn
  have hl := via_linear h.derives_at
    ((ReflectionAPI.viaPhase_unit .inversion).lin (s.showP x).2)
  rw [show s.showP (twist x) = Reflection.inversion.map (s.showP x) from s.showP_twist _] at hl
  refine h'.derives_at.unique (hl.congr_of_eventuallyEq ?_)
  filter_upwards [h.seats_here, h'.seats_here] with t ht ht'
  have e : twisted (g + t • v) = twisted g + t • twisted v := by
    funext y
    simp only [twisted, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
  rw [← e] at ht' ⊢
  exact ht.rep_twisted_eq ht'.near

/-! ## Providers -/

variable [GeoExterior] [ConformalAPI] [InitialAPI] [RawAPI]

def formulas : s.Forms where
  conn0 := s.conn0Fn
  connD := s.connDFn
  phase := s.phaseFn
  cd_conn0 hx hn := s.cd_conn0Fn hx hn
  cd_connD hx hn := s.cd_connDFn hx hn
  cd_phase hx hn := s.cd_phaseFn hx hn
  conn_eq h := h.connFn_value
  phase_eq h := h.phaseFn_value
  lin_eq h := h.lin_weight

theorem theory [CurvatureAPI] [CovarianceAPI] [ReflectionAPI]
    [EdgeAPI] [Sweep.Gauge.WallFrameAPI] : Theory where
  near_bg s _ hx := s.near_background hx
  near_open hg hx := near_eventually _ hx hg
  seat_open := Seat.eventually
  fits_bg s _ hx := s.fits_background hx
  rep_bg s _ hx := s.rep_background hx
  source_linear := linear_sourceAt
  lift_congr := Recipe.lift_congr
  rep_congr hx _ _ he := rep_congr_at _ hx he
  output := Seat.conclusion
  cmAt_rep h := h.regular.lift_cd
  wall := Seat.wall_match
  derives h := h.derives_at
  seat_var := Pencil.seats
  cmAt_lin h := h.cm_lin
  cmAt_var h := h.cm_var
  solderVar_eq := Pencil.solderVar_value
  derives_weyl := Pencil.weyl_derivative
  variation := Pencil.variation_gen
  variation_free := Pencil.variation_at_bg
  seat_twisted := Seat.twist_chart
  fits_twisted := Fits.twist_chart
  rep_twisted := Seat.rep_twisted_eq
  pencil_twisted := Pencil.twist_chart
  lin_twisted := Pencil.lin_twisted_eq
  rep_read s t g _ hp := s.rep_read_eq t g hp
  lin_read s t g v _ hp := s.lin_read_eq t g v hp
  fits_read := Fits.read_chart
  pencil_read := Pencil.read_chart

end Skin
end ADS.Soft.Geo
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Geo.Skin.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
