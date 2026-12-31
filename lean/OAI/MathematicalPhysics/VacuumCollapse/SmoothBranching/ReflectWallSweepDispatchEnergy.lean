module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDispatchPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# PEC subsidiary system and constraint propagation

For constraint propagation we evolve:

* Spatial E, F, plus ψ and the tractor length gap. Pure transport.
* The Dirac component of H.
* Covariant ∇ψ, as a Dirac variable.

At principal level, exterior derivatives of the CEFE constraints
and d∇ψ, plus time derivatives of ψ and length, recover the transport
and Dirac operators on these variables. We give the exact symbol
factorization. This works at general covector ξ. At dt it lets us
recover at the Cauchy surface from spatial constraints (the transport
and Dirac symbols there are invertible). For derivatives, one then
combines this principal part logic with lower order estimates.

All these variables together form a "packet" `Bag`, which embeds in
two copies of State for applying the Dirac energy estimates.

## Guide

See Reduction (Dirac residual and wall identities) for notation.
Main maps:
* `spread`: from the packet, recover master forms (R = unsplit PEC
  constraints, ψ, length gap, ∇ψ). In particular H from the first
  Dirac slot (H is precisely the Dirac part, due to diagonality).
  We can even recover G, by the Dirac reduction identity, because the
  second Dirac slot encodes ∇ψ. We include all the source terms. Thus,
  `master`: the master forms equal a pointwise linear map (`unfolding`)
  applied to packet plus PEC source.
* `curl` of the master forms: satisfies a zeroth order system
  (`curl_body`), using the divergence identity DivAPI for R.
* `folding` on such curls: returns outputs of the transport plus Dirac
  operators (up to lower order terms). This principal-symbol point is
  `retrieve_symbol`; the first-order operator version is
  `retrieve_principal`. The torsion term in G is of the form F wedged
  with a one-form; in dG it only contributes via dF, which is separately
  recoverable from the curls.

`packet` is the variables encoded in two State values (`wrapBag`). Our
PDE for it, `packet_eq`, gives the output of the principal operator in
terms of undifferentiated variables, source, and first derivatives of
coefficients and source. (Wall flux inputs `h_wall`,
`Reduction.wall_z` are separate.)
Then `Parcel` gives the resulting pointwise estimates for using
the energy method. We only need second-order jets of all PEC fields.

In the last part (§Energy), `wake` is the current and we deduce
propagation and assemble the Propagation contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace ADS.Sweep
open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Dispatch
open scoped PolyFamily VRing
open Metric

open Reduction TwoForm

/-! ## Exterior algebra -/

section
variable {X : Type} [AddCommGroup X] [Module ℝ X]

def wedgeF (ξ : V 4) (F : Two X) :=
  d₂ (long4 ξ F)

def wedgeG (ξ : V 4) (g : Tri X) :=
  d₃ (long4 ξ g)

def wedgeψ (ξ : V 4) (z : Frm X) :=
  d₁ (long4 ξ z)

lemma wedgeG_pull (m : Mat 4 4) (ξ : V 4) (g : Tri X) :
    wedgeG (pull₁ m ξ) (pull₃ m g) = m.det • wedgeG ξ g := by
  have shift (h : Tri X) : wedgeG (pull₁ m ξ) h = wedgeG ξ (push m h) := by
    simp only [wedgeG, d₃, long4, Pi.smul_apply, pull₁, push, sum4_eq, Finset.sum_smul,
      smul_eq_mul, Finset.smul_sum, mul_smul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..
  rw [shift, pull₃, ← push_mul, Matrix.mul_adjugate, push_smul, push_one]
  simp only [wedgeG, d₃, long4, Pi.smul_apply, sum4_eq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma wedgeF_map (f : X →ₗ[ℝ] ℝ) (ξ : V 4) (F : Two X) (k : Fin 4) :
    wedgeF ξ (CEFE.map₂ f F) k = f (wedgeF ξ F k) := by
  have h (c : ℝ) : c • CEFE.map₂ f F = CEFE.map₂ f (c • F) :=
    Prod.ext (funext fun _ => (map_smul f c _).symm) (funext fun _ => (map_smul f c _).symm)
  simp only [wedgeF, d₂, cyc, long4, h, get_map₂_linear, ← map_add]
  fin_cases k <;> rfl

lemma wedgeF_scalar (m : Mat 4 4) (ξ : V 4) (F : Two ℝ) :
    wedgeF (pull₁ m ξ) (pull₂ m F) = pull₃ m (wedgeF ξ F) := by
  rw [pull₃, adj_eq]
  vring_mod [m,ξ]

lemma wedgeF_pull (m : Mat 4 4) (ξ : V 4) (F : Two X) :
    wedgeF (pull₁ m ξ) (pull₂ m F) = pull₃ m (wedgeF ξ F) := by
  funext i
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  rw [map_sub, ← wedgeF_map, ← pull₂_map₂_linear, wedgeF_scalar]
  simp only [pull₃, push, sum4_eq, map_sum, map_smul, wedgeF_map, sub_self]

end

lemma wedgeψ_pull (m : Mat 4 4) (ξ : V 4) (z : Spin) :
    wedgeψ (pull₁ m ξ) (pull₁ m z) = pull₂ m (wedgeψ ξ z) :=
  (pull₂_wedgeK_lor m ξ z).symm

lemma frame_pull (m : Mat 4 4) (ξ : V 4) : Symbol.frame m ξ = pull₁ m⁻¹ ξ := by
  rw [Symbol.frame_apply, pull₁, push_eq_mulVec]

/-! ## H-spin -/

/-- Convert the eight H-components into a spinor. Intertwines the
two conventions for Dirac symbols. -/
def hSpin (p : HP) : Spin :=
  -flip3 (fun i => (row3 (p.1 i) 0 0, row3 (-p.2 i) 0 0))

def hUnspin (v : Spin) : HP :=
  let f := -flip3 v
  (fun i => (f i).1 0, fun i => -(f i).2 0)

lemma hLeft (p : HP) : hUnspin (hSpin p) = p := by vring

lemma hSpin_pair (p q : HP) :
    Symbol.pairSpin (hSpin p) (hSpin q) = dotHP p q := by
  rw [Symbol.pairSpin_formula]; vring

lemma hSpin_dirac (ξ : V 4) (p : HP) :
    hSpin (CEFE.dirac ξ p) = Symbol.cliff ξ (hSpin p) := by
  rw [Symbol.cliff_apply]; vring

/-- Dirac component of H in coframe (before scaling). -/
def charge (s : Spin) : HP := hWedge flatLegs (diagR s) 0

lemma charge_column (c : ℝ) (s : Spin) :
    dColumn (c • charge s) = hWedge flatLegs (c • diagR s) := by vring

def hForm (m : Mat 4 4) (p : HP) :=
  pull₃ m (dColumn p)

variable {m : Mat 4 4}

lemma hForm_law (m : Mat 4 4) (c : ℝ) (s : Spin) :
    hForm m (c • charge s) = hWedge (colegs m) (c • curvature m s) := by
  have he : pull₁ m flatLegs = colegs m := by vring
  rw [hForm, charge_column, ← hWedge_pull, he, pull₂_smul]; rfl

def readHSpin (m : Mat 4 4) (dH : HP) :=
  hSpin (m⁻¹.det • dH)

lemma readHSpin_ok (hm : TimeFrame m) (ξ : V 4) (p : HP) :
    readHSpin m (wedgeG ξ (hForm m p)) = Symbol.spin m ξ (hSpin p) := by
  rw [readHSpin, ← wedgeG_pull, hForm, ← pull₃_mul, hm.mul_inv, pull₃_one, Symbol.spin_eq,
    frame_pull]
  change hSpin (contract4 _ (dColumn p)) = _
  rw [contract_dColumn, hSpin_dirac]

def mir4 (n : V 3) (v : V 4) :=
  CEFE.join (v 0) (mirror n (tail v))

def axial (n : V 3) (p : HP) : HP :=
  (-mir4 n p.1, mir4 n p.2)

lemma charge_mirror {n : V 3} (hn : dot n n = 1) (c : ℝ) (s : Spin) :
    c • charge (mirrorSpin n s) = axial n (c • charge s) := by vring_mod [n,hn]

def testAxial (n : V 3) (p : HP) :=
  dotHP p (CEFE.dirac (Parity.normal4 n) p)

lemma testAxial_neg {n : V 3} (hn : dot n n = 1) (p : HP) :
    testAxial n (axial n p) = -testAxial n p := by vring_mod [n,hn]

/-- Vanishing flux on an aligned wall for this H-spinor. It suffices
to test one covector; the flux test is odd under axial reflection. -/
lemma h_wall {ν : V 4} {n : V 3} (ha : Symbol.Aligned m ν n)
    (ht : ν 0 = 0) {s : Spin} (hs : oddSpin n s = 0) (c : ℝ)
    {w : State} (hw : w.spin = hSpin (c • charge s)) :
    ν ⬝ᵥ Symbol.flow m w = 0 := by
  let p := c • charge s
  have he : axial n p = p := by
    have he : mirrorSpin n s = s := Symbol.odd_zero.mp hs
    exact (charge_mirror ha.unit c s).symm.trans (by rw [he])
  have hz : testAxial n p = 0 :=
    neg_eq_self.mp ((testAxial_neg ha.unit p).symm.trans (congrArg _ he))
  rw [Symbol.dot_flow, Symbol.pair_apply, Symbol.symbol_apply, ht, zero_smul]
  change Symbol.pairTr _ 0 + Symbol.pairSpin w.spin (Symbol.spin m ν w.spin) = 0
  obtain ⟨a,h⟩ := ha.exists
  rw [map_zero, zero_add, Symbol.spin_eq, hw, h, map_smul, smul_apply,
    map_smul, ← hSpin_dirac, hSpin_pair]
  change a • testAxial n p = 0
  rw [hz, smul_zero]

/-! ## ∇ψ-spin -/

/-- The G component by the Dirac reduction, given F, auxiliary
spinor Z (= `flip3 z`) and PEC spin source S. -/
def gForm (m : Mat 4 4) (s : Spin) (c : ℝ) (F : Two TAlg) (Z S : Spin) :=
  pull₃ m (c • (torsion s (pull₂ m⁻¹ F) + (flip3 S - Z)))

def zForm (m : Mat 4 4) (Z : Spin) :=
  pull₁ m (flip3 Z)

/-- Torsion term in dG. -/
def dT (s : Spin) (dF : Tri TAlg) : LorAlg :=
  -(sum4 fun i => sum4 fun a => (dF i).e a • (diagR s).get a i)

def zOut (s : Spin) (dF : Tri TAlg) (dG : LorAlg) (dZ : Two LorAlg) : Spin :=
  CEFE.join (dT s dF - dG) (fun i => -(dZ.1 i) + (dZ.2 i).dual)

/-- Read the Dirac output on the auxiliary spinor. In frame:
gradient terms from the exterior derivative of ∇ψ;
divergence term from dG, removing the torsion contribution. -/
def readZ (m : Mat 4 4) (s : Spin) (c : ℝ)
    (dF : Tri TAlg) (dG : LorAlg) (dZ : Two LorAlg) : Spin :=
  zOut s (pull₃ m⁻¹ dF) (c⁻¹ • (m⁻¹.det • dG)) (pull₂ m⁻¹ dZ)

lemma zOut_ok (s : Spin) (ξ : V 4) (F : Two TAlg) (Z : Spin) :
    zOut s (wedgeF ξ F) (wedgeG ξ (torsion s F + (flip3 0 - Z))) (wedgeψ ξ (flip3 Z)) =
      Symbol.cliff ξ Z := by
  rw [Symbol.cliff_apply]
  vring_mod [ξ,s]

lemma wedgeG_smul (ξ : V 4) (c : ℝ) (g : Tri LorAlg) :
    wedgeG ξ (c • g) = c • wedgeG ξ g := by vring

lemma readZ_ok (hm : TimeFrame m) {c : ℝ} (hc : c ≠ 0)
    (s : Spin) (ξ : V 4) (F : Two TAlg) (Z : Spin) :
    readZ m s c (wedgeF ξ F) (wedgeG ξ (gForm m s c F Z 0)) (wedgeψ ξ (zForm m Z)) =
      Symbol.spin m ξ Z := by
  rw [readZ, ← wedgeF_pull, ← wedgeG_pull, ← wedgeψ_pull,
    gForm, zForm, ← pull₃_mul, ← pull₁_mul, hm.mul_inv, pull₃_one, pull₁_one,
    wedgeG_smul, inv_smul_smul₀ hc, zOut_ok, Symbol.spin_eq, frame_pull]

/-! ## Packet -/

def Carry := Sp3 Tcr × Sp3 TAlg × LorAlg × ℝ
cefe_inst Carry as Sp3 Tcr × Sp3 TAlg × LorAlg × ℝ

/-- Constraints carried and two Dirac slots. -/
def Bag := Carry × HP × Spin
cefe_inst Bag as Carry × HP × Spin

/-- Master forms (R, ψ, length, ∇ψ). -/
def Body := Res × LorAlg × ℝ × Spin
cefe_inst Body as Res × LorAlg × ℝ × Spin

/-- Their curls (time derivative on ψ, length). -/
def Curl := DivRes × LorAlg × ℝ × Two LorAlg
cefe_inst Curl as DivRes × LorAlg × ℝ × Two LorAlg

def curl (dx : Frm Body) : Curl :=
  (divOf (fun i => (dx i).1), (dx 0).2.1, (dx 0).2.2.1, d₁ (fun i => (dx i).2.2.2))

/-- Transport variables arranged to fit two Tr's. -/
def belt (v : Carry) : Tr × Tr :=
  let vv : Sp3 TAlg := fun i =>
    ((v.1 i).Ω, (v.1 i).n, CEFE.join (v.1 i).s 0, v.2.2.1)
  let l : Tcr := (v.2.2.2, 0, 0)
  ((l, vv), (0,v.2.1))

def unbelt (y : Tr × Tr) : Carry :=
  let v := y.1.2
  (fun i => ((v i).lam, (v i).e, (v i).p 0), y.2.2, (v 0).γ, y.1.1.Ω)

lemma unbelt_belt (v : Carry) : unbelt (belt v) = v := rfl

def tie (v : Carry) (h z : Spin) : State × State :=
  (((belt v).1,h), ((belt v).2,z))

def wrapBag (x : Bag) := tie x.1 (hSpin x.2.1) x.2.2

def unwrapBag (x : State × State) : Bag :=
  (unbelt (x.1.tr,x.2.tr), hUnspin x.1.spin, x.2.spin)

lemma unwrap_wrap (x : Bag) : unwrapBag (wrapBag x) = x :=
  Prod.ext (unbelt_belt _) (Prod.ext (hLeft _) rfl)

/-- Spread packet to master forms. Linear in packet plus PEC source. -/
def spread (m : Mat 4 4) (s : Spin) (c : ℝ) (y : Bag × State) : Body :=
  let x := y.1
  let E := CEFE.join y.2.I x.1.1
  let F := (y.2.tr.2,x.1.2.1)
  let G := gForm m s c F x.2.2 y.2.spin
  ((E,F,G,hForm m x.2.1),x.1.2.2.1,x.1.2.2.2,zForm m x.2.2)

def readCarry (C : Curl) : Carry :=
  (C.1.dE.1, -(tail C.1.dF), C.2.1, C.2.2.1)

def retrieve (m : Mat 4 4) (s : Spin) (c : ℝ) (C : Curl) :=
  tie (readCarry C) (readHSpin m C.1.dH)
    (readZ m s c C.1.dF C.1.dG C.2.2.2)

poly_compile [hSpin, hUnspin, charge, hForm, readHSpin,
  gForm, zForm, dT, zOut, readZ, curl, belt, unbelt, tie, wrapBag, unwrapBag,
  spread, readCarry, retrieve]

lemma readCarry_ok (m : Mat 4 4) (s : Spin) (c : ℝ) (ξ : V 4) (x : Bag) :
    readCarry (curl (long4 ξ (spread m s c (x,0)))) = ξ 0 • x.1 := by vring

lemma tie_symbol (m : Mat 4 4) (ξ : V 4) (v : Carry) (h z : Spin) :
    tie (ξ 0 • v) (Symbol.spin m ξ h) (Symbol.spin m ξ z) =
      (Symbol.symbol m ξ (tie v h z).1, Symbol.symbol m ξ (tie v h z).2) := by
  have hb : IsLinearMap ℝ belt := by poly_fam
  rw [tie, hb.map_smul, Symbol.symbol_apply, Symbol.symbol_apply]; rfl

lemma curl_H (ξ : V 4) (x : Body) :
    (curl (long4 ξ x)).1.dH = wedgeG ξ x.1.H := rfl
lemma curl_F (ξ : V 4) (x : Body) :
    (curl (long4 ξ x)).1.dF = wedgeF ξ x.1.F := by
  rw [curl, DivRes.dF, divOf, wedgeF]; rfl
lemma curl_G (ξ : V 4) (x : Body) :
    (curl (long4 ξ x)).1.dG = wedgeG ξ x.1.G := rfl
lemma curl_ψ (ξ : V 4) (x : Body) :
    (curl (long4 ξ x)).2.2.2 = wedgeψ ξ x.2.2.2 := rfl

/-- Symbol factorization. Exterior / time symbol applied to master
forms, in the absence of forcing, recovers both Dirac symbols. -/
lemma retrieve_symbol (hm : TimeFrame m) {c : ℝ} (hc : c ≠ 0)
    (s : Spin) (ξ : V 4) (x : Bag) :
    retrieve m s c (curl (long4 ξ (spread m s c (x,0)))) =
      (Symbol.symbol m ξ (wrapBag x).1, Symbol.symbol m ξ (wrapBag x).2) := by
  rw [retrieve, readCarry_ok, wrapBag, ← tie_symbol,
    curl_H, curl_F, curl_G, curl_ψ]
  exact congr (congrArg (tie _) (readHSpin_ok hm ξ x.2.1))
    (readZ_ok hm hc s ξ (0,x.1.2.1) x.2.2)

section Maps

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def cl (f : X → Y) (h : IsLinearMap ℝ f) :=
  (IsLinearMap.mk' f h).toContinuousLinearMap

lemma cl_apply (f : X → Y) (h : IsLinearMap ℝ f) (x : X) : cl f h x = f x := rfl

end Maps

def spreadL (m : Mat 4 4) (s : Spin) (c : ℝ) := cl (spread m s c) (by poly_fam)
def retrieveL (m : Mat 4 4) (s : Spin) (c : ℝ) := cl (retrieve m s c) (by poly_fam)
def curlL := cl curl (by poly_fam)
def wrapL := cl wrapBag (by poly_fam)
def unwrapL := cl unwrapBag (by poly_fam)

lemma retrieve_ray (hm : TimeFrame m) {c : ℝ} (hc : c ≠ 0)
    (s : Spin) (ξ : V 4) (x : Bag) :
    retrieveL m s c (curlL (long4 ξ (spreadL m s c (x,0)))) =
      (Symbol.symbol m ξ (wrapL x).1, Symbol.symbol m ξ (wrapL x).2) := by
  simp only [retrieveL, curlL, spreadL, wrapL, cl_apply]
  exact retrieve_symbol hm hc s ξ x

lemma retrieve_principal (hm : TimeFrame m) {c : ℝ} (hc : c ≠ 0)
    (s : Spin) (dx : Frm Bag) :
    retrieveL m s c (curlL (fun i => spreadL m s c (dx i,0))) =
      (principal m (fun i => (wrapL (dx i)).1), principal m (fun i => (wrapL (dx i)).2)) := by
  have split (v : Frm Body) : v = ∑ i, long4 (Pi.single i 1) (v i) := by
    funext i
    simp [long4, Pi.single_apply]
  simp only [split (fun i => spreadL m s c (dx i,0)), map_sum,
    Symbol.principal_eq, retrieve_ray hm hc]
  exact Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..)

lemma cd_clm {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : X → Y →L[ℝ] Z} {a : X} {k : ℕ∞ω}
    (h : ContDiffAt ℝ (k+1) (fun x : X × Y => L x.1 x.2) (a,0)) :
    ContDiffAt ℝ k L a := by
  simpa using ContDiffAt.fderiv (f := fun x => L x) (g := fun _ => 0)
    (x₀ := a) h contDiffAt_const (show k+1 ≤ k+1 from le_rfl)

abbrev Param := Mat 4 4 × Spin × ℝ

def unfolding (x : Param) := spreadL x.1 x.2.1 x.2.2
def folding (x : Param) := retrieveL x.1 x.2.1 x.2.2

lemma cd_unfolding {p : Param} (hd : p.1.det ≠ 0) : ContDiffAt ℝ 1 unfolding p := by
  apply cd_clm
  change ContDiffAt _ _ (fun x : Param × Bag × State => spread x.1.1 x.1.2.1 x.1.2.2 x.2) _
  poly_fam; exact hd

lemma cd_folding {p : Param} (hd : p.1.det ≠ 0) (hc : p.2.2 ≠ 0) :
    ContDiffAt ℝ 1 folding p := by
  apply cd_clm
  change ContDiffAt _ _ (fun x : Param × Curl => retrieve x.1.1 x.1.2.1 x.1.2.2 x.2) _
  poly_fam <;> first | exact hd | exact hc

/-! ## Master identity -/

def length (I : Tcr) (κ : ℝ) := I.dot I - κ

section
variable (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4)

def param : Param := (P.cof w p, spin w p, P.c)
def body : Body := (R P w p, aux w p, length (w p).I κ, nabla P w p)
def bag : Bag :=
  ((tail (R P w p).E, (R P w p).F.2, aux w p, length (w p).I κ),
   P.c • charge (spin w p), flip3 (z P w p))

end

variable {P : Problem} {w : V 4 → State} {κ : ℝ} {d : Drum} {p : V 4}

lemma mEF (hα : P.α = 1) (hw : P.Sol d w p) :
    EF (R P w p) = (P.source w p).tr := by
  rw [EF_response hα (hw.cd.differentiableAt (by decide))
    (hw.valid.cd_a.differentiableAt (by decide)), response, hw.eqn, zero_add]

lemma mG [TransformAPI] (hα : P.α = 1) (hw : P.Sol d w p) :
    (R P w p).G =
      gForm (P.cof w p) (spin w p) P.c (R P w p).F (flip3 (z P w p)) (P.source w p).spin := by
  have he := congrArg (pull₃ (P.cof w p))
    (G hα (hw.cd.of_le (by decide)) (hw.valid.cd_a.of_le (by decide)) hw.thread.det)
  have hl : IsLinearMap ℝ flip3 := by poly_fam
  rw [← pull₃_mul, hw.thread.inv_mul, pull₃_one, response, hw.eqn, zero_add, hl.map_sub] at he
  exact he

lemma mZ (hw : P.Sol d w p) :
    nabla P w p = zForm (P.cof w p) (flip3 (z P w p)) := by
  rw [zForm, Reduction.flip_flip, z, ← pull₁_mul, hw.thread.inv_mul, pull₁_one]

lemma mH : (R P w p).H = hForm (P.cof w p) (P.c • charge (spin w p)) :=
  (defects_H (P.raw w) p).trans (hForm_law (P.cof w p) P.c (spin w p)).symm

/-- Exact recovery of master forms, linearly from packet and source. -/
lemma master [TransformAPI] (hα : P.α = 1) (hw : P.Sol d w p) :
    body P w κ p =
      unfolding (param P w p) (bag P w κ p, P.source w p) := by
  have he := mEF hα hw
  have hE : (R P w p).E = CEFE.join (P.source w p).I (tail (R P w p).E) := by
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    all_goals rfl
  have hF : (R P w p).F = ((P.source w p).tr.2, (R P w p).F.2) :=
    Prod.ext (congrArg Prod.snd he) rfl
  have hG := mG hα hw
  rw [hF] at hG
  exact Prod.ext (Prod.ext hE (Prod.ext hF (Prod.ext hG mH)))
    (Prod.ext rfl (Prod.ext rfl (mZ hw)))

/-! ## Exterior system for master forms -/

def readAux (A : Frm TAlg) (ψ : LorAlg) (v : Spin) : Spin :=
  fun i => v i - (A i).op ψ

def op (A : Frm TAlg) (ψ : LorAlg) : Spin :=
  fun i => (A i).op ψ

def outcome (v : Raw × Frm (Frm TAlg)) (b : Body) : Curl :=
  let u := v.1
  let dψ := readAux u.A b.2.1 b.2.2.2
  (u.div 0 b.1 0, dψ 0, 2 * u.I.dot (b.1.E 0),
    d₁ (fun i => op (v.2 i) b.2.1 + op u.A (dψ i)))

poly_compile [length, readAux, op, outcome]

def outcomeL (v : Raw × Frm (Frm TAlg)) := cl (outcome v) (by poly_fam)

lemma cd_outcomeL : ContDiff ℝ 1 outcomeL := by
  rw [contDiff_iff_contDiffAt]
  intro v
  apply cd_clm
  change ContDiffAt _ _ (Function.uncurry outcome) _
  unfold Function.uncurry
  poly_fam

lemma readAux_ok : parts (aux w) p =
    readAux (P.raw w p).A (aux w p) (nabla P w p) := by
  funext i
  exact (add_sub_cancel_right ..).symm

def conn (P : Problem) (w : V 4 → State) (p : V 4) := (P.raw w p).A
def coeff (P : Problem) (w : V 4 → State) (p : V 4) :=
  (P.raw w p, parts (conn P w) p)

lemma cd_aux (hw : P.Sol d w p) : ContDiffAt ℝ 2 (aux w) p := by
  poly_fam; exact hw.cd

lemma cd_conn (hw : P.Sol d w p) : ContDiffAt ℝ 2 (conn P w) p :=
  hw.cd_raw.snd.fst

lemma curl_nabla (hw : P.Sol d w p) :
    d₁ (parts (nabla P w) p) =
    d₁ (fun i => op (parts (conn P w) p i) (aux w p) +
      op (conn P w p) (parts (aux w) p i)) := by
  have ha := cd_aux hw
  have hv : DifferentiableAt ℝ (parts (aux w)) p :=
    (cd_parts (k := 1) ha).differentiableAt one_ne_zero
  have hc := (cd_conn hw).differentiableAt (by decide)
  have hd := ha.differentiableAt (by decide)
  have ho : IsBilinearMap ℝ op := by poly_fam
  let B := Symbol.asCL₂ ho.toLinearMap
  have hf := (B.differentiableAt.comp _ hc).clm_apply hd
  have he (i j) :
      parts (nabla P w) p i j =
        pd i (pd j (aux w)) p +
          (op (parts (conn P w) p i) (aux w p) +
            op (conn P w p) (parts (aux w) p i)) j := by
    refine (congrFun (pd_add hv hf) j).trans ?_
    rw [Pi.add_apply, ← pd_apply hv j]
    exact congrArg (_ + ·) (congrFun (pd_bilinear B hc hd) j)
  apply congrArg two
  funext i j
  rw [he, he, pd_comm ha i j, add_sub_add_left_eq_sub]

lemma dot_energy (I dI : Tcr) (A : TAlg) :
    dI.dot I + I.dot dI = 2 * I.dot (dI + A.act I) := by vring

def len (w : V 4 → State) (κ : ℝ) (p : V 4) :=
  length (w p).I κ

lemma pd_len (hw : P.Sol d w p) (κ : ℝ) :
    pd 0 (len w κ) p = 2 * (P.raw w p).I.dot ((R P w p).E 0) := by
  let f := fun q => (P.raw w q).I
  have hf : DifferentiableAt ℝ f p := (hw.cd_raw.differentiableAt (by decide)).fst
  have h : IsBilinearMap ℝ Tcr.dot := by poly_fam
  let B := Symbol.asCL₂ h.toLinearMap
  change pd 0 (fun q => B (f q) (f q) - κ) p = _
  rw [pd_sub_const, pd_bilinear B hf hf]
  exact dot_energy ..

set_option backward.isDefEq.respectTransparency.types false in
/-- Exterior system, linear in master forms. -/
lemma curl_body [DivAPI] (hw : P.Sol d w p)
    (hd : DifferentiableAt ℝ (body P w κ) p) :
    curlL (parts (body P w κ) p) = outcomeL (coeff P w p) (body P w κ p) := by
  have he : parts (body P w κ) p = fun i =>
      (pd i (R P w) p, pd i (aux w) p, pd i (len w κ) p, pd i (nabla P w) p) :=
    funext fun i => by
      exact (pd_prodMk hd.fst hd.snd).trans (congrArg _ ((pd_prodMk hd.snd.fst hd.snd.snd).trans
        (congrArg _ (pd_prodMk hd.snd.snd.fst hd.snd.snd.snd))))
  have he' := readAux_ok (P := P) (w := w) (p := p)
  simp only [he, curlL, outcomeL, cl_apply, curl, outcome, body, coeff]
  rw [pd_len hw, ← he']
  have hz := curl_nabla hw
  exact congrArg₂ Prod.mk (div_defects hw.cd_raw)
    (congrArg (fun y => (_,_,y)) hz)

/-! ## Time symbol at the seed -/

def Seed := ResSp × ℝ × LorAlg × Sp3 LorAlg
cefe_inst Seed as ResSp × ℝ × LorAlg × Sp3 LorAlg

def seed (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4) : Seed :=
  ((R P w p).spatial, len w κ p, aux w p, tail (parts (aux w) p))

def load (A : Frm TAlg) (v : Seed) : Curl :=
  (((v.1.1,0), CEFE.join 0 (-v.1.2.1), v.1.2.2),
    v.2.2.1, v.2.1, (v.2.2.2 + tail (op A v.2.2.1),0))

def loadL (A : Frm TAlg) := cl (load A) (by poly_fam)

lemma cd_loadL : ContDiff ℝ 1 loadL := by
  rw [contDiff_iff_contDiffAt]
  intro x
  apply cd_clm
  change ContDiffAt _ _ (Function.uncurry load) _
  unfold Function.uncurry
  poly_fam

lemma curl_time (r : Res) (A : Frm TAlg) (ψ : LorAlg) (l : ℝ) (dψ : Spin) :
    curl (long4 Symbol.dt (r,ψ,l,cov A ψ dψ)) =
      load A (r.spatial,l,ψ,tail dψ) := by vring

def tim (x : Body) : Frm Body :=
  long4 Symbol.dt x

def timL := cl tim (by
  unfold tim
  poly_fam)

lemma curl_seed :
    curlL (timL (body P w κ p)) =
      loadL (conn P w p) (seed P w κ p) :=
  curl_time ..

def unf (P : Problem) (w : V 4 → State) (p : V 4) :=
  unfolding (param P w p)

def fol (P : Problem) (w : V 4 → State) (p : V 4) :=
  folding (param P w p)

def packet (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4) :=
  wrapL (bag P w κ p)

def stamps (m : Mat 4 4) (x : State × State) :=
  (Symbol.symbol m Symbol.dt x.1, Symbol.symbol m Symbol.dt x.2)

/-- Recovery from spatial constraints — both dt symbols from seeds
and source. -/
lemma stamps_at [TransformAPI] (hα : P.α = 1) (hc : P.c ≠ 0) (hw : P.Sol d w p) :
    stamps (P.cof w p) (packet P w κ p) =
      fol P w p (loadL (conn P w p) (seed P w κ p) -
        curlL (timL (unf P w p (0,P.source w p)))) := by
  rw [← curl_seed]
  have he : body P w κ p = unf P w p (bag P w κ p,P.source w p) := master hα hw
  rw [he, ← map_sub, ← map_sub, ← map_sub]
  rw [Prod.mk_sub_mk, sub_zero, sub_self, timL, cl_apply]
  exact (retrieve_ray hw.thread.toTimeFrame hc (spin w p) Symbol.dt (bag P w κ p)).symm

/-! ## Packet equation -/

def lowerDiff (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4) : Frm Body :=
  fun i => pd i (unf P w) p (bag P w κ p,P.source w p) +
    unf P w p (0,pd i (P.source w) p)

lemma parts_body [TransformAPI] (hα : P.α = 1)
    (hp : p ∈ d.tube) (hw : ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q)
    (hd : DifferentiableAt ℝ (body P w κ) p)
    (hu : DifferentiableAt ℝ (unf P w) p)
    (hb : DifferentiableAt ℝ (bag P w κ) p) :
    parts (body P w κ) p - lowerDiff P w κ p =
      fun i => unf P w p (parts (bag P w κ) p i,0) := by
  have hs := (hw.self_of_nhdsWithin hp).cd_source.differentiableAt (by decide)
  have em : body P w κ =ᶠ[𝓝[d.tube] p] fun q => unf P w q (bag P w κ q,P.source w q) :=
    hw.mono fun _ hw => master hα hw
  rw [parts_congr_rel d.uniqueDiffOn_tube hp hd (hu.clm_apply (hb.prodMk hs)) em]
  funext i
  rw [Pi.sub_apply, parts, pd_clm_apply hu (hb.prodMk hs), pd_prodMk hb hs,
    lowerDiff, add_sub_add_left_eq_sub, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  rfl

def doublePrincipal (m : Mat 4 4) (f : V 4 → State × State) (p : V 4) :=
  (principal m (parts (fun q => (f q).1) p),
   principal m (parts (fun q => (f q).2) p))

/-- Equation for the packet. PEC holds to first order at p,
including at boundary, by relative equality. -/
lemma packet_eq [TransformAPI] [DivAPI] (hα : P.α = 1) (hc : P.c ≠ 0)
    (hp : p ∈ d.tube) (hw : ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q)
    (hd : DifferentiableAt ℝ (body P w κ) p)
    (hu : DifferentiableAt ℝ (unf P w) p)
    (hb : DifferentiableAt ℝ (bag P w κ) p) :
    doublePrincipal (P.cof w p) (packet P w κ) p =
      fol P w p (outcomeL (coeff P w p) (body P w κ p) - curlL (lowerDiff P w κ p)) := by
  have h := hw.self_of_nhdsWithin hp
  have hL (f : State × State →L[ℝ] State) :
      parts (fun q => f (packet P w κ q)) p =
        fun i => f (wrapL (parts (bag P w κ) p i)) :=
    funext fun _ => pd_clm_comp (f.comp wrapL) hb
  have hf : parts (fun q => (packet P w κ q).1) p = fun i =>
      (wrapL (parts (bag P w κ) p i)).1 := hL (ContinuousLinearMap.fst ℝ ..)
  have hs : parts (fun q => (packet P w κ q).2) p = fun i =>
      (wrapL (parts (bag P w κ) p i)).2 := hL (ContinuousLinearMap.snd ℝ ..)
  rw [← curl_body h hd, ← map_sub, parts_body hα hp hw hd hu hb, doublePrincipal, hf, hs]
  exact (retrieve_principal h.thread.toTimeFrame hc (spin w p)
    (parts (bag P w κ) p)).symm

/-! ## Bounds -/

/-- Pointwise setup. The equations are imposed in a germ since we also
need their derivatives. In exact results we'll apply the bounds even to
nonstandard points of a standard compact. -/
structure Parcel (d : Drum) (P : Hy Problem) (w : Hy (V 4 → State))
    (κ : Hy ℝ) (p : Hy (V 4)) : Prop where
  mem : Ev (p ∈ d.tube)
  germ : Ev (∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q)
  hα : Ev (P.α = 1)
  scale : ∃ c : ℝ, c ≠ 0 ∧ Near (𝓝 c) P.c
  size : κ ≲ 1
  gauge : JetAt .base 2 1 P.a p
  state : JetAt .base 2 1 w p
  robust : Robust (P.cof w p)

lemma Fee.pi {X : Type} [NormedAddCommGroup X]
    {x : Hy (Frm X)} {a : Hy ℝ} (h : ∀ i : Fin 4, Fee a (x i)) : Fee a x := by
  have he : (∑ i, ‖x i‖) ≲ a := Bound.sum (fun i _ => h i)
  refine via he ?_
  intro
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    (fun i => Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.weaken {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (V 4 → X)} {p : Hy (V 4)} (h : JetAt .base 2 1 f p) : JetAt .base 1 1 f p :=
  h.of_le (ev_const.mpr (by decide))

namespace Parcel

variable {P : Hy Problem} {w : Hy (V 4 → State)} {κ a : Hy ℝ} {p : Hy (V 4)}
  (h : Parcel d P w κ p)
include h

lemma sol : Ev (P.Sol d w p) :=
  (h.germ.and h.mem).mono fun h => h.1.self_of_nhdsWithin h.2

lemma cval : Fee 1 P.c := by
  obtain ⟨_,_,hn⟩ := h.scale
  exact Fee.of_near hn

lemma cnz : Ev (P.c ≠ 0) := by
  obtain ⟨_,hne,hn⟩ := h.scale
  exact hn.ev_ne (.const _) hne

lemma jet_raw : JetAt .base 2 1 (P.raw w) p :=
  (h.state.prodMk (h.cval.constant.prodMk h.gauge)).fee_post cd_stateRaw

lemma jet_cof : JetAt .base 2 1 (P.cof w) p :=
  (h.state.prodMk h.gauge).fee_post cd_coframe

lemma jet_aux : JetAt .base 2 1 (aux w) p :=
  h.state.snd.apply 0

lemma jet_conn : JetAt .base 2 1 (conn P w) p :=
  h.jet_raw.snd.fst

lemma jet_R : JetAt .base 1 1 (R P w) p := by
  let f := fun x : Raw × Frm Raw => unsplitRaw x.1 x.2 0
  refine ((h.jet_raw.weaken.prodMk (h.jet_raw.fee_parts (k := 1))).fee_post
    (g := f) (by unfold f; poly_fam)).congr ?_
  refine h.jet_raw.cd.mono fun hc => ?_
  exact (hc.eventually (by decide)).mono fun _ hc =>
    unsplitAt_eq (hc.differentiableAt (by decide)) _

lemma jet_len : JetAt .base 2 1 (len w κ) p :=
  (h.state.fst.fst.prodMk (Fee.of_real h.size).constant).fee_post
    (g := fun x => length x.1 x.2) (by poly_fam)

lemma jet_nabla : JetAt .base 1 1 (nabla P w) p :=
  (h.jet_conn.weaken.prodMk
    (h.jet_aux.weaken.prodMk (h.jet_aux.fee_parts (k := 1)))).fee_post
      (g := fun x => cov x.1 x.2.1 x.2.2) (by poly_fam)

lemma jet_body : JetAt .base 1 1 (body P w κ) p :=
  h.jet_R.prodMk (h.jet_aux.weaken.prodMk (h.jet_len.weaken.prodMk h.jet_nabla))

lemma jet_param : JetAt .base 1 1 (param P w) p :=
  h.jet_cof.weaken.prodMk (h.state.weaken.snd.prodMk h.cval.constant)

lemma base_param :
    ∃ x, Near (𝓝 x) (param P w p) ∧ TimeFrame x.1 ∧ x.2.2 ≠ 0 := by
  obtain ⟨m,hm,hn⟩ := h.robust
  obtain ⟨s,hs⟩ := h.jet_param.snd.fst.fee.near
  obtain ⟨c,hne,hc⟩ := h.scale
  exact ⟨(m,s,c),hn.prodMk (hs.prodMk hc),hm.toTimeFrame,hne⟩

lemma jet_unf : JetAt .base 1 1 (unf P w) p := by
  obtain ⟨x,hx,ht,-⟩ := h.base_param
  exact h.jet_param.fee_comp hx (cd_unfolding ht.det)

lemma jet_fol : JetAt .base 1 1 (fol P w) p := by
  obtain ⟨x,hx,ht,hc⟩ := h.base_param
  exact h.jet_param.fee_comp hx (cd_folding ht.det hc)

lemma jet_bag : JetAt .base 1 1 (bag P w κ) p := by
  obtain ⟨x,hx,ht,-⟩ := h.base_param
  obtain ⟨b,hb⟩ := h.jet_body.fee.near
  let f : Param × Body → Bag := fun y =>
    let x := y.1
    let b := y.2
    ((tail b.1.E,b.1.F.2,b.2.1,b.2.2.1), x.2.2 • charge x.2.1,
      flip3 (pull₁ x.1⁻¹ b.2.2.2))
  exact (h.jet_param.prodMk h.jet_body).fee_comp (hx.prodMk hb)
    (g := f) (by unfold f; poly_fam; exact ht.det)

lemma jet_packet : JetAt .base 1 1 (packet P w κ) p :=
  h.jet_bag.map wrapL

lemma fee_coeff : Fee 1 (outcomeL (coeff P w p)) :=
  ((h.jet_raw.weaken.prodMk (h.jet_conn.fee_parts (k := 1))).fee_post cd_outcomeL).fee

omit h in
lemma fee_bag (hp : Fee a (packet P w κ p)) : Fee a (bag P w κ p) :=
  (hp.map unwrapL).cong (unwrap_wrap (bag P w κ p))

lemma fee_body [TransformAPI] (hp : Fee a (packet P w κ p)) (hs : Fee a (P.source w p)) :
    Fee a (body P w κ p) :=
  (h.jet_unf.fee.cl ((fee_bag hp).pair hs)).congr
    ((h.hα.and h.sol).mono fun hh => (master hh.1 hh.2).symm)

lemma fee_defect [TransformAPI] (hp : Fee a (packet P w κ p)) (hs : Fee a (P.source w p)) :
    P.defect w κ p ≲ a :=
  let hb := h.fee_body hp hs
  (hb.fst.bound.add hb.snd.snd.fst.bound).add hb.snd.fst.bound

/-- Source jet costs a; if packet also costs a, so does the output
of its principal operator. -/
lemma fee_principal [TransformAPI] [DivAPI]
    (hp : Fee a (packet P w κ p)) (hs : JetAt .base 1 a (P.source w) p) :
    Fee a (doublePrincipal (P.cof w p) (packet P w κ) p) := by
  have hl : Fee a (lowerDiff P w κ p) := by
    apply Fee.pi
    intro i
    exact ((h.jet_unf.pd (k := 0) i).fee.cl ((fee_bag hp).pair hs.fee)).add
      (h.jet_unf.fee.cl (Fee.zero.pair (hs.pd (k := 0) i).fee))
  refine (h.jet_fol.fee.cl ((h.fee_coeff.cl (h.fee_body hp hs.fee)).sub
    (hl.map curlL))).congr ?_
  filter_upwards [h.hα, h.cnz, h.mem, h.germ, h.jet_body.cd, h.jet_unf.cd, h.jet_bag.cd]
    with i ha hc hp hw hd hu hb
  exact (packet_eq ha hc hp hw (hd.differentiableAt (by decide))
    (hu.differentiableAt (by decide)) (hb.differentiableAt (by decide))).symm

omit h in
private lemma max_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : y ≤ z) :
    max x y ≤ x + z :=
  max_le (le_add_of_nonneg_right (hy.trans hz)) (hz.trans (le_add_of_nonneg_left hx))

omit h in
lemma fee_seed (hs : P.seed w κ p ≲ a) : Fee a (seed P w κ p) := by
  have he (s : Seed) : ‖s‖ ≤ ‖s.1‖ + |s.2.1| + ‖s.2.2.1‖ + ‖s.2.2.2‖ := by
    simp only [add_assoc]
    exact max_add (norm_nonneg _) (norm_nonneg s.2)
      (max_add (norm_nonneg _) (norm_nonneg s.2.2)
        (max_add (norm_nonneg _) (norm_nonneg _) le_rfl))
  exact Fee.via hs (he (seed P w κ p))

lemma unstamp {y : Hy State}
    (hx : Fee a (Symbol.symbol (P.cof w p) Symbol.dt y)) : Fee a y := by
  obtain ⟨m,hm,hn⟩ := h.robust
  refine ((Fee.of_near (hn.map_nhds
    (Symbol.cd_normalize hm.toTimeFrame).continuousAt)).cl hx).congr ?_
  refine h.sol.mono fun hw => ?_
  exact DFunLike.congr_fun (Symbol.normalize_dt hw.thread.toTimeFrame) y

/-- At the seed, packet size controlled. -/
lemma fee_packet [TransformAPI] (hb : P.seed w κ p ≲ a)
    (hs : Fee a (P.source w p)) : Fee a (packet P w κ p) := by
  have hf : Fee a (stamps (P.cof w p) (packet P w κ p)) := by
    have hl := (h.jet_conn.weaken.fee_post cd_loadL).fee
    refine (h.jet_fol.fee.cl ((hl.cl (fee_seed hb)).sub
      (((h.jet_unf.fee.cl (Fee.zero.pair hs)).map timL).map curlL))).congr ?_
    filter_upwards [h.hα, h.cnz, h.sol] with i ha hc hw
    exact (stamps_at ha hc hw).symm
  exact (h.unstamp hf.fst).pair (h.unstamp hf.snd)

end Parcel

end Dispatch

/-!
## Energy

Apply the scalar current argument of Region to the subsidiary
variables. Coercivity and divergence are as for PEC itself (Pair)
because this is again a Dirac + transport system. Wall flux vanishes
in two parts:

* H-spin flux tests the mirror parity of the PEC solution.
* ∇ψ-spin flux uses also the residual equation at the wall and tangential
  derivatives of that parity.
-/

namespace Dispatch
open Metric

open Reduction Gate

/-- Two Dirac currents, for the subsidiary packet. -/
def wake (P : Problem) (w : V 4 → State) (κ : ℝ) (p : V 4) :=
  let m := P.cof w
  let f := packet P w κ
  wind m (fun p => (f p).1) p + wind m (fun p => (f p).2) p

lemma adds {x y : Hy ℝ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y)) :
    x ≲ x+y ∧ y ≲ x+y :=
  ⟨.of_le hx (hy.mono le_add_of_nonneg_right),
   .of_le hy (hx.mono le_add_of_nonneg_left)⟩

lemma unsquare {x y : Hy ℝ} (h : x^2 ≲ y^2) : x ≲ y := by
  by_contra he
  exact StrictBound.not_bound (StrictBound.mul he he) (by simpa only [sq] using h)

section

variable {d : Drum} {P : Problem} {w : V 4 → State} {p : V 4}

lemma flow_nn {m : Mat 4 4} (h : Thread m 0) (v : State) :
    0 ≤ Symbol.flow m v 0 :=
  (Upright.of_thread h).sliced.causal_nonneg (Symbol.flow_causal h v)

lemma wake_causal (h : P.Sol d w p) (κ : ℝ) :
    (P.lor w).causal p (wake P w κ p) :=
  h.upright.sliced.good.causal_add (Symbol.flow_causal h.thread _) (Symbol.flow_causal h.thread _)

lemma wake_wall [TransformAPI] [DivAPI] (hα : P.α = 1) (hc : P.c ≠ 0)
    (hp : p ∈ d.wall)
    (h : ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q) (hs : P.source w p = 0) (κ : ℝ) :
    d.conormal p ⬝ᵥ wake P w κ p = 0 := by
  have hw := h.filter_mono (nhdsWithin_mono _ d.wall_subset_tube)
  have ha := wall_aligned hp hw
  have ht := d.conormal_zero p
  simp only [wake, wind, dotProduct_add]
  apply (show ∀ {x y : ℝ}, x = 0 → y = 0 → x+y=0 from fun hx hy => by rw [hx, hy, add_zero])
  · exact h_wall ha ht (odd_wall hp (hw.self_of_nhdsWithin hp)) P.c rfl
  · exact Symbol.wall_flow ha ht (wall_z hα hc hp hw hs)

end

namespace Parcel

variable {d : Drum} {P : Hy Problem} {w : Hy (V 4 → State)}
  {p : Hy (V 4)} {κ a : Hy ℝ} (h : Parcel d P w κ p)
include h

lemma wake_jet : JetAt .base 1 1 (wake P w κ) p :=
  (jet_wind h.robust h.jet_cof.weaken h.jet_packet.fst).add
    (jet_wind h.robust h.jet_cof.weaken h.jet_packet.snd)

lemma wake_nonneg : Ev (0 ≤ wake P w κ p 0) :=
  h.robust.thread.mono fun ht => add_nonneg (flow_nn ht _) (flow_nn ht _)

lemma wake_stamp :
    wake P w κ p 0 ≲ a^2 ↔ Fee a (packet P w κ p) := by
  let x := fun [UIdx] => packet P w κ p
  have hf := flow_coercive h.robust x.1
  have hg := flow_coercive h.robust x.2
  constructor
  · intro hw
    obtain ⟨hi,hj⟩ := adds (h.robust.thread.mono fun ht => flow_nn ht x.1)
      (h.robust.thread.mono fun ht => flow_nn ht x.2)
    exact Fee.pair (unsquare (hf.2.trans (hi.trans hw))) (unsquare (hg.2.trans (hj.trans hw)))
  · intro hx
    exact (hf.1.trans (hx.fst.bound.pow 2)).add (hg.1.trans (hx.snd.bound.pow 2))

lemma wake_zero :
    Ev (wake P w κ p 0 = 0) ↔ Fee 0 (packet P w κ p) := by
  rw [← h.wake_stamp, ← bound_zero_iff]
  simp

lemma wake_div [TransformAPI] [DivAPI]
    (hs : JetAt .base 1 a (P.source w) p)
    (ha : Ev (0 ≤ a)) (hb : a ≲ 1) :
    currentDiv (wake P w κ) p ≲ wake P w κ p 0 + a := by
  let b : Hy ℝ := Real.sqrt (wake P w κ p 0 + a)
  have he : Ev (b^2 = wake P w κ p 0 + a) :=
    (h.wake_nonneg.and ha).mono fun hh => Real.sq_sqrt (add_nonneg hh.1 hh.2)
  obtain ⟨hw,ha'⟩ := adds h.wake_nonneg ha
  have hx := h.wake_stamp.mp (hw.trans (.of_ev_eq (he.mono Eq.symm)))
  have hab : a ≲ b := by
    apply unsquare
    have : a^2 ≲ a := by simpa [_root_.sq] using hb.mul (.refl a)
    exact this.trans (ha'.trans (.of_ev_eq (he.mono Eq.symm)))
  have hy := h.fee_principal hx (hs.mono (Budget.bound_base.mpr hab))
  have hm := h.jet_cof.weaken
  have hf := h.jet_packet.fst
  have hg := h.jet_packet.snd
  have hd := div_wind h.robust hm (hf.cd.mono fun h => h.differentiableAt (by decide))
    hx.fst hy.fst
  have hd' := div_wind h.robust hm (hg.cd.mono fun h => h.differentiableAt (by decide))
    hx.snd hy.snd
  refine (hd.add hd').congr ?_ he
  filter_upwards [(jet_wind h.robust hm hf).cd, (jet_wind h.robust hm hg).cd] with _ hf hg
  exact (currentDiv_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))).symm

end Parcel

variable {d : Drum} {K E : Set (V 4)}

/-! ## Exact discharge -/

def Delivered (d : Drum) (P : Problem) (w : V 4 → State) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.source w q = 0

section
open Ultra.Extensions

variable {P : Problem} {w : V 4 → State} {κ : ℝ} {p : V 4}

lemma delivered_parcel (hα : P.α = 1) (hc : P.c ≠ 0) (hp : p ∈ d.tube)
    (h : Delivered d P w p)
    (κ : ℝ) {q : Hy (V 4)} (hq : Near (𝓝[d.tube] p) q) :
    Parcel d P w κ q ∧ JetAt .base 1 0 (P.source w) q := by
  unfold Delivered at h
  have hw := (h.self_of_nhdsWithin hp).1
  have hn := hq.of_within
  exact ⟨⟨hq.mem_of_within, hq.mem (eventually_eventually_nhdsWithin.mpr (h.mono fun _ h => h.1)),
      ev_const.mpr hα, ⟨_, hc, .const _⟩, .const _, .of_near hw.valid.cd_a hn, .of_near hw.cd hn,
      robust_closed hw hn⟩,
    jet_zero_near d.uniqueDiffOn_tube hq (hw.cd_source.of_le (by decide)) (h.mono fun _ h => h.2)⟩

lemma stop_seed (hp : p ∈ d.tube) (hw : P.Sol d w p)
    (he : ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) :
    P.seed w κ p = 0 := by
  have ht : tail (parts (fun q => (w q).ψ) p) = 0 := by
    change tail (parts (aux w) p) = 0
    rw [parts_congr_rel d.uniqueDiffOn_tube hp
      ((cd_aux hw).differentiableAt (by decide)) (differentiableAt_const 0)
      (he.mono fun _ h => h.2)]
    funext i
    simp [tail, parts, pd]
  have h := he.self_of_nhdsWithin hp
  have hl : (w p).I.dot (w p).I = κ := h.1.normEq
  rw [Problem.seed, h.1.eqn, hl, h.2, ht, show (0 : Res).spatial = 0 from rfl]
  simp

variable [TransformAPI] [DivAPI] [Lor.PathCalc]

/-- Exact propagation on a standard compact. -/
lemma full_seed (hα : P.α = 1) (hc : P.c ≠ 0)
    (hd : DrainedTo d (P.lor w) K E)
    (hw : ∀ p ∈ K, Delivered d P w p)
    (hb : ∀ x : V 3, tx 0 x ∈ K → P.seed w κ (tx 0 x) = 0)
    (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) :
    ∀ p ∈ K, P.Full w κ p := by
  have hv := fun p hp => delivered_parcel hα hc (hd.sub hp) (hw p hp) κ
    ((Near.const p).within (ev_const.mpr (hd.sub hp)))
  have hs := fun p hp => ev_const.mp (hv p hp).1.sol
  have hzero (p) (hp : p ∈ K) (hz : P.seed w κ p = 0) : wake P w κ p 0 = 0 := by
    obtain ⟨h,v⟩ := hv _ hp
    exact ev_const.mp (h.wake_zero.mpr (h.fee_packet (bound_zero_iff.mpr (ev_const.mpr hz)) v.fee))
  suffices hJ : ∀ p ∈ K, wake P w κ p 0 = 0 by
    intro p hp
    obtain ⟨h,v⟩ := hv _ hp
    exact Problem.full_of_defect (hs p hp).thread.det (ev_const.mp (bound_zero_iff.mp
      (h.fee_defect (h.wake_zero.mp (ev_const.mpr (hJ p hp))) v.fee)))
  apply density_pointwise hd (plumb_closed hs)
  · intro p hp
    obtain ⟨h,v⟩ := hv _ hp
    exact ⟨ev_const.mp h.wake_jet.cd, wake_causal (hs p hp) κ,
      fun hp => wake_wall hα hc hp (ev_const.mp h.germ) (ev_const.mp (Fee.zero_iff.mp v.fee)) κ⟩
  · intro p hp
    obtain ⟨_,hq,hn⟩ := hd.compact.exists_near hp
    obtain ⟨h,v⟩ := delivered_parcel hα hc (hd.sub hq) (hw _ hq) κ (hn.within (hp.mono fun h => hd.sub h))
    simpa only [add_zero] using h.wake_div v (ev_const.mpr le_rfl) .zero
  · intro p hp
    have hk := hd.stopSub hp
    exact hzero p hk (stop_seed (hd.sub hk) (hs p hk) (he p hp))
  · intro p hp ht
    have ee : tx 0 (sp p) = p := ht ▸ tx_sp p
    exact hzero p hp (ee ▸ hb (sp p) (ee.symm ▸ hp))

end

variable [TransformAPI] [DivAPI] [Lor.PathCalc]

lemma full_hy {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
    {P : Hy Problem} {w : Hy (V 4 → State)} {κ : Hy ℝ} {b : Hy (V 3 → State)}
    (hα : Ev (P.α = 1)) (hc : Ev (P.c ≠ 0))
    (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K (P.metric w))
    (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (P.Sol d w p ∧ P.source w p = 0))
    (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) →
      Ev (ContDiffAt ℝ 1 b x ∧ w (tx 0 x) = b x ∧ P.Initial b κ x))
    (he : ∀ p : Hy (V 4), d.Halo E p → Ev (P.Full w κ p)) :
    ∀ p : Hy (V 4), d.Halo K p → Ev (P.Full w κ p) := by
  have hi (x : Hy (V 3)) (hx : d.Halo K (tx 0 x)) :
      Ev (P.Initial (w ∘ tx 0) κ x) := by
    have he := hx.slice_germ (fun y => w (tx 0 y) = b y)
      (fun y h => (hb y h).mono fun r => r.2.1)
    filter_upwards [he, hw _ hx, hb x hx, hx.mem] with i he h h' hx
    exact h'.2.2.congr_rel d.uniqueDiffOn_base (Drum.tx_mem_tube.mp hx)
      (h.1.valid.cd_a.of_le (by decide)) h'.1 ((cd_slice h.1.cd).of_le (by decide))
      (he.mono fun _ h => h.symm)
  let R : Hy (V 3 → Prop) := fun x => P.seed w κ (tx 0 x) = 0
  have hr (x : Hy (V 3)) (hx : d.Halo K (tx 0 x)) : Ev (R x) := by
    filter_upwards [hx.slice_germ (P.Initial (w ∘ tx 0) κ) hi, hw _ hx, hx.mem]
      with i hi h hx
    exact Problem.seed_zero d.uniqueDiffOn_base (Drum.tx_mem_tube.mp hx) h.1 hi
  refine transfer hd hg ht (fun p => Delivered d P w p ∧ Root R p)
    (fun p => ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) (P.Full w κ)
    (fun _ h => (h.germ _ hw).and (root_halo R hr h)) (fun _ h => h.germ _ he) ?_
  filter_upwards [hα,hc] with i ha hc
  exact fun _ _ hd _ hw => full_seed ha hc hd (fun _ h => (hw _ h).1)
    (fun _ h => root_tx (hw _ h).2)

lemma full_from_feet_hy {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
    {P : Hy Problem} {w : Hy (V 4 → State)} {κ : Hy ℝ}
    (hα : Ev (P.α = 1)) (hc : Ev (P.c ≠ 0))
    (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K (P.metric w))
    (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (P.Sol d w p ∧ P.source w p = 0))
    (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (P.Full w κ (tx 0 x)))
    (he : ∀ p : Hy (V 4), d.Halo E p → Ev (P.Full w κ p)) :
    ∀ p : Hy (V 4), d.Halo K p → Ev (P.Full w κ p) := by
  refine full_hy (b := w ∘ tx 0) hα hc hd hg ht hw ?_ he
  intro x hx
  filter_upwards [hw _ hx, hb x hx] with i h hi
  exact ⟨(cd_slice h.1.cd).of_le (by decide), rfl, hi.initial h.1⟩

lemma full {d : Drum} {P : Problem} {w : V 4 → State} {K E : Set (V 4)}
    {κ : ℝ} {b : V 3 → State}
    (hα : P.α = 1) (hc : P.c ≠ 0)
    (hd : DrainedTo d (P.lor w) K E)
    (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.source w q = 0)
    (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x,
      ContDiffAt ℝ 1 b y ∧ w (tx 0 y) = b y ∧ P.Initial b κ y)
    (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) :
    ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q := by
  obtain ⟨hg,ht⟩ := plumb_tracks hd.sub (fun p h => (hw p h).mono fun _ h => h.1)
  intro p hp
  refine eventually_iff_near.mpr fun q hq =>
    full_hy (b := b) (ev_const.mpr hα) (ev_const.mpr hc) hd hg ht
      (fun _ h => h.ev hw) ?_ (fun _ h => h.ev he) q (.of_within hp hq)
  intro x hx
  obtain ⟨y,hy,h⟩ := hx.slice
  exact h.mem (hb y hy)

lemma full_from_feet {d : Drum} {P : Problem} {w : V 4 → State} {K E : Set (V 4)}
    {κ : ℝ}
    (hα : P.α = 1) (hc : P.c ≠ 0)
    (hd : DrainedTo d (P.lor w) K E)
    (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.source w q = 0)
    (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x, P.Full w κ (tx 0 y))
    (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q) :
    ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Full w κ q := by
  obtain ⟨hg,ht⟩ := plumb_tracks hd.sub (fun p h => (hw p h).mono fun _ h => h.1)
  intro p hp
  refine eventually_iff_near.mpr fun q hq =>
    full_from_feet_hy (ev_const.mpr hα) (ev_const.mpr hc) hd hg ht
      (fun _ h => h.ev hw) ?_ (fun _ h => h.ev he) q (.of_within hp hq)
  intro x hx
  obtain ⟨y,hy,h⟩ := hx.slice
  exact h.mem (hb y hy)

/-! ## Approximate discharge -/

omit [TransformAPI] [DivAPI] [Lor.PathCalc] in
lemma feet_lip {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (V 4 → X)} {a : Hy ℝ}
    (ha : Ev (0 ≤ a))
    (hf : ∀ p : Hy (V 4), d.Halo K p → JetAt .base 1 1 f p)
    (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Fee a (f (tx 0 x)))
    {p : Hy (V 4)} (hp : d.Halo K p) :
    Fee (|p 0| + a) (f p) := by
  obtain ⟨ht,ha'⟩ := adds (.of_forall (abs_nonneg (p 0))) ha
  by_cases ht' : 1 ≲ |p 0|
  · exact (hf p hp).fee.mono (ht'.trans ht)
  obtain ⟨u,hu,hn⟩ := hp.near
  let q := fun [UIdx] => tx 0 (sp p)
  have he : Ev (dist p q = |p 0|) := by
    refine .of_forall ?_
    intro
    rw [dist_eq_norm]
    have : p - q = tx (p 0) 0 := by
      nth_rw 1 [← tx_sp p]
      simp only [q, ← tx_sub, sub_zero, sub_self]
    rw [this, norm_tx, norm_zero, max_eq_left (norm_nonneg _)]
    rfl
  have hq : Near (𝓝[d.tube] u) q :=
    (near_ball hn (near_zero ht') (he.mono Eq.le)).within
      (hp.mem.mono fun h => Drum.tx_mem_tube.mpr h)
  obtain ⟨C,_,hc⟩ := jet_lip d.convex_tube (fun z hz => hf z (.of_within hu hz))
    (hn.within hp.mem) hq
  have h : Fee |p 0| (f p - f q) := by
    refine Bound.of_at C ?_
    filter_upwards [he, hc] with i he hc
    rw [abs_norm, abs_abs, ← he, ← dist_eq_norm]
    exact hc
  exact ((h.mono ht).add ((hb _ (.of_within hu hq)).mono ha')).cong (sub_add_cancel ..)

lemma approx {g : Lor (flat 4)} {K : Set (V 4)}
    {P : Hy Problem} {w : Hy (V 4 → State)} {κ σ : Hy ℝ}
    (hα : Ev (P.α = 1)) (hc : Ev (P.c = 1)) (hκ : κ ≲ 1)
    (hσ : σ ≺ 1) (hpos : Ev (0 < σ))
    (hd : Drained .space g K) (hg : Plumb .space g K)
    (ht : Tracks .space g K (P.metric w))
    (hw : ∀ p : Hy (V 4), Drum.space.Halo K p →
      Ev (P.Sol .space w p) ∧
      JetAt .base 2 1 P.a p ∧ JetAt .base 2 1 w p ∧ Robust (P.cof w p))
    (hs : ∀ p : Hy (V 4), Drum.space.Halo K p →
      JetAt .base 1 (σ^16) (P.source w) p)
    (hb : ∀ x : Hy (V 3), Drum.space.Halo K (tx 0 x) →
      P.seed w κ (tx 0 x) ≲ σ^16) :
    ∀ p : Hy (V 4), Drum.space.Halo K p → P.defect w κ p ≲ σ := by
  have ha : Ev (0 ≤ σ^16) := hpos.mono fun h => pow_nonneg h.le _
  have hsmall : σ^16 ≲ σ := by
    simpa only [one_pow, one_mul, ← pow_succ] using (hσ.bound.pow 15).mul (.refl σ)
  have hi (p : Hy (V 4)) (hp : Drum.space.Halo K p) : Parcel .space P w κ p :=
    ⟨hp.mem, hp.germ _ (fun _ h => (hw _ h).1), hα,
     ⟨1, one_ne_zero, (Near.const 1).congr (hc.mono Eq.symm)⟩, hκ,
     (hw _ hp).2.1, (hw _ hp).2.2.1, (hw _ hp).2.2.2⟩
  suffices hm : ∀ p : Hy (V 4), Drum.space.Halo K p → wake P w κ p 0 ≲ σ ^ 2 by
    intro p hp
    exact (hi p hp).fee_defect ((hi p hp).wake_stamp.mp (hm p hp)) ((hs p hp).fee.mono hsmall)
  apply density_small hd hg ht hσ hpos
  · intro p hp
    filter_upwards [(hi p hp).wake_jet.cd, (hw p hp).1] with i hc h
    exact ⟨hc, wake_causal h _, by simp⟩
  · exact fun p hp => (hi p hp).wake_div (hs p hp) ha (hsmall.trans hσ.bound)
  · intro p hp
    exact (hi p hp).wake_stamp.mpr (feet_lip ha (fun _ h => (hi _ h).jet_packet)
      (fun _ h => (hi _ h).fee_packet (hb _ h) (hs _ h).fee) hp)
  · exact fun p hp => (hi p hp).wake_jet

end Dispatch

/-- Assembly of the propagation contract. -/
theorem propagation_impl [Lor.PathCalc] [WP] [TransformAPI] [DivAPI] : Propagation :=
  ⟨Dispatch.grow, Dispatch.full, Dispatch.full_from_feet, Dispatch.unique, Dispatch.full_hy,
    Dispatch.full_from_feet_hy, Dispatch.unique_hy, Dispatch.smooth, Dispatch.approx⟩

end ADS.Sweep
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.propagation_impl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
