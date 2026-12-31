module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Evolution of the split conformal equations

Deterministic evolution system (Zc2), restoration, raw uniqueness.
This file proves `EvolutionAPI` and `CoreAPI`.

* `Energy` for normalized symbols. A positive flux in all temporal
  directions gives exactly the causality needed for finite propagation.
  Allow adding transport blocks.
* `Main`: the reduced system, with Maxwell energy on spatial a.
  `hiA` and `hiB` are symbol and energy form for that block.
  We check agreement with `redAt` by expanding a jet as sum of
  rank-one jets (covector times a state vector); the symbol
  calculation for one rank-one jet is `symb_jet`. Lower-order
  contributions capture derivatives of the gauge.
* `Subsidiary`: constraint propagation by the Bianchi identities.
  `fill` expresses full residuals in terms of spatial ones. For
  the H block this uses the Dirac flux. Thus, projecting the exterior
  derivatives, we get an equation for the spatial residuals; calculation
  of symbol again on rank-one jets, with lower-order terms now including
  derivatives of `fill`. Apply finite propagation `Depends.sym_zero`.
  The tractor norm is constant in a stronger sense and we just argue
  by extremum on dependence pieces for that part.
* `Core`: raw uniqueness. We split with zero gauge-a and mixed b,
  which requires solving an ODE (local `transport`, then
  `choose_a`). Germ uniqueness now follows by the reduction:
  the spatial solution is unique in full gauge and the raw solution
  can be read off from that.

Some local irreducibility and choices like `rewrite` are to avoid
costly defeq checks on deeply nested spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Evo

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing
open scoped FastInstances FastInstances.Normed
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
open scoped _root_.ContDiff Topology
open _root_.Filter

sb_fix_matrix

section

/-! ## Common setup: normalized symbol and causal symmetrizer -/

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Symb (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := V 4 → E →L[ℝ] E
abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

structure Energy (m : Mat 4 4) (A : Symb E) (B : Bil E) : Prop where
  linear (x : E) : IsLinearMap ℝ (fun k => A k x)
  dt (x) : A (flatLegs 0) x = x
  sym (k x y) : B (A k x) y = B (A k y) x
  pos {k} (hk : timelike (pull₁ m⁻¹ k)) {x} (hx : x ≠ 0) : 0 < B (A k x) x

def clm [FiniteDimensional ℝ E] (f : E → F) (h : IsLinearMap ℝ f) :=
  (h.mk' f).toContinuousLinearMap

def bil [FiniteDimensional ℝ E] (f : E → E → ℝ) (h : IsBilinearMap ℝ f) : Bil E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap).toContinuousLinearMap

lemma cdCL [FiniteDimensional ℝ E] {r : ℕ∞ω} {L : X → E →L[ℝ] F} {x : X}
    (h : ∀ y, ContDiffAt ℝ r (fun z => L z y) x) : ContDiffAt ℝ r L x := by
  -- As contDiffOn_clm_apply: evaluate on basis
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let forward := (e.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans
    (ContinuousLinearEquiv.piRing _)
  have hw : ContDiffAt ℝ r (forward ∘ L) x := contDiffAt_pi.mpr fun _ => h _
  convert forward.symm.contDiff.comp_contDiffAt x hw
  exact funext fun z => (forward.symm_apply_apply _).symm
variable {m : Mat 4 4} {v : V 3} {r : ℕ∞ω} {A : Symb E} {B : Bil E}

lemma pull₁_axis (m : Mat 4 4) (i : Fin 4) :
    pull₁ m (flatLegs i) = m i := by
  fin_cases i <;> vring

lemma timelike_iff (hm : TimeFrame m) (k : V 4) :
    timelike (pull₁ m⁻¹ k) ↔ (Cone.ofSlice (pull (eta 4) m)).temporal k := by
  rw [← hm.temporal_iff, pull₁, push_eq_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, hm.inv_mul, Matrix.transpose_one, Matrix.one_mulVec]

def rhs (A : Symb E) (i : Fin 3) := -A (flatLegs i.succ)

namespace Energy
variable (h : Energy m A B)
include h

lemma isEnergy (hm : TimeFrame m) : PDE.IsEnergy B := by
  exact ⟨fun x y => by simpa only [h.dt] using h.sym (flatLegs 0) x y,
    fun x hx => by
      have ht : timelike (pull₁ m⁻¹ (flatLegs 0)) := by rw [pull₁_axis]; exact hm.dt
      simpa only [h.dt] using h.pos ht hx⟩

lemma isSym (hm : TimeFrame m) (i : Fin 3) : PDE.IsSym B (rhs A i) := by
  intro x y
  simp only [rhs, neg_apply, map_neg]
  rw [h.sym, (h.isEnergy hm).1]

lemma nonneg {k} (hk : timelike (pull₁ m⁻¹ k)) (x) : 0 ≤ B (A k x) x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  exact (h.pos hk hx).le

lemma causal (hm : TimeFrame m) : PDE.CausalSymbol (pull (eta 4) m) B (rhs A) := by
  intro x
  have hc : tx (B x x) (fun i => -B (rhs A i x) x) =
      fun i => B (A (flatLegs i) x) x := by
    refine funext (Fin.cases (by simp [h.dt]) fun i => by simp [rhs])
  rw [hc, hm.sliced.good.causal_iff_forall_temporal]
  intro k hk
  convert h.nonneg ((timelike_iff hm k).mpr hk) x
  let L := (ContinuousLinearMap.apply ℝ ℝ x).comp
    (B.comp (clm _ (h.linear x)))
  change k ⬝ᵥ (fun i => L (flatLegs i)) = L k
  rw [clm_apply_eq_sum L k]
  have e (i) : flatLegs i = Pi.single i 1 := by
    funext
    simp [flatLegs, colegs, Matrix.one_apply, Pi.single_apply]
  simp only [dotProduct, e, smul_eq_mul]

lemma eqLHS (p : Frm E) :
    p 0 - ∑ i, rhs A i (p i.succ) = ∑ i, A (flatLegs i) (p i) := by
  conv_rhs => rw [Fin.sum_univ_succ, h.dt]
  simp only [rhs, neg_apply, Finset.sum_neg_distrib, sub_neg_eq_add]

end Energy

section
/-! Add a transport block. -/

def testT (v : V 3) (k : V 4) := dot4 k (join 1 v)

lemma testT_pos (ht : Thread m v) {k : V 4} (hk : timelike (pull₁ m⁻¹ k)) :
    0 < testT v k := by
  have hm := ht.toTimeFrame
  have ht' := (hm.time_iff _).mpr ht.time
  have h := (timelike_iff hm k).mp hk _ (hm.sliced.good.causal_of_time ht')
    (hm.sliced.good.ne_zero ht')
  rw [dotProduct, Fin.sum_univ_succ] at h
  rwa [testT, dot4, dot, sum3_eq]

variable (F) in
def extendA (v : V 3) (A : Symb E) : Symb (F × E) := fun k =>
  (testT v k • ContinuousLinearMap.id ℝ F).prodMap (A k)

variable (F) [FiniteDimensional ℝ F]
def euclid : Bil F := (PDE.exists_isEnergy F).choose

open ContinuousLinearMap in
def extendB (B : Bil E) : Bil (F × E) :=
  (euclid F).bilinearComp (fst ..) (fst ..) +
    B.bilinearComp (snd ..) (snd ..)

lemma Energy.extend (h : Energy m A B) (ht : Thread m v) :
    Energy m (extendA F v A) (extendB F B) := by
  let eu := euclid F
  have hEu : PDE.IsEnergy eu := (PDE.exists_isEnergy F).choose_spec
  have eval k x y : extendB F B (extendA F v A k x) y =
      testT v k * eu x.1 y.1 + B (A k x.2) y.2 := by
    rw [show _ * eu x.1 y.1 = eu (testT v k • x.1) y.1 by
      rw [map_smul, smul_apply, smul_eq_mul]]
    rfl
  constructor
  · intro x
    have hl : IsLinearMap ℝ (fun k => testT v k • x.1) := by poly_fam
    exact ⟨fun _ _ => Prod.ext (hl.map_add ..) ((h.linear x.2).map_add ..),
      fun _ _ => Prod.ext (hl.map_smul ..) ((h.linear x.2).map_smul ..)⟩
  · intro x
    refine Prod.ext ?_ (h.dt x.2)
    change testT v (flatLegs 0) • x.1 = x.1
    rw [show testT v (flatLegs 0) = 1 by vring, one_smul]
  · intro k x y
    rw [eval, eval, hEu.1, h.sym]
  · intro k hk x hx
    rw [eval]
    have hp := testT_pos ht hk
    by_cases h0 : x.1 = 0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (hEu.nonneg _))
        (h.pos hk fun e => hx (Prod.ext h0 e))
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (hEu.2 _ h0)) (h.nonneg hk _)

variable {x : X} [FiniteDimensional ℝ E]

lemma cdExtA {v : X → V 3} {A : X → Symb E} {k : V 4}
    (hv : ContDiffAt ℝ r v x) (ha : ContDiffAt ℝ r (fun z => A z k) x) :
    ContDiffAt ℝ r (fun z => extendA F (v z) (A z) k) x := by
  have ht : ContDiffAt ℝ r (fun z => testT (v z) k) x := by poly_fam; exact hv
  exact cdCL fun y => (ht.smul (contDiffAt_const (c := y.1))).prodMk
    (ha.clm_apply (contDiffAt_const (c := y.2)))

lemma cdExtB {B : X → Bil E} (hb : ContDiffAt ℝ r B x) :
    ContDiffAt ℝ r (fun z => extendB F (B z)) x :=
  cdCL fun y => cdCL fun w => (contDiffAt_const (c := euclid F y.1 w.1)).add
    ((hb.clm_apply (contDiffAt_const (c := y.2))).clm_apply (contDiffAt_const (c := w.2)))
end

/-! Expand a tuple of partials as sum of singletons. -/

lemma asSum (p : Frm E) :
    p = ∑ i, long4 (flatLegs i) (p i) := by
  funext j
  simp [long4, flatLegs, colegs, Matrix.one_apply]

/-! ## Maxwell block for main evolution -/

namespace Main

/-- Lift spatial a with threading-gauge zero. -/
def extend (v : V 3) (a : MaxA) : Frm LorAlg :=
  Fin.cons (-contract3 v a) a

def frame (m : Mat 4 4) (v : V 3) (a : MaxA) :=
  pull₁ m⁻¹ (extend v a)

def T (m : Mat 4 4) (v : V 3) := m *ᵥ join 1 v

lemma frame_spec (hm : TimeFrame m) (v : V 3) (a : MaxA) :
    contract4 (T m v) (frame m v a) = 0 := by
  rw [T, ← push_eq_mulVec, frame]
  have e (u) (x : Frm LorAlg) :
      contract4 (push m u) x = contract4 u (pull₁ m x) := by vring
  rw [e, ← pull₁_mul, hm.inv_mul, pull₁_one]
  exact (show contract4 (join 1 v) (extend v a) = 0 from by vring)

lemma frame_ne (hm : TimeFrame m) (v : V 3) {a} (h : a ≠ 0) :
    frame m v a ≠ 0 := by
  intro e
  apply h
  have he : tail (pull₁ m (frame m v a)) = a := by
    rw [frame, ← pull₁_mul, hm.inv_mul, pull₁_one]
    funext; simp [tail, extend]
  rw [← he, e, (plin% (pull₁ (E := LorAlg) m)).map_zero]
  rfl

def antiSym (m : Mat 4 4) (v : V 3) (k : V 4) (a : MaxA) :=
  maxSymb (pull₁ m⁻¹ k) (frame m v a)

def principal (m : Mat 4 4) (v : V 3) (k : V 4) (a : MaxA) :=
  timeSolve m (antiSym m v k a)

def hiA (m : Mat 4 4) (v : V 3) : Symb MaxA :=
  fun k => clm (principal m v k) (by poly_fam)

/-- Time energy. -/
def test (m : Mat 4 4) (v : V 3) (a b : MaxA) :=
  dotA (antiAt m (a, 0)) (maxTest (T m v) (frame m v b))

def hiB (m : Mat 4 4) (v : V 3) : Bil MaxA := bil (test m v) (by poly_fam)

lemma flux (hm : TimeFrame m) (v : V 3) (k : V 4) (a b : MaxA) :
    hiB m v (hiA m v k a) b =
      dotA (antiSym m v k a) (maxTest (T m v) (frame m v b)) := by
  change dotA (antiAt m (timeSolve m _, _)) _ = _
  rw [hm.antiAt_timeSolve]

lemma hiEnergy [MaxwellAPI] (ht : Thread m v) : Energy m (hiA m v) (hiB m v) := by
  have hm := ht.toTimeFrame
  constructor
  · intro a
    change IsLinearMap ℝ (fun k => principal m v k a)
    poly_fam
  · intro a
    change timeSolve m (maxSymb _ (pull₁ _ _)) = _
    have e : wedgeK (flatLegs 0) (extend v a) = (a, 0) := by vring
    rw [← antiAt_wedgeK, e, MaxwellAPI.timeSolve_antiAt hm]
  · intro k a b
    rw [flux hm, flux hm]
    exact MaxwellAPI.maxTest_sym (frame_spec hm v a) (frame_spec hm v b) _
  · intro k hk a ha
    rw [flux hm]
    exact MaxwellAPI.maxTest_pos ht.time hk (frame_spec hm v a) (frame_ne hm v ha)

def symb (m : Mat 4 4) (v : V 3) : Symb SplitSp :=
  extendA _ v (extendA _ v (extendA _ v (hiA m v)))

def form (m : Mat 4 4) (v : V 3) : Bil SplitSp :=
  extendB _ (extendB _ (extendB _ (hiB m v)))

lemma energy [MaxwellAPI] (ht : Thread m v) : Energy m (symb m v) (form m v) :=
  (((hiEnergy ht).extend _ ht).extend _ ht).extend _ ht

lemma den_ne (hm : TimeFrame m) : denA (m⁻¹ 0) ≠ 0 :=
  (mul_pos hm.dt.1 (neg_pos.mpr hm.dt.2)).ne'

section
variable {m : X → Mat 4 4} {v : X → V 3} {x : X}
  (hm : ContDiffAt ℝ r m x) (hv : ContDiffAt ℝ r v x) (ht : TimeFrame (m x))
include hm hv ht

lemma cdSymb (k) : ContDiffAt ℝ r (fun z => symb (m z) (v z) k) x := by
  unfold symb
  apply cdExtA _ hv
  apply cdExtA _ hv
  apply cdExtA _ hv
  refine cdCL fun a => ?_
  change ContDiffAt ℝ r (fun z => principal (m z) (v z) k a) x
  poly_fam <;> first | exact hm | exact hv | exact ht.det | exact den_ne ht

lemma cdForm : ContDiffAt ℝ r (fun z => form (m z) (v z)) x := by
  unfold form
  apply cdExtB
  apply cdExtB
  apply cdExtB
  refine cdCL fun a => cdCL fun b => ?_
  change ContDiffAt ℝ r (fun z => test (m z) (v z) a b) x
  poly_fam <;> first | exact hm | exact hv | exact ht.det
end

/-! ## Main system and verification of symbol -/

def liftState (v : V 3) (x : SplitSp) : Split :=
  (x.I, Fin.cons (-contract3 v x.U) x.U, (cross3 v x.b, x.b), extend v x.a)

def liftDriver (x : SplitSp) (d : Driver) : Split :=
  (0, Fin.cons (d.g.U - contract3 d.v x.U) 0,
    (d.g.b + cross3 d.v x.b, 0), Fin.cons (d.g.a - contract3 d.v x.a) 0)

variable {u : V 4 → SplitSp} {d : V 4 → Driver} {z : V 4}

lemma pd_decode (hu : DifferentiableAt ℝ u z) (hd : DifferentiableAt ℝ d z)
    (i : Fin 4) :
    pd i (decode u d) z =
      liftState (d z).v (pd i u z) + liftDriver (u z) (pd i d z) := by
  let F (x : SplitSp × Driver) := x.1.decode x.2
  have hf : DifferentiableAt ℝ F (u z, d z) := by unfold F; poly_fam
  have step {u' : V 4 → SplitSp} {d' : V 4 → Driver}
      (hu' : DifferentiableAt ℝ u' z) (hd' : DifferentiableAt ℝ d' z)
      (eu : u' z = u z) (ed : d' z = d z) :
      pd i (decode u' d') z = fderiv ℝ F (u z, d z) (pd i u' z, pd i d' z) := by
    rw [← eu, ← ed] at hf ⊢
    exact (pd_comp hf (hu'.prodMk hd')).trans (congrArg _ (pd_prodMk hu' hd'))
  calc
    _ = pd i (decode u (fun _ => d z)) z + pd i (decode (fun _ => u z) d) z := by
      rw [step hu hd rfl rfl, step hu (differentiableAt_const _) rfl rfl,
        step (differentiableAt_const _) hd rfl rfl, pd_const, pd_const, ← map_add]
      simp
    _ = _ := by
      have le (x : SplitSp) (d) : x.decode d =
          liftState d.v x + (0 : SplitSp).decode d := by vring
      have re (x : SplitSp) (d) : x.decode d = liftDriver x d + x.decode 0 := by vring
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [funext (fun y => show decode u (fun _ => d z) y = _ from le (u y) (d z)),
          pd_add_const]
        exact pd_clm_comp (clm (liftState (d z).v) (by poly_fam)) hu
      · rw [funext (fun y => show decode (fun _ => u z) d y = _ from re (u z) (d y)),
          pd_add_const]
        exact pd_clm_comp (clm (liftDriver (u z)) (by poly_fam)) hd

/-- Linear part in the jet. -/
def top (m : Mat 4 4) (d : SplitD) : Res :=
  (d.dI, d.dU, d.db, hWedge (colegs m) d.da)

lemma res_affine (x : Split) (d e : SplitD) (Y : Current) :
    x.res (d + e) Y = top x.cof d + x.res e Y := by
  have h : x.resH (d.da + e.da) Y =
      hWedge x.e d.da + x.resH e.da Y := by
    unfold Split.resH resH Split.r
    rw [add_assoc, (plin% (hWedge x.e)).map_add, add_sub_assoc]
  exact Prod.ext (add_assoc d.dI e.dI _)
    (Prod.ext (add_assoc d.dU e.dU _) (Prod.ext (add_assoc d.db e.db _) h))

section
attribute [local irreducible] timeSolve
lemma symb_jet (hm : TimeFrame m) (v : V 3) (k : V 4) (x : SplitSp) :
    reduced m v (top m (ofPartials (long4 k (liftState v x)))) =
      symb m v k x := by
  have a : readAt m (hWedge (colegs m) (ofPartials (long4 k (liftState v x))).da) =
      antiSym m v k x.a := by
    rw [readAt_hWedge hm.det]
    change antiAt m (wedgeK k (extend v x.a)) = _
    exact antiAt_wedgeK ..
  change _ = (testT v k • x.I, testT v k • x.U, testT v k • x.b, principal m v k x.a)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (congrArg (timeSolve m) a))) <;> vring
end

abbrev Point := EParam × SplitSp
def value (x : Point) := x.2.decode x.1.1
def cof (x : Point) := (value x).cof
def thread (x : Point) := x.1.1.v
def gaugeD (x : Point) := ofPartials fun i => liftDriver x.2 (x.1.2.1 i)
def dom : Set Point := {x | Thread (cof x) (thread x)}
def source (x : Point) :=
  -reduced (cof x) (thread x) ((value x).res (gaugeD x) x.1.2.2)

lemma cd_cof (x : Point) : ContDiffAt ℝ r cof x := by poly_fam
lemma cd_thread (x : Point) : ContDiffAt ℝ r thread x := by poly_fam

lemma cd_source (x : Point) (h : TimeFrame (cof x)) : ContDiffAt ℝ r source x := by
  poly_fam <;> first | exact h.det | exact den_ne h

variable [MaxwellAPI]

def system : PDE.VarSymSystem EParam SplitSp where
  dom := dom
  A i x := rhs (symb (cof x) (thread x)) i
  F := source
  B x := form (cof x) (thread x)
  open_dom := MaxwellAPI.open_thread.preimage
    (by poly_fam : Continuous (fun x => (cof x, thread x)))
  smooth_A i x h :=
    (cdSymb (cd_cof x) (cd_thread x) h.1 _).neg.contDiffWithinAt
  smooth_F x h := (cd_source x h.1).contDiffWithinAt
  smooth_B x h := (cdForm (cd_cof x) (cd_thread x) h.1).contDiffWithinAt
  energy x h := (energy h).isEnergy h.1
  sym i x h := (energy h).isSym h.1 i

attribute [local irreducible] reduced ofPartials liftState top Split.res
theorem isReduction : IsReduction system where
  dom _ _ := Iff.rfl
  causal _ _ h := (energy h).causal h.1
  resid {u d z} hu hd hg Y := by
    let x : Point := (eparam d Y z, u z)
    let m := cof x
    let v := thread x
    change Thread m v at hg
    let p i := liftState v (pd i u z)
    have hp : splitD (decode u d) z = ofPartials p + gaugeD x := by
      rewrite [gaugeD, ← (plin% ofPartials).map_add]
      exact congrArg ofPartials (funext (pd_decode hu hd))
    let L := clm (fun q => reduced m v (top m (ofPartials q))) (by unfold reduced top; poly_fam)
    have symb : L p = ∑ i, symb m v (flatLegs i) (pd i u z) := by
      rewrite [asSum p, map_sum]
      exact Finset.sum_congr rfl fun _ _ => symb_jet hg.1 v _ _
    dsimp only [PDE.VarSymSystem.resid, system, redAt, resAt]
    rewrite [(energy hg).eqLHS (fun i => pd i u z), source, sub_neg_eq_add, hp, res_affine, ← symb]
    have hl : IsLinearMap ℝ (reduced m v) := by unfold reduced; poly_fam
    exact (hl.map_add (top m (ofPartials p))
      ((value x).res (gaugeD x) (Y z))).symm

end Main

/-! ## Subsidiary Dirac system -/

namespace Subsidiary

def principal (m : Mat 4 4) (k : V 4) (x : HP) :=
  dirac (pull₁ m⁻¹ k) (diracInv (m⁻¹ 0) x)

def hiA (m : Mat 4 4) : Symb HP := fun k => clm (principal m k) (by poly_fam)

def test (m : Mat 4 4) (x y : HP) :=
  dotHP x (diracInv (m⁻¹ 0) y)

def hiB (m : Mat 4 4) : Bil HP := bil (test m) (by poly_fam)

lemma hiEnergy [MaxwellAPI] (hm : TimeFrame m) : Energy m (hiA m) (hiB m) := by
  constructor
  · intro x
    change IsLinearMap ℝ (fun k => principal m k x)
    poly_fam
  · intro x
    change dirac (pull₁ _ _) _ = _
    rw [pull₁_axis, dirac_right hm.dt.2.ne]
  · intro k x y
    have e (x y) : dotHP x y = dotHP y x := by vring
    exact (MaxwellAPI.dirac_sym _ _ _).trans (e _ _)
  · intro k hk x hx
    have h : diracInv (m⁻¹ 0) x ≠ 0 := by
      intro he
      exact hx (by rw [← dirac_right hm.dt.2.ne x, he, (plin% (dirac (m⁻¹ 0))).map_zero])
    exact MaxwellAPI.dirac_pos hk h

def symb (m : Mat 4 4) (v : V 3) : Symb ResSp :=
  extendA _ v (extendA _ v (extendA _ v (hiA m)))

def form (m : Mat 4 4) : Bil ResSp :=
  extendB _ (extendB _ (extendB _ (hiB m)))

lemma energy [MaxwellAPI] (ht : Thread m v) : Energy m (symb m v) (form m) :=
  (((hiEnergy ht.1).extend _ ht).extend _ ht).extend _ ht

/-- Express residuals through spatial ones. -/
def fill (m : Mat 4 4) (v : V 3) (x : ResSp) : Res :=
  (Fin.cons (-contract3 v x.1) x.1, (cross3 v x.2.1, x.2.1),
    Fin.cons x.2.2.1 (long3 v x.2.2.1), diracFlux m x.2.2.2)

def fillL (m : Mat 4 4) (v : V 3) := clm (fill m v) (by poly_fam)

section
variable {m : X → Mat 4 4} {v : X → V 3} {x : X}
  (hm : ContDiffAt ℝ r m x) (ht : TimeFrame (m x))
include hm ht

lemma cdSymb (hv : ContDiffAt ℝ r v x) (k) :
    ContDiffAt ℝ r (fun z => symb (m z) (v z) k) x := by
  unfold symb
  apply cdExtA _ hv
  apply cdExtA _ hv
  apply cdExtA _ hv
  refine cdCL fun a => ?_
  change ContDiffAt ℝ r (fun z => principal (m z) k a) x
  poly_fam <;> first | exact hm | exact ht.det | exact neg_ne_zero.mpr ht.dt.2.ne

lemma cdForm : ContDiffAt ℝ r (fun z => form (m z)) x := by
  unfold form
  apply cdExtB
  apply cdExtB
  apply cdExtB
  refine cdCL fun a => cdCL fun b => ?_
  change ContDiffAt ℝ r (fun z => test (m z) a b) x
  poly_fam <;> first | exact hm | exact ht.det | exact neg_ne_zero.mpr ht.dt.2.ne

lemma cdFill (hv : ContDiffAt ℝ r v x) : ContDiffAt ℝ r (fun z => fillL (m z) (v z)) x := by
  refine cdCL fun a => ?_
  change ContDiffAt ℝ r (fun z => fill (m z) (v z) a) x
  poly_fam <;> first | exact hm | exact hv | exact ht.det | exact neg_ne_zero.mpr ht.dt.2.ne
end

lemma get_fill [MaxwellAPI] (hm : TimeFrame m)
    {s : Res} (hs : reduced m v s = 0) (hl : lowSlot (colegs m) s.H = 0) :
    s = fillL m v s.spatial := by
  have he : applyT v s.E = 0 := congrArg Prod.fst hs
  have hf : s.F.1 = cross3 v s.F.2 := sub_eq_zero.mp (congrArg (fun x => x.2.1) hs)
  have hg : long3 v (s.G 0) = tail s.G := sub_eq_zero.mp (congrArg (fun x => x.2.2.1) hs)
  have h0 : timeSolve m (readAt m s.H) = 0 := congrArg (fun x => x.2.2.2) hs
  have hr : readAt m s.H = 0 := by
    rewrite [← hm.antiAt_timeSolve (readAt m s.H), h0]
    exact (plin% (antiAt m)).map_zero
  have hh := MaxwellAPI.build_readAt hm hl
  rw [hr, MaxwellAPI.buildAt_zero] at hh
  refine Prod.ext ?_ (Prod.ext (Prod.ext hf rfl) (Prod.ext ?_ hh.symm))
  · change s.E = Fin.cons (-contract3 v (tail s.E)) _
    rw [← show s.E 0 = -contract3 v (tail s.E) from eq_neg_of_add_eq_zero_left he]
    exact (Fin.cons_self_tail _).symm
  · change s.G = Fin.cons _ (long3 v (s.G 0))
    rw [hg]; exact (Fin.cons_self_tail _).symm

/-- Mixed projection on div(E, F), full div(G, H). -/
def mixed (v : V 3) (r : DivRes) : ResSp :=
  (r.dE.1 - cross3 v r.dE.2,
    long3 v (r.dF 0) - tail r.dF,
    r.dG, r.dH)

lemma contract_flux (m : Mat 4 4) (k : V 4) (x : HP) :
    contract4 k (diracFlux m x) = principal m k x := by
  unfold diracFlux principal
  generalize diracInv _ x = y
  generalize m⁻¹ = n
  vring

section
attribute [local irreducible] principal
lemma symb_jet (m : Mat 4 4) (v : V 3) (k : V 4) (x : ResSp) :
    mixed v (divOf (long4 k (fill m v x))) = symb m v k x := by
  change _ = (testT v k • x.1, testT v k • x.2.1, testT v k • x.2.2.1, principal m k x.2.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (contract_flux _ _ _))) <;> vring
end

def mixL (v : V 3) := clm (mixed v) (by poly_fam)
def divL := clm divOf (by poly_fam)

lemma symb_sum (m : Mat 4 4) (v : V 3) (p : Frm ResSp) :
    mixL v (divL (fun i => fillL m v (p i))) = ∑ i, symb m v (flatLegs i) (p i) := by
  rewrite [asSum (fun i => fillL m v (p i)), map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => symb_jet m v _ (p i)

def divError (L : V 4 → ResSp →L[ℝ] Res) (z : V 4) :=
  divL.comp (ContinuousLinearMap.pi (parts L z))

lemma div_fill {L : V 4 → ResSp →L[ℝ] Res} {f : V 4 → ResSp} {s : V 4 → Res} {z : V 4}
    (hL : ContDiffAt ℝ 1 L z) (hf : ContDiffAt ℝ 1 f z)
    (e : s =ᶠ[𝓝 z] fun y => L y (f y)) :
    divL (fun i => L z (parts f z i)) = divRes s z - divError L z (f z) := by
  apply (sub_eq_iff_eq_add'.mpr ?_).symm
  have hp : parts s z =
      (fun i => parts L z i (f z)) + (fun i => L z (parts f z i)) :=
    funext fun _ => e.pd_eq.trans
      (pd_clm_apply (hL.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero))
  rewrite [divRes, hp]
  exact divL.map_add _ _

lemma contError {L : V 4 → ResSp →L[ℝ] Res} {z : V 4} (hL : ContDiffAt ℝ 1 L z) :
    ContinuousAt (divError L) z := by
  refine continuousAt_clm_apply.mpr fun x => ?_
  change ContinuousAt (fun y => divL (fun i => pd i L y x)) z
  refine divL.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
  exact (hL.pd (m := 0) i le_rfl).continuousAt.clm_apply continuousAt_const

lemma contMix : Continuous mixL :=
  continuous_clm_apply.mpr fun x =>
    (by poly_fam : Continuous (fun v => mixed v x))

attribute [local irreducible] symb fillL mixL divL divError

/-- Spatial charges propagate zero if the residuals are filled
and have exterior derivative linear in themselves. -/
lemma propagate [MaxwellAPI] {m : V 4 → Mat 4 4} {v : V 4 → V 3} {K D : Set (V 4)}
    {s : V 4 → Res} {G : V 4 → Res →L[ℝ] DivRes}
    (hd : PDE.Depends (fun z => pull (eta 4) (m z)) K D)
    (hm : ∀ z ∈ K, ContDiffAt ℝ 1 m z)
    (hv : ∀ z ∈ K, ContDiffAt ℝ 1 v z)
    (ht : ∀ z ∈ K, Thread (m z) (v z))
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 s z)
    (hf : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, s y = fillL (m y) (v y) (s y).spatial)
    (hG : ∀ z ∈ K, ContinuousAt G z)
    (hg : ∀ z ∈ K, divRes s z = G z (s z))
    (hb : ∀ z ∈ K ∩ D, (s z).spatial = 0) :
    ∀ z ∈ K, s z = 0 := by
  let f z := (s z).spatial
  have cf z (hz : z ∈ K) : ContDiffAt ℝ 1 f z := by unfold f; poly_fam; exact hs z hz
  let L z := fillL (m z) (v z)
  have cL z (hz : z ∈ K) : ContDiffAt ℝ 1 L z :=
    cdFill (hm z hz) (ht z hz).1 (hv z hz)
  suffices h : ∀ z ∈ K, f z = 0 by
    intro z hz
    calc s z = L z (f z) := (hf z hz).self_of_nhds
         _ = 0 := by rw [h z hz, map_zero]
  let P z := (mixL (v z)).comp ((G z).comp (L z) - divError L z)
  have cP z (hz : z ∈ K) : ContinuousAt P z :=
    (contMix.continuousAt.comp (hv z hz).continuousAt).clm_comp
      (((hG z hz).clm_comp (cL z hz).continuousAt).sub (contError (cL z hz)))
  refine hd.sym_zero (A := fun i z => rhs (symb (m z) (v z)) i)
    (B := fun z => form (m z)) (c := fun z => ‖P z‖) (fun z h => (ht z h).1.sliced) cf
    (fun i z h => (cdSymb (hm z h) (ht z h).1 (hv z h) _).neg)
    (fun z h => cdForm (hm z h) (ht z h).1)
    (fun z h => (energy (ht z h)).isEnergy (ht z h).1)
    (fun i z h => (energy (ht z h)).isSym (ht z h).1 i)
    (fun z h => (energy (ht z h)).causal (ht z h).1)
    (fun z h => (cP z h).norm.continuousWithinAt) ?_ hb
  intro z hz
  have e : s =ᶠ[𝓝 z] fun y => L y (f y) := hf z hz
  erw [(energy (ht z hz)).eqLHS (parts f z), ← symb_sum,
    div_fill (cL z hz) (cf z hz) e, hg z hz, e.self_of_nhds]
  exact (P z).le_opNorm _

end Subsidiary

/-! ## Tractor norm propagation by constancy -/

/-- A simple maximum principle: a scalar with vanishing derivative
on the dependence set propagates zero. -/
lemma constancy {g : V 4 → Mat 4 4} {K D : Set (V 4)} {f : V 4 → ℝ}
    (h : PDE.Depends g K D) (hg : ∀ z ∈ K, Sliced (g z))
    (hf : ∀ z ∈ K, HasFDerivAt f (0 : _ →L[ℝ] ℝ) z)
    (hb : ∀ z ∈ K ∩ D, f z = 0) :
    ∀ z ∈ K, f z = 0 := by
  intro z hz
  obtain ⟨k, hk, hz', hsub, a, hs⟩ := h z hz
  by_contra hn
  obtain ⟨δ, hd, hd'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (z 0 - a)^2 < (f z)^2 := by
    have h0 : (0 : ℝ) * (z 0 - a)^2 < (f z)^2 := by rw [zero_mul]; exact sq_pos_of_ne_zero hn
    have hc : ContinuousWithinAt (fun d => d * (z 0 - a)^2) (Set.Ioi 0) 0 :=
      (continuousAt_id.mul continuousAt_const).continuousWithinAt
    exact (Eventually.and (eventually_mem_nhdsWithin)
      (hc.tendsto.eventually (gt_mem_nhds h0))).exists
  let F (x : V 4) := (f x)^2 - δ * (x 0 - a)^2
  obtain ⟨x, hx, hx'⟩ := hk.exists_isMaxOn ⟨_, hz'⟩ (f := F) (by
    intro x hx
    exact (((hf x (hsub hx)).continuousAt.pow _).sub (continuousAt_const.mul
      (((continuous_apply 0).continuousAt.sub continuousAt_const).pow _))).continuousWithinAt)
  have hp : δ * (x 0 - a)^2 < (f x)^2 :=
    sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr hd') (hx' hz'))
  have hstep := (hs x hx).resolve_right fun hxD => by
    rw [hb x ⟨hsub hx, hxD⟩, sq (0 : ℝ), zero_mul] at hp
    exact (mul_nonneg hd.le (sq_nonneg _)).not_gt hp
  obtain ⟨w, hw, hw'⟩ : ∃ w : V 4, (x 0 - a) * w 0 < 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ k := by
    obtain ⟨w, hw, hw0⟩ := (hg x (hsub hx)).good.exists_time
    rcases hstep with ⟨ht, hst⟩ | ⟨ht, hst⟩
    · exact ⟨-w, mul_neg_of_pos_of_neg (sub_pos.mpr ht) (neg_neg_of_pos hw0),
        by simpa only [smul_neg, ← sub_eq_add_neg] using hst w hw0 hw⟩
    · exact ⟨w, mul_neg_of_neg_of_pos (sub_neg.mpr ht) hw0, hst w hw0 hw⟩
  let q (t : ℝ) := x + t • w
  have q0 : q 0 = x := by simp [q]
  have hq : HasDerivAt q w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x)
  let r := δ * (2 * -((x 0 - a) * w 0))
  have hder : HasDerivAt (fun t => F (q t)) r 0 := by
    have hdf : HasDerivAt (f ∘ q) 0 0 :=
      (hf (q 0) (q0.symm ▸ hsub hx)).comp_hasDerivAt 0 hq
    have hq0 : HasDerivAt (fun t => q t 0) (w 0) 0 :=
      (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hq
    convert! (hdf.pow 2).sub (((hq0.sub_const a).pow 2).const_mul δ) using 1
    dsimp [r]
    rw [q0]
    ring
  have hn : r ≤ 0 := by
    apply le_of_tendsto (hder.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [hw', eventually_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, q0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx' ht)) (le_of_lt ht0)
  exact hn.not_gt (mul_pos hd (mul_pos (by norm_num) (neg_pos.mpr hw)))

lemma norm_fixed {u : V 4 → Split} {z : V 4} {Y : Current}
    (hu : DifferentiableAt ℝ u z) (he : resAt u z Y = 0) :
    HasFDerivAt (fun y => (u y).I.dot (u y).I) (0 : _ →L[ℝ] ℝ) z := by
  let f y := (u y).I.dot (u y).I
  have hd : DifferentiableAt ℝ f z := by unfold f; poly_fam; exact hu
  have hP (i) : pd i f z = 0 := by
    have e : pd i (fun y => (u y).I) z = -((u z).U i).act (u z).I := by
      rw [show pd i (fun y => (u y).I) z = _ from pd_fst hu]
      exact eq_neg_of_add_eq_zero_left (congrArg (fun s => s.E i) he)
    let B := bil Tcr.dot (by poly_fam)
    have h1 : DifferentiableAt ℝ (fun y => (u y).I) z := hu.fst
    change pd i (fun y => B (u y).I (u y).I) z = 0
    rw [pd_bilinear _ h1 h1, e]
    exact (show ∀ (A : TAlg) (x : Tcr), Tcr.dot (-A.act x) x + x.dot (-A.act x) = 0
      from by intros; vring) _ _
  have he : fderiv ℝ f z = 0 := by
    apply ContinuousLinearMap.ext; intro v
    rw [clm_apply_eq_sum]
    exact Finset.sum_eq_zero fun i _ => (congrArg (v i • ·) (hP i)).trans (smul_zero _)
  exact he ▸ hd.hasFDerivAt

/-! ## Evolution API -/

open Subsidiary

def coupling (u : V 4 → Split) (Y : V 4 → Current) (z : V 4) :=
  clm (fun r => (u z).div (splitD u z).da (Y z) r 0) (by poly_fam)

lemma contCoupling {u : V 4 → Split} {Y : V 4 → Current} {z : V 4}
    (hu : ContDiffAt ℝ 2 u z) (hy : ContinuousAt Y z) :
    ContinuousAt (coupling u Y) z := by
  refine continuousAt_clm_apply.mpr fun r => ?_
  change ContinuousAt (fun y => (u y).div (splitD u y).da (Y y) r 0) z
  poly_fam [splitD]
  · exact hu.continuousAt
  · exact (cd_splitD (k := 1) hu).continuousAt
  · exact hy

lemma low_zero {u : V 4 → Split} {Y : V 4 → Current} {z : V 4} {c : ℝ}
    (hs : srcErrAt (u z).I (u z).A Y z c = 0) :
    lowSlot (colegs (u z).cof) (resAt u z (Y z)).H = 0 := by
  have ha : asymSource (legs (u z).A) (Y z) = 0 := congrArg Prod.fst hs
  rw [Split.legs_A] at ha
  change lowSlot (u z).e (resH _ _ _ _) = 0
  rw [lowSlot_resH, ha, (plin% LorAlg.dual).map_zero, smul_zero]

public theorem evolution [MaxwellAPI] [DivAPI] : EvolutionAPI where
  reduction := ⟨_, Main.isReduction⟩
  reduced_zero m v := (plin% (reduced m v)).map_zero
  restore {K B u v Y} hd hu hv hy ht hr hs hb := by
    let m z := (u z).cof
    have hm z (h : z ∈ K) : ContDiffAt ℝ 1 m z := by
      unfold m
      poly_fam
      exact (hu z h).of_le (by decide)
    refine propagate (G := coupling u Y) hd hm hv ht
      (fun z h => cd_resAt (hu z h) (hy z h)) ?_
      (fun z h => contCoupling (hu z h) (hy z h).continuousAt) ?_ hb
    · intro z h
      filter_upwards [(hm z h).continuousAt.eventually (ht z h).1.eventually,
        hr z h, hs z h] with w hw hr ⟨_, hs⟩
      exact get_fill hw hr (low_zero hs)
    · intro z h
      obtain ⟨c, hc⟩ := (hs z h).self_of_nhds
      rw [DivAPI.div_split (hu z h) ((hy z h).differentiableAt one_ne_zero) c, hc]
      rfl
  restore_norm hd hu ht hr hb z h :=
    sub_eq_zero.mp (constancy hd (fun _ h => (ht _ h).sliced)
      (fun _ h => (norm_fixed ((hu _ h).differentiableAt one_ne_zero) (hr _ h)).sub_const _)
      (fun _ h => sub_eq_zero.mpr (hb _ h)) z h)
  cd_raw := raw_smooth
  cd_driver _ := by poly_fam
  cd_decode _ := by poly_fam

end

section
namespace Core

/-! ## Unsplit consequences -/

lemma resH_det [MaxwellAPI] {Ω : ℝ} {e : Frm (V 4)} {Y : Current} {r s : Two LorAlg}
    (ht : TimeFrame (legsMat e))
    (h : resH Ω e r Y = resH Ω e s Y)
    (hr : r.2 = s.2) : r = s := by
  let m := legsMat e
  have ha : antiAt m r = antiAt m s := by
    rw [← readAt_hWedge ht.det, ← readAt_hWedge ht.det]
    exact congrArg _ (sub_left_inj.mp h)
  rewrite [← MaxwellAPI.complete_antiAt ht r, hr, ha]
  exact MaxwellAPI.complete_antiAt ht s

lemma dF_zero {f : V 4 → Res} {z : V 4} (h : ∀ᶠ y in 𝓝 z, (f y).F = 0) :
    (divRes f z).dF = 0 := by
  have e : (fun i => (parts f z i).F) = 0 := by
    funext i
    by_cases hf : DifferentiableAt ℝ f z
    · exact (pd_clm_comp (clm Res.F (by poly_fam)) hf).symm.trans
        ((Filter.EventuallyEq.pd_eq (g := fun _ => 0) h).trans (pd_const _))
    · unfold parts pd
      rw [fderiv_zero_of_not_differentiableAt hf]
      rfl
  change d₂ (fun i => (parts f z i).F) = 0
  rw [e]
  exact (plin% (d₂ (α := TAlg))).map_zero

lemma div_det {x : Raw} {s : Res} {Y : Current} {err : SrcErr}
    (hΩ : x.I.Ω ≠ 0) (hE : s.E = 0) (hF : s.F = 0) (hH : s.H = 0)
    (h : (x.div Y s err).dF = 0) : s = 0 := by
  have hs : s = (0, 0, s.G, 0) := Prod.ext hE (Prod.ext hF (Prod.ext rfl hH))
  rewrite [hs] at h
  have γ (g) (i) : ((x.div Y (0, 0, g, 0) err).dF i).γ = (-x.I.Ω) • g i := by
    fin_cases i <;> vring
  have hg : s.G = 0 := funext fun i => by
    have e := γ s.G i
    rw [h] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr hΩ)
  exact Prod.ext hE (Prod.ext hF (Prod.ext hg hH))

lemma get_G [DivAPI] {X : V 4 → Raw} {z : V 4} (hX : ContDiffAt ℝ 2 X z)
    (hΩ : (X z).I.Ω ≠ 0) (hE : (unsplitAt X z 0).E = 0)
    (hF : ∀ᶠ w in 𝓝 z, (unsplitAt X w 0).F = 0)
    {Y : Current} (hH : (unsplitAt X z Y).H = 0) :
    unsplitAt X z Y = 0 := by
  have hf : (divRes (fun y => unsplitAt X y Y) z).dF = 0 := dF_zero hF
  rw [DivAPI.div_raw hX (differentiableAt_const _) 0] at hf
  exact div_det hΩ hE hF.self_of_nhds hH hf

/-! ## Germ uniqueness -/

def LocalDep (z : V 4) (D : Set (V 4)) (g : V 4 → Mat 4 4) : Prop :=
  ∀ U ∈ 𝓝[D] z, ∃ K ∈ 𝓝[D] z, K ⊆ U ∧ PDE.Depends g K {y | y 0 = z 0}

variable {D : Set (V 4)}

/-- Germ uniqueness for two vacuum reduced solutions in the
same gauge. -/
lemma reduced_unique [EvolutionAPI]
    {u w : V 4 → SplitSp} {d : V 4 → Driver} {z : V 4}
    (hu : ContDiffAt ℝ 1 u z) (hw : ContDiffAt ℝ 1 w z)
    (hd : ContDiffAt ℝ 2 d z)
    (ht : Thread (decode u d z).cof (d z).v)
    (hz : z ∈ D) (germ : LocalDep z D (fun y => (decode u d y).metric))
    (hru : ∀ᶠ y in 𝓝[D] z, redAt (decode u d) y (d y).v 0 = 0)
    (hrw : ∀ᶠ y in 𝓝[D] z, redAt (decode w d) y (d y).v 0 = 0)
    (hb : ∀ᶠ y in 𝓝[D] z, y 0 = z 0 → u y = w y) :
    u =ᶠ[𝓝[D] z] w := by
  obtain ⟨S, hS⟩ := EvolutionAPI.reduction
  let p := eparam d (fun _ => 0)
  have d1 : ContDiffAt ℝ 1 d z := hd.of_le (by decide)
  have hp : ContDiffAt ℝ 1 p z :=
    d1.prodMk ((cd_parts hd).prodMk contDiffAt_const)
  have hu0 : (p z, u z) ∈ S.dom := (hS.dom _ _).mpr ht
  have hw0 : (p z, w z) ∈ S.dom := hb.self_of_nhdsWithin hz rfl ▸ hu0
  have sol {u} (hu : ContDiffAt ℝ 1 u z) (hu0 : (p z, u z) ∈ S.dom)
      (hr : ∀ᶠ y in 𝓝[D] z, redAt (decode u d) y (d y).v 0 = 0) :
      ∀ᶠ y in 𝓝[D] z, ContDiffAt ℝ 1 u y ∧ (p y, u y) ∈ S.dom ∧ S.resid p u y = 0 := by
    filter_upwards [(hu.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
      (d1.eventually (by decide)).filter_mono nhdsWithin_le_nhds, hr,
      (hp.prodMk hu).continuousAt.continuousWithinAt (S.open_dom.mem_nhds hu0)] with y hu hd hr h
    exact ⟨hu, h, (hS.resid (hu.differentiableAt one_ne_zero) (hd.differentiableAt one_ne_zero)
      ((hS.dom (p y) (u y)).mp h) (fun _ => 0)).trans hr⟩
  obtain ⟨K, hK, hsub, hdep⟩ := germ _
    (((sol hu hu0 hru).and (sol hw hw0 hrw)).and
      (((hp.eventually (by decide)).filter_mono nhdsWithin_le_nhds).and hb))
  have et {y} (hy : y ∈ K) := ((hS.dom _ _).mp (hsub hy).1.1.2.1)
  exact Filter.eventually_of_mem hK (S.unique (p := p) (u := u) (v := w) hdep
    (fun _ h => (et h).1.sliced)
    (fun _ h => (hsub h).2.1)
    (fun _ h => (hsub h).1.1.1)
    (fun _ h => (hsub h).1.2.1)
    (fun _ h => (hsub h).1.1.2.1)
    (fun _ h => (hsub h).1.2.2.1)
    (fun y h => hS.causal (p y) (u y) (hsub h).1.1.2.1)
    (fun _ h => (hsub h).1.1.2.2.trans (hsub h).1.2.2.2.symm)
    (fun _ h => (hsub h.1).2.2 h.2))

/-! ## Characteristic ODE -/

/-- A map preserving time and fixing one slice has a smooth local
inverse near that slice. -/
lemma flow_inv {p : V 4 → V 4} {z : V 4} (hp : ContDiffAt ℝ 2 p z)
    (pt : ∀ y, p y 0 = y 0) (pi : ∀ y : V 4, y 0 = z 0 → p y = y) :
    map p (𝓝 z) = 𝓝 z ∧ ∃ q : V 4 → V 4, ContDiffAt ℝ 2 q z ∧
      ∀ᶠ y in 𝓝 z, q (p y) = y := by
  have str := hp.hasStrictFDerivAt (by decide)
  let proj : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hinj : Function.Injective (fderiv ℝ p z) := by
    have proj_eq : proj ∘ p = proj := funext pt
    have hproj := proj.hasFDerivAt.comp z str.hasFDerivAt
    rw [proj_eq] at hproj
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h0 : x 0 = 0 := calc
      x 0 = proj (fderiv ℝ p z x) :=
        DFunLike.congr_fun (proj.hasFDerivAt.unique hproj) x
      _ = 0 := by rw [hx, map_zero]
    let γ (s : ℝ) := z + s • x
    have hg : HasDerivAt γ x 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add z)
    have he : p ∘ γ = γ := funext fun _ => pi _ (by simp [γ, h0])
    have hs : HasFDerivAt p (fderiv ℝ p z) (γ 0) := by
      rw [show γ 0 = z by simp [γ]]
      exact str.hasFDerivAt
    have hpg := hs.comp_hasDerivAt 0 hg
    rw [he, hx] at hpg
    exact hg.unique hpg
  let e := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  change HasStrictFDerivAt p (e : V 4 →L[ℝ] V 4) z at str
  constructor
  · rw [str.map_nhds_eq_of_equiv, pi z rfl]
  · have hq := hp.to_localInverse str.hasFDerivAt (by decide)
    rw [pi z rfl] at hq
    exact ⟨_, hq, str.eventually_left_inverse⟩

/-- Local semilinear transport from zero data. -/
lemma transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z : V 4} {v : V 4 → V 3} {F : V 4 × E → E} (hv : ContDiffAt ℝ 2 v z)
    (hF : ContDiffAt ℝ 2 F (z, 0)) :
    ∃ a : V 4 → E, ContDiffAt ℝ 2 a z ∧
      (∀ᶠ y in 𝓝 z, y 0 = z 0 → a y = 0) ∧
      (∀ᶠ y in 𝓝 z, fderiv ℝ a y (tx 1 (v y)) = F (y, a y)) := by
  let G (st : ℝ × V 3 × E) :=
    let y := tx st.1 st.2.1
    (v y, F (y, st.2.2))
  let t := z 0
  let i (y : V 4) := (sp y, (0 : E))
  have hG : ContDiffAt ℝ 2 G (t, i z) := by
    dsimp only [G, i, t]
    refine ContDiffAt.prodMk (.comp _ ?_ (contDiffAt_fst.tx contDiffAt_snd.fst))
      (.comp _ ?_ ((contDiffAt_fst.tx contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))
    · simpa only [tx_sp]
    · simpa only [tx_sp]
  let P := odeC G
  have hP : P.Good := odeC_good G
  have hl : P.Lives t (i z) t := hP.lives_refl (hG.of_le (by decide : (1 : ℕ∞ω) ≤ 2))
  have hc : ContDiffAt ℝ 2 P.flowMap (t, i z, t) := by
    apply hP.contDiffAt_flowMap hl (by decide) (by decide)
    simpa only [Set.uIcc_self, Set.mem_singleton_iff, forall_eq, Evolution.flow_self]
  have ct : ContDiffAt ℝ 2 (fun y : V 4 => y 0) z := contDiffAt_apply ℝ _ 0 _
  have cj : ContDiffAt ℝ 2 (fun y => (t, i y, y 0)) z :=
    contDiffAt_const.prodMk ((contDiffAt_id.sp.prodMk contDiffAt_const).prodMk ct)
  let γ y := P.flow t (i y) (y 0)
  have cg : ContDiffAt ℝ 2 γ z := hc.comp (g := P.flowMap) z cj
  let p y := tx (y 0) (γ y).1
  have cp : ContDiffAt ℝ 2 p z := ct.tx cg.fst
  have ig (y) (hy : y 0 = t) : γ y = i y := by unfold γ; rw [hy, P.flow_self]
  have ip y (hy : y 0 = t) : p y = y := by unfold p; rw [ig y hy]; exact tx_sp _
  obtain ⟨hm, q, cq, qp⟩ := flow_inv cp (fun _ => rfl) ip
  let a y := (γ (q y)).2
  have qz : q z = z := by simpa only [ip z rfl] using qp.self_of_nhds
  have ca : ContDiffAt ℝ 2 a z := ((show ContDiffAt ℝ 2 γ (q z) by rwa [qz]).comp z cq).snd
  have ea : ∀ᶠ y in 𝓝 z, a (p y) = (γ y).2 := qp.mono fun y h => by unfold a; rw [h]
  refine ⟨a, ca, ea.mono fun y h hy => ?_, ?_⟩
  · rw [ip y hy, ig y hy] at h; exact h
  rw [← hm, eventually_map]
  have hp : Tendsto p (𝓝 z) (𝓝 z) := hm.le
  filter_upwards [ea.eventually_nhds,
    hp.eventually (ca.eventually (by decide)),
    cj.continuousAt (hP.isOpen_flowSet.mem_nhds hl)] with y ey cy hy
  let path := P.flow t (i y)
  have dpath : HasDerivAt path (G (y 0, γ y)) (y 0) := hP.hasDerivAt hy
  let r s := tx s (path s).1
  have dr : HasDerivAt r (tx 1 (v (p y))) (y 0) :=
    (hasDerivAt_id' _).tx
      ((ContinuousLinearMap.fst ℝ (V 3) E).hasFDerivAt.comp_hasDerivAt _ dpath)
  have eq : a ∘ r =ᶠ[𝓝 (y 0)] (fun s => (path s).2) := by
    have h : Tendsto (fun s => tx s (sp y)) (𝓝 (y 0)) (𝓝 y) := by
      simpa only [tx_sp] using (continuous_id'.tx (continuous_const (y := sp y))).tendsto (y 0)
    filter_upwards [h.eventually ey] with s hs
    simpa only [p, γ, tx_zero, i, sp_tx] using! hs
  rw [ey.self_of_nhds]
  apply ((cy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ dr).unique
  exact ((ContinuousLinearMap.snd ℝ (V 3) E).hasFDerivAt.comp_hasDerivAt _ dpath)
    |>.congr_of_eventuallyEq eq

/-! ## Splitting in threading gauge -/

def lift (v : V 3) := clm (Main.extend v) (by poly_fam)

def mix (v : V 3) (b : Two LorAlg) : MaxA := b.1 - cross3 v b.2

/-- Raw determined gauge. Mixed b and threading a set to zero. -/
def gauge (x : Raw) (v : V 3) : Driver := (v, applyT v x.A, 0, 0)

lemma mix_d (v : V 3) (p : Frm MaxA) :
    mix v (d₁ (fun i => lift v (p i))) = contract4 (tx 1 v) p := by
  change mix v (d₁ (fun i => Main.extend v (p i))) = _
  rw [← join_eq_tx]
  exact (show mix v (d₁ (fun i => Main.extend v (p i))) = contract4 (join 1 v) p from by vring)

lemma split_gauge (x : Raw) (v : V 3) (a : MaxA) (d : Two LorAlg)
    (h : mix v d = mix v (x.split (lift v a) 0).b) :
    (x.split (lift v a) d).driver v = gauge x v := by
  have eb : (x.split (lift v a) d).b = (x.split (lift v a) 0).b - d := by
    exact (show ∀ t, x.r - d - t = x.r - 0 - t - d from by intro; abel) _
  have mb : mix v (x.split (lift v a) d).b = 0 := by
    rw [eb, (plin% (mix v)).map_sub, h, sub_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext mb ?_))
  · change applyT v (x.A - insertJ₁ x.I (Main.extend v a)) = _
    vring
  · change applyT v (Main.extend v a) = 0
    vring

variable {X : V 4 → Raw} {v : V 4 → V 3} {z : V 4}

def curl (a : V 4 → Frm LorAlg) (y : V 4) := d₁ (parts a y)

/-- Choose potential by imposing zero mixed b; this is just
transport along the threading. -/
lemma choose_a (hv : ContDiffAt ℝ 3 v z) (hX : ContDiffAt ℝ 3 X z) :
    ∃ a, ContDiffAt ℝ 2 a z ∧ (∀ᶠ y in 𝓝 z, y 0 = z 0 → a y = 0) ∧
      (∀ᶠ y in 𝓝 z, ((X y).split (a y) (curl a y)).driver (v y) = gauge (X y) (v y)) := by
  let L y := lift (v y)
  have cL : ContDiffAt ℝ 3 L z := by
    refine cdCL fun x => ?_
    change ContDiffAt ℝ 3 (fun y => Main.extend (v y) x) z
    poly_fam; exact hv
  let base (p : V 4 × MaxA) := ((X p.1).split (L p.1 p.2) 0).b
  let err (p : V 4 × MaxA) := fun i => parts L p.1 i p.2
  have ce : ContDiffAt ℝ 2 err (z, 0) := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact ((cL.pd i (by decide)).comp (z, (0 : MaxA)) contDiffAt_fst).clm_apply contDiffAt_snd
  let F p := mix (v p.1) (base p) - mix (v p.1) (d₁ (err p))
  have cF : ContDiffAt ℝ 2 F (z, 0) := by
    change ContDiffAt ℝ 2 (fun p =>
      mix (v p.1) ((X p.1).split (Main.extend (v p.1) p.2) 0).b -
      mix (v p.1) (d₁ (err p))) (z, (0 : MaxA))
    poly_fam
    · exact (hX.comp (z, (0 : MaxA)) contDiffAt_fst).of_le (by decide)
    · exact (hv.comp (z, (0 : MaxA)) contDiffAt_fst).of_le (by decide)
    · exact ce
  obtain ⟨s, hs, hb, he⟩ := transport (hv.of_le (by decide)) cF
  refine ⟨fun y => L y (s y), (cL.of_le (by decide)).clm_apply hs,
    hb.mono (fun y h hy => by dsimp only; rw [h hy, map_zero]), ?_⟩
  filter_upwards [he, cL.eventually (by decide), hs.eventually (by decide)]
    with y he cL cs
  apply split_gauge _ _ (s y)
  have ep : parts (fun y => L y (s y)) y =
      err (y, s y) + (fun i => lift (v y) (parts s y i)) :=
    funext fun _ => pd_clm_apply (cL.differentiableAt (by decide))
      (cs.differentiableAt (by decide))
  have cf : contract4 (tx 1 (v y)) (parts s y) = F (y, s y) := by
    rw [clm_apply_eq_sum] at he
    rw [contract4, sum4_eq]
    exact he
  rewrite [curl, ep, (plin% (d₁ (α := LorAlg))).map_add,
    (plin% (mix (v y))).map_add, mix_d, cf]
  exact add_sub_cancel ..

lemma curl_sp_zero {a : V 4 → Frm LorAlg} (ha : DifferentiableAt ℝ a z)
    (h : ∀ᶠ y in 𝓝 z, y 0 = z 0 → a y = 0) :
    (curl a z).2 = 0 := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, z = tx t x := ⟨_, _, (tx_sp z).symm⟩
  have ht : Continuous (fun y : V 3 => tx t y) := continuous_const.tx continuous_id
  have he : (fun y => tail (a (tx t y))) =ᶠ[𝓝 x] fun _ => 0 :=
    ((ht.tendsto x).eventually h).mono fun _ h => congrArg tail (h rfl)
  rw [curl, ← curl3_slice ha, parts3_congr he]
  have e : parts3 (fun _ => (0 : MaxA)) x = 0 := funext fun _ => pd_const _
  rw [e]
  exact (plin% (curl3 (E := LorAlg))).map_zero

lemma split_sp_zero (x : Raw) :
    x.spatial.split 0 0 = x.spatial.toSplit := by vring

variable [EvolutionAPI] [DivAPI]

/-- Lift an exact raw solution to the reduced system, preserving
spatial data and the raw determined gauge. -/
lemma lift_reduced (hv : ContDiffAt ℝ 3 v z) (hX : ContDiffAt ℝ 3 X z)
    (hx : ∀ᶠ y in 𝓝[D] z, unsplitAt X y 0 = 0)
    {d : V 4 → Driver} (hd : ∀ᶠ y in 𝓝 z, d y = gauge (X y) (v y)) :
    ∃ u, ContDiffAt ℝ 1 u z ∧
      raw (decode u d) =ᶠ[𝓝 z] X ∧
      (∀ᶠ y in 𝓝[D] z, redAt (decode u d) y (d y).v 0 = 0) ∧
      (∀ᶠ y in 𝓝 z, y 0 = z 0 → u y = (X y).spatial.toSplit) := by
  obtain ⟨a, ha, ab, ga⟩ := choose_a hv hX
  let s y := (X y).split (a y) (curl a y)
  have hs : ContDiffAt ℝ 1 s z := by
    unfold s
    poly_fam [parts] <;> first | exact hX.of_le (by decide) | exact ha.of_le (by decide)
                                 | exact cd_parts ha
  let u y := (s y).spatial
  have e : decode u d =ᶠ[𝓝 z] s := by
    filter_upwards [ga, hd] with y hg hd
    rw [decode, hd, ← hg]
    exact driver_decode ..
  have h : ContDiffAt ℝ 1 (decode u d) z := hs.congr_of_eventuallyEq e
  have ea : (fun y => (decode u d y).a) =ᶠ[𝓝 z] a := e.fun_comp Split.a
  have ex : raw (decode u d) =ᶠ[𝓝 z] X := by
    filter_upwards [e, ea.eventually_nhds, h.eventually (by decide)] with y e ea h
    have ep : parts (fun y => (decode u d y).a) y = parts a y :=
      funext fun _ => Filter.EventuallyEq.pd_eq ea
    rewrite [raw, splitD_da (h.differentiableAt one_ne_zero), ep, e]
    exact Raw.split_raw ..
  refine ⟨u, Split.spatialCL.contDiff.comp_contDiffAt _ hs, ex, ?_, ?_⟩
  · have ca : ContDiffAt ℝ 2 (fun y => (decode u d y).a) z := ha.congr_of_eventuallyEq ea
    filter_upwards [(h.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
      (ca.eventually (by decide)).filter_mono nhdsWithin_le_nhds, hx,
      ex.eventually_nhds.filter_mono nhdsWithin_le_nhds] with y h ca hx ex
    have zero := (unsplit_zero h ca 0).mp ((unsplitAt_congr_gen ex 0).trans hx)
    rw [redAt, zero, EvolutionAPI.reduced_zero]
  · filter_upwards [ab.eventually_nhds, ha.eventually (by decide)] with y ab ha hy
    have e := curl_sp_zero (ha.differentiableAt (by decide))
      (ab.mono fun _ h hw => h (hw.trans hy))
    unfold u s
    rewrite [Raw.split_spatial, ab.self_of_nhds hy, e]
    exact split_sp_zero _

lemma unique (hv : ContDiffAt ℝ 3 v z) {X X' : V 4 → Raw}
    (hX : ContDiffAt ℝ 3 X z) (hX' : ContDiffAt ℝ 3 X' z)
    (ht : Thread (X z).cof (v z))
    (hx : ∀ᶠ y in 𝓝[D] z, unsplitAt X y 0 = 0)
    (hx' : ∀ᶠ y in 𝓝[D] z, unsplitAt X' y 0 = 0)
    (hg : ∀ᶠ y in 𝓝 z, applyT (v y) (X y).A = applyT (v y) (X' y).A)
    (hz : z ∈ D) (dense : D ⊆ closure (interior D))
    (dep : LocalDep z D (fun y => pull (eta 4) (X y).cof))
    (hb : ∀ᶠ y in 𝓝[D] z, y 0 = z 0 → (X y).spatial = (X' y).spatial) :
    X =ᶠ[𝓝[D] z] X' := by
  let d y := gauge (X y) (v y)
  have cd : ContDiffAt ℝ 3 d z := by unfold d; poly_fam <;> assumption
  obtain ⟨u, hu, ex, hr, eb⟩ := lift_reduced (d := d) hv hX hx (.of_forall fun _ => rfl)
  obtain ⟨w, hw, ex', hr', eb'⟩ := lift_reduced (d := d) hv hX' hx'
    (hg.mono fun _ h => Prod.ext rfl (Prod.ext h rfl))
  have eq : u =ᶠ[𝓝[D] z] w := by
    have ec : ∀ᶠ y in 𝓝 z, (X y).cof = (decode u d y).cof :=
      ex.mono fun y hy => by rw [← hy, raw, Split.raw_cof]
    rw [ec.self_of_nhds] at ht
    refine reduced_unique hu hw (cd.of_le (by decide)) ht hz ?_ hr hr' ?_
    · intro U hU
      obtain ⟨K, hK, sub, h⟩ := dep _ (inter_mem hU (nhdsWithin_le_nhds ec))
      refine ⟨K, hK, fun y hy => (sub hy).1, h.congr fun y hy => ?_⟩
      exact congrArg (pull (eta 4)) (sub hy).2
    · filter_upwards [eb.filter_mono nhdsWithin_le_nhds,
        eb'.filter_mono nhdsWithin_le_nhds, hb] with y eb eb' hb hy
      rw [eb hy, eb' hy, hb hy]
  have e : decode u d =ᶠ[𝓝[D] z] decode w d :=
    eq.mono fun _ h => congrArg (fun x : SplitSp => x.decode _) h
  have eqx : X =ᶠ[𝓝[interior D] z] X' := by
    have e₁ := (eventually_nhdsWithin_iff.mp e).eventually_nhds
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [ex, ex', e₁] with y ex ex' e hy
    have ey : decode u d =ᶠ[𝓝 y] decode w d := by
      filter_upwards [e, mem_interior_iff_mem_nhds.mp hy] with _ h hx using h hx
    have ep : parts (decode u d) y = parts (decode w d) y :=
      funext fun _ => Filter.EventuallyEq.pd_eq ey
    rw [← ex, ← ex', raw, raw, splitD, ep, ey.self_of_nhds]
    rfl
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards [hX.eventually (by decide), hX'.eventually (by decide),
    (eventually_nhdsWithin_iff.mp eqx).eventually_nhds] with y h h' he hy
  exact tendsto_nhds_unique_of_frequently_eq h.continuousAt h'.continuousAt
    (((mem_closure_iff_frequently.mp (dense hy)).and_eventually he).mono fun _ hh => hh.2 hh.1)

end Core
end

/-- Germ uniqueness for the raw fields in threading gauge. Allows
one-sided local dependence domains: smoothness and gauge use an
ambient neighborhood, while the equations and data are only assumed
on the domain. Near p it must admit arbitrarily small dependence
neighborhoods relative to itself. We use density of the interior for
recovering raw fields (recovery involves a derivative). -/
public lemma local_unique [EvolutionAPI] [DivAPI] {p : V 4}
    {u l : V 4 → Raw} {v : V 4 → V 3} {K : Set (V 4)}
    (hp : p ∈ K) (pt : p 0 = 0) (dense : K ⊆ closure (interior K))
    (dep : ∀ U ∈ 𝓝 p, ∃ L ∈ 𝓝[K] p, L ⊆ K ∩ U ∧
      PDE.Depends (fun y => pull (eta 4) (u y).cof) L {y | y 0 = 0})
    (h : ∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ l y ∧ ContDiffAt ℝ ∞ v y ∧
      applyT (v y) (u y).A = applyT (v y) (l y).A ∧
      (y ∈ K →
        Thread (u y).cof (v y) ∧
        unsplitAt u y 0 = 0 ∧ unsplitAt l y 0 = 0 ∧
        (y 0 = 0 → (u y).spatial = (l y).spatial))) :
    u =ᶠ[𝓝[K] p] l := by
  obtain ⟨hu, hl, hv, _, ht⟩ := h.self_of_nhds
  refine Core.unique (hv.of_le (by decide)) (hu.of_le (by decide)) (hl.of_le (by decide))
    (ht hp).1 ?_ ?_ (h.mono fun _ e => e.2.2.2.1) hp dense ?_ ?_
  · exact eventually_nhdsWithin_iff.mpr (h.mono fun _ e hk => (e.2.2.2.2 hk).2.1)
  · exact eventually_nhdsWithin_iff.mpr (h.mono fun _ e hk => (e.2.2.2.2 hk).2.2.1)
  · intro U hU
    obtain ⟨V, hV, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    obtain ⟨L, hL, s, d⟩ := dep V hV
    rw [pt]
    exact ⟨L, hL, fun y hy => sub ⟨(s hy).2, (s hy).1⟩, d⟩
  · exact eventually_nhdsWithin_iff.mpr (h.mono fun _ e hk hy => (e.2.2.2.2 hk).2.2.2 (hy.trans pt))

public theorem core [EvolutionAPI] [DivAPI] [MaxwellAPI] : CoreAPI where
  get_G := Core.get_G
  resH_det := Core.resH_det
  unique {t x X X' v} hX hX' hv ht hx hx' hg hb := by
    rw [← nhdsWithin_univ] at hx hx' ⊢
    refine Core.unique hv hX hX' ht hx hx' hg trivial (by simp) ?_ ?_
    · have hc : ContinuousAt (fun y => pull (eta 4) (X y).cof) (tx t x) := by
        poly_fam; exact hX.continuousAt
      intro U hU
      rw [nhdsWithin_univ] at hU ⊢
      exact PDE.Propagation.germ hc ht.1.sliced hU
    · rw [nhdsWithin_univ]
      have h : Tendsto sp (𝓝 (tx t x)) (𝓝 x) := by simpa using continuous_sp.tendsto (tx t x)
      filter_upwards [h.eventually hb] with y e hy
      rwa [← tx_sp y, hy]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.Evo.evolution SmoothBranching.CEFE.Evo.core

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Evo
