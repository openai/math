module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # The incoming axis -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Tangential determination on AP faces -/

@[expose] public section

section

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Criterion: thicken along the normal to obtain a set of unique differentiability. -/
private lemma Coord.det (c : Coord D) {S P : Set D} (a : ℝ) (u : UniqueDiffOn ℝ P)
    (sub : ∀ p ∈ S, c.get p = a ∧ p ∈ P) (map : MapsTo (c.put a) P S) :
    c.Determines S where
  dir_eq {F} _ _ {f g} {p v} hp hf hg he hv := by
    obtain ⟨eq, hp⟩ := sub p hp
    have d (f : D → F) (hf : DifferentiableAt ℝ f p) :
        HasFDerivWithinAt (f ∘ c.put a) ((fderiv ℝ f p).comp c.tan) P p := by
      have hf' : HasFDerivAt f (fderiv ℝ f p) (c.put a p) := by
        rw [c.put_eq eq]; exact hf.hasFDerivAt
      exact (hf'.comp p (c.fd_put a p)).hasFDerivWithinAt
    have e : EqOn (f ∘ c.put a) (g ∘ c.put a) P := fun _ h => he (map h)
    rw [← c.tan_eq hv]
    exact DFunLike.congr_fun ((u p hp).eq (d f hf) ((d g hg).congr e (e hp))) v

end

def cv : Coord Pt where
  get := Pt.vL
  v := dv
  unit := rfl

def cw : Coord Pt where
  get := Pt.wL
  v := dw
  unit := rfl

lemma cv_get (p : Pt) : cv.get p = p.v := rfl
lemma cw_get (p : Pt) : cw.get p = p.w := rfl
lemma cv_v : cv.v = dv := rfl
lemma cw_v : cw.v = dw := rfl

lemma cv_put (t : ℝ) (p : Pt) : cv.put t p = ((t, p.w), p.u) := by
  simp [Coord.put, Coord.tan_apply, cv_get, cv_v, dv, Prod.ext_iff, Pt.v, Pt.w, Pt.u]

lemma cw_put (t : ℝ) (p : Pt) : cw.put t p = ((p.v, t), p.u) := by
  simp [Coord.put, Coord.tan_apply, cw_get, cw_v, dw, Prod.ext_iff, Pt.v, Pt.w, Pt.u]

variable {b l r : ℝ} {Ω : Set Q}

lemma det_axisPart (a : ℝ) (hlt : l < r) (ho : IsOpen Ω) :
    cv.Determines (axisPart a l r Ω) := by
  refine cv.det a ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlt)).prod ho.uniqueDiffOn)
    (fun p hp => ⟨hp.1, ⟨trivial, hp.2.1⟩, hp.2.2⟩) ?_
  intro p hp
  rw [cv_put]
  exact ⟨rfl, hp.1.2, hp.2⟩

lemma slab_axisPart (a : ℝ) (hb : b ∈ Icc l r) (Ω : Set Q) :
    cv.Slab cw a b (axisPart a l r Ω) where
  face _ hp := hp.1
  along p hp s hs := by
    rw [cw_put]
    exact ⟨hp.1, ordConnected_Icc.uIcc_subset hb hp.2.1 hs, hp.2.2⟩

/-- A piece of scri. -/
def scriPart (l r : ℝ) (Ω : Set Q) : Set Pt :=
  {p | p.w = 0 ∧ p.v ∈ Icc l r ∧ p.u ∈ Ω}

lemma det_scriPart (hlt : l < r) (ho : IsOpen Ω) :
    cw.Determines (scriPart l r Ω) := by
  refine cw.det 0 (((uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ).prod ho.uniqueDiffOn)
    (fun p hp => ⟨hp.1, ⟨hp.2.1, trivial⟩, hp.2.2⟩) ?_
  intro p hp
  rw [cw_put]
  exact ⟨rfl, hp.1.1, hp.2⟩

lemma slab_scriPart (hb : b ∈ Icc l r) (Ω : Set Q) :
    cw.Slab cv 0 b (scriPart l r Ω) where
  face _ hp := hp.1
  along p hp s hs := by
    rw [cv_put]
    exact ⟨hp.1, ordConnected_Icc.uIcc_subset hb hp.2.1 hs, hp.2.2⟩

def angles : Set Q := {u | u ≠ 0}

lemma angles_open : IsOpen angles := isOpen_ne_fun continuous_id continuous_const

variable {B : Box}

lemma axis_eq (h : B.Good) :
    B.axis = axisPart B.lo (B.bot B.lo) (B.top B.lo) angles := by
  ext p
  constructor
  · intro hp
    refine ⟨hp.2, ?_, hp.1.2.2⟩
    rw [← hp.2]
    exact hp.1.2.1
  · intro hp
    refine ⟨⟨?_, ?_, hp.2.2⟩, hp.1⟩
    · rw [hp.1]; exact left_mem_Icc.mpr h.time.le
    · rw [hp.1]; exact hp.2.1

lemma base_eq (h : B.Good) (hb : B.bot = 0) :
    B.base = scriPart B.lo B.hi angles := by
  ext p
  constructor
  · intro hp
    exact ⟨hp.2.trans (congrFun hb _), hp.1.1, hp.1.2.2⟩
  · intro hp
    have he : p.w = B.bot p.v := hp.1.trans (congrFun hb.symm _)
    refine ⟨⟨hp.2.1, ?_, hp.2.2⟩, he⟩
    rw [he]
    exact left_mem_Icc.mpr (h.depth _ hp.2.1).le

lemma depth (h : B.Good) : B.bot B.lo < B.top B.lo :=
  h.depth _ (left_mem_Icc.mpr h.time.le)

lemma det_axis (h : B.Good) : cv.Determines B.axis := by
  rw [axis_eq h]; exact det_axisPart _ (depth h) angles_open

lemma slab_axis : cv.Slab cw B.lo (B.bot B.lo) B.axis where
  face _ hp := hp.2
  along p hp s hs := by
    rw [cw_put]
    refine ⟨⟨hp.1.1, ?_, hp.1.2.2⟩, hp.2⟩
    rw [← hp.2] at hs
    exact ordConnected_Icc.uIcc_subset
      (left_mem_Icc.mpr (hp.1.2.1.1.trans hp.1.2.1.2)) hp.1.2.1 hs

lemma det_base (h : B.Good) (hb : B.bot = 0) : cw.Determines B.base := by
  rw [base_eq h hb]; exact det_scriPart h.time angles_open

lemma slab_base (h : B.Good) (hb : B.bot = 0) : cw.Slab cv 0 B.lo B.base := by
  rw [base_eq h hb]; exact slab_scriPart (left_mem_Icc.mpr h.time.le) _

end

namespace Axis

/-! ## Axis transport: analytic formulation

Each positive level satisfies an ODE with RHS depending on the field
at lower levels (and tangential derivatives). Here we give equivalence
with the intrinsic constraints, then ODE tools and uniqueness. -/

@[expose] public section
open AP.Extensions

def dPsi (p : Pt) (e : ℝ) (d : Pt →L[ℝ] State) (j : ℕ) : Row :=
  Drow e p.u ((State.ψL j).comp d)

/-- The source applied to a field. -/
def src (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : State :=
  source p.w (l p) (s p) (dPsi p e (fderiv ℝ s p))

def rhsModel (k : ℕ) (p : Pt) (y : State) (e l : ℝ) (s : State)
    (d : Pt →L[ℝ] State) : State :=
  mask k (source p.w l (put k s y) (dPsi p e d))

/-- The RHS for positive level k, affine in that unknown level. -/
def rhs (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (k : ℕ) (z : Pt × State) : State :=
  rhsModel k z.1 z.2 e (l z.1) (s z.1) (fderiv ℝ s z.1)

/-- The equation for level k (k ≠ 0). -/
def Eqn (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) (k : ℕ) : Prop :=
  mask k (dir dw s p) = mask k (src e l s p)

variable {p : Pt} {e : ℝ} {l : Pt → ℝ} {s t : Pt → State} {k : ℕ}

private lemma dPsi_D (hs : DifferentiableAt ℝ s p) (e) (j) :
    dPsi p e (fderiv ℝ s p) j = D e (fun q => (s q).ψ j) p := by
  rw [dPsi, D_Drow]
  congr 1
  exact ContinuousLinearMap.ext fun _ => (fderiv_state_ψ hs j _).symm

lemma A_src (hs : DifferentiableAt ℝ s p) (e l) {j : ℕ} (hj : j < 5) :
    A e s p j = (dir dw s p).ψ j - (src e l s p).ψ j := by
  rw [A, src, source_ψ _ _ _ _ hj, psiSource, dPsi_D hs]
  rw [nab, Pi.add_apply, D_3, fderiv_state_ψ hs, nabLow_w, add_zero]
  rfl

lemma axis_iff (hl : DifferentiableAt ℝ l p) (hs : DifferentiableAt ℝ s p) :
    AxisAt e l s p ↔
    (s p).Good p.w (l p) ∧ fderiv ℝ l p dw = 0 ∧ ∀ k, k ≠ 0 → Eqn e l s p k := by
  unfold Eqn
  rw [mask_pos_eq]
  constructor
  · intro h
    have r := (F_radial_iff hs hl).mp h.curv
    refine ⟨h.good, r.2, r.1, fun j hj => sub_eq_zero.mp ?_⟩
    rw [← A_src hs _ _ (by omega), h.a j hj]
  · rintro ⟨hg, hw, hr, hψ⟩
    refine ⟨hg, (F_radial_iff hs hl).mpr ⟨hr, hw⟩, fun j hj => ?_⟩
    rw [A_src hs _ l (by omega), hψ j hj, sub_self]

variable {S : Set Pt}

lemma D_tangent {c : Coord Pt} (det : c.Determines S)
    (ha : ∀ u, c.get (0, u) = 0) (hp : p ∈ S) {f g : Pt → ℂ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (he : EqOn f g S)
    (i : Fin 4) (hv : i = 0 → c.get dv = 0) (hw : i = 3 → c.get dw = 0) :
    D e f p i = D e g p i := by
  have ang (u) : fderiv ℝ f p (0, u) = fderiv ℝ g p (0, u) :=
    det.dir_eq hp hf hg he (ha u)
  cases i using quadCases
  · exact det.dir_eq hp hf hg he (hv rfl)
  · simp only [D, quad_1, ang]
  · simp only [D, quad_2, ang]
  · exact det.dir_eq hp hf hg he (hw rfl)

/-- In the ODE RHS, apart from the unknown itself we only need a
background field agreeing in lower levels on the sheet. -/
lemma src_as_rhs (det : cv.Determines S) (hp : p ∈ S)
    (hs : DifferentiableAt ℝ s p) (ht : DifferentiableAt ℝ t p) (hk : k ≠ 0)
    (he : ∀ n < k, ∀ q ∈ S, mask n (s q) = mask n (t q)) :
    mask k (src e l s p) = rhs e l t k (p, mask k (s p)) := by
  refine source_congr _ _ hk ?_ ?_
  · intro n hn
    rcases hn.lt_or_eq with hn | rfl
    · rw [mask_put_ne hn.ne]
      exact he n hn p hp
    · rw [mask_put, mask_mask]
  · intro j hj i hi
    rw [dPsi_D hs, dPsi_D ht]
    refine D_tangent det (fun _ => rfl) hp (hs.state_ψ _) (ht.state_ψ _) ?_ i
      (fun h => (hi h).elim) (fun _ => rfl)
    exact fun q hq => psi_congr j (he _ hj q hq)

private lemma rhs_mask (e l s k) (p y) :
    rhs e l s k (p, mask k y) = rhs e l s k (p, y) := by
  simp only [rhs, rhsModel, put, map_sub, mask_mask]

private lemma mask_rhs (e l s k z) :
    mask k (rhs e l s k z) = rhs e l s k z := mask_mask ..

private lemma homog_rhs (e l s) (hk : k ≠ 0) (p) :
    Homog (fun y => rhs e l s k (p, y)) :=
  source_affine p.w (l p) hk (s p) (dPsi p e (fderiv ℝ s p))

/-- The constraints are intrinsic: independent of extension from the face. -/
lemma axis_congr (det : cv.Determines S) (hp : p ∈ S)
    (hl : DifferentiableAt ℝ l p) (hs : DifferentiableAt ℝ s p)
    (ht : DifferentiableAt ℝ t p) (he : EqOn s t S)
    (h : AxisAt e l s p) : AxisAt e l t p := by
  obtain ⟨hg, hw, hn⟩ := (axis_iff hl hs).mp h
  rw [axis_iff hl ht, ← he hp]
  refine ⟨hg, hw, fun k hk => ?_⟩
  have dd : dir dw s p = dir dw t p := det.dir_eq hp hs ht he rfl
  unfold Eqn
  rw [← dd, hn k hk,
    src_as_rhs det hp hs ht hk (fun _ _ q hq => congrArg _ (he hq)),
    src_as_rhs det hp ht ht hk (fun _ _ _ _ => rfl), he hp]

/-! ### Regularity -/

section
open scoped Reg

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {n : ℕ∞ω}

/-- The Jacobi block has no restriction on the determinant. -/
lemma cd_rhsModel {pf : X → Pt} {ef lf : X → ℝ} {y sf : X → State}
    {d : X → (Pt →L[ℝ] State)}
    (hp : ContDiffAt ℝ n pf x) (hy : ContDiffAt ℝ n y x)
    (he : ContDiffAt ℝ n ef x) (hl : ContDiffAt ℝ n lf x)
    (hs : ContDiffAt ℝ n sf x) (hd : ContDiffAt ℝ n d x)
    (hdm : k ≠ 1 → (sf x).det (pf x).w ≠ 0) :
    ContDiffAt ℝ n (fun z => rhsModel k (pf z) (y z) (ef z) (lf z) (sf z) (d z)) x := by
  have hput : ContDiffAt ℝ n (fun z => put k (sf z) (y z)) x := by unfold put; ap_reg
  have hw : ContDiffAt ℝ n (fun z => (pf z).w) x := hp.fst.snd
  rcases eq_or_ne k 1 with rfl | hk
  · simp only [rhsModel, mask_source_one]
    ap_reg
  unfold rhsModel source psiSource dPsi
  ap_reg
  rw [det_congr _ (mask_put_ne hk.symm ..)]
  exact hdm hk

end

private lemma cd_rhs (hl : CD 2 l p) (hs : CD 2 s p) (hdm : k ≠ 1 → (s p).det p.w ≠ 0) (y) :
    CD 1 (rhs e l s k) (p, y) :=
  cd_rhsModel contDiffAt_fst contDiffAt_snd contDiffAt_const
    (hl.pred.comp _ contDiffAt_fst)
    (hs.pred.comp _ contDiffAt_fst)
    (hs.fd.comp _ contDiffAt_fst) hdm

private lemma at_rhs {T : Test Problem} {s : Problem → Pt → State} {n : ℕ}
    (he : T.At n (fun P _ => P.e) p) (hl : T.At n Problem.l p)
    (hs : T.At (n+1) s p) (hdm : k ≠ 1 → (s T.base p).det p.w ≠ 0) (y : State) :
    T.At n (fun P => rhs P.e P.l (s P) k) (p, y) := by
  have hg := ((he.prod hl).prod (hs.pred.prod hs.fd)).pre
    (p := (p, y)) (v := Prod.fst) contDiffAt_fst
  exact (Test.At.id.prod hg).post (cd_rhsModel
    contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst.fst contDiffAt_snd.fst.snd
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd hdm)

/-! ### Uniqueness -/

variable {v a : ℝ}

/-- Solve for level k using t to provide the lower levels. -/
private def solve (a e : ℝ) (l : Pt → ℝ) (ini t : Pt → State) (k : ℕ) :=
  cw.solve a (rhs e l t k) (fun p => mask k (ini p))

private lemma eq_solve (sl : cv.Slab cw v a S) (det : cv.Determines S)
    (hl : ∀ q ∈ S, CD 2 l q)
    (hs : ∀ q ∈ S, CD 2 s q ∧ AxisAt e l s q) (ht : ∀ q ∈ S, CD 2 t q)
    (hk : k ≠ 0) (he : ∀ n < k, ∀ q ∈ S, mask n (s q) = mask n (t q))
    {ini : Pt → State} (hi : ∀ q ∈ S, q.w = a → s q = ini q)
    (hp : p ∈ S) :
    mask k (s p) = solve a e l ini t k p := by
  refine cw.eq_solve (u := fun p => mask k (s p)) ?_ ?_
  · exact congrArg _ (hi _ (sl.along p hp a left_mem_uIcc) (cw.get_put ..))
  intro w hw
  let q := cw.put w p
  have hq : q ∈ S := sl.along p hp w hw
  have ds := (hs q hq).1.diff
  have dt := (ht q hq).diff
  obtain ⟨good, -, hn⟩ := (axis_iff (hl q hq).diff ds).mp (hs q hq).2
  have hdm (hk' : k ≠ 1) : (t q).det q.w ≠ 0 := by
    rw [← det_congr _ (he 1 (by omega) q hq)]
    exact good.2.ne'
  exact ⟨(mask k).differentiableAt.comp q ds, cd_rhs (hl q hq) (ht q hq) hdm _,
    (dir_map dw (mask k) ds).trans
      ((hn k hk).trans (src_as_rhs det hq ds dt hk he))⟩

/-- Determinism from data on a section and ψ₄ on the sheet. -/
theorem unique (sl : cv.Slab cw v a S) (det : cv.Determines S)
    (hl : ∀ q ∈ S, CD 2 l q)
    (hs : ∀ q ∈ S, CD 2 s q ∧ AxisAt e l s q)
    (ht : ∀ q ∈ S, CD 2 t q ∧ AxisAt e l t q)
    (he : ∀ q ∈ S, (s q).ψ 4 = (t q).ψ 4)
    (hi : ∀ q ∈ S, q.w = a → s q = t q) :
    EqOn s t S := by
  have h k : ∀ q ∈ S, mask k (s q) = mask k (t q) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hq
      rcases eq_or_ne k 0 with rfl | hk
      · exact (mask_zero_eq ..).mpr (he q hq)
      have cd := fun q hq => (ht q hq).1
      exact (eq_solve sl det hl hs cd hk ih hi hq).trans
        (eq_solve sl det hl ht cd hk (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hq).symm
  exact fun q hq => mask_ext fun k _ => h k q hq

/-- Determinism in the affine null hierarchy, local in angle. -/
theorem unique_part {v a b : ℝ} {Ω : Set Q} {e : ℝ} {l : Pt → ℝ} {s t : Pt → State}
    (hlt : a < b) (ho : IsOpen Ω)
    (hl : ∀ p ∈ axisPart v a b Ω, ContDiffAt ℝ 2 l p)
    (hs : ∀ p ∈ axisPart v a b Ω, ContDiffAt ℝ 2 s p ∧ AxisAt e l s p)
    (ht : ∀ p ∈ axisPart v a b Ω, ContDiffAt ℝ 2 t p ∧ AxisAt e l t p)
    (he : ∀ p ∈ axisPart v a b Ω, (s p).ψ 4 = (t p).ψ 4)
    (hi : ∀ u ∈ Ω, s ((v,a),u) = t ((v,a),u)) :
    EqOn s t (axisPart v a b Ω) := by
  refine unique (slab_axisPart v (left_mem_Icc.mpr hlt.le) Ω)
    (det_axisPart v hlt ho) hl hs ht he ?_
  intro q hq hw
  have h : q = ((v, a), q.u) := by rw [← hq.1, ← hw]
  rw [h]; exact hi q.u hq.2.2

end

/-! ## Building the axis trace

The first transport block (Jacobi equation) is global, no matter
how poor the guard becomes. We can continue the hierarchy as long as
the screen determinant calculated at this stage stays positive.
Only a finite loss in regularity; the same proof also gives convergence
and joint parameter regularity, via Test.At. -/

def build (a : ℝ) (P : Problem) : ℕ → Pt → State
| 0 => fun p => free (P.left p)
| k+1 => fun p => put (k+1) (build a P k p)
    (solve a P.e P.l P.bot (build a P k) (k+1) p)

/-- Transport for level k+1. -/
def piece (a : ℝ) (P : Problem) (k : ℕ) :=
  solve a P.e P.l P.bot (build a P k) (k+1)

lemma build_zero (a P) : build a P 0 = fun p => free (P.left p) := by rw [build]
lemma build_step (a P k) :
    build a P (k+1) = fun p => put (k+1) (build a P k p) (piece a P k p) := by
  rw [build]; rfl

attribute [local irreducible] build

/-- The intrinsic solution on the axis. -/
public def tr (a : ℝ) (P : Problem) : Pt → State := build a P 5

variable {P : Problem} {p : Pt} {v a : ℝ} {k n : ℕ} {S : Set Pt}

lemma mask_stable (h : k ≤ n) :
    mask k (build a P n p) = mask k (build a P k p) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [build_step, mask_put_ne (by omega)]
    exact ih

lemma mask_piece (h : k+1 ≤ n) :
    mask (k+1) (build a P n p) = mask (k+1) (piece a P k p) := by
  rw [mask_stable h, build_step, mask_put]

public lemma psi (a P p) : (tr a P p).ψ 4 = P.left p :=
  ((mask_zero_eq ..).mp (mask_stable (show 0 ≤ 5 by decide))).trans
    (by rw [build_zero, psi4_free])

public lemma ini (hp : p.w = a) (he : (P.bot p).ψ 4 = P.left p) :
    tr a P p = P.bot p := by
  apply mask_ext
  rintro (_ | k) hk
  · rw [mask_zero_eq, psi, he]
  · rw [tr, mask_piece hk, piece, solve, cw.solve_init _ _ hp, mask_mask]

/-- Screen determinant seen already at the Jacobi level. -/
public def jac (a : ℝ) (P : Problem) (p : Pt) : ℝ :=
  (build a P 1 p).det p.w

lemma det_build (hk : 1 ≤ k) : (build a P k p).det p.w = jac a P p :=
  det_congr _ (mask_stable hk)

public lemma det_tr (a P p) : (tr a P p).det p.w = jac a P p := det_build (by decide)

public lemma jac_ini (hp : p.w = a) :
    jac a P p = (P.bot p).det p.w :=
  det_congr _ (by rw [mask_piece (k := 0) le_rfl, piece, solve, cw.solve_init _ _ hp, mask_mask])

/-! ### Regularity -/

/-- Regularity through the indicated order (also parametrized).
For the bottom datum we only need this at the initial section. -/
public structure ReadyAt (T : Test Problem) (S : Set Pt) (a : ℝ) (cap : ℕ) : Prop where
  e : ∀ p ∈ S, T.At cap (fun P _ => P.e) p
  l : ∀ p ∈ S, T.At cap Problem.l p
  left : ∀ p ∈ S, T.At cap Problem.left p
  bot : ∀ p ∈ S, p.w = a → T.At cap Problem.bot p

namespace ReadyAt

variable {T : Test Problem} {cap : ℕ}

/-- Inductive verification of regularity and equations.

Through k: regularity (lose k derivatives; no guard needed up to k=1);
at the reference input, the final trace—if differentiable—already solves
the first k equations, provided tangential differentiation is intrinsic. -/
lemma build_spec (r : ReadyAt T S a cap) (sl : cv.Slab cw v a S) (hk : k ≤ 5)
    (hg : 2 ≤ k → ∀ q ∈ S, 0 < jac a T.base q)
    (hn : 1 ≤ n) (hc : n + k ≤ cap) (hp : p ∈ S) :
    T.At n (fun P => build a P k) p ∧
    (cv.Determines S → DifferentiableAt ℝ (tr a T.base) p →
      ∀ i < k, Eqn T.base.e T.base.l (tr a T.base) p (i+1)) := by
  induction k generalizing n p with
  | zero =>
    simp only [build_zero]
    exact ⟨((r.left p hp).lower hc).map _, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    have prev q (hq : q ∈ S) :=
      ih (Nat.le_of_succ_le hk) (fun h => hg h.step) (n := n+1) hn.step (by omega) hq
    have hf : T.At n (fun P => piece a P k) p ∧
        dir dw (piece a T.base k) p =
          rhs T.base.e T.base.l (build a T.base k) (k+1) (p, piece a T.base k p) := by
      have hz : n ≤ cap := by omega
      unfold piece solve
      apply cw.at_solve hn
      · intro w hw y
        have hq := sl.along p hp w hw
        refine at_rhs ((r.e _ hq).lower hz) ((r.l _ hq).lower hz) (prev _ hq).1 ?_ y
        intro hne
        rw [det_build (by omega)]
        exact (hg (by omega) _ hq).ne'
      · exact fun _ _ => homog_rhs _ _ _ (Nat.succ_ne_zero _) _
      · exact ((r.bot _ (sl.along p hp a left_mem_uIcc) (cw.get_put ..)).lower hz).map _
    constructor
    · simp only [build_step]
      have hb := (prev p hp).1.pred
      exact hb.add ((hf.1.sub hb).map (mask (k+1)))
    · intro det dt i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact (prev p hp).2 det dt i hi
      subst i
      -- New level: our ODE for piece gives the required equation
      -- for the final trace, since updates don't disturb lower levels.
      have low : ∀ j < k+1, ∀ q ∈ S,
          mask j (tr a T.base q) = mask j (build a T.base k q) :=
        fun _ _ _ _ => (mask_stable (n := 5) (by omega)).trans (mask_stable (by omega)).symm
      have top q : mask (k+1) (tr a T.base q) = mask (k+1) (piece a T.base k q) :=
        mask_piece hk
      rw [Eqn, src_as_rhs det hp dt (prev p hp).1.cd.diff (Nat.succ_ne_zero _) low, top, rhs_mask,
        ← dir_map dw _ dt, funext top, dir_map dw _ (hf.1.cd.da hn), hf.2, mask_rhs]

/-- Regularity and intrinsic equations of the axis trace, under
the positivity guard. -/
public theorem tr_spec (r : ReadyAt T S a cap) (sl : cv.Slab cw v a S)
    (hg : ∀ q ∈ S, 0 < jac a T.base q)
    (hn : 1 ≤ n) (hc : n + 5 ≤ cap) (hp : p ∈ S) :
    T.At n (tr a) p ∧
    (cv.Determines S → 0 < T.base.l p → fderiv ℝ T.base.l p dw = 0 →
      AxisAt T.base.e T.base.l (tr a T.base) p) := by
  obtain ⟨reg, eq⟩ := r.build_spec sl le_rfl (fun _ => hg) hn hc hp
  refine ⟨reg, fun det hl hw => ?_⟩
  have dt : DifferentiableAt ℝ (tr a T.base) p := reg.cd.da hn
  rw [axis_iff ((r.l p hp).cd.da (by omega)) dt]
  refine ⟨⟨hl, by rw [det_tr]; exact hg p hp⟩, hw, ?_⟩
  rintro (_ | k) hk
  · exact (hk rfl).elim
  · rcases le_or_gt (k+1) 5 with h | h
    · exact eq det dt k h
    · exact mask_large h _ _

/-- Regularity of the guard itself is unconditional (no positivity needed). -/
public theorem at_jac (r : ReadyAt T S a cap) (sl : cv.Slab cw v a S)
    (hn : 1 ≤ n) (hc : n + 1 ≤ cap) (hp : p ∈ S) :
    T.At n (jac a) p :=
  ((r.build_spec sl (by decide) (by omega) hn hc hp).1.prod
    (Test.At.id.map cw.get)).post (state_det_tuple ..)

end ReadyAt

public section

/-! ### Guard -/

/-- If we already have a solution on the axis, we can read off
positivity of the Jacobi determinant. -/
lemma jac_pos {s : Pt → State}
    (sl : cv.Slab cw v a S) (det : cv.Determines S)
    (hl : ∀ q ∈ S, CD 2 P.l q) (he : ∀ q ∈ S, CD 2 P.left q)
    (hs : ∀ q ∈ S, CD 2 s q ∧ AxisAt P.e P.l s q)
    (hf : ∀ q ∈ S, (s q).ψ 4 = P.left q)
    (hi : ∀ q ∈ S, q.w = a → s q = P.bot q) (hp : p ∈ S) :
    0 < jac a P p := by
  have dt : ∀ q ∈ S, CD 2 (build a P 0) q := by
    rw [build_zero]
    exact fun q hq => free.contDiff.contDiffAt.comp q (he q hq)
  have hm : mask 1 (s p) = piece a P 0 p := by
    refine eq_solve sl det hl hs dt (by decide) ?_ hi hp
    intro n hn q hq
    obtain rfl : n = 0 := by omega
    rw [mask_zero_eq, hf q hq, build_zero, psi4_free]
  have hd : jac a P p = (s p).det p.w := det_congr _ (by
    rw [mask_piece (k := 0) le_rfl, ← hm, mask_mask])
  rw [hd]
  exact (hs p hp).2.good.2

/-- The Jacobi determinant only uses data on a single ray. -/
lemma jac_ray {q : Pt} (hw : p.w = q.w)
    (he : ∀ t, P.left (cw.put t p) = P.left (cw.put t q))
    (hl : ∀ t, P.l (cw.put t p) = P.l (cw.put t q))
    (hb : P.bot (cw.put a p) = P.bot (cw.put a q)) :
    jac a P p = jac a P q := by
  rw [jac, jac, hw]
  apply det_congr
  rw [mask_piece (k := 0) le_rfl, mask_piece (k := 0) le_rfl]
  apply congrArg (mask 1)
  unfold piece solve
  refine cw.solve_ray_congr hw (congrArg _ hb) ?_
  intro t y
  have h (p) : (cw.put t p).w = t := cw.get_put ..
  simp only [rhs, rhsModel, zero_add, mask_source_one, h, build_zero, he, hl]

end

end Axis

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
