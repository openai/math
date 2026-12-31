module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Hamilton ODE, exact lemmas

Canonical flow with a possibly time-dependent Hamiltonian.
Null alignment for the quadratic root. Under the Euler identity we have
pointwise preservation of the tautological form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Hamilton

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

abbrev State := V 3 × V 3
abbrev Param := ℝ × State

/-- Hamilton vector from a differential in state variables. -/
def stateGrad : (State →L[ℝ] ℝ) →L[ℝ] State :=
  let L : (State →L[ℝ] ℝ) →ₗ[ℝ] State := {
    toFun := fun A => (fun i => A (0, Pi.single i 1), fun i => -A (Pi.single i 1, 0))
    map_add' := by intros; ext <;> simp [add_comm]
    map_smul' := by intros; ext <;> simp }
  L.toContinuousLinearMap

lemma fst_stateGrad (A : State →L[ℝ] ℝ) (i : Fin 3) :
    (stateGrad A).1 i = A (0, Pi.single i 1) := rfl

lemma snd_stateGrad (A : State →L[ℝ] ℝ) (i : Fin 3) :
    (stateGrad A).2 i = -A (Pi.single i 1, 0) := rfl

/-- Hamilton vector from a full differential. -/
def hamGrad : (Param →L[ℝ] ℝ) →L[ℝ] State :=
  stateGrad.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
    (ContinuousLinearMap.inr ℝ ℝ State))

def field (H : Param → ℝ) (z : Param) : State :=
  hamGrad (fderiv ℝ H z)

variable {H : Param → ℝ} {z : Param}

lemma fst_field (H : Param → ℝ) (z : Param) (i : Fin 3) :
    (field H z).1 i = fderiv ℝ H z (0, 0, Pi.single i 1) := rfl

lemma snd_field (H : Param → ℝ) (z : Param) (i : Fin 3) :
    (field H z).2 i = -fderiv ℝ H z (0, Pi.single i 1, 0) := rfl

lemma dot_fst (H : Param → ℝ) (z : Param) (p : V 3) :
    p ⬝ᵥ (field H z).1 = fderiv ℝ H z (0, 0, p) := by
  simp only [dotProduct, fst_field, ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

lemma dot_snd (H : Param → ℝ) (z : Param) (x : V 3) :
    x ⬝ᵥ (field H z).2 = -fderiv ℝ H z (0, x, 0) := by
  simp only [dotProduct, snd_field, smul_neg, Finset.sum_neg_distrib, neg_inj,
    ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

lemma total (H : Param → ℝ) (z : Param) (v : State) :
    fderiv ℝ H z (0, v) = v.2 ⬝ᵥ (field H z).1 - v.1 ⬝ᵥ (field H z).2 := by
  rw [dot_fst, dot_snd, sub_neg_eq_add, ← map_add]
  simp

lemma field_state (hd : DifferentiableAt ℝ H z) :
    field H z = stateGrad (fderiv ℝ (fun x => H (z.1, x)) z.2) := by
  have e := (hd.hasFDerivAt.comp (f := fun x => (z.1, x)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  simp only [Function.comp_def] at e
  rw [e]
  rfl

lemma cd_field {k : ℕ∞ω} (hd : ContDiffAt ℝ (k + 1) H z) :
    ContDiffAt ℝ k (field H) z :=
  hamGrad.contDiff.comp_contDiffAt z (hd.fderiv_right le_rfl)

/-- Euler identity at a point. -/
def Euler (H : Param → ℝ) (z : Param) : Prop :=
  z.2.2 ⬝ᵥ (field H z).1 = H z

section Deriv

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E × F} {g : E × F} {t : ℝ}

lemma deriv_left (d : HasDerivAt f g t) : HasDerivAt (fun s => (f s).1) g.1 t :=
  (hasFDerivAt_fst (p := f t) (𝕜 := ℝ)).comp_hasDerivAt t d

lemma deriv_right (d : HasDerivAt f g t) : HasDerivAt (fun s => (f s).2) g.2 t :=
  (hasFDerivAt_snd (p := f t) (𝕜 := ℝ)).comp_hasDerivAt t d

lemma test_line (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

lemma test_deriv {h : E → F} {x : E} (d : DifferentiableAt ℝ h x) (v : E) :
    HasDerivAt (fun t : ℝ => h (x + t • v)) (fderiv ℝ h x v) 0 := by
  exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using d.hasFDerivAt) (test_line x v)

end Deriv

lemma deriv_taut
    (dh : DifferentiableAt ℝ H z) (df : DifferentiableAt ℝ (field H) z)
    (he : ∀ᶠ y in 𝓝 z, Euler H y) (v : State) :
    (field H z).2 ⬝ᵥ v.1 + z.2.2 ⬝ᵥ (fderiv ℝ (field H) z (0,v)).1 = 0 := by
  have dt := test_line z (0,v)
  have d := (deriv_right (deriv_right dt)).dotProduct (deriv_left (test_deriv df (0,v)))
  have ht : Tendsto (fun t : ℝ => z + t • (0,v)) (𝓝 0) (𝓝 z) := by
    simpa using dt.continuousAt.tendsto
  simp only [zero_smul, add_zero] at d
  have e := d.unique ((test_deriv dh (0,v)).congr_of_eventuallyEq (ht.eventually he))
  rw [total] at e
  rw [dotProduct_comm _ v.1]
  linarith

/-- Exact conservation along the flow. -/
lemma flow_taut {s t : ℝ} {x : State}
    (hl : (odeC (field H)).Lives s x t)
    (good : ∀ u ∈ uIcc s t,
      DifferentiableAt ℝ H (u, (odeC (field H)).flow s x u) ∧
      ∀ᶠ z in 𝓝 (u, (odeC (field H)).flow s x u), Euler H z)
    (a : State) :
    ((odeC (field H)).flow s x t).2 ⬝ᵥ
      ((odeC (field H)).stateDeriv s x t a).1 = x.2 ⬝ᵥ a.1 := by
  have h := odeC_good (field H)
  have d : ∀ u ∈ uIcc s t, HasDerivAt (fun b =>
      ((odeC (field H)).flow s x b).2 ⬝ᵥ
        ((odeC (field H)).stateDeriv s x b a).1) 0 u := by
    intro u hu
    have hu' : (odeC (field H)).Lives s x u := h.uIcc_life hl hu
    have d := h.hasDerivAt_stateDeriv_apply' hu'
      (fun b hb => h.finish (h.uIcc_life hu' hb)) a
    refine ((deriv_right (h.hasDerivAt hu')).dotProduct (deriv_left d)).congr_deriv ?_
    have df : ContDiffAt ℝ 1 _ _ := h.finish hu'
    exact deriv_taut (good u hu).1 df.differentiableAt_one (good u hu).2 _
  simpa [Evolution.flow_self, Evolution.stateDeriv_self, sub_eq_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const).symm

structure Quad where
  a : ℝ
  d : ℝ
  c : ℝ

namespace Quad

def disc (q : Quad) := q.d^2 - q.a*q.c

def root (q : Quad) := q.c / (q.d + Real.sqrt q.disc)

def Good (q : Quad) : Prop := 0 < q.d ∧ 0 < q.disc

variable {q : Quad}

lemma denom (hq : q.Good) : 0 < q.d + Real.sqrt q.disc :=
  add_pos_of_pos_of_nonneg hq.1 (Real.sqrt_nonneg _)

lemma time (hq : q.Good) : q.d - q.root * q.a = Real.sqrt q.disc := by
  rw [root]
  field_simp [(denom hq).ne']
  have e : q.disc = q.d^2 - q.a*q.c := rfl
  linear_combination -Real.sq_sqrt hq.2.le - e

lemma quadric (hq : q.Good) : q.c = q.root * (q.d + (q.d - q.root * q.a)) := by
  rw [time hq, root]
  field_simp [(denom hq).ne']

end Quad

/-- Quadratic coefficients given an inverse metric (or its negative). -/
def poly (m : Mat 4 4) (p : V 3) : Quad :=
  ⟨bil m (tx 1 0) (tx 1 0), bil m (tx 1 0) (tx 0 p), bil m (tx 0 p) (tx 0 p)⟩

section Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {m : E → Mat 4 4} {p : E → V 3} {x : E}

lemma cd_d (dm : ContDiffAt ℝ k m x) (dp : ContDiffAt ℝ k p x) :
    ContDiffAt ℝ k (fun y => (poly (m y) (p y)).d) x :=
  dm.bil contDiffAt_const (contDiffAt_const.tx dp)

lemma cd_c (dm : ContDiffAt ℝ k m x) (dp : ContDiffAt ℝ k p x) :
    ContDiffAt ℝ k (fun y => (poly (m y) (p y)).c) x :=
  dm.bil (contDiffAt_const.tx dp) (contDiffAt_const.tx dp)

lemma cd_disc (dm : ContDiffAt ℝ k m x) (dp : ContDiffAt ℝ k p x) :
    ContDiffAt ℝ k (fun y => (poly (m y) (p y)).disc) x :=
  ((cd_d dm dp).pow 2).sub ((dm.bil contDiffAt_const contDiffAt_const).mul (cd_c dm dp))

lemma cd_root (dm : ContDiffAt ℝ k m x) (dp : ContDiffAt ℝ k p x)
    (g : (poly (m x) (p x)).Good) :
    ContDiffAt ℝ k (fun y => (poly (m y) (p y)).root) x :=
  (cd_c dm dp).div ((cd_d dm dp).add ((cd_disc dm dp).sqrt g.2.ne'))
    (Quad.denom g).ne'

end Regular

lemma isOpen_good :
    IsOpen {x : Mat 4 4 × V 3 | (poly x.1 x.2).Good} := by
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun _ =>
      (cd_d (k:=0) contDiffAt_fst contDiffAt_snd).continuousAt)
  · exact isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun _ =>
      (cd_disc (k:=0) contDiffAt_fst contDiffAt_snd).continuousAt)

section Null

variable {m : Mat 4 4} {p : V 3} {r : ℝ}

private lemma split (u : ℝ) (v : V 3) :
    tx u v = u • tx 1 0 + tx 0 v := by
  rw [← tx_smul, ← tx_add]
  simp

private lemma dot (u : ℝ) (v : V 3) (w : V 4) :
    tx u v ⬝ᵥ w = u * w 0 + v ⬝ᵥ sp w := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [dotProduct, sp]

lemma null (hm : m.IsSymm) (hg : (poly m p).Good) (he : r = (poly m p).root) :
    bil m (tx (-r) p) (tx (-r) p) = 0 := by
  rw [split (-r), bil_add_left, bil_add_right, bil_add_right, bil_smul_left,
      bil_smul_right, bil_smul_left, bil_smul_right, bil_comm hm (tx 0 p) (tx 1 0)]
  change -r * (-r * (poly m p).a) + -r * (poly m p).d +
    (-r * (poly m p).d + (poly m p).c) = 0
  rw [he, Quad.quadric hg]
  ring

lemma speed (hg : (poly m p).Good) (he : r = (poly m p).root) :
    (m *ᵥ tx (-r) p) 0 = Real.sqrt (poly m p).disc := by
  have a : (m *ᵥ tx (-r) p) 0 = bil m (tx 1 0) (tx (-r) p) := by rw [bil, dot]; simp
  rw [a, split (-r), bil_add_right, bil_smul_right, he, neg_mul, add_comm, ← sub_eq_add_neg]
  exact Quad.time hg

end Null

/-- Identification of a Hamiltonian, varying momentum only. -/
structure AtRoot (m : Mat 4 4) (H : Param → ℝ) (z : Param) : Prop where
  symm : m.IsSymm
  good : (poly m z.2.2).Good
  diff : DifferentiableAt ℝ H z
  root : ∀ᶠ p in 𝓝 z.2.2, H (z.1,z.2.1,p) = (poly m p).root

namespace AtRoot

variable {m : Mat 4 4}

lemma null (h : AtRoot m H z) :
    bil m (tx (-H z) z.2.2) (tx (-H z) z.2.2) = 0 :=
  Hamilton.null h.symm h.good h.root.self_of_nhds

lemma speed (h : AtRoot m H z) :
    (m *ᵥ tx (-H z) z.2.2) 0 = Real.sqrt (poly m z.2.2).disc :=
  Hamilton.speed h.good h.root.self_of_nhds

lemma orthogonal (h : AtRoot m H z) (v : V 3) :
    bil m (tx (-(v ⬝ᵥ (field H z).1)) v) (tx (-H z) z.2.2) = 0 := by
  have dh : HasDerivAt (fun t : ℝ => H (z.1,z.2.1,z.2.2+t • v)) (v ⬝ᵥ (field H z).1) 0 := by
    rw [dot_fst]
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using h.diff.hasFDerivAt)
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (test_line z.2.2 v)))
  have dp := test_line z.2.2 v
  have dq := dh.neg.tx dp
  have d := (hasDerivAt_const (0:ℝ) m).bil dq dq
  simp only [zero_smul, add_zero, Pi.neg_apply, Prod.mk.eta] at d
  rw [bil_comm h.symm (tx (-H z) z.2.2)] at d
  have tp : Tendsto (fun t : ℝ => z.2.2 + t • v) (𝓝 0) (𝓝 z.2.2) := by
    simpa using dp.continuousAt.tendsto
  have g := (tendsto_const_nhds.prodMk_nhds tp).eventually (isOpen_good.mem_nhds h.good)
  have e := d.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
    ((g.and (tp.eventually h.root)).mono fun _ hh => Hamilton.null h.symm hh.1 hh.2))
  simp only [bil, Matrix.zero_mulVec, dotProduct_zero] at e ⊢
  linarith

lemma tangent (h : AtRoot m H z) :
    m *ᵥ tx (-H z) z.2.2 =
      (Real.sqrt (poly m z.2.2).disc) • tx 1 (field H z).1 := by
  rw [← h.speed, ← tx_smul, mul_one]
  refine (tx_sp _).symm.trans (congrArg (tx _) ?_)
  funext i
  have e := h.orthogonal (Pi.single i 1)
  rw [bil, dot, single_one_dotProduct, single_one_dotProduct] at e
  rw [Pi.smul_apply, smul_eq_mul]
  linarith

lemma euler (h : AtRoot m H z) : Euler H z := by
  have e := h.null
  rw [bil, h.tangent, dotProduct_smul, smul_eq_mul, dot] at e
  have ne : Real.sqrt (poly m z.2.2).disc ≠ 0 :=
    (Real.sqrt_pos.mpr h.good.2).ne'
  replace e := (mul_eq_zero.mp e).resolve_left ne
  simp at e
  unfold Euler
  linarith

end AtRoot

/-! ## The null flow of a port metric

The variable `g` gives metric components in fixed chart coordinates.
The symbol `tone` is a smooth function of the metric value and the
spatial covector in an open set. We always take the symmetric part
of the inverse when computing the symbol, so Euler holds regardless
of how a metric field might be extended.
-/

abbrev Form := V 4 → Mat 4 4

def co (A : Mat 4 4) : Mat 4 4 :=
  (1/2 : ℝ) • (A⁻¹ + A⁻¹ᵀ)

lemma co_symm (A : Mat 4 4) : (co A).IsSymm := by
  simp [co, Matrix.IsSymm, add_comm]

lemma co_of_symm {A : Mat 4 4} (h : A.IsSymm) : co A = A⁻¹ := by
  rw [co, h.inv.eq, smul_add, ← add_smul]
  norm_num

lemma cd_co {A : Mat 4 4} (h : A.det ≠ 0) {k : ℕ∞ω} :
    ContDiffAt ℝ k co A :=
  (contDiffAt_const (c := (1/2 : ℝ))).smul ((contDiffAt_id.matrix_inv h).add
    (contDiffAt_id.matrix_inv h).matrix_transpose)

def tone (v : Mat 4 4 × V 3) : ℝ :=
  (poly (co v.1) v.2).root

def Allows (A : Mat 4 4) (p : V 3) : Prop :=
  A.det ≠ 0 ∧ (poly (co A) p).Good

lemma Allows.cd {A : Mat 4 4} {p : V 3}
    (h : Allows A p) {k : ℕ∞ω} :
    ContDiffAt ℝ k tone (A,p) :=
  cd_root ((cd_co h.1).comp (f := Prod.fst) (A,p) contDiffAt_fst) contDiffAt_snd h.2

lemma isOpen_allows : IsOpen {x : Mat 4 4 × V 3 | Allows x.1 x.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨A,p⟩ ⟨hd,h⟩
  have hc := (cd_co (k:=0) hd).continuousAt.comp (f := Prod.fst)
    (continuousAt_fst (p := (A,p)))
  exact ((contDiffAt_fst (n:=0)).matrix_det.continuousAt.eventually
    (isOpen_ne.mem_nhds hd)).and
      ((hc.prodMk_nhds continuousAt_snd).eventually (isOpen_good.mem_nhds h))

def site (z : Param) : V 4 :=
  tx z.1 z.2.1

lemma cd_site {k : ℕ∞ω} : ContDiff ℝ k site :=
  contDiff_fst.tx contDiff_snd.fst

def pitch (g : Form) (z : Param) : ℝ :=
  tone (g (site z), z.2.2)

def vector (g : Form) : Param → State :=
  field (pitch g)

def covector (g : Form) (z : Param) : V 4 :=
  tx (-pitch g z) z.2.2

def velocity (g : Form) (z : Param) : V 4 :=
  tx 1 (vector g z).1

def lapse (g : Form) (z : Param) : ℝ :=
  Real.sqrt (poly (co (g (site z))) z.2.2).disc

variable {g : Form}

/-- Locus of interest for the field `vector g`. -/
structure Sound (g : Form) (z : Param) : Prop where
  cd : ContDiffAt ℝ ∞ g (site z)
  allows : Allows (g (site z)) z.2.2

lemma cd_pitch {k : ℕ∞ω} (hc : ContDiffAt ℝ k g (site z))
    (ha : Allows (g (site z)) z.2.2) :
    ContDiffAt ℝ k (pitch g) z :=
  ha.cd.comp (f := fun y => (g (site y), y.2.2)) z
    ((hc.comp z cd_site.contDiffAt).prodMk contDiffAt_snd.snd)

lemma allows_near (hc : ContinuousAt g (site z))
    (ha : Allows (g (site z)) z.2.2) :
    ∀ᶠ y in 𝓝 z, Allows (g (site y)) y.2.2 :=
  ((hc.comp ((cd_site (k:=0)).continuous.continuousAt)).prodMk_nhds
    continuousAt_snd.snd).eventually (isOpen_allows.mem_nhds ha)

lemma pitch_atRoot (dp : DifferentiableAt ℝ (pitch g) z)
    (ha : Allows (g (site z)) z.2.2) :
    AtRoot (co (g (site z))) (pitch g) z :=
  ⟨co_symm _, ha.2, dp, .of_forall fun _ => rfl⟩

namespace Sound

variable (h : Sound g z)
include h

lemma pitch_cd : ContDiffAt ℝ ∞ (pitch g) z :=
  cd_pitch h.cd h.allows

lemma vector_cd : ContDiffAt ℝ ∞ (vector g) z :=
  cd_field (by simpa using h.pitch_cd)

lemma diff : DifferentiableAt ℝ (pitch g) z :=
  h.pitch_cd.differentiableAt (by decide)

lemma root : AtRoot (co (g (site z))) (pitch g) z :=
  pitch_atRoot h.diff h.allows

lemma euler : ∀ᶠ y in 𝓝 z, Euler (pitch g) y := by
  have hp : ContDiffAt ℝ 1 (pitch g) z := h.pitch_cd.of_le (by decide)
  filter_upwards [allows_near h.cd.continuousAt h.allows, hp.eventually (by decide)]
    with y ha hy
  exact (pitch_atRoot hy.differentiableAt_one ha).euler

lemma lapse_pos : 0 < lapse g z :=
  Real.sqrt_pos.mpr h.allows.2.2

variable (hs : (g (site z)).IsSymm)
include hs

lemma null : bil (g (site z))⁻¹ (covector g z) (covector g z) = 0 := by
  rw [← co_of_symm hs]
  exact h.root.null

lemma tangent : (g (site z))⁻¹ *ᵥ covector g z = lapse g z • velocity g z := by
  rw [← co_of_symm hs]
  exact h.root.tangent

lemma lower (w : V 4) :
    lapse g z * bil (g (site z)) (velocity g z) w = covector g z ⬝ᵥ w := by
  rw [bil_comm hs, ← bil_smul_right, ← h.tangent hs, bil, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.allows.1),
      Matrix.one_mulVec, dotProduct_comm]

lemma orthogonal {w : V 4} (e : covector g z ⬝ᵥ w = 0) :
    bil (g (site z)) (velocity g z) w = 0 :=
  (mul_eq_zero.mp ((h.lower hs _).trans e)).resolve_left h.lapse_pos.ne'

end Sound

/-! ## Flight along a null ray -/

abbrev dynamics (g : Form) := odeC (vector g)

/-- Follow to the requested time. -/
def reach (g : Form) (a : ℝ) (z : Param) : Param :=
  (z.1, (dynamics g).flow a z.2 z.1)

/-- Same in the base instead of phase space. -/
def hit (g : Form) (a : ℝ) (z : Param) : V 4 :=
  site (reach g a z)

structure Flight (g : Form) (a : ℝ) (x : State) (b : ℝ) : Prop where
  lives : (dynamics g).Lives a x b
  along : ∀ t ∈ uIcc a b, Sound g (reach g a (t,x))

lemma tends_vector {ι : Type*} {l : Filter ι} {w : ι → Form} {k : ℕ∞ω}
    (hz : Allows (g (site z)) z.2.2)
    (h : TendsCAt (k+1) l w g (site z)) :
    TendsCAt k l (fun i => vector (w i)) (vector g) z := by
  have hi := tendsCAt_id (n := k+1) (l := l) (x := z)
  have hg := cd_site.contDiffAt.tendsCAt.andThen h
  exact (((hg.prodMk hi.snd.snd).andThen hz.cd.tendsCAt).fderiv_right le_rfl).clm hamGrad

namespace Flight

variable {a b : ℝ} {x : State} (h : Flight g a x b)
include h

lemma sound : Sound g (reach g a (b,x)) := h.along b right_mem_uIcc

lemma deriv_flow :
    HasDerivAt ((dynamics g).flow a x) (vector g (reach g a (b,x))) b :=
  (odeC_good _).hasDerivAt h.lives

lemma deriv_hit :
    HasDerivAt (fun t => hit g a (t,x)) (velocity g (reach g a (b,x))) b :=
  (hasDerivAt_id' b).tx (deriv_left h.deriv_flow)

lemma first {t : ℝ} (ht : t ∈ uIcc a b) : Flight g a x t :=
  ⟨(odeC_good _).uIcc_life h.lives ht, fun u hu =>
    h.along u (uIcc_subset_uIcc_left ht hu)⟩

lemma reach_cd : ContDiffAt ℝ ∞ (reach g a) (b,x) := by
  have hd := (odeC_good _).contDiffAt_flowMap h.lives
    (k := ∞) (by decide) (by decide) (fun t ht => (h.along t ht).vector_cd)
  exact contDiffAt_fst.prodMk (hd.comp (f := fun z => (a,z.2,z.1)) (b,x)
    (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst)))

lemma hit_cd : ContDiffAt ℝ ∞ (hit g a) (b,x) :=
  cd_site.comp_contDiffAt _ h.reach_cd

lemma hit_diff : DifferentiableAt ℝ (hit g a) (b,x) :=
  h.hit_cd.differentiableAt (by decide)

/-- Time derivative. -/
lemma time (s : ℝ) :
    fderiv ℝ (hit g a) (b,x) (s,0) = s • velocity g (reach g a (b,x)) := by
  have e := h.hit_diff.hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_id' b).prodMk (hasDerivAt_const b x))
  have e' := h.deriv_hit.unique e
  rw [e', ← map_smul]
  simp

lemma state_hit (v : State) :
    fderiv ℝ (hit g a) (b,x) (0,v) =
      tx 0 ((dynamics g).stateDeriv a x b v).1 := by
  have d := test_deriv h.hit_diff (0,v)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] at d
  have dh := (odeC_good _).hasFDerivAt_states h.lives
    (fun t ht => (h.along t ht).vector_cd.of_le (by decide))
  have dd : HasDerivAt (fun t : ℝ => (dynamics g).flow a (x+t • v) b)
      ((dynamics g).stateDeriv a x b v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun y => (dynamics g).flow a y b)
      (l' := (dynamics g).stateDeriv a x b) _ (by simpa using! dh) (test_line x v)
  exact d.unique ((hasDerivAt_const _ b).tx (deriv_left dd))

lemma linear_hit (s : ℝ) (v : State) :
    fderiv ℝ (hit g a) (b,x) (s,v) =
      s • velocity g (reach g a (b,x)) + tx 0 ((dynamics g).stateDeriv a x b v).1 := by
  rw [← h.time, ← h.state_hit, ← map_add]
  simp

lemma perpendicular :
    covector g (reach g a (b,x)) ⬝ᵥ velocity g (reach g a (b,x)) = 0 := by
  rw [covector, velocity, dot]
  have he : (reach g a (b,x)).2.2 ⬝ᵥ (vector g (reach g a (b,x))).1 =
      pitch g (reach g a (b,x)) :=
    h.sound.root.euler
  simp [he]

lemma taut (s : ℝ) (v : State) :
    covector g (reach g a (b,x)) ⬝ᵥ fderiv ℝ (hit g a) (b,x) (s,v) = x.2 ⬝ᵥ v.1 := by
  rw [h.linear_hit, dotProduct_add, dotProduct_smul, h.perpendicular, smul_zero,
    zero_add, covector, dot]
  simp
  exact flow_taut h.lives
    (fun t ht => ⟨(h.along t ht).diff, (h.along t ht).euler⟩) _

/-- In the plane orthogonal to the direction of flight. -/
lemma orthogonal (hs : (g (hit g a (b,x))).IsSymm)
    (s : ℝ) (v : State) (hv : x.2 ⬝ᵥ v.1 = 0) :
    bil (g (hit g a (b,x))) (velocity g (reach g a (b,x)))
      (fderiv ℝ (hit g a) (b,x) (s,v)) = 0 :=
  h.sound.orthogonal hs ((h.taut s v).trans hv)

/-- Convergence through order k including both state and time. -/
lemma tends {ι : Type*} {l : Filter ι} {w : ι → Form} {k : ℕ∞ω}
    (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hw : ∀ t ∈ uIcc a b, TendsCAt (k+1) l w g (hit g a (t,x))) :
    TendsCAt k l (fun i => reach (w i) a) (reach g a) (b,x) ∧
      ∀ᶠ z in l ×ˢ 𝓝 (b,x), (dynamics (w z.1)).Lives a z.2.2 z.2.1 := by
  have hv (t) (ht : t ∈ uIcc a b) := tends_vector (h.along t ht).allows (hw t ht)
  obtain ⟨hd,he⟩ := (odeC_good _).tendsCAt_flowMap h.lives
    (.of_forall fun i => odeC_good (vector (w i))) hk hk'
    (fun t ht => (hv t ht).eventually_contDiffAt hk (by decide)) hv
  have i := tendsCAt_id (n := k) (l := l) (x := (b,x))
  have j := (tendsCAt_const (tendsto_const_nhds (x:=a))).prodMk (i.snd.prodMk i.fst)
  exact ⟨i.fst.prodMk (j.andThen hd), (tendsto_fst.prodMk j.tendsto).eventually he⟩

end Flight

lemma of_solution {a b : ℝ} {x : State} {γ : ℝ → State} (ha : γ a = x)
    (hs : ∀ t ∈ uIcc a b, Sound g (t,γ t))
    (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (vector g (t,γ t)) t) :
    Flight g a x b ∧ reach g a (b,x) = (b,γ b) := by
  subst x
  have sol : (dynamics g).Sol γ (uIcc a b) := fun t ht =>
    ⟨(hs t ht).vector_cd.of_le (show 1 ≤ _ by decide), (hd t ht).hasDerivWithinAt⟩
  have e (t) (ht : t ∈ uIcc a b) : reach g a (t,γ a) = (t,γ t) :=
    congrArg (Prod.mk t) ((odeC_good _).eq_of_sol isPreconnected_uIcc sol left_mem_uIcc ht)
  exact ⟨⟨⟨γ,sol,rfl⟩, fun t ht => (e t ht).symm ▸ hs t ht⟩, e b right_mem_uIcc⟩

/-! ## Periodicity

Unconditional so that derivatives can be shifted easily.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x c : E} {f : E → F} {k : ℕ∞ω}

lemma period_cd (hp : Function.Periodic f c) (h : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k f (x+c) := by
  have d := (show ContDiffAt ℝ k f (x+c + -c) from by simpa using h).comp
    (f := (· + -c)) (x+c) (contDiffAt_id.add contDiffAt_const)
  simpa only [Function.comp_def, hp.neg _] using d

lemma period_fderiv (hp : Function.Periodic f c) :
    Function.Periodic (fderiv ℝ f) c := by
  intro x
  rw [← fderiv_comp_add_right c, show (fun y => f (y+c)) = f from funext hp]

lemma equiv_fderiv {d : F} (hp : ∀ y, f (y+c) = f y + d) :
    Function.Periodic (fderiv ℝ f) c := by
  intro x
  rw [← fderiv_comp_add_right c, show (fun y => f (y+c)) = (fun y => f y + d) from funext hp,
      fderiv_add_const]

variable [CompleteSpace E] {v : ℝ × E → E} {s t : ℝ}

lemma period_solution (hp : Function.Periodic v (0,c)) (hl : (odeC v).Lives s x t) :
    (odeC v).Lives s (x+c) t ∧ (odeC v).flow s (x+c) t = (odeC v).flow s x t + c := by
  obtain ⟨γ,h,rfl,e⟩ := hl.exists_sol
  have h' : (odeC v).Sol (fun r => γ r + c) (uIcc s t) := by
    intro r hr
    rw [show (r,γ r + c) = (r,γ r) + (0,c) by simp, hp]
    exact ⟨period_cd (k:=1) (x:=(r,γ r)) hp (h r hr).1, (h r hr).2.add_const c⟩
  refine ⟨⟨_, h', rfl⟩, ?_⟩
  rw [← e]
  exact (odeC_good v).eq_of_sol isPreconnected_uIcc h' left_mem_uIcc right_mem_uIcc

lemma period_flow (hp : Function.Periodic v (0,c)) :
    (odeC v).flow s (x+c) t = (odeC v).flow s x t + c := by
  by_cases hl : (odeC v).Lives s x t
  · exact (period_solution hp hl).2
  have h' : ¬(odeC v).Lives s (x+c) t := fun h =>
    hl (by simpa using (period_solution (c := -c) (by simpa using hp.neg) h).1)
  simp [Evolution.flow, h', hl]

end

lemma shift_site (z : Param) (c : V 3) :
    site (z+(0,c,0)) = site z + tx 0 c :=
  tx_add ..

section

variable {c : V 3} (hp : Function.Periodic g (tx 0 c))
include hp

lemma period_pitch : Function.Periodic (pitch g) (0,c,0) := by
  intro z
  simp [pitch, shift_site, hp _]

lemma period_vector : Function.Periodic (vector g) (0,c,0) :=
  fun z => congrArg hamGrad (period_fderiv (period_pitch hp) z)

lemma Sound.shift (h : Sound g z) : Sound g (z+(0,c,0)) :=
  ⟨by rw [shift_site]; exact period_cd hp h.cd, by simpa [shift_site, hp _] using h.allows⟩

lemma shift_reach (a : ℝ) (z : Param) :
    reach g a (z+(0,c,0)) = reach g a z + (0,c,0) := by
  simp [reach, dynamics, period_flow (period_vector hp)]

lemma shift_hit (a : ℝ) (z : Param) :
    hit g a (z+(0,c,0)) = hit g a z + tx 0 c := by
  rw [hit, shift_reach hp, shift_site, hit]

lemma Flight.shift {a b : ℝ} {x : State}
    (h : Flight g a x b) : Flight g a (x+(c,0)) b where
  lives := (period_solution (period_vector hp) h.lives).1
  along t ht := by
    rw [show (t,x+(c,0)) = (t,x)+(0,c,0) by simp, shift_reach hp]
    exact (h.along t ht).shift hp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Hamilton
