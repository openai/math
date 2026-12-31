module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityArrival
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Transported angles on Scri

Common to:
* The regauging of the reference collar (regular high-order metric, closed Scri band).
* Establishing the Bondi normalization after perturbation (C¹ metric, singular endpoint of
  Scri band; start the angle flow there).

`Sky` allows a change of time for the singular case.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

open Set Filter Topology
open Opt Ode

@[expose] public section

structure Sky where
  g : X 4 → Mat 4
  /-- Retarded time as a function of flow time. -/
  u : ℝ → ℝ
  /-- Its derivative. -/
  rate : ℝ → ℝ

namespace Sky

variable (S : Sky)

/-- Sphere section. -/
def point (t : ℝ) := projectBasic (S.u t) 0

def lapse (t : ℝ) (x : X 4) := S.rate t * f x (S.g x)

/-- Multiple of the generator field. -/
def V (t : ℝ) (x : X 4) := S.lapse t x • N x (S.g x)

/-- Angular speed, extended off the unit sphere. -/
def spin (t : ℝ) (m : X 3) :=
  let x := S.point t (ang m)
  fderiv ℝ dir x (S.V t x)

def turn (s t : ℝ) (m : X 3) := flow S.spin s t (ang m)

def cut (s t : ℝ) (m : X 3) := S.point t (S.turn s t m)

/-- Section metric in transported angles. -/
def pair (s t : ℝ) (m v w : X 3) :=
  let x := S.cut s t m
  (S.g x).bil (fderiv ℝ (S.cut s t) m v) (fderiv ℝ (S.cut s t) m w)

structure Here (k : ℕ∞) (x : X 4) : Prop where
  met : MetricAt k S.g x
  form : Form x (S.g x)
  flat : hess S.g uncY x = 0

/-- Regular interval I, angle flow interval J (possibly adding singular endpoint where
we set `rate` to zero and only ask for regularity of the angular velocity). -/
structure OK (k : ℕ∞) (I J : Set ℝ) : Prop where
  high : 1 ≤ k
  interval : I.OrdConnected
  larger : J.OrdConnected
  sub : I ⊆ J
  neg : ∀ ⦃t⦄, t ∈ I → S.u t < 0
  clock : COn k S.u I
  rate : COn k S.rate I
  deriv : ∀ ⦃t⦄, t ∈ I → HasDerivAt S.u (S.rate t) t
  here : ∀ ⦃t⦄, t ∈ I → ∀ ⦃n⦄, n ∈ shell 3 → S.Here k (S.point t n)
  extra : ∀ ⦃t⦄, t ∈ J → t ∉ I → S.rate t = 0 ∧
    ∀ m : X 3, m ≠ 0 → CAt k (Function.uncurry S.spin) (t, m)

end Sky

end

namespace Sky

open scoped Accelerate
open Function (uncurry)
open StableAttractors renaming ne_zero_of_mem_shell → ne0

variable {S : Sky} {k : ℕ∞} {I J : Set ℝ} {s t : ℝ} {x : X 4} {m : X 3}

lemma constant (hc : Convex ℝ I) (f : ℝ → ℝ)
    (hf : ContinuousOn f I) (h : ∀ t ∈ interior I, HasDerivAt f 0 t)
    (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  have d := fun r hr => (h r hr).hasDerivWithinAt (s := interior I)
  have a := monotoneOn_of_hasDerivWithinAt_nonneg hc hf d (fun _ _ => le_rfl)
  have b := antitoneOn_of_hasDerivWithinAt_nonpos hc hf d (fun _ _ => le_rfl)
  exact (le_total s t).elim (fun l => le_antisymm (a hs ht l) (b hs ht l))
    (fun l => le_antisymm (b ht hs l) (a ht hs l))

lemma Here.normal (e : S.Here k x) :
    CAt k (fun y => N y (S.g y)) x := Conf.c_grad e.met (contDiffAt_uncY e.form.ret_neg)

namespace OK
open Extensions

variable (h : S.OK k I J)
include h

lemma lapse_reg (ht : t ∈ I) (e : S.Here k x) :
    CAt k (uncurry S.lapse) (t, x) :=
  have hx := e.form.ret_neg
  have c : CAt k (fun y => f y (S.g y)) x :=
    (e.met.reg.bil (contDiffAt_L hx) (contDiffAt_U hx)).neg
  ((h.rate _ ht).chain contDiffAt_fst).mul (c.comp (f := Prod.snd) (t, x) contDiffAt_snd)

lemma V_reg (ht : t ∈ I) (e : S.Here k x) : CAt k (uncurry S.V) (t, x) :=
  (h.lapse_reg ht e).smul (e.normal.comp (t, x) contDiffAt_snd)

lemma point_reg (ht : t ∈ I) (n : X 3) : CAt k (uncurry S.point) (t, n) :=
  contDiff_projectBasic.contDiffAt.comp (t, n)
    (((h.clock _ ht).chain contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma spin_reg (ht : t ∈ J) (hm : m ≠ 0) : CAt k (uncurry S.spin) (t, m) := by
  by_cases i : t ∈ I; swap
  · exact (h.extra ht i).2 m hm
  let a (q : ℝ × X 3) := S.point q.1 (ang q.2)
  have ca : CAt k a (t, m) := (h.point_reg i (ang m)).comp
    (f := fun q : ℝ × X 3 => (q.1, ang q.2)) (t, m) <|
    contDiffAt_fst.prodMk ((contDiffAt_ang hm).comp (t, m) contDiffAt_snd)
  have e := h.here i (ang_mem hm)
  have cd : CAt k (fderiv ℝ dir) (a (t, m)) :=
    CAt.fderiv_c (contDiffAt_dir e.form.ret_neg) le_rfl
  have d := (h.V_reg i e).comp (t, m) (f := fun q => (q.1, a q)) (contDiffAt_fst.prodMk ca)
  exact (cd.chain ca).clm_apply d

lemma orth (ht : t ∈ J) (m : X 3) : m ⬝ᵥ S.spin t m = 0 := by
  by_cases i : t ∈ I; swap
  · simp [spin, V, lapse, (h.extra ht i).1]
  by_cases hm : m = 0
  · rw [hm, zero_dotProduct]
  have a : ang m ⬝ᵥ S.spin t m = 0 := by
    have e := tangent_dir (h.here i (ang_mem hm)).form.ret_neg (S.V t (S.point t (ang m)))
    rw [point, dir_projectBasic (h.neg i) (ang_mem hm)] at e
    exact e
  simpa only [← smul_dotProduct, len_smul_ang, smul_zero] using congrArg (fun x => len m • x) a

lemma between (hs : s ∈ J) (ht : t ∈ J) : uIcc s t ⊆ J :=
  h.larger.uIcc_subset hs ht

lemma spin_len (hs : s ∈ J) (ht : t ∈ J) (hf : Flows S.spin s t m) :
    len (flow S.spin s t m) = len m := by
  let z r := flow S.spin s r m
  have d (r) (hr : r ∈ uIcc s t) : HasDerivAt (fun r => z r ⬝ᵥ z r) 0 r := by
    have a := (hf.mono hr).hasDerivAt
    have b := a.dotProd a
    rw [dotProduct_comm (S.spin _ _), h.orth (h.between hs ht hr), add_zero] at b
    exact b
  have e := constant (convex_uIcc s t) (fun r => z r ⬝ᵥ z r)
    (fun _ hr => (d _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => d _ (interior_subset hr)) right_mem_uIcc left_mem_uIcc
  simpa only [len, z, flow_self, dotProduct, pow_two] using congrArg Real.sqrt e

/-- Global across J by norm conservation and compactness. -/
public lemma spin_flows (hs : s ∈ J) (ht : t ∈ J) (hm : m ∈ shell 3) :
    Flows S.spin s t m := by
  let D := uIcc s t ×ˢ shell 3
  have c : IsCompact D := isCompact_uIcc.prod (isCompact_shell _)
  have reg (q) (hq : q ∈ D) : Regular S.spin q.1 q.2 :=
    regular_of_contDiffAt
      ((h.spin_reg (h.between hs ht hq.1) (ne0 hq.2)).lower h.high) (by decide)
  obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn (f := uncurry S.spin)
    fun q hq => (reg q hq).continuousAt.continuousWithinAt
  refine (flows_continue (B := C) c.isClosed reg ⟨left_mem_uIcc, hm⟩ fun u _ hu along =>
    ⟨hC (u, flow S.spin s u m) (along _ right_mem_uIcc), ?_⟩).1
  have ev : ∀ᶠ r in 𝓝[uIcc s t] u, Flows S.spin s r m :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_flows (v := S.spin) (s := s) (x := m)).mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin, ev] with r hr fr
  exact ⟨hr, (h.spin_len hs (h.between hs ht hr) fr).trans hm⟩

section
variable (hs : s ∈ J) (ht : t ∈ J) (hm : m ≠ 0)
include hs ht hm

public lemma unit : S.turn s t m ∈ shell 3 :=
  (h.spin_len hs ht (h.spin_flows hs ht (ang_mem hm))).trans (ang_mem hm)

public lemma joint : CAt k (uncurry (S.turn s)) (t, m) := by
  refine ContDiffAt.comp (𝕜 := ℝ) (t, m) (f := fun q => (s, q.1, ang q.2))
    (g := fun z => flow S.spin z.1 z.2.1 z.2.2) ?_ ?_
  · apply (h.spin_flows hs ht (ang_mem hm)).contDiffAt
    intro r hr
    have i := h.between hs ht hr
    exact h.spin_reg i (ne0 (h.unit hs i hm))
  · fun_prop (disch := exact hm)

public lemma reg : CAt k (S.turn s t) m :=
  (h.joint hs ht hm).comp (f := fun z => (t, z)) m (contDiffAt_const.prodMk contDiffAt_id)

public lemma inverse : S.turn t s (S.turn s t m) = ang m := by
  rw [turn, ang_of_mem (h.unit hs ht hm)]
  exact (h.spin_flows hs ht (ang_mem hm)).flow_symm

end

/-! ## Geometry on I -/

section
variable (hs : s ∈ J) (ht : t ∈ I) (hm : m ≠ 0)
include hs ht hm

lemma on_cut : S.Here k (S.cut s t m) :=
  h.here ht (h.unit hs (h.sub ht) hm)

lemma cut_joint : CAt k (uncurry (S.cut s)) (t, m) := by
  have θ := h.joint hs (h.sub ht) hm
  have hp := h.point_reg ht (S.turn s t m)
  exact hp.comp (t, m) (f := fun q => (q.1, S.turn s q.1 q.2)) (contDiffAt_fst.prodMk θ)

public lemma cut_reg : CAt k (S.cut s t) m :=
  (h.cut_joint hs ht hm).comp (f := fun z => (t, z)) m (contDiffAt_const.prodMk contDiffAt_id)

public lemma tangent (v) : S.turn s t m ⬝ᵥ fderiv ℝ (S.turn s t) m v = 0 :=
  shell_fderiv_tan ((h.reg hs (h.sub ht) hm).diff h.high)
    ((eventually_ne_nhds hm).mono fun _ hz => h.unit hs (h.sub ht) hz) v

lemma cut_diff (v) :
    fderiv ℝ (S.cut s t) m v = A (S.cut s t m) (fderiv ℝ (S.turn s t) m v) := by
  have d := fderiv_projectBasic (differentiableAt_const (S.u t)) (differentiableAt_const 0)
    ((h.reg hs (h.sub ht) hm).diff h.high) (h.neg ht) (h.unit hs (h.sub ht) hm) rfl v
  simpa only [fderiv_const_apply, zero_apply, neg_zero, zero_smul, zero_add] using! d

lemma speed : HasDerivAt (fun r => S.cut s r m) (S.V t (S.cut s t m)) t := by
  have hθ := h.unit hs (h.sub ht) hm
  have d : HasDerivAt (fun r => S.turn s r m) (fderiv ℝ dir (S.cut s t m)
      (S.V t (S.cut s t m))) t := by
    have d : HasDerivAt (fun r => S.turn s r m) (S.spin t (S.turn s t m)) t :=
      (h.spin_flows hs (h.sub ht) (ang_mem hm)).hasDerivAt
    rw [spin, ang_of_mem hθ] at d
    exact d
  let x := S.cut s t m
  have e := (h.on_cut hs ht hm).form
  have a : du x ⬝ᵥ S.V t x = S.rate t := by
    rw [V, dotProduct_smul, e.du_N, lapse, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ e.f_pos.ne', mul_one]
  have b : dy x ⬝ᵥ S.V t x = 0 := by rw [V, dotProduct_smul, e.null, smul_zero]
  have c : DifferentiableAt ℝ (fun r => S.cut s r m) t :=
    ((h.cut_joint hs ht hm).diff h.high).comp t (f := fun r => (r, m))
      (differentiableAt_id.prodMk (differentiableAt_const m))
  have dp := fderiv_projectBasic (h.deriv ht).differentiableAt (differentiableAt_const 0)
    d.differentiableAt (h.neg ht) hθ (show _ = x from rfl) 1
  have du : fderiv ℝ S.u t 1 = _ := (h.deriv ht).deriv
  have dθ : fderiv ℝ (fun r => S.turn s r m) t 1 = _ := d.deriv
  have dc := decomp e.ret_neg (S.V t x)
  rw [a, b] at dc
  rw [fderiv_const_apply, zero_apply, du, dθ] at dp
  exact c.hasFDerivAt.hasDerivAt.congr_deriv (dp.trans dc)

public lemma pair_sect (v w) :
    S.pair s t m v w = sect (S.cut s t m) (S.g (S.cut s t m))
      (fderiv ℝ (S.turn s t) m v) (fderiv ℝ (S.turn s t) m w) := by
  simp only [pair, h.cut_diff hs ht hm, sect]

lemma cont (v w) : ContinuousAt (fun r => S.pair s r m v w) t := by
  have cx := h.cut_joint hs ht hm
  have cp : CAt 0 (fun r => S.g (S.cut s r m)) t :=
    ((h.on_cut hs ht hm).met.reg.lower bot_le).comp t (f := fun r => S.cut s r m)
      ((cx.lower bot_le).comp t (f := fun r => (r, m)) (contDiffAt_id.prodMk contDiffAt_const))
  have cw : CAt 0 (fun r => fderiv ℝ (S.cut s r) m) t :=
    (cx.lower h.high).fderiv (g := fun _ => m) contDiffAt_const (by simp)
  exact (cp.bil (cw.clm_apply (CAt.const v)) (cw.clm_apply (CAt.const w))).continuousAt

open Coord

lemma transport (v) :
    D S.g (S.cut s t) v (S.V t ∘ S.cut s t) m =
      fderiv ℝ (S.lapse t ∘ S.cut s t) m v • N (S.cut s t m) (S.g (S.cut s t m)) := by
  have e := h.on_cut hs ht hm
  have dx := (h.cut_reg hs ht hm).diff h.high
  let n := gradVec S.g uncY
  have dn : DifferentiableAt ℝ n (S.cut s t m) := e.normal.diff h.high
  have da : DifferentiableAt ℝ (S.lapse t ∘ S.cut s t) m :=
    ((h.lapse_reg ht e).diff h.high).comp m (f := fun z => (t, S.cut s t z))
      ((differentiableAt_const t).prodMk dx)
  let x := S.cut s t m
  let w := fderiv ℝ (S.cut s t) m v
  let a := S.lapse t ∘ S.cut s t
  have grad : fderiv ℝ n x w = -(conn S.g x w).mv (n x) := by
    rw [Conf.fderiv_grad (e.met.lower h.high) (contDiffAt_uncY e.form.ret_neg), e.flat]
    simp [x, n]
  change fderiv ℝ (fun z => a z • (n ∘ S.cut s t) z) m v +
    (conn S.g x w).mv (a m • n x) = _
  rw [fderiv_fun_smul da (dn.comp m dx), fderiv_comp _ dn dx, Mat.mv_smul]
  change a m • fderiv ℝ n x w + (fderiv ℝ a m v • n x) + _ = fderiv ℝ a m v • n x
  rw [grad, smul_neg, add_right_comm, neg_add_cancel, zero_add]

lemma orthogonal (v w) :
    (S.g (S.cut s t m)).bil (D S.g (S.cut s t) v (S.V t ∘ S.cut s t) m)
      (fderiv ℝ (S.cut s t) m w) = 0 := by
  rw [h.transport hs ht hm, Mat.bil_smul_left, h.cut_diff hs ht hm,
    (h.on_cut hs ht hm).form.N_A, smul_zero]
  rw [cut, point, dir_projectBasic (h.neg ht) (h.unit hs (h.sub ht) hm)]
  exact h.tangent hs ht hm w

omit ht in
lemma pair_deriv (i : t ∈ interior I) (v w) :
    HasDerivAt (fun r => S.pair s r m v w) 0 t := by
  have ht := interior_subset i
  have e := h.on_cut hs ht hm
  have g := e.met.lower h.high
  have cv : CAt k (uncurry (fun r => S.V r ∘ S.cut s r)) (t, m) :=
    (h.V_reg ht e).comp (t, m) (f := fun z => (z.1, S.cut s z.1 z.2))
      (contDiffAt_fst.prodMk (h.cut_joint hs ht hm))
  have d := covAt_variation g ((h.cut_joint hs ht hm).lower h.high) (cv.lower h.high)
    (by
      filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp i),
        continuousAt_snd.eventually (eventually_ne_nhds hm)] with q hq hn
      exact h.speed hs hq hn)
  have b := (d v).bil (q := fun r => S.cut s r m) (d w) g
    (h.speed hs ht hm).hasDerivWithinAt
  rw [h.orthogonal hs ht hm, g.isMetric.symm.bil (fderiv _ _ _ v),
    h.orthogonal hs ht hm, zero_add] at b
  exact hasDerivWithinAt_univ.mp b

end

/-- Section metric independent of section, expressed in angles transported from s. -/
public theorem preserve (hs : s ∈ J) {r} (ht : t ∈ I) (hr : r ∈ I) (hm : m ≠ 0) (v w) :
    S.pair s t m v w = S.pair s r m v w :=
  constant h.interval.convex (fun a => S.pair s a m v w)
    (fun _ i => (h.cont hs i hm v w).continuousWithinAt)
    (fun _ i => h.pair_deriv hs hm i v w) ht hr

end OK

public lemma turn_self (S : Sky) (s) : S.turn s s = ang := funext fun _ => flow_self

end Sky

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
