module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Seam.HorizontalDynamicsInJets
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Agreement on an interior seam

Compare verification data to increasing jet order at a junction between
two cells or two strips. This is a variant of the seam induction in Paper II,
"Agreement on the seams". We work with exact equality in Col, so
instead of a final finite-order interpolation and gluing step we use Taylor
to obtain exact agreement even on a little overlap. This allows unrolling
without a loss at any derivative order.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam.Seam
open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

variable {c : Collar}

/-- Scalar representatives for the three components of a vector function. -/
def Has (a : Fin 3 → A c) (f : Spot → AsymptoticVector3) : Prop :=
  ∀ s ∈ c.dom, ∀ j, a j s = f s j

namespace Has
variable {a : Fin 3 → A c} {f : Spot → AsymptoticVector3}

lemma lift (h : RegularOn f c.dom) : Has (fun j => A.lift (h.apply j)) f :=
  fun _ hs _ => A.lift_apply _ hs

lemma regular (h : Has a f) : RegularOn f c.dom :=
  (RegularOn.pi (fun j => (a j).regular)).congr fun s hs => funext fun j => (h s hs j).symm

lemma pd_apply (h : Has a f) (d : Spot) {s} (hs : s ∈ c.dom) (j) :
    pd d (a j) s = dirDerivWithin univ d f s j := by
  rw [pd_apply_of_eq (g := fun t => f t j) d (fun s hs => h s hs j) hs]
  have hr : RegularAt f s := ⟨_, c.isOpen, hs, h.regular⟩
  exact hr.cdr.dirDerivWithin_apply ..

lemma horizontal_pd (h : Has a f) (g : A c) {s} (hs : s ∈ c.dom) (hf : f s 2 = 0) :
    pd (0, f s) g s = (a 0 * dz g + a 1 * da g) s := by
  have eq : (0, f s) = f s 0 • axis 0 + f s 1 • axis 1 := by
    refine Prod.ext (by simp [axis]) (funext fun j => ?_)
    fin_cases j <;> simp [axis, asymptoticUnitVec, hf]
  rw [eq, pd_add, pd_smul, pd_smul]
  simp [dz, da, h s hs]

end Has

/-- Common graph and launch parameters of a seam. -/
structure Setup (c : Collar) where
  graph : Graph
  e : 𝓡
  b : Spot → 𝓡
  regular : RegularOn b c.dom
  symmetric : ∀ s ∈ c.dom, dirDerivWithin univ (axis 1) b s = 0
  C : ℝ

/-- Data on one side of a seam, valid also on an overlap. -/
structure Face (S : Setup c) where
  f : Film
  force : Spot → AsymptoticVector3
  ok : Sheet c.w c.disk f S.graph S.e S.b force S.C

/-! ## Lifting

In the surface ring we work with the two data sets on the same collar domain.
Here are the bridges from sheet conditions and launch data (see Spool)
to the equations and hypothesized conditions for the momentum calculation.
-/

namespace Face
variable {S : Setup c} (a : Face S)

lemma reg : RegularOn a.f c.dom := a.ok.reg

lemma force_reg : RegularOn a.force c.dom := a.ok.regular

lemma place_reg : RegularOn (a.f.place S.graph) c.dom :=
  a.ok.graph.point.comp (RegularOn.id.prod a.reg.snd.fst.snd) (fun _ hs => (a.ok.surface _ hs).mem)

def H : A c := A.lift a.reg.snd.fst.snd

def init : A c := A.lift a.reg.snd.snd.snd

def m : A c := A.lift a.reg.snd.fst.fst

def speed (j : Fin 3) : A c := A.lift (a.reg.fst.apply j)

def forceField (j : Fin 3) : A c :=
  A.lift (a.force_reg.apply j)

def sys : System c where
  P j := A.lift (a.place_reg.apply j)
  p := A.lift a.reg.snd.snd.fst
  u := a.speed 0
  v := a.speed 1

variable {s : Spot}

lemma has_speed : Has a.speed a.f.v := .lift a.reg.fst
lemma has_force : Has a.forceField a.force := .lift a.force_reg
lemma has_P : Has a.sys.P (a.f.place S.graph) := .lift a.place_reg

lemma H_apply (hs : s ∈ c.dom) : a.H s = a.f.height s := A.lift_apply _ hs
lemma init_apply (hs : s ∈ c.dom) : a.init s = a.f.init s := A.lift_apply _ hs
lemma m_apply (hs : s ∈ c.dom) : a.m s = a.f.m s := A.lift_apply _ hs
lemma p_apply (hs : s ∈ c.dom) : a.sys.p s = a.f.pressure s := A.lift_apply _ hs

lemma no_drift : a.speed 2 = 0 :=
  A.ext fun s hs => by rw [a.has_speed s hs, a.ok.flat s hs, A.zero_apply]

lemma flow_rate (g : A c) (hs : s ∈ c.dom) :
    flow a.sys.u a.sys.v g s = pd ((1, 0), a.f.v s) g s := by
  have eq : ((1, 0), a.f.v s) = time + (0, a.f.v s) := by simp [time]
  rw [eq, pd_add, flow_def, add_assoc, A.add_apply, A.add_apply (pd time g),
    a.has_speed.horizontal_pd _ hs (a.ok.flat s hs)]
  rfl

lemma flow_has {g : Fin 3 → A c} {G} (h : Has g G) :
    Has (fun j => flow a.sys.u a.sys.v (g j)) (a.f.D G) := by
  intro s hs j
  exact (a.flow_rate _ hs).trans (h.pd_apply _ hs j)

lemma has_V : Has a.sys.V (a.f.D (a.f.place S.graph)) := a.flow_has a.has_P

lemma launch_K (i) (hs : s ∈ c.dom) :
    boot (a.sys.K (axis i)) s = a.f.momentum S.graph i (c.w.initial s) := by
  rw [boot_apply _ hs]
  have hs := c.w.initial_mem hs
  rw [System.K, A.sum_apply, Film.momentum, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    rw [A.mul_apply, a.has_V _ hs, a.has_P.pd_apply _ hs]

lemma in_region (hs : s ∈ c.dom) : (s, a.H s) ∈ S.graph.region := by
  rw [a.H_apply hs]
  exact (a.ok.surface s hs).mem

def factor : A c :=
  A.lift (a.ok.graph.rate.comp (RegularOn.id.prod a.H.regular) (fun _ hs => a.in_region hs))

lemma factor_apply (hs : s ∈ c.dom) : a.factor s = S.graph.rate (s, a.H s) :=
  A.lift_apply _ hs

lemma dqH : dq a.H = a.factor * a.m := by
  ext s hs
  rw [dq, pd_apply_of_eq (g := a.f.height) _ (fun _ h => a.H_apply h) hs,
      A.mul_apply, a.factor_apply hs, a.H_apply hs, a.m_apply hs]
  exact (a.ok.surface s hs).height

def load (d : Spot) := ∑ j, a.forceField j * pd d (a.sys.P j)

lemma motion (i) :
    a.sys.accel (axis i) + pd (axis i) a.sys.p = a.load (axis i) := by
  rw [← sub_eq_zero, add_sub_right_comm]
  ext s hs
  have hm := a.ok.motion s hs i
  rw [A.add_apply,
    pd_apply_of_eq (g := a.f.pressure) _ (fun _ h => a.p_apply h) hs, A.zero_apply,
    ← hm]
  congr 1
  rw [System.accel, load, ← Finset.sum_sub_distrib, A.sum_apply, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← sub_mul, A.mul_apply, A.sub_apply,
        a.flow_has a.has_V s hs, a.has_force s hs, a.has_P.pd_apply _ hs]
    rfl

lemma launch_z : boot a.sys.form.z = dz a.init + A.lift S.regular := by
  ext s hs
  change boot (a.sys.K (axis 0)) s = _
  rw [a.launch_K _ hs, A.add_apply, dz, init, pd_lift _ _ hs, A.lift_apply _ hs]
  exact (a.ok.launch s hs).axial

lemma launch_a : boot a.sys.form.a = da a.init := by
  ext s hs
  change boot (a.sys.K (axis 1)) s = _
  rw [a.launch_K _ hs, da, init, pd_lift _ _ hs]
  exact (a.ok.launch s hs).angular

lemma launch_q : dq a.init = cn S.e * boot (a.sys.K (axis 2)) := by
  ext s hs
  rw [A.mul_apply, A.cn_apply, a.launch_K _ hs, dq, init, pd_lift _ _ hs]
  exact (a.ok.launch s hs).vertical

lemma boot_curl : boot a.sys.form.curl = 0 := by
  have hb : da (A.lift S.regular) = 0 :=
    A.ext fun s hs => by rw [da, pd_lift _ _ hs, A.zero_apply, S.symmetric s hs]
  rw [Form.initial, a.launch_a, a.launch_z, map_add, hb, add_zero, sub_eq_zero]
  exact pd_comm ..

lemma continuity : flow a.sys.u a.sys.v a.m + (dz a.sys.u + da a.sys.v) * a.m = 0 := by
  have h : dz a.sys.u + da a.sys.v = ∑ i, pd (axis i) (a.speed i) := by
    rw [Fin.sum_univ_three, a.no_drift, map_zero, add_zero]
    rfl
  rw [h]
  ext s hs
  rw [A.add_apply, a.flow_rate _ hs,
      pd_apply_of_eq (g := a.f.m) _ (fun _ h => a.m_apply h) hs, A.mul_apply,
      A.sum_apply, a.m_apply hs, A.zero_apply]
  simp_rw [a.has_speed.pd_apply _ hs]
  exact a.ok.continuity s hs

lemma finite_speed (j) : FiniteSpeed (a.speed j) := by
  refine ⟨Real.exp S.C, fun s hs => ?_⟩
  rw [a.has_speed s hs]
  exact ((a.ok.jet s hs).fst.apply j).norm

private lemma jac (i j) (hs : s ∈ c.dom) :
    jacobianWithin univ (fun x => a.f.place S.graph (s.1, x)) s.2 j i =
      pd (axis i) (a.sys.P j) s := by
  change dirDerivWithin univ (asymptoticUnitVec i) (fun x => a.f.place S.graph (s.1, x)) s.2 j = _
  rw [a.has_P.pd_apply _ hs]
  exact congrFun (HasRegularDerivAlongAt.after (a.f.place S.graph) ((HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id)
    ⟨_, c.isOpen, hs, a.place_reg⟩).eqn j

open Matrix in
private lemma det_gram (M : Matrix (Fin 3) (Fin 3) 𝓡) (hm : M.det ≠ 0) :
    let g := fun i j => ∑ a, M a i * M a j
    g 0 0 * g 1 1 - g 1 0 * g 0 1 ≠ 0 := by
  intro g
  let N := M.transpose
  change N 0 ⬝ᵥ N 0 * N 1 ⬝ᵥ N 1 - N 1 ⬝ᵥ N 0 * N 0 ⬝ᵥ N 1 ≠ 0
  rw [mul_comm (N 1 ⬝ᵥ N 0), ← cross_dot_cross]
  refine (asymptoticVector_dot_self_pos ?_).ne'
  intro e
  have eq : ![N 0, N 1, N 2] = N := by
    ext i
    fin_cases i <;> rfl
  have h : N.det ≠ 0 := (det_transpose M).trans_ne hm
  apply h
  rw [← eq, ← triple_product_eq_det, ← triple_product_permutation, e, dotProduct_zero]

lemma gram_unit : IsUnit a.sys.gram := by
  refine A.isUnit _ (fun s hs => ?_)
  have hn := det_gram _ ((a.ok.surface s hs).det.trans_ne
    (neg_ne_zero.mpr (a.ok.positive s hs).ne'))
  simpa only [a.jac _ _ hs, System.gram, System.g, A.add_apply, A.sub_apply,
    A.mul_apply, A.sum_apply] using hn

lemma current : Current a.sys.u a.sys.v a.m :=
  ⟨a.finite_speed 0, a.finite_speed 1,
    A.isUnit _ fun s hs => by rw [a.m_apply hs]; exact (a.ok.positive s hs).ne',
    a.continuity⟩

lemma forceZ : a.sys.form.forceZ a.sys.v = a.load (axis 0) :=
  a.sys.forceZ.trans (a.motion 0)

lemma forceA : a.sys.form.forceA a.sys.u = a.load (axis 1) :=
  a.sys.forceA.trans (a.motion 1)

lemma along (j) : Along (fun p => S.graph.point p j) a.H :=
  ⟨_, a.ok.graph.region, a.ok.graph.point.apply j, fun _ hs => a.in_region hs⟩

lemma along_factor : Along S.graph.rate a.H :=
  ⟨_, a.ok.graph.region, a.ok.graph.rate, fun _ hs => a.in_region hs⟩

lemma P_apply (j) (hs : s ∈ c.dom) : a.sys.P j s = S.graph.point (s, a.H s) j := by
  rw [a.H_apply hs]
  exact a.has_P s hs j

end Face

/-! ## Upgrading -/

variable {S : Setup c}

/-- Traces from the vertical integration in the construction
(first part of `MatchOn`, without launch momentum). -/
structure Traces (x y : Film) (c : Collar) : Prop where
  height : ∀ s ∈ c.dom, s.2 2 = c.center → x.height s = y.height s
  pressure : ∀ s ∈ c.dom, s.2 2 = c.center → x.pressure s = y.pressure s
  init : ∀ s ∈ c.dom, s.2 2 = c.center → x.init s = y.init s
  mass : ∀ s ∈ c.dom, s.1.1 = c.w.start → x.m s = y.m s

/-- Data agree to order `k`. -/
structure Agree (a b : Face S) (k : ℕ) : Prop where
  height : cut k a.H = cut k b.H
  pos (j) : cut k (a.sys.P j) = cut k (b.sys.P j)
  pressure : cut k a.sys.p = cut k b.sys.p
  init : cut k a.init = cut k b.init
  axial : cut k a.sys.u = cut k b.sys.u
  angular : cut k a.sys.v = cut k b.sys.v
  mass : cut k a.m = cut k b.m

/-- Also allow a force, provided it is higher order in a filtered sense. -/
structure Higher (a b : Face S) : Prop where
  null (j) : cut 1 (b.forceField j) = 0
  step {k} (h : Agree a b k) (j) :
    cut (k + 1) (a.forceField j) = cut (k + 1) (b.forceField j)

variable {x y : Face S} {k : ℕ}

lemma Higher.curl (h : Higher x y) : cut 1 y.sys.form.curl = 0 := by
  have h0 (d) : cut 1 (y.load d) = 0 := by
    simp only [Face.load, map_sum, map_mul, h.null, zero_mul, Finset.sum_const_zero]
  exact y.sys.form.curl_zero y.current (by rw [y.boot_curl, map_zero])
    (by rw [y.forceZ, h0]) (by rw [y.forceA, h0])

namespace Agree

lemma velocity (h : Agree x y k) (j) : cut k (x.sys.V j) = cut k (y.sys.V j) :=
  cut_flow h.axial h.angular (h.pos j)

lemma height_next (h : Agree x y k) (tr : Traces x.f y.f c) :
    cut (k + 1) x.H = cut (k + 1) y.H := by
  have hr := cut_curve x.along_factor y.along_factor
    (fun _ => x.factor_apply) (fun _ => y.factor_apply) h.height
  refine cut_vertical ?_ (by rw [x.dqH, y.dqH, map_mul, map_mul, hr, h.mass])
  intro s hs hq
  rw [x.H_apply hs, y.H_apply hs, tr.height s hs hq]

lemma pos_next (h : Agree x y k) (tr : Traces x.f y.f c) (j) :
    cut (k + 1) (x.sys.P j) = cut (k + 1) (y.sys.P j) :=
  cut_curve (x.along j) (y.along j)
    (fun _ => x.P_apply j) (fun _ => y.P_apply j) (h.height_next tr)

lemma normal (h : Agree x y k) (tr : Traces x.f y.f c) (j) :
    cut k (pd (axis 2) (x.sys.P j)) = cut k (pd (axis 2) (y.sys.P j)) :=
  cut_dq (h.pos_next tr j)

lemma load_next (h : Agree x y k) (tr : Traces x.f y.f c) (hi : Higher x y)
    (d) (hl : d.1.2 = 0) (hq : d.2 2 = 0) :
    cut (k + 1) (x.load d) = cut (k + 1) (y.load d) := by
  rw [Face.load, Face.load, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul, map_mul, hi.step h j, cut_horizontal (h.pos_next tr j) hl hq]

lemma init_next (h : Agree x y k) (tr : Traces x.f y.f c) :
    cut (k + 1) x.init = cut (k + 1) y.init := by
  apply cut_vertical
  · intro s hs hq
    rw [x.init_apply hs, y.init_apply hs, tr.init s hs hq]
  · have hd : cut k (x.sys.K (axis 2)) = cut k (y.sys.K (axis 2)) := by
      simp only [System.K, map_sum, map_mul, h.velocity, h.normal tr]
    rw [x.launch_q, y.launch_q, map_mul, map_mul, cut_boot hd]

lemma pressure_next (h : Agree x y k) (tr : Traces x.f y.f c) (hi : Higher x y) :
    cut (k + 1) x.sys.p = cut (k + 1) y.sys.p := by
  apply cut_vertical
  · intro s hs hq
    rw [x.p_apply hs, y.p_apply hs, tr.pressure s hs hq]
  · have he (a : Face S) : dq a.sys.p = a.load (axis 2) - a.sys.accel (axis 2) :=
      eq_sub_of_add_eq' (a.motion 2)
    have hl (j) := (cut_succ.mp (hi.step h j)).1
    have ha (j) := cut_flow h.axial h.angular (h.velocity j)
    simp only [he, Face.load, System.accel, map_sub, map_sum, map_mul, hl, ha, h.normal tr]

end Agree

/-- Seam induction: vertical upgrade, horizontal upgrade, then mass. -/
lemma agree (tr : Traces x.f y.f c) (hi : Higher x y) (k) : Agree x y k := by
  induction k with
  | zero => constructor <;> intros <;> exact cut_trivial _ _
  | succ k h =>
    have pos := h.pos_next tr
    have press := h.pressure_next tr hi
    have init := h.init_next tr
    obtain ⟨u, v⟩ := x.sys.velocity y.sys pos y.gram_unit
      (x.sys.form.agree y.sys.form x.current
        (by rw [x.launch_z, y.launch_z, map_add, map_add, cut_dz init])
        (by rw [x.launch_a, y.launch_a, cut_da init])
        (by rw [x.forceZ, y.forceZ]; exact h.load_next tr hi _ rfl (by simp [axis, asymptoticUnitVec]))
        (by rw [x.forceA, y.forceA]; exact h.load_next tr hi _ rfl (by simp [axis, asymptoticUnitVec]))
        (cut_gain h.axial hi.curl) (cut_gain h.angular hi.curl)
        (System.ave_speed x.current.speed_z y.current.speed_z)
        (System.ave_speed x.current.speed_a y.current.speed_a)
        (x.sys.at_average y.sys pos press))
    have start : boot x.m = boot y.m := by
      ext s hs
      have h0 := c.w.initial_mem hs
      rw [boot_apply _ hs, boot_apply _ hs, x.m_apply h0, y.m_apply h0, tr.mass _ h0 rfl]
    exact ⟨h.height_next tr, pos, press, init, u, v,
      x.current.density (congrArg _ start)
        (by rw [x.current.continuity]; exact congrArg _ y.current.continuity.symm)
        (by rw [u]) (by rw [v])⟩

/-! ## Overlap -/

lemma point_eq {C : ℝ} {f g : Spot → 𝓡}
    {rf : RegularOn f c.dom} {rg : RegularOn g c.dom}
    {s} (hs : s ∈ c.dom)
    (hq : ‖s.2 2 - c.center‖ ≤ Real.exp (-1 - C))
    (h : ∀ k, cut k (A.lift rf) = cut k (A.lift rg))
    (hf : ∀ t ∈ c.dom, JetBound (seamBox c.w.rad C) f t (Real.exp C))
    (hg : ∀ t ∈ c.dom, JetBound (seamBox c.w.rad C) g t (Real.exp C)) :
    f s = g s := by
  rw [← sub_eq_zero, ← A.lift_apply rf hs, ← A.lift_apply rg hs, ← A.sub_apply]
  refine vanish (M := max (Real.exp C) (Real.exp C)) (fun k => cut_eq.mp (h k)) ?_ hs hq
  exact fun t ht => ((hf t ht).sub (hg t ht)).congr
    (Eventually.mono (c.isOpen.mem_nhds ht) (fun _ ht => by
      rw [A.sub_apply, A.lift_apply _ ht, A.lift_apply _ ht]))

lemma overlap (tr : Traces x.f y.f c) (hi : Higher x y)
    {s} (hs : s ∈ c.dom)
    (hq : ‖s.2 2 - c.center‖ ≤ Real.exp (-1 - S.C)) :
    x.f s = y.f s := by
  have h := agree tr hi
  have speed (j) (k) : cut k (x.speed j) = cut k (y.speed j) := by
    fin_cases j
    · exact (h k).axial
    · exact (h k).angular
    · exact congrArg _ (x.no_drift.trans y.no_drift.symm)
  refine Prod.ext (funext fun j => ?_)
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · exact point_eq hs hq (speed j)
      (fun t ht => (x.ok.jet t ht).fst.apply j)
      (fun t ht => (y.ok.jet t ht).fst.apply j)
  · exact point_eq hs hq (fun k => (h k).mass)
      (fun t ht => (x.ok.jet t ht).snd.fst.fst) (fun t ht => (y.ok.jet t ht).snd.fst.fst)
  · exact point_eq hs hq (fun k => (h k).height)
      (fun t ht => (x.ok.jet t ht).snd.fst.snd) (fun t ht => (y.ok.jet t ht).snd.fst.snd)
  · exact point_eq hs hq (fun k => (h k).pressure)
      (fun t ht => (x.ok.jet t ht).snd.snd.fst) (fun t ht => (y.ok.jet t ht).snd.snd.fst)
  · exact point_eq hs hq (fun k => (h k).init)
      (fun t ht => (x.ok.jet t ht).snd.snd.snd) (fun t ht => (y.ok.jet t ht).snd.snd.snd)

lemma higher_zero (hx : ∀ s ∈ c.dom, x.force s = 0) (hy : ∀ s ∈ c.dom, y.force s = 0) :
    Higher x y := by
  have h {z : Face S} (hz : ∀ s ∈ c.dom, z.force s = 0) (j) : z.forceField j = 0 :=
    A.ext fun s hs => by rw [z.has_force s hs, hz s hs, A.zero_apply]; rfl
  exact ⟨fun j => by rw [h hy, map_zero], fun _ j => by rw [h hx, h hy]⟩

end HarmonicTransfer.InteriorSeam.Seam

end

end OAI.MathematicalPhysics.NavierStokes
