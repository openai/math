module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Switch
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Integral
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound

/-!
# Threshold criterion, conclusion

Complete the proof of EI by Lorentz certificates. On usable chains
strict and with finite energy system, the benchmark inequality gives a
weak certificate for uncharged degrees. This uses the energy gap
`direction_between`: a directional bound implies an endpoint bound
with additional between-layer quadratic gain.

Then the switch lemma proves the strong certificates; applying
persistence, this gives strong certificates with any charges.
Finally specialize to the ray `(t,1,0)` near zero. Passing to the
boundary also in test data (to undo perturbations throughout),
we get all wide comparisons and are done.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Cone

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
variable {d : Deg L (Form v)} {e : Euler v}
variable {J : Type*} [Fintype J]

structure Usable (d : Deg L (Form v)) (c : FChain L) : Prop where
  strict : c.Strict
  reg : d.ChainReg c
  system : (d.grade c).ESystem

namespace StrictBench
variable {X : Form v}
variable (w : d.StrictBench e) (h : d.ESystem)
include w h

theorem usable {c : FChain L} (hc : d.ChainReg c) (hst : c.Strict)
    (hX : X.PD) (hs : ((d.grade c).test X).Small) : d.Usable c := by
  refine ⟨hst,hc,⟨(h.eBase_grade hc).eGrowth_of_perturbed hX hs e ?_,
    h.closed_grade hc⟩⟩
  intro p t ht Y hY
  obtain ⟨q,hq⟩ := Form.exists_sq_probe_zero v
  exact le_trans (add_le_add_right (EReal.coe_le_coe
    (le_add_of_nonneg_right (mul_nonneg (p.k_nonneg q) (mixedSq_nonneg _ _ _)))) _)
    (w hc hst p q ht (hq.trans_le hY.nonneg))

theorem windows_test (hX : X.PD) :
    (d.test X).Windows d.Usable where
  toEGood := h.testPD hX
  reg hc := hc.reg.test X
  good hc := by rw [← grade_test]; exact hc.system.testPD hX
  of_energy hc hst hs := w.usable h ((chainReg_test ..).mp hc) hst hX
    (by rw [grade_test]; exact hs)

end StrictBench

theorem Windows.charges {D : Deg L ℝ} {U : FChain L → Prop} (w : D.Windows U)
    (f : J → F L) {a : J → ℝ} (ha : 0 ≤ a) :
    (D.charges f a).Windows U where
  toEGood := w.toEGood.charges f ha
  reg hc := (chainReg_charges ..).mpr (w.reg hc)
  good hc := by rw [charges_grade]; exact (w.good hc).charges _ ha
  of_energy hc hst hs := by
    rw [chainReg_charges] at hc
    rw [charges_grade, (w.eBase_grade hc).small_charges_iff _ ha] at hs
    exact w.of_energy hc hst hs

/-- Fixed probe and test data for all trials. -/
structure Panel (v : Dims B) where
  p : Probe v
  q : Probe v
  ε : ℝ
  Y : Form v
  pos : 0 < ε
  extra : q.sq ≤ Y
  pd : Y.PD

namespace Panel

variable (P : Panel v)

def X := P.p.sq + P.ε • 1
def Z := P.p.xy P.q
def k := P.p.k P.q

theorem hk : P.k ∈ Set.Icc 0 1 := ⟨P.p.k_nonneg _, P.p.k_le_one _⟩

theorem hX : P.X.PD := (Form.pd_one.smul P.pos).add' P.p.sq_nonneg

def testVec (u : Vec) := u.a • P.Y + u.b • P.X + (-(2*P.k*u.z)) • P.Z

theorem pd_testVec {u : Vec} (hv : Inner u) : (P.testVec u).PD := by
  have eq : P.testVec u =
      u.b • P.ε • (1 : Form _) + u.a • (P.Y-P.q.sq) +
        (u.a • P.q.sq + u.b • P.p.sq - (2*P.k*u.z) • P.Z) := by
    unfold testVec X
    module
  rw [eq]
  exact (((Form.pd_one.smul P.pos).smul hv.right).add
    (smul_nonneg hv.left.le (sub_nonneg.mpr P.extra))).add
      (Probe.mix_nonneg _ _ hv.left.le hv.right.le hv.det.le
        ((abs_of_nonneg P.hk.1).trans_le P.hk.2))

variable (g : J → Vec)

def left : Side v J := (P.X, fun i => (g i).a)

def right : Side v J := (P.Y, fun i => (g i).b)

def mixed : Side v J := (P.Z, fun i => (g i).z)

def query (u : Vec) : Side v J := (P.testVec u, fun i => dot P.k u (g i))

omit [Fintype J] in
theorem query_eq (u : Vec) :
    P.query g u =
      u.a • P.right g + u.b • P.left g + (-(2*P.k*u.z)) • P.mixed g := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [query, dot, left, right, mixed, sub_eq_add_neg]

omit [Fintype J] in
theorem query_ray (t : ℝ) :
    P.query g (ray t) = P.left g + t • P.right g := by
  simp [query_eq, ray, add_comm]

variable (d) (f : J → F L)

def field (u : Vec) := d.side f (P.query g u)

def cells (c : FChain L) (i : c.ι) : Vec :=
  ⟨(d.side f (P.left g)).means c i, (d.side f (P.right g)).means c i,
    (d.side f (P.mixed g)).means c i⟩

/-- Lorentz certificate for the charged trial. -/
def HasCert (e : Euler v) : Prop :=
  Certificate P.k d.Usable (P.field d g f)
    (d.adjust e f (P.left g) (P.right g) (P.mixed g) P.k)

variable {d g} (w : d.StrictBench e) (h : d.ESystem)

include w h in
theorem setup (hg : ∀ j, Inner (g j)) :
    Setup P.k d.Usable (P.field d g f) (P.cells d g f) where
  hk := P.hk
  means c y i := by
    rw [field, query_eq]
    simp only [side_add, side_smul, means_def, deg_add, deg_smul, cells, dot, smul_eq_mul]
    ring
  win _ hu := (w.windows_test h (P.pd_testVec hu)).charges f
    (fun i => (hu.dot_pos P.hk (hg i)).le)

include w in
theorem scaled_ineq {c : FChain L} (hc : d.Usable c) {t : ℝ} (ht : 0 < t) :
    ((d.grade c).test P.X).energy +
      ((t * (e P.X P.Y + P.k * d.mixedSq P.Z c) : ℝ) : EReal) ≤
        ((d.grade c).test (P.X + t • P.Y)).energy := by
  have le : (√t • P.q).sq ≤ t • P.Y := by
    rw [Probe.sq_smul, Real.sq_sqrt ht.le]
    exact smul_le_smul_of_nonneg_left P.extra ht.le
  have eq : d.mixedSq (√t • P.Z) c = t * d.mixedSq P.Z c := by
    simp only [mixedSq, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_pow, Real.sq_sqrt ht.le, Finset.mul_sum, mul_left_comm t]
  have a := w hc.reg hc.strict P.p _ P.pos le
  unfold Z at eq
  dsimp only at a
  rw [Probe.xy_smul, Probe.k_smul, map_smul, smul_eq_mul, eq,
    mul_left_comm _ t, ← mul_add] at a
  exact a

section Empty
variable (g) [IsEmpty J]

theorem quad_empty (d : Deg L (Form v)) (c : FChain L) :
    quadratic P.k c (P.cells d g f c) =
      ((d.test (P.X+P.Y)).betweenV c - (d.test P.X).betweenV c -
        (d.test P.Y).betweenV c) / 2 - P.k * d.mixedSq P.Z c := by
  rw [quadratic, mixedSq, betweenV, betweenV, betweenV, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dot, cells, side_empty, left, right, mixed, test_means, map_add,
    LinearMap.add_apply]
  ring

include w h in
theorem cert_empty : P.HasCert d g f e := by
  have setup := P.setup f w h (g := g) (by simp)
  refine Weak.cert ?_ setup (inner_ray zero_lt_one)
  refine ⟨1,one_pos, fun c hc => ?_⟩
  have dir : ∀ t : ℝ, 0 < t →
      ((d.test P.X).grade c).s + t * (e P.X P.Y + P.k * d.mixedSq P.Z c) ≤
        ((d.test P.X).grade c + t • (d.test P.Y).grade c).s := by
    intro t ht
    rw [← grade_test, ← grade_test, ← test_smul, ← test_add,
      ← EReal.coe_le_coe_iff, EReal.coe_add,
      (hc.system.toEGrowth.test P.hX.nonneg).coe_s,
      (hc.system.toEGrowth.test
        (add_nonneg P.hX.nonneg (smul_nonneg ht.le P.pd.nonneg))).coe_s]
    exact P.scaled_ineq w hc ht
  have wx := w.windows_test h P.hX
  have le := wx.direction_between (w.windows_test h P.pd)
    (w.windows_test h (P.hX.add P.pd.nonneg)) hc
    (by rw [← grade_test, ← grade_test, ← grade_test, test_add]) dir
  have nonneg := wx.spreadEnergy_nonneg (wx.reg hc) (wx.good hc).toEFin
  have ray : P.field d g f (Cone.ray 1) = d.test (P.X+P.Y) := by
    rw [field, side_empty, query_ray, one_smul]
    rfl
  have pay : d.adjust e f (P.left g) (P.right g) (P.mixed g) P.k = e P.X P.Y := by
    simp [adjust, cross_empty, left, right]
  rw [quad_empty, ray, pay, spreadEnergy, one_mul]
  unfold spreadEnergy at nonneg
  linarith only [le, nonneg]

end Empty

variable {f}

include w h in
theorem cert_step (hg : ∀ j, Inner (g j)) (cert : P.HasCert d g f e)
    {u : Vec} (hu : Inner u) {x} (hx : d.FinReg x) :
    P.HasCert d (prepend u g) (prepend x f) e := by
  have hg' (j) : Inner (prepend u g j) := by
    cases j with
    | none => exact hu
    | some j => exact hg j
  refine Certificate.charge cert (P.setup _ w h hg') hu
    ((P.setup _ w h hg).win _ hu) hx ?_ ?_
  · intro y
    have eq : P.query (prepend u g) y = (P.query g y).cons (dot P.k y u) :=
      Prod.ext rfl (funext fun j => by cases j <;> rfl)
    rw [field, eq, side_cons, field]
  · have a : P.left (prepend u g) = (P.left g).cons u.a :=
      Prod.ext rfl (funext fun j => by cases j <;> rfl)
    have b : P.right (prepend u g) = (P.right g).cons u.b :=
      Prod.ext rfl (funext fun j => by cases j <;> rfl)
    have z : P.mixed (prepend u g) = (P.mixed g).cons u.z :=
      Prod.ext rfl (funext fun j => by cases j <;> rfl)
    rw [a,b,z,adjust,adjust,cross_cons, cross_cons, field, query_eq,
      (h.adm hx).fd_side_add, (h.adm hx).fd_side_add, fd_side_smul,
      fd_side_smul, fd_side_smul, dot]
    · ring
    · exact h.adm hx
    · exact h.adm hx

theorem hasCert_reindex {I : Type*} [Fintype I] (r : I ≃ J) :
    P.HasCert d (g ∘ r) (f ∘ r) e ↔ P.HasCert d g f e := by
  have eq : P.field d (g ∘ r) (f ∘ r) = P.field d g f :=
    funext fun u => d.side_reindex f (P.query g u) r
  have adj : d.adjust e (f ∘ r) (P.left (g ∘ r)) (P.right (g ∘ r))
      (P.mixed (g ∘ r)) P.k = d.adjust e f (P.left g) (P.right g) (P.mixed g) P.k :=
    d.adjust_reindex e f (P.left g) (P.right g) (P.mixed g) P.k r
  rw [HasCert, eq, adj, HasCert]

include w h

theorem cert (hg : ∀ j, Inner (g j)) (hf : ∀ j, d.FinReg (f j)) :
    P.HasCert d g f e := by
  refine Fintype.induction_empty_option
    (P := fun J => ∀ {g : J → Vec} {f : J → F L},
      (∀ j, Inner (g j)) → (∀ j, d.FinReg (f j)) → P.HasCert d g f e)
    ?_ ?_ ?_ J hg hf
  · intro I J _ r ih g f hg hf
    let := Fintype.ofEquiv J r.symm
    exact (P.hasCert_reindex r).mp (ih (fun i => hg (r i)) (fun i => hf (r i)))
  · intro g f _ _
    exact P.cert_empty g f w h
  · intro I _ ih g f hg hf
    have prev := ih (g := g ∘ some) (f := f ∘ some)
      (fun i => hg _) (fun i => hf _)
    simpa only [prepend_eta] using
      P.cert_step w h (g := g ∘ some) (fun i => hg _) prev (hg none) (hf none)

open Filter
open scoped Topology

theorem comparison (hg : ∀ j, Inner (g j)) (hf : ∀ j, d.FinReg (f j)) :
    d.Comparison e f (P.left g) (P.right g) (P.mixed g) P.k := by
  have cert := P.cert w h hg hf
  have setup := P.setup f w h hg
  have ha : 0 ≤ P.left g := ⟨P.hX.nonneg,fun i => (hg i).left.le⟩
  have hb : 0 ≤ P.right g := ⟨P.pd.nonneg,fun i => (hg i).right.le⟩
  let R := d.adjust e f (P.left g) (P.right g) (P.mixed g) P.k
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' : Tendsto (fun t : ℝ => P.left g + t • P.right g) (𝓝[>] 0) (𝓝 (P.left g)) := by
    simpa using (ht.smul_const (P.right g)).const_add (P.left g)
  have up : ∀ᶠ t : ℝ in 𝓝[>] 0, P.left g ≤ P.left g + t • P.right g := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact le_add_of_nonneg_right (smul_nonneg ht.le hb)
  have lim := (h.tendsto_s_side_above f ha up ht').add
    ((ht.const_sub 1).mul_const R)
  rw [sub_zero, one_mul] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (ge_mem_nhds zero_lt_one)] with t ht ht1
  simpa only [field, query_ray, one_smul] using Certificate.ray_bound cert setup ht ht1

end Panel

open Filter
open scoped Topology

theorem StrictBench.wide (w : d.StrictBench e) (h : d.ESystem)
    {f : J → F L} (hf : ∀ j, d.FinReg (f j)) (p : Probe v) :
    d.Wide e f p := by
  intro q a b z coef Y hq
  have hy := q.sq_nonneg.trans hq
  let raise (s : Side v J) (t : ℝ) : Side v J :=
    (s.1 + t • 1, fun j => s.2 j + t)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lim s : Tendsto (raise s) (𝓝[>] 0) (𝓝 s) := by
    refine Tendsto.prodMk_nhds (x := s.1) (y := s.2) ?_ (tendsto_pi_nhds.mpr fun j => ?_)
    · simpa using (ht.smul_const (1 : Form v)).const_add s.1
    · simpa using ht.const_add (s.2 j)
  have ha : (0 : Side v J) ≤ (p.sq, a) := ⟨p.sq_nonneg,coef.left⟩
  refine Comparison.limit h.toEGrowth ha ⟨hy,coef.right⟩ (lim _) (lim _) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have pd := Form.pd_one (v := v) |>.smul ht
  have up s : s ≤ raise s t := ⟨le_add_of_nonneg_right pd.nonneg,
    fun _ => le_add_of_nonneg_right ht.le⟩
  let P : Panel v := ⟨p,q,t,Y+t • 1,ht,
    hq.trans (le_add_of_nonneg_right pd.nonneg), pd.add' hy⟩
  let g (j : J) : Vec := ⟨a j + t, b j + t, z j⟩
  have hg (j : J) : Inner (g j) :=
    ⟨add_pos_of_nonneg_of_pos (coef.left j) ht, add_pos_of_nonneg_of_pos (coef.right j) ht,
      (coef.sq j).trans_lt
        (mul_lt_mul_of_nonneg_of_pos (lt_add_of_pos_right _ ht)
          (le_add_of_nonneg_right ht.le) (coef.left j)
          (add_pos_of_nonneg_of_pos (coef.right j) ht))⟩
  refine ⟨ha.trans (up _), add_le_add (up _) (up _), ?_⟩
  have l : P.left g = raise (p.sq,a) t := rfl
  have r : P.right g = raise (Y,b) t := rfl
  have m : P.mixed g = (p.xy q,z) := rfl
  have k : P.k = p.k q := rfl
  rw [← l, ← r, ← m, ← k]
  exact P.comparison w h hg hf

theorem StrictBench.eiGood (w : d.StrictBench e) (h : d.ESystem) (he : e.IsSymm) :
    d.EIGood e where
  toEI := h.ei_of_forward he (fun hf => Wide.forward_mixed (w.wide h hf))
  closed := h.closed

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.Energy

universe u

theorem advancedEI : AdvancedEI.{u} where
  threshold h he ht := Deg.StrictBench.eiGood (ht.strictBench h) h he
  indicator h he hi := { toEI := hi.ei h.toEGrowth he, closed := h.closed }
  integral h he hi ht := { toEI := ht.ei h.toEGrowth he hi, closed := h.closed }

end OAI.NumberTheory.BSD.RADCOM.Energy
