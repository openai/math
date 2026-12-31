module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Keys
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Dye
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI

/-!
# Steering wave and Lorenz jets at the ray

[V H4]. Theorems `Null.solve`, `Null.neutral`. Charts and symbols are
abstracted in `Null`. We work with smooth backgrounds. No frame slots
equation needed yet.

* Principal jets
* Field operator calculus
* Vertical symbol and lift
* Aligned wave
* Solving
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-!
## Principal jet of an operator

A few helpers here encode reading the first nonzero jet of a field.
They give a short proof of `WaveTop`, the top-degree contribution
when taking angular jets of a wave about an aligned null axis.
-/

open scoped ContDiff
open Filter Topology

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Read one jet of lowest potentially nonzero degree. -/
structure Lead (o : X 3) (k : Key) (t : ℝ) (f : X 4 → E) (y : E) : Prop where
  van : Vanish o k.deg f
  at_k : jet o k f t = y

variable {o : X 3} {k : Key} {t : ℝ} {f g : X 4 → E} {y z : E}

lemma Vanish.lead {n : ℕ} (hf : Vanish o n f) (hk : k.deg < n) :
    Lead o k t f 0 := ⟨hf.mono hk.le, hf.eq_zero hk _⟩

namespace Lead

lemma congr (hf : Lead o k t f y) (e : ∀ t, f =ᶠ[𝓝 (X.cons t o)] g) :
    Lead o k t g y :=
  ⟨⟨hf.van.along.of_eq e, fun i hi => by rw [← jet_of_eq i e, hf.van.jet_zero i hi]⟩,
   by rw [← jet_of_eq k e, hf.at_k]⟩

lemma zero : Lead o k t (fun _ => 0) (0 : E) := .mk .zero (congrFun (jet_zero k) t)

lemma add (hf : Lead o k t f y) (hg : Lead o k t g z) :
    Lead o k t (fun x => f x + g x) (y+z) := by
  refine ⟨hf.van.add hg.van, (congrFun (jet_add hf.van.along hg.van.along k) t).trans ?_⟩
  rw [Pi.add_apply, hf.at_k, hg.at_k]

lemma sub (hf : Lead o k t f y) (hg : Lead o k t g z) :
    Lead o k t (fun x => f x - g x) (y-z) := by
  refine ⟨hf.van.sub hg.van, (congrFun (jet_sub hf.van.along hg.van.along k) t).trans ?_⟩
  rw [Pi.sub_apply, hf.at_k, hg.at_k]

lemma app (hf : Lead o k t f y) {A : X 4 → E →L[ℝ] F} (hA : Along o A) :
    Lead o k t (fun x => A x (f x)) (A (X.cons t o) y) :=
  ⟨hf.van.app hA, by rw [hf.van.jet_app hA k le_rfl, hf.at_k]⟩

lemma clm (hf : Lead o k t f y) (A : E →L[ℝ] F) :
    Lead o k t (fun x => A (f x)) (A y) := hf.app (.const A)

lemma smul (hf : Lead o k t f y) {a : X 4 → ℝ} (ha : Along o a) :
    Lead o k t (fun x => a x • f x) (a (X.cons t o) • y) :=
  hf.app (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))

variable {ι : Type} [Fintype ι]

lemma apply {f : X 4 → ι → E} {y} (hf : Lead o k t f y) (i : ι) :
    Lead o k t (fun x => f x i) (y i) :=
  hf.clm (ContinuousLinearMap.proj i)

lemma pi {f : X 4 → ι → E} {y : ι → E}
    (hf : ∀ i, Lead o k t (fun x => f x i) (y i)) : Lead o k t f y := by
  have ha : Along o f := fun t => contDiffAt_pi.mpr fun i => (hf i).van.along t
  have e (j) (i : ι) := jet_clm ha (ContinuousLinearMap.proj i) j
  refine ⟨⟨ha, fun j hj => ?_⟩, funext fun i => ((congrFun (e k i) t).symm.trans (hf i).at_k)⟩
  funext s i
  exact (congrFun (e j i) s).symm.trans (congrFun ((hf i).van.jet_zero j hj) s)

lemma sum {f : ι → X 4 → E} {y : ι → E}
    (hf : ∀ i, Lead o k t (f i) (y i)) : Lead o k t (fun x => ∑ i, f i x) (∑ i, y i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_hom_rel zero fun i _ _ => add (hf i)

lemma sum_zero {f : ι → X 4 → E}
    (hf : ∀ i, Lead o k t (f i) 0) : Lead o k t (fun x => ∑ i, f i x) 0 := by
  simpa using sum hf

end Lead

lemma Along.apply {ι : Type} [Fintype ι] {f : X 4 → ι → E} (hf : Along o f) (i : ι) :
    Along o (fun x => f x i) := hf.clm (ContinuousLinearMap.proj i)

lemma Along.fst {f : X 4 → E × F} (hf : Along o f) : Along o (fun x => (f x).1) :=
  hf.clm (ContinuousLinearMap.fst ℝ E F)

lemma Along.snd {f : X 4 → E × F} (hf : Along o f) : Along o (fun x => (f x).2) :=
  hf.clm (ContinuousLinearMap.snd ℝ E F)

lemma Lead.smul_zero (hf : Lead o k t f 0) {a : X 4 → ℝ} (ha : Along o a) :
    Lead o k t (fun x => a x • f x) 0 := by simpa using hf.smul ha

section

variable {ι : Type} [Fintype ι] {u : X 4 → ι → E} {A : Wave.LinearEq ι}

lemma lead_lower (hA : Along o A) (hu : Vanish o (k.deg+2) u) :
    Lead o k t (fun x => (A x).lower (Wave.jet u (pd 0 u) x)) 0 := by
  have hj (j) : Lead o k t (fun x => Wave.jet u (pd 0 u) x j) 0 := by
    cases j with
    | none => exact hu.lead (by omega)
    | some j =>
      cases j using Fin.cases with
      | zero => exact (hu.pd 0).lead (by omega)
      | succ j => exact (hu.pd j.succ).lead (by omega)
  refine Lead.pi (fun i => .sum_zero fun j => .sum_zero fun r => ?_)
  exact ((hj j).apply r).smul_zero (((hA.snd.apply j).apply i).apply r)

/-- Leading jet identity for an aligned wave about a null axis. -/
theorem wave_top (hA : Along o A)
    (hr : ∀ t i, (A (X.cons t o)).1.c 0 i = 0)
    (hc : ∀ t i, (A (X.cons t o)).1.c i 0 = 0) :
    WaveTop (E := ι → E) o (fun u x => pds [0, 0] u x - (A x).acc u x)
      (fun t => -(A (X.cons t o)).1.c 1 1)
      (fun t => -(A (X.cons t o)).1.c 2 2) := by
  intro k u hu hab t
  -- Leading parts: spatial Hessian, mixed derivatives, lower order (and pure time)
  have hess : Lead o k t
      (fun x => ∑ i : Fin 3, ∑ j : Fin 3, (A x).1.c i j • pds [i.succ, j.succ] u x)
      (∑ i : Fin 3, ∑ j : Fin 3, (A (X.cons t o)).1.c i j • jet o ((k.up i.succ).up j.succ) u t) := by
    refine Lead.sum (fun i => Lead.sum (fun j => ?_))
    refine Lead.smul ⟨(hu.pd j.succ).pd i.succ, ?_⟩ (((hA.fst.fst).apply i).apply j)
    rw [jet_up hu.along _ j.succ_ne_zero, jet_up (hu.along.pd _) _ i.succ_ne_zero]
  have hd : Lead o k t
      (fun x => ∑ i : Fin 3, (2 * (A x).1.d i) • pd i.succ (pd 0 u) x) 0 := by
    refine Lead.sum_zero fun i => .smul_zero ((hu.pd_time.pd _).lead (by omega)) ?_
    exact fun t => contDiffAt_const.mul ((hA.fst.snd.apply i) t)
  have hl := lead_lower (t := t) hA hu
  have huv : Lead o k t (pds [0, 0] u) 0 := hu.pd_time.pd_time.lead (by omega)
  refine (huv.sub ((hess.add hd).add hl)).at_k.trans ?_
  simp only [add_zero, Fin.sum_univ_three, hr, hc, zero_smul, zero_add]
  have ea (k : Key) : k.up (Fin.succ 1) = k.A := rfl
  have eb (k : Key) : k.up (Fin.succ 2) = k.B := rfl
  simp only [ea, eb, show k.B.A = k.A.B by rfl, hab, Pi.zero_apply, smul_zero, add_zero, zero_add,
    zero_sub, neg_add, neg_smul]

end

lemma Lead.change (hf : Lead o k t f y) (hz : y = z) : Lead o k t f z := hz ▸ hf

/-- Leading jet of a lab derivative, if neighboring angular jets vanish. -/
lemma lead_lab_pd {φ ψ : X 4 → X 4}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (inv : Function.LeftInverse ψ φ)
    (hf : Vanish o (k.deg + 1) f) (ha : jet o k.A f = 0) (hb : jet o k.B f = 0)
    (i : Fin 4) :
    Lead o k t (pd i (f ∘ ψ) ∘ φ)
      (pd i ψ (φ (X.cons t o)) 1 • jet o k.V f t) := by
  have top (j : Fin 4) :
      Lead o k t (pd j f) (if j = 1 then jet o k.V f t else 0) := by
    by_cases hj : j = 0
    · subst j
      exact hf.pd_time.lead (by omega)
    refine ⟨hf.pd _, ?_⟩
    rw [← jet_up hf.along k hj]
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · exact congrFun ha _
    · exact congrFun hb _

  have hdp : Along o (pd i ψ ∘ φ) := fun _ =>
    (CAt.pd (k := ⊤) hψ.contDiffAt i le_top).chain hφ.contDiffAt
  have step := Lead.sum fun j => (top j).smul (hdp.apply j)
  refine (step.change ?_).congr ?_
  · simp [smul_ite]
  · intro t
    filter_upwards [hf.along.ev_diff t] with x hx
    change (∑ j, pd i ψ (φ x) j • pd j f x) = pd i (f ∘ ψ) (φ x)
    refine Eq.trans ?_ (pd_comp i (by rw [inv]; exact hx) (hψ.differentiable (by simp) _)).symm
    rw [inv]
    rfl

end

/-! ## Equality through finite (or all) jet orders -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

lemma jeq_of_jets {o : X 3} {f g : X 4 → F} (hf : Along o f) (hg : Along o g)
    (h : ∀ k : Key, k.deg ≤ n → jet o k f = jet o k g) (t) :
    JEq (X.cons t o) n f g := by
  refine ⟨(hf t).lower le_top, (hg t).lower le_top, fun w hw => ?_⟩
  have hv : Vanish o (w.length+1) (f-g) := ⟨hf.sub hg, fun k hk => by
    rw [jet_sub hf hg, h k ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)).trans hw), sub_self]⟩
  have hh := hv.pds w (Nat.lt_succ_self _) t
  exact sub_eq_zero.mp ((pds_sub w ((hf t).lower le_top) ((hg t).lower le_top)).symm.trans hh)

end

/-! ## Linearized local field operators -/

open ContinuousLinearMap
open Aug ER

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z : ℂ} {c : Source.Config}

lemma lorenz_part (p : Play c) (g : TenF) (h : Tensor ℂ) (i) :
    vec.part i ∘ lorenz p g h = p.par.base.linC g (ten.part i ∘ h) := by
  cases i <;> rfl

lemma wave_part (p : Play c) {g : TenF} {h : Tensor ℂ} {x : X 4}
    (ht : Temporal (unpack (g x))) (hh : CAt 2 h x) (i) :
    ten.part i (wave p g h x) = p.par.base.linF g (ten.part i ∘ h) x := by
  rw [wave, map_sub, Function.comp_def, p.par.base.linF_eq_acc ht (hh.clm (ten.part i))]
  exact congrArg₂ (·-·)
    (pds_clm (ten.part i) [0, 0] hh).symm
    (Wave.Coeff.acc_clm _ (scalar.part i) hh).symm

section
variable {p : Play c}

/-- A local operator in the metric variation via a pointwise CLM.
`K` is in Eulerian lab variables. -/
structure Local (p : Play c) [SMul ℂ E] (D : Dye E F) (fn : Inp ℝ → F)
    (K : TenF → Tensor ℂ → X 4 → E) : Prop where
  smooth : ∀ {j : Inp ℝ}, Temporal (unpack j.g) → CAt ⊤ fn j
  map {g : TenF} {x : X 4} {h : Tensor ℂ} :
    Temporal (unpack (g x)) → CAt 2 h x →
    K g h x = D.both fun i => fderiv ℝ fn (p.par.base.input g x)
      ((0 : Frozen).input (ten.part i ∘ h) x)

lemma wave_local : Local p ten Inp.localF (wave p) where
  smooth ht := Inp.localF_cAt (Inp.good_of_temporal ht)
  map ht hh := ten.ext fun i => by
    rw [Dye.read, wave_part p ht hh, Inp.fderiv_localF (Inp.good_of_temporal _)]
    · rfl
    · exact ht

lemma lorenz_local : Local p vec Inp.localC (lorenz p) where
  smooth ht := Inp.localC_cAt (Inp.good_of_temporal ht).1
  map {g x h} ht _ := vec.ext fun i => by
    have hj : (p.par.base.input g x).Good := Inp.good_of_temporal ht
    rw [Dye.read, Inp.fderiv_localC hj.1]
    exact congrFun (lorenz_part ..) x

variable {x : X 4} {k : ℕ∞} {g g' : TenF}

lemma jeq_clm {a b : X 4 → E} (hab : JEq x k a b) (A : E →L[ℝ] F) :
    JEq x k (A ∘ a) (A ∘ b) := hab.post A.contDiff.contDiffAt

lemma input_jeq {s : Frozen} (hg : JEq x (k+2) g g') (hd : CAt k s.data x) :
    JEq x k (s.input g) (s.input g') := by
  refine .pi fun i => ?_
  cases i with
  | g i => exact jeq_clm (hg.lower le_self_add) (proj i)
  | p j i => exact jeq_clm (hg.pd j (add_le_add_right (by decide) k)) (proj i)
  | q j l i =>
    exact jeq_clm ((hg.pd l (m := k+1) (by rw [add_assoc]; rfl)).pd j le_rfl) (proj i)
  | data i => exact jeq_clm (.refl hd) (proj i)

lemma jeq_congr {a b a' b' : X 4 → E} (hab : JEq x k a b)
    (e : a' =ᶠ[𝓝 x] a) (f : b' =ᶠ[𝓝 x] b) : JEq x k a' b' :=
  (JEq.of_eq hab.left e.symm).symm.trans (hab.trans (.of_eq hab.right f.symm))

lemma jeq_app {a b : X 4 → E} (hab : JEq x k a b)
    {A B : X 4 → E →L[ℝ] F} (hAB : JEq x k A B) :
    JEq x k (fun y => A y (a y)) (fun y => B y (b y)) :=
  (hAB.prodMk hab).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma ev_two {a : X 4 → E} (ha : CAt 2 a x) :
    ∀ᶠ y in 𝓝 x, CAt 2 a y :=
  ha.eventually (by decide)

namespace Local

variable [SMul ℂ E] {D : Dye E F} {fn : Inp ℝ → F} {K : TenF → Tensor ℂ → X 4 → E}
  (op : Local p D fn K) {h h' : Tensor ℂ}
include op

lemma map_near (ht : Temporal (unpack (g x))) (hg : ContinuousAt g x) (hh : CAt 2 h x) :
    K g h =ᶠ[𝓝 x] fun y => D.both fun i => fderiv ℝ fn (p.par.base.input g y)
      ((0 : Frozen).input (ten.part i ∘ h) y) := by
  filter_upwards [hg.eventually (temporal_eventually ht), ev_two hh] with y ht hh
  exact op.map ht hh

lemma jeq (hg : JEq x (k+2) g g') (ht : Temporal (unpack (g x)))
    (hd : CAt k p.par.base.data x) (hh : JEq x (k+2) h h') :
    JEq x k (K g h) (K g' h') := by
  refine jeq_congr ?_ (op.map_near ht hg.left.continuousAt (hh.left.lower le_add_self))
    (op.map_near (hg.value ▸ ht) hg.right.continuousAt (hh.right.lower le_add_self))
  apply jeq_clm _ D.both
  apply JEq.pi
  intro i
  refine jeq_app (input_jeq (jeq_clm hh (ten.part i)) ?_)
    ((input_jeq hg hd).post ((op.smooth (j := p.par.base.input g x) ht).fderiv_right ?_))
  · rw [Frozen.data_zero]; exact CAt.const _
  · exact_mod_cast (show k + 1 ≤ ⊤ from le_top)

lemma add (ht : Temporal (unpack (g x))) (hh : CAt 2 h x) (hh' : CAt 2 h' x) :
    K g (h+h') x = K g h x + K g h' x := by
  rw [op.map (h := h+h') ht (hh.add hh'), op.map ht hh, op.map ht hh', ← map_add]
  congr 1
  funext i
  have e : ten.part i ∘ (h+h') = (ten.part i ∘ h) + (ten.part i ∘ h') :=
    funext fun y => map_add ..
  have hh₁ : CAt 2 (ten.part i ∘ h) x := hh.clm _
  have hh₂ : CAt 2 (ten.part i ∘ h') x := hh'.clm _
  rw [e, Frozen.input_add _ hh₁ hh₂, map_add]; rfl

lemma smul (ht : Temporal (unpack (g x))) (hh : CAt 2 h x) (z : ℂ) :
    K g (z • h) x = z • K g h x := by
  have hz : CAt 2 (z • h) x := contDiffAt_const.smul hh
  rw [op.map ht hz, op.map ht hh]
  refine D.ext fun i => ?_
  rw [D.smul, D.read, D.read, D.read]
  have ha j (r : ℝ) : CAt 2 (r • (ten.part j ∘ h)) x :=
    contDiffAt_const.smul (hh.clm _)
  rw [show ten.part i ∘ (z • h) =
        PBH.row z i false • (ten.part false ∘ h) + PBH.row z i true • (ten.part true ∘ h)
      from funext fun _ => ten.smul ..,
      Frozen.input_add _ (ha _ _) (ha _ _), Frozen.input_smul, Frozen.input_smul,
      map_add, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul]

end Local

lemma input_slide (s : Frozen) (x a : X 4) (he : s.data x = s.data (x+a)) :
    s.input (fun y => g (y+a)) x = s.input g (x+a) :=
  Frozen.input_eq_of_jets (fun _ _ => congrFun (pds_comp_add_right ..) x) he

end

/-- Lab/align interface. -/
structure Scene (p : Play c) : Prop extends p.Charts ⊤ where
  pos : 0 < p.L
  data : ∀ t, CAt ⊤ p.par.base.data (p.ray t)
  data_per : Cyl.Periodic p.par.base.data p.L

local notation "o" => (Cyl.focus)
open Wave (WP wpOf LinearEq changeJet invChange)

def onRay (p : Play c) (g : TenF) (t : ℝ) : WP :=
  wpOf (Mat.pull (unpack (g (p.ray t))) (jac p.phi (X.cons t o)))

/-- Smooth along the ray, periodic, null-axis wave symbol. -/
structure Null (p : Play c) (g : TenF) : Prop extends Scene p where
  smooth : ∀ t, CAt ⊤ g (p.ray t)
  per : Cyl.Periodic g p.L
  tem : ∀ t, Temporal (unpack (g (p.ray t)))
  row (t i) : (onRay p g t).c 0 i = 0
  col (t i) : (onRay p g t).c i 0 = 0
  nonzero (t) (i : Fin 2) : (onRay p g t).c i.succ i.succ ≠ 0

variable {p : Play c}

lemma Scene.phi (s : Scene p) : ContDiff ℝ ∞ p.phi :=
  contDiff_iff_contDiffAt.mpr s.phi_reg
lemma Scene.psi (s : Scene p) : ContDiff ℝ ∞ p.psi :=
  contDiff_iff_contDiffAt.mpr s.psi_reg

def AtRay (p : Play c) (a : X 4 → E) : Prop :=
  ∀ t, CAt ⊤ a (p.ray t)

lemma AtRay.along {a : X 4 → E} (ha : AtRay p a) (sc : Scene p) :
    Along Cyl.focus (a ∘ p.phi) := fun t =>
  CAt.chain (f := p.phi) (ha t) sc.phi.contDiffAt

lemma Along.atRay {a : X 4 → E} (ha : Along Cyl.focus a) (sc : Scene p) :
    AtRay p (a ∘ p.psi) := by
  intro t
  apply CAt.chain _ sc.psi.contDiffAt
  rw [Play.ray, sc.psi_phi]
  exact ha t

lemma SmoothTw.atRay [SMul ℂ E] {a : X 4 → E}
    (ha : SmoothTw (X.cons p.L 0) z a) : AtRay p a :=
  fun _ => ha.cd.contDiffAt

namespace Scene

variable (sc : Scene p)
include sc
local notation "L" => (X.cons p.L 0)

lemma ray_cd : ContDiff ℝ ∞ p.ray := contDiff_iff_contDiffAt.mpr sc.ray_reg

lemma read_tw [NormedSpace ℂ E] {a : X 4 → E} (ha : SmoothTw L z a) (k : Key) :
    SmoothTw p.L z (read p k a) :=
  (ha.comp sc.phi sc.phi_shift_one).jetTw.smooth k

end Scene

variable {g : TenF}

local notation "step" => (X.cons p.L 0)

lemma Null.input_per (s : Null p g) : Cyl.Periodic (p.par.base.input g) p.L := by
  intro x
  rw [← input_slide _ _ _ (s.data_per _).symm,
    show (fun y => g (y + step)) = g from funext s.per]

lemma Null.tem_ev (s : Null p g) (t : ℝ) :
    ∀ᶠ y in 𝓝 (p.ray t), Temporal (unpack (g y)) :=
  (s.smooth t).continuousAt.eventually (temporal_eventually (s.tem t))

namespace Local

variable [NormedSpace ℂ E] {D : Dye E F} {fn : Inp ℝ → F} {K : TenF → Tensor ℂ → X 4 → E}
  (op : Local p D fn K) (s : Null p g) {h h' : Tensor ℂ}

include op s

lemma shift {x : X 4} (ht : Temporal (unpack (g x))) (hh : CAt 2 h (x + step)) :
    K g h (x + step) = K g (fun y => h (y+step)) x := by
  have ht' : Temporal (unpack (g (x + step))) := by rw [s.per]; exact ht
  have hh' : CAt 2 (fun y => h (y+step)) x := by
    apply CAt.chain _ (contDiffAt_id.add contDiffAt_const)
    exact hh
  rw [op.map ht hh', op.map ht' hh, s.input_per]
  congr 1
  funext i
  rw [← input_slide _ _ _ (by rw [Frozen.data_zero]; rfl)]
  rfl

lemma atRay (hh : AtRay p h) : AtRay p (K g h) := fun t =>
  (op.jeq (.refl (s.smooth t)) (s.tem t) (s.data t) (.refl (hh t))).left

lemma along (hh : AtRay p h) : Along Cyl.focus (K g h ∘ p.phi) :=
  (op.atRay s hh).along s.toScene

lemma read_add (hh : AtRay p h) (hh' : AtRay p h') (k : Key) :
    read p k (K g (h+h')) = read p k (K g h) + read p k (K g h') := by
  refine (jet_of_eq _ ?_).trans (jet_add (op.along s hh) (op.along s hh') k)
  intro t
  suffices K g (h+h') =ᶠ[𝓝 (p.ray t)] K g h + K g h' from
    this.comp_tendsto s.phi.continuous.continuousAt
  filter_upwards [s.tem_ev t, ev_two ((hh t).lower le_top), ev_two ((hh' t).lower le_top)]
    with x ht hh hh'
  exact op.add ht hh hh'

lemma read_sub (hh : AtRay p h) (hh' : AtRay p h') (k : Key) :
    read p k (K g (h-h')) = read p k (K g h) - read p k (K g h') :=
  eq_sub_iff_add_eq.mpr <| by
    have ha : AtRay p (h-h') := fun t => (hh t).sub (hh' t)
    rw [← op.read_add s ha hh', sub_add_cancel]

lemma jet_tw (hh : SmoothTw step z h) :
    JetTw Cyl.focus p.L z (K g h ∘ p.phi) := by
  have ha : AtRay p h := hh.atRay
  refine (op.along s ha).tw fun t => ?_
  have ht : Tendsto p.phi (𝓝 (X.cons t o)) (𝓝 (p.ray t)) :=
    s.phi.continuous.continuousAt
  have hd x : CAt 2 h x := CAt.lower (k := ⊤) hh.cd.contDiffAt le_top
  filter_upwards [ht.eventually (s.tem_ev t)] with y hy
  rw [Function.comp_apply, s.phi_shift_one, op.shift s hy (hd _),
    show (fun y => h (y + step)) = z • h from funext hh.shift, op.smul hy (hd _)]
  rfl

lemma read_tw (hh : SmoothTw step z h) (k : Key) :
    SmoothTw p.L z (read p k (K g h)) := (op.jet_tw s hh).smooth k

lemma maps : Maps Cyl.focus p.L z (fun h => K g (h ∘ p.psi) ∘ p.phi) where
  twist hh := op.jet_tw s (hh.comp s.psi s.psi_shift_one)
  sub hh hh' := op.read_sub s (hh.atRay s.toScene) (hh'.atRay s.toScene)

end Local

/-!
## Lorenz symbol

Its vertical part governs the leading jet (modulo angular terms).
`qtop`. We lift through this symbol using an algebraic right inverse,
built from the metric and the pair `d(v ∘ ψ), dφ·∂v`.
-/

lemma point_pd_shift {φ : X 4 → E} {a b}
    (he : ∀ x, φ (x + a) = φ x + b) (i : Fin 4) (x : X 4) :
    pd i φ (x+a) = pd i φ x := by
  rw [← congrFun (pd_comp_add_right i φ a) x, funext he, pd, fderiv_add_const]
  rfl

/-- Input to C-derivative for vertical symbol. -/
private def thrust (ξ : X 4) (h : Ten ℝ) : Inp ℝ :=
  Inp.mk 0 (fun i => ξ i • h) 0 0

private def dv (p : Play c) (t : ℝ) : X 4 :=
  fun i => pd i p.psi (p.ray t) 1

private def encoder (p : Play c) (g : TenF) (x : X 4) :=
  fderiv ℝ Inp.localC (p.par.base.input g x)

private def symbol (p : Play c) (g : TenF) (t : ℝ) (h : Ten ℝ) : X 4 :=
  encoder p g (p.ray t) (thrust (dv p t) h)

private def complexSymbol (p : Play c) (g : TenF) (t : ℝ) (h : Ten ℂ) :=
  vec.both fun i => symbol p g t (ten.part i h)

namespace Null

variable (s : Null p g)
include s

private lemma encoder_at : AtRay p (encoder p g) := by
  intro t
  apply CAt.chain _ (Frozen.input_cAt (s.smooth t) (s.data t))
  have hb : Temporal (unpack (p.par.base.input g (p.ray t)).g) := s.tem t
  apply ContDiffAt.fderiv_right ((lorenz_local (p := p)).smooth hb)
  simp

omit s in
/-- Ignore the Hessian slots when computing Lorenz. -/
private lemma truncated (f : TenF) (x) (ht : Temporal (unpack (g x))) :
    encoder p g x (Inp.mk (f x) (grad4 f x) 0 0) = p.par.base.linC g f x := by
  let j := p.par.base.input g x
  have hd := (Inp.good_of_temporal (j := j) ht).1
  let a := (0 : Frozen).input f x
  change fderiv ℝ Inp.localC j _ = j.linC j.u a
  rw [Inp.fderiv_localC hd, j.linC_decomp, j.linC_decomp j.u a,
    show a.data = 0 from congrFun Frozen.data_zero x]
  rfl

private lemma qtop_real (k : Key) {f : TenF} (hf : Vanish o (k.deg+1) f)
    (ha : jet o k.A f = 0) (hb : jet o k.B f = 0) (t) :
    read p k (p.par.base.linC g (f ∘ p.psi)) t = symbol p g t (jet o k.V f t) := by
  let a := f ∘ p.psi
  have hz : Lead o k t (a ∘ p.phi) 0 := by
    rw [show a ∘ p.phi = f from funext fun x => congrArg f (s.psi_phi x)]
    exact hf.lead (by omega)
  have hi (i : Fin 4) : Lead o k t (pd i a ∘ p.phi)
      (dv p t i • jet o k.V f t) :=
    lead_lab_pd s.phi s.psi s.psi_phi hf ha hb i
  have hr : Lead o k t
      ((fun x => Inp.mk (a x) (grad4 a x) 0 0) ∘ p.phi)
      (thrust (dv p t) (jet o k.V f t)) := by
    apply Lead.pi
    intro i
    cases i with
    | g i => exact hz.apply i
    | p j i => exact (hi j).apply i
    | q _ _ _ | data _ => exact .zero
  suffices Lead o k t (p.par.base.linC g a ∘ p.phi)
      (symbol p g t (jet o k.V f t)) from this.at_k
  refine (hr.app (s.encoder_at.along s.toScene)).congr fun u => ?_
  have ht : Tendsto p.phi (𝓝 (X.cons u o)) (𝓝 (p.ray u)) :=
    s.phi.continuous.continuousAt
  filter_upwards [ht.eventually (s.tem_ev u)] with x hx
  exact truncated a _ hx

end Null

lemma Vanish.clm {o' : X 3} {n : ℕ} {f : X 4 → E}
    (hf : Vanish o' n f) (A : E →L[ℝ] F) : Vanish o' n (A ∘ f) :=
  hf.app (.const _)

private lemma qtop (s : Null p g) (k : Key) {f : Tensor ℂ} (hf : Vanish o (k.deg+1) f)
    (ha : jet o k.A f = 0) (hb : jet o k.B f = 0) (t) :
    read p k (lorenz p g (f ∘ p.psi)) t =
      complexSymbol p g t (jet o k.V f t) := by
  refine vec.ext fun i => ?_
  rw [complexSymbol, Dye.read]
  have e (j : Key) := (jet_clm hf.along (ten.part i) j)
  have vanish {j} (hj : jet o j f = 0) : jet o j (ten.part i ∘ f) = 0 :=
    (e j).trans (by rw [hj]; exact funext fun _ => map_zero _)
  have along := lorenz_local.along s (hf.along.atRay s.toScene)
  refine (congrFun (jet_clm along (vec.part i) k) t).symm.trans ?_
  change read p k (vec.part i ∘ lorenz p g (f ∘ p.psi)) t = _
  rw [lorenz_part]
  exact (s.qtop_real k (hf.clm _) (vanish ha) (vanish hb) t).trans
    (congrArg _ (congrFun (e k.V) t))

namespace Null
open scoped ER.PolyRel.Tactic
variable (s : Null p g)
include s

/-- Lift through the symbol with the vertical vector `dφ·∂v` as partner. -/
private def raise (p : Play c) (g : TenF) (t : ℝ) :=
  Raw.liftC (g (p.ray t)) (invTen (g (p.ray t))) (dv p t)
    (Raw.mv (g (p.ray t)) (pd 1 p.phi (X.cons t o)))

private lemma right_inverse (t : ℝ) (w : X 4) :
    symbol p g t (raise p g t w) = w := by
  let j := p.par.base.input g (p.ray t)
  have ht : Temporal (unpack j.g) := s.tem t
  have hd := (Inp.good_of_temporal ht).1
  have e (h : Ten ℝ) : symbol p g t h = Raw.symC j.u (dv p t) h := by
    let a := thrust (dv p t) h
    change fderiv ℝ Inp.localC j a = _
    have ea : Inp.mk a.g 0 0 a.data = 0 := by funext i; cases i <;> rfl
    rw [Inp.fderiv_localC hd, Inp.linC_decomp, ea, (Inp.linC_linear ..).map_zero, add_zero]
    exact Raw.lorenz_symbol ..
  let v : X 4 := fun i => jac p.phi (X.cons t o) i 1
  have hu : Raw.IsInv j.g j.u := invTen_isInv_temporal ht
  have hb : Raw.bil j.u (dv p t) (Raw.mv j.g v) = 1 := by
    rw [show Raw.bil j.u = Mat.bil (unpack j.u) from rfl, Mat.bil_eq_dot]
    change _ ⬝ᵥ Raw.mv j.u (Raw.mv j.g v) = 1
    rw [hu.symm.mv_mv]
    have ej := jac_left_inv ((s.psi_reg _).diff le_top) ((s.phi_reg (X.cons t o)).diff le_top)
      (Eventually.of_forall s.psi_phi)
    exact congrFun (congrFun ej 1) 1
  exact (e _).trans (Raw.liftC_right_of_bil hu hb w)

omit s in
private lemma smooth_lift (g u : ℝ → Ten ℝ) (a v f : ℝ → X 4) (t : ℝ)
    (hg : CAt ⊤ g t) (hu : CAt ⊤ u t) (ha : CAt ⊤ a t)
    (hv : CAt ⊤ v t) (hf : CAt ⊤ f t) :
    CAt ⊤ (fun r => Raw.liftC (g r) (u r) (a r) (Raw.mv (g r) (v r)) (f r)) t := by
  polysmooth

private lemma raise_hue {f : Bool → ℝ → X 4} (hf : Hue p.L z f) :
    Hue p.L z (fun i t => raise p g t (f i t)) := by
  refine ⟨fun i => contDiff_iff_contDiffAt.mpr fun t => ?_, fun i t => ?_⟩
  · have hg : CAt ⊤ (g ∘ p.ray) t := (s.smooth t).comp t s.ray_cd.contDiffAt
    have hu := invTen_cAt (Inp.good_of_temporal
      (j := p.par.base.input g (p.ray t)) (s.tem t)).1
    have hd : CAt ⊤ (dv p) t := contDiffAt_pi.mpr fun j =>
      have he : CAt ⊤ (pd j p.psi ∘ p.ray) t :=
        (CAt.pd s.psi.contDiffAt j le_top).comp t s.ray_cd.contDiffAt
      he.clm (proj 1)
    exact smooth_lift _ _ _ _ _ _ hg (hu.comp (f := g ∘ p.ray) t hg) hd
      ((CAt.pd s.phi.contDiffAt 1 le_top).comp t
        (show ContDiff ℝ ∞ (fun t => X.cons t o) by fun_prop).contDiffAt)
      (hf.cd i).contDiffAt
  · have e : dv p (t+p.L) = dv p t := by
      funext j
      rw [dv, dv, s.ray_shift_one, point_pd_shift s.psi_shift_one]
    unfold raise
    rw [s.ray_shift_one, s.per, e, X.cons_add_time,
      point_pd_shift s.phi_shift_one, hf.shift, PBH.map_spin_linear z (Raw.liftC_linear ..)]

private lemma lift_symbol {f} (hf : SmoothTw p.L z f) :
    ∃ h, SmoothTw p.L z h ∧ ∀ t, complexSymbol p g t (h t) = f t := by
  refine ⟨_, (s.raise_hue (hf.hue vec)).both ten, fun t => vec.ext fun i => ?_⟩
  rw [complexSymbol, Dye.read, Dye.read, s.right_inverse]
  rfl

end Null

/-! ## Wave symbol in aligned coordinates -/

def chief (p : Play c) (g : TenF) (i : Fin 2) (t : ℝ) :=
  -(onRay p g t).c i.succ i.succ

lemma Scene.det (s : Scene p) (x) : (jac p.phi x).det ≠ 0 := by
  exact (s.phi_det le_top x).ne'

lemma Scene.clock (s : Scene p) (x) : (changeJet p.phi x).time :=
  Wave.changeJet_time (s.phi.differentiable (by simp) _) (.of_forall p.phi_time)

namespace Null

variable (s : Null p g)
include s

lemma periodic : Function.Periodic (onRay p g) p.L := by
  intro t
  unfold onRay
  rw [s.ray_shift_one, s.per, X.cons_add_time]
  congr 2
  exact funext fun i => funext fun j => congrFun (point_pd_shift s.phi_shift_one j _) i

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : LinearEq ι}
  (hp : ∀ t, (A (p.ray t)).1 = wpOf (unpack (g (p.ray t)))) (ha : AtRay p A)

omit [Fintype ι] in
private lemma wp_align (hp : ∀ t, (A (p.ray t)).1 = wpOf (unpack (g (p.ray t)))) (t) :
    (A.align p.phi (X.cons t o)).1 = onRay p g t := by
  change (A (p.ray t)).1.pull (invChange p.phi (X.cons t o)) = _
  rw [hp, Wave.wpOf_invChange (s.tem t) (s.clock _) (s.det _)]
  rfl

private lemma along_align (ha : AtRay p A) :
    Along o (A.align p.phi) :=
  fun t => Wave.Coeff.cAt_pull ((ha.along s.toScene) t)
    (Wave.cAt_invChange s.phi.contDiffAt (s.det _))

include hp ha

private lemma top_aligned :
    WaveTop (E := ι → E) o
      (fun f x => pds [0, 0] f x - (A.align p.phi x).acc f x)
      (chief p g 0) (chief p g 1) := by
  have h := wave_top (E := E) (s.along_align ha)
    (by intro t i; rw [s.wp_align hp, s.row])
    (by intro t i; rw [s.wp_align hp, s.col])
  simp_rw [s.wp_align hp] at h
  exact h

/-- Eulerian operator conjugated by the chart. -/
private lemma top_lab (P : (X 4 → ι → E) → X 4 → ι → E)
    (he : ∀ f x, Temporal (unpack (g x)) → CAt 2 f x →
      P f x = pds [0, 0] f x - (A x).acc f x) :
    WaveTop o (fun f => P (f ∘ p.psi) ∘ p.phi) (chief p g 0) (chief p g 1) := by
  intro k f hf hab t
  refine (congrFun (jet_of_eq _ ?_) t).trans (s.top_aligned hp ha _ hf hab t)
  intro u
  let j := X.cons u o
  have ht : Tendsto p.phi (𝓝 j) (𝓝 (p.ray u)) :=
    s.phi.continuous.continuousAt
  have hr := hf.along.atRay s.toScene
  filter_upwards [ht.eventually (s.tem_ev _), ht.eventually (ev_two ((hr u).lower le_top))]
    with x tem hh
  have e := A.acc_align hh
    (s.phi.contDiffAt.of_le (by norm_cast)) (s.det _) (s.clock _)
  rw [show (f ∘ p.psi) ∘ p.phi = f from funext fun y => congrArg f (s.psi_phi y)] at e
  exact (he _ _ tem hh).trans e.symm

end

private lemma input_at : AtRay p (p.par.base.input g) :=
  fun t => Frozen.input_cAt (s.smooth t) (s.data t)

private lemma eWave_at : AtRay p (p.par.base.eWave g) := by
  intro t
  exact (Inp.eCoeff_cAt (j := p.par.base.input g (p.ray t)) (s.tem t)).comp _ (s.input_at t)

lemma ptop : WaveTop o (fun f => wave p g (f ∘ p.psi) ∘ p.phi) (chief p g 0) (chief p g 1) :=
  s.top_lab (fun _ => rfl) s.eWave_at (wave p g) (fun _ _ _ _ => rfl)

lemma unit (i : Fin 2) : UnitCoeff p.L (chief p g i) := by
  refine ⟨?_, fun t => by rw [chief, s.periodic]; rfl, fun t => neg_ne_zero.mpr (s.nonzero t i)⟩
  have ha := (s.along_align s.eWave_at).fst
  have he (t) : ((p.par.base.eWave g).align p.phi (X.cons t o)).1 = onRay p g t :=
    s.wp_align (fun _ => rfl) _
  have hc := ((ha.fst.apply i.succ).apply i.succ).cd_jet 0
  unfold jet at hc
  change ContDiff ℝ ∞ (fun t => ((p.par.base.eWave g).align p.phi
    (X.cons t o)).1.1 i.succ i.succ) at hc
  simp_rw [he] at hc
  exact hc.neg

/-- Formal constraint propagation: from zero C-wave residual jets and
zero constrained subset of Lorenz jets, all Lorenz jets vanish. -/
lemma constraint (h : VecF) (hr : AtRay p h)
    (hw : ∀ k, read p k (p.par.base.cF g h) = 0)
    (hd : ∀ k : Key, k.a ≤ 1 → read p k h = 0) :
    ∀ k, read p k h = 0 := by
  have ha : AtRay p (p.par.base.cWave g) := fun t =>
    (Inp.cCoeff_cAt (j := p.par.base.input g (p.ray t)) (s.tem t)).comp _ (s.input_at t)
  have hp := s.top_lab (fun _ => rfl) ha (p.par.base.cF g)
    (fun _ _ ht hc => Frozen.cF_eq_acc _ ht hc)
  refine hp.zero (s.unit _).ne (hr.along s.toScene) ?_
    (fun k h => hd k (by omega))
  intro k
  rw [show (h ∘ p.phi) ∘ p.psi = h from funext fun x => congrArg h (s.phi_psi x)]
  exact hw k

private lemma has_system :
    Nonempty (System o p.L z
      (fun f => wave p g (f ∘ p.psi) ∘ p.phi)
      (fun f => lorenz p g (f ∘ p.psi) ∘ p.phi)) :=
  ⟨{ pm := wave_local.maps s
     qm := lorenz_local.maps s
     a := chief p g 0
     b := chief p g 1
     v := complexSymbol p g
     aa := s.unit _
     bb := s.unit _
     ptop := s.ptop
     qtop := qtop s
     lift := s.lift_symbol }⟩

end Null

/-! ## The solver -/

/-- A solution of the prescribed wave & Lorenz jet problem,
before adding slot equations. -/
structure Plays (p : Play c) (g : TenF) (z : ℂ) (h : Tensor ℂ)
    (f : Key → ℝ → Ten ℂ) (q : Key → ℝ → Fin 4 → ℂ) : Prop where
  twist : SmoothTw (X.cons p.L 0) z h
  plays : ∀ k, read p k (wave p g h) = f k
  constraint : ∀ k : Key, k.a ≤ 1 → read p k (lorenz p g h) = q k

abbrev Mute (p : Play c) (g : TenF) (z : ℂ) (h : Tensor ℂ) :=
  Plays p g z h 0 0

variable {f u : Key → ℝ → Ten ℂ} {q : Key → ℝ → Fin 4 → ℂ}
  {h j : Tensor ℂ}

/-- Solve before imposing frame equations, with vanishing below a specified degree
and freedom to excite adjacent angular jets at that degree. -/
theorem Null.solve (s : Null p g) (r d : ℕ)
    (hf : ∀ k, SmoothTw p.L z (f k)) (hq : ∀ k, SmoothTw p.L z (q k))
    (hf₀ : ∀ k, k.deg + 2 < d → f k = 0)
    (hq₀ : ∀ k, k.deg + 1 < d → q k = 0)
    (hu : ∀ k, SmoothTw p.L z (u k)) :
    ∃ h, Plays p g z h f q ∧ Vanish o d (h ∘ p.phi) ∧
      ∀ k : Key, k.deg = d → k.v = 0 → k.a = r ∨ k.a = r+1 → read p k h = u k := by
  obtain ⟨S⟩ := s.has_system (z := z)
  obtain ⟨h, ht, hf, hq, hv, he⟩ := S.solve r d hf hf₀ hq hq₀ hu
  refine ⟨h ∘ p.psi, ⟨ht.comp s.psi s.psi_shift_one, hf, fun k hk => hq k (by omega)⟩, ?_⟩
  unfold read
  rw [show (h ∘ p.psi) ∘ p.phi = h from funext fun x => congrArg h (s.psi_phi x)]
  exact ⟨hv, he⟩

lemma Null.plays (s : Null p g)
    (hf : ∀ k, SmoothTw p.L z (f k)) (hq : ∀ k, SmoothTw p.L z (q k)) :
    ∃ h, Plays p g z h f q := by
  obtain ⟨h, hh, _⟩ := s.solve 0 0 hf hq (by omega) (by omega)
    (u := 0) fun _ => .zero
  exact ⟨h, hh⟩

lemma Plays.add (a : Plays p g z h f q) (b : Mute p g z j) (s : Null p g) :
    Plays p g z (h+j) f q :=
  ⟨a.twist.add b.twist,
    fun k => by rw [wave_local.read_add s a.twist.atRay b.twist.atRay,
      a.plays, b.plays, Pi.zero_apply, add_zero],
    fun k hk => by rw [lorenz_local.read_add s a.twist.atRay b.twist.atRay,
      a.constraint k hk, b.constraint k hk, Pi.zero_apply, add_zero]⟩

lemma Plays.cancel (a : Plays p g z h f q) (b : Plays p g z j f q) (s : Null p g) :
    Mute p g z (h-j) :=
  ⟨a.twist.sub b.twist,
    fun k => by rw [wave_local.read_sub s a.twist.atRay b.twist.atRay,
      a.plays, b.plays, sub_self]; rfl,
    fun k hk => by rw [lorenz_local.read_sub s a.twist.atRay b.twist.atRay,
      a.constraint k hk, b.constraint k hk, sub_self]; rfl⟩

lemma Mute.zero (s : Null p g) : Mute p g z 0 := by
  let h : Tensor ℂ := 0
  have a : Plays p g z h (fun k => read p k (wave p g h)) (fun k => read p k (lorenz p g h)) :=
    ⟨.zero, fun _ => rfl, fun _ _ => rfl⟩
  simpa using a.cancel a s

lemma Scene.jeq {n : ℕ∞} {a b : X 4 → E}
    (s : Scene p) (ha : AtRay p a) (hb : AtRay p b)
    (h : ∀ k, k.deg ≤ n → read p k a = read p k b) (t) :
    JEq (p.ray t) n a b := by
  have e : JEq (p.psi (p.ray t)) n (a ∘ p.phi) (b ∘ p.phi) := by
    rw [Play.ray, s.psi_phi]; exact jeq_of_jets (ha.along s) (hb.along s) h t
  simpa only [Function.comp_def, show ∀ x, p.phi (p.psi x) = x from s.phi_psi]
    using e.pre (s.psi.contDiffAt.of_le (by norm_cast; exact le_top))

lemma Scene.read_eq {a b : X 4 → E} {n : ℕ∞} (s : Scene p)
    (h : ∀ t, JEq (p.ray t) n a b) {k : Key} (hk : k.deg ≤ n) :
    read p k a = read p k b := by
  funext t
  have hφ : CAt n p.phi (X.cons t o) :=
    s.phi.contDiffAt.of_le (by norm_cast; exact le_top)
  exact ((h t).pre (p := p.phi) (y := X.cons t o) hφ).jets k.word (by rw [Key.length_word]; exact hk)

lemma Null.correct (s : Null p g) (d : ℕ)
    (hh : SmoothTw step z h)
    (hp : ∀ k, k.deg ≤ d → read p k (wave p g h) = 0)
    (hq : ∀ k, k.deg ≤ d → read p k (lorenz p g h) = 0) :
    ∃ j, Mute p g z j ∧ ∀ t, JEq (p.ray t) d j h := by
  obtain ⟨j, hj, hv, _⟩ := s.solve 0 (d+1)
    (wave_local.read_tw s hh) (lorenz_local.read_tw s hh)
    (fun k hk => hp k (by omega)) (fun k hk => hq k (by omega))
    (u := 0) (fun _ => .zero)
  have hm := Plays.cancel ⟨hh, fun _ => rfl, fun _ _ => rfl⟩ hj s
  refine ⟨_, hm, s.jeq hm.twist.atRay hh.atRay (fun k hk => ?_)⟩
  have e := jet_sub (hh.atRay.along s.toScene) (hj.twist.atRay.along s.toScene) k
  rw [hv.jet_zero k (Nat.lt_succ_of_le (Nat.cast_le.mp hk)), sub_zero] at e
  exact e

lemma Local.read_zero [NormedSpace ℂ E] {D : Dye E F} {fn : Inp ℝ → F}
    {K : TenF → Tensor ℂ → X 4 → E} (op : Local p D fn K) (s : Null p g)
    {d : ℕ} {g' : TenF} {h' : Tensor ℂ}
    (hg : ∀ t, JEq (p.ray t) (d+2) g g')
    (hh : ∀ t, JEq (p.ray t) (d+2) h h')
    (he : ∀ t, K g' h' =ᶠ[𝓝 (p.ray t)] 0) (k : Key) (hk : k.deg ≤ d) :
    read p k (K g h) = 0 := by
  have a t : JEq (p.ray t) d (K g h) 0 := by
    have hr := op.jeq (hg t) (s.tem t) ((s.data t).lower le_top) (hh t)
    exact hr.trans (.of_eq hr.right (he t))
  exact (s.read_eq a (Nat.cast_le.mpr hk)).trans (jet_zero _)

/-- For neutral-mode frame control: take a homogeneous solution for a
lower-regularity background (both solution and background admitting ray-smooth
periodic representatives of their jets through order d+2; for the solution, a globally
smooth representative). Turn it into
a formally homogeneous solution for g while retaining d jets. 'Homogeneous'
in the sense of `Mute` applies to the wave and selected Lorenz jets only. -/
lemma Null.neutral (s : Null p g) {d : ℕ} {g' : TenF}
    (hg : ∀ t, JEq (p.ray t) (d+2) g g')
    (hj : ∃ j, SmoothTw step 1 j ∧ ∀ t, JEq (p.ray t) (d+2) j h)
    (hp : ∀ t, wave p g' h =ᶠ[𝓝 (p.ray t)] 0)
    (hq : ∀ t, lorenz p g' h =ᶠ[𝓝 (p.ray t)] 0) :
    ∃ j, Mute p g 1 j ∧ ∀ t, JEq (p.ray t) d j h := by
  obtain ⟨b, hb, eb⟩ := hj
  obtain ⟨j, hj, ej⟩ := s.correct d hb
    (wave_local.read_zero s hg eb hp) (lorenz_local.read_zero s hg eb hq)
  exact ⟨j, hj, fun t => (ej t).trans ((eb t).lower le_self_add)⟩

lemma Strong.steerable (h : Strong p) (setup : ∀ g, Model p g → Null p g) :
    Steerable p := by
  intro g hg z hz f hf
  have s := setup _ hg
  obtain ⟨x, hx, hw, hv, _⟩ := h hg hz (s.read_tw hf.metric) hf.slots
    (h := 0) fun _ => .zero
  refine ⟨x, hx, fun w t => ?_, hv⟩
  have he := s.jeq (n := ⊤) (wave_local.atRay s hx.metric.atRay)
    hf.metric.atRay (fun k _ => hw k) t
  exact he.jets w le_top

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
