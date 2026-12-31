module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.GrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialSecond
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Trail
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.ArrayLayer
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisSplits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Front
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Uniqueness

/-!
# Subsidiary evolution and propagation

We build the dissipative subsidiary operator for a trail and prove
propagation of constraints. `provideGrow` assembles the argument:

* Given the launch symbols, the geometric seed lift reduces `Grows`
  to showing `LocalResult` for each good solution trail with certified
  initial seed.
* Initial matching identifies spatial leg and spin components and hence
  initial charges.
* Bianchi gives the subsidiary evolution of the charges. Uniqueness
  propagates vacuum.
* Obtain `LocalResult` by the metric readback theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro

namespace Trail
open SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily

open SmoothBranching.Stat.Rf
local notation "ii" => Complex.I

/-!
## Synthesis on the slab

For the subsidiary system, we synthesize operators by their action
on a specific input and principal action on all probes. We need proper
layers on all of time but exact action and principal formulas only on
the slab.

`Runs` is closed under the operations needed: fiber maps, order-zero
layers, multiplication by coefficients, and first-order differentiation.
-/

section

open Fiber

variable (Y : Mfd 3) [Pack Y] {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axis F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]

def Runs (u : ℝ → V 3 → E) (m : ℝ) (v : ℝ → V 3 → F)
    (p : ℝ → PS 3 → CV E → ℂ → F) : Prop :=
  ∃ A a, RF.Layer Y m A a ∧
    (∀ t ∈ slab, A t (store Y (u t)) = store Y (v t)) ∧
    (∀ t ∈ slab, ∀ z : PS 3, z.2 ≠ 0 → ∀ w c, probe c (a t z *ᵥ w) = p t z w c)

namespace Runs

variable {Y} {m : ℝ} {u : ℝ → V 3 → E}
  {v : ℝ → V 3 → F} {p : ℝ → PS 3 → CV E → ℂ → F}

-- In particular, vanishing of the input implies vanishing of the output.

lemma goes (h : Runs Y u m v p) {t} (ht : t ∈ slab) (hz : store Y (u t) = 0) :
    store Y (v t) = 0 := by
  obtain ⟨_,_,_,k,_⟩ := h
  rw [← k t ht, hz, map_zero]

lemma congr_field (h : Runs Y u m v p) {f}
    (e : ∀ t ∈ slab, ∀ x, v t x = f t x) : Runs Y u m f p := by
  obtain ⟨_,_,l,k,i⟩ := h
  exact ⟨_,_,l,fun t ht => (k t ht).trans (congrArg _ (funext (e t ht))),i⟩

lemma congr_top (h : Runs Y u m v p) {q}
    (e : ∀ t ∈ slab, ∀ z : PS 3, z.2 ≠ 0 → ∀ w c, p t z w c = q t z w c) :
    Runs Y u m v q := by
  obtain ⟨_,_,l,k,i⟩ := h
  exact ⟨_,_,l,k,fun _ ht _ hz _ _ => (i _ ht _ hz _ _).trans (e _ ht _ hz _ _)⟩

variable [FIO.API]

lemma add (h : Runs Y u m v p) {f q} (g : Runs Y u m f q) :
    Runs Y u m (fun t x => v t x + f t x) (fun t z w c => p t z w c + q t z w c) := by
  obtain ⟨_,_,l,k,i⟩ := h
  obtain ⟨_,_,l',k',i'⟩ := g
  refine ⟨_,_,l.add l',fun t ht => ?_,fun t ht z hz w c => ?_⟩
  · rw [Pi.add_apply, LinearMap.add_apply, k t ht, k' t ht, ← map_add]
    rfl
  · rw [Pi.add_apply, Pi.add_apply, Matrix.add_mulVec, map_add, i t ht z hz, i' t ht z hz]

lemma lower (h : Runs Y u 0 v p) : Runs Y u 1 v (fun _ _ _ _ => 0) := by
  obtain ⟨_,_,l,k,_⟩ := h
  exact ⟨_,_,l.lift (by norm_num),k,fun _ _ _ _ _ _ => by simp⟩

lemma add_lower (h : Runs Y u 1 v p) {f : ℝ → V 3 → F} {q}
    (g : Runs Y u 0 f q) : Runs Y u 1 (fun t x => v t x + f t x) p :=
  (h.add g.lower).congr_top fun _ _ _ _ _ _ => add_zero _

variable (Y u) in
lemma origin : Runs Y u 0 u (fun _ _ w c => probe c w) := by
  classical
  exact ⟨_,_,.id,fun _ _ => rfl,fun _ _ _ _ _ _ => congrArg _ (Matrix.one_mulVec _)⟩

variable [QTAPI]

lemma post (h : Runs Y u m v p) {n : ℝ} {B : ℝ → FOp 3 (Idx F) (Idx G)} {b}
    (l : RF.Layer Y n B b)
    {f} (e : ∀ t ∈ slab, B t (store Y (v t)) = store Y (f t))
    {q : ℝ → PS 3 → CV E → ℂ → G}
    (s : ∀ t ∈ slab, ∀ z : PS 3, z.2 ≠ 0 → ∀ w w',
      (∀ c, probe c w' = p t z w c) → ∀ c, probe c (b t z *ᵥ w') = q t z w c)
    {r} (d : n + m = r) :
    Runs Y u r f q := by
  obtain ⟨_,_,l',k,i⟩ := h
  refine ⟨_,_,(l.comp l').cong_order d,fun t ht => ?_,fun t ht z hz w c => ?_⟩
  · rw [LinearMap.comp_apply, k t ht, e t ht]
  · rw [← Matrix.mulVec_mulVec]
    exact s t ht z hz w _ (i t ht z hz w) c

lemma linear (h : Runs Y u m v p) {g : F → G} (l : IsLinearMap ℝ g) :
    Runs Y u m (fun t x => g (v t x)) (fun t z w c => g (p t z w c)) :=
  h.post (.matrix (realMatrix_mtx g)) (fun _ _ => mmul_store Y l _)
    (fun _ _ _ _ _ _ e _ => by rw [probe_mtx l, e]) (zero_add m)

lemma prod (h : Runs Y u m v p) {f : ℝ → V 3 → G} {q} (g : Runs Y u m f q) :
    Runs Y u m (fun t x => (v t x,f t x)) (fun t z w c => (p t z w c,q t z w c)) := by
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using
    (h.linear (lin_inl F G)).add (g.linear (lin_inr F G))

lemma neg (h : Runs Y u m v p) :
    Runs Y u m (fun t x => -v t x) (fun t z w c => -p t z w c) :=
  h.linear ((-LinearMap.id : F →ₗ[ℝ] F).isLinear)

lemma gauge (h : Runs Y u m v p) {B : ℝ → FOp 3 (Idx F) (Idx G)} {b}
    (l : RF.Layer Y 0 B b)
    {f} (e : ∀ t ∈ slab, B t (store Y (v t)) = store Y (f t))
    (q : ℝ → PS 3 → CV E → CV F)
    (s : ∀ t ∈ slab, ∀ z : PS 3, z.2 ≠ 0 → ∀ w c,
      probe c (q t z w) = p t z w c) :
    Runs Y u m f (fun t z w c => probe c (b t z *ᵥ q t z w)) :=
  h.post l e (fun t ht z hz w w' k _ => by
    rw [show w' = q t z w from probe_ext fun c => (k c).trans (s t ht z hz w c).symm]) (zero_add m)

lemma first [DeliveryAPI] [Turns F] [Turns G] [Body F] [Body G]
    (h : Runs Y u 0 v p) {D : FirstOrder F G} {a : Auxiliary Y} (s : D.Symbolic a)
    (hf : ∀ t, SectionAt a 0.52 (v t)) (hc : ∀ t, a.Coh 0.52 (D.eval t (v t))) :
    Runs Y u 1 (fun t => D.eval t (v t))
      (fun t z w c => D.top t z.1 z.2 (p t z w (c * Complex.I))) := by
  refine h.post s.twoLayer.toLayer (fun t _ => ?_) ?_ (add_zero _)
  · exact s.op_store t ((hf t).mono (by norm_num)) fun _ _ _ k => hc t (k.mono (by norm_num))
  · intro t _ z _ w w' e c
    rw [FirstOrder.principal, Matrix.smul_mulVec, probe_csmul, probe_mtx (s.lin_top ..), e]

open _root_.Set _root_.Filter

omit [FIO.API] [QTAPI] in
lemma cutoff {S : Set ℝ} (o : IsOpen S) (s : slab ⊆ S) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t ∈ slab, f t = 1) ∧
      (∀ t ∉ S, ∀ᶠ v in 𝓝 t, f v = 0) ∧ (∀ t, 2 < |t| → f t = 0) := by
  let T := (S ∩ Ioo (-2) 2)ᶜ
  have c : IsClosed T := (o.inter isOpen_Ioo).isClosed_compl
  have k (t) (h : t ∈ slab) : t ∉ T :=
    fun e => e ⟨s h,lt_of_lt_of_le (by norm_num) h.1,h.2.trans_lt (by norm_num)⟩
  obtain ⟨f,-,cd,one,zero⟩ := exists_smooth_cutoff slab T
  have cl : IsClosed slab := isClosed_Icc
  simp only [cl.closure_eq, c.closure_eq] at cd one zero
  have z t (h : t ∈ T) : ∀ᶠ v in 𝓝 t, f v = 0 :=
    zero t h fun g => k t g h
  exact ⟨f,contDiff_iff_contDiffAt.mpr (fun t => cd t fun e => k t e.1 e.2),
    fun t ht => (one t ht (k t ht)).self_of_nhds,
    fun t ht => z t fun h => ht h.1,
    fun t ht => (z t fun h => ht.not_ge (abs_lt.mpr h.2).le).self_of_nhds⟩

-- Post-compose with a linear fiber operation depending on a parameter
-- field. It need only be smooth near the field values on a time neighborhood.
-- Cut off in time for the global layer.

lemma coeff {b : Auxiliary Y} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Turns D]
    (h : Runs Y u m v p) (L : D → F → G) (lin : ∀ d, IsLinearMap ℝ (L d))
    {w : V 4 → D} (hw : Sound b w)
    (hf : ∀ t ∈ slab, SmoothPer (v t))
    {S : Set ℝ} (o : IsOpen S) (s : slab ⊆ S)
    (cd : ∀ t ∈ S, ∀ x y, ContDiffAt ℝ ∞ (Function.uncurry L) (cut w t x,y)) :
    Runs Y u m (fun t x => L (cut w t x) (v t x))
      (fun t z r c => L (cut w t z.1) (p t z r c)) := by
  let g t x := L (cut w t x)
  have l t x : IsLinearMap ℝ (g t x) := lin _
  have per t : TPer (g t) := fun _ _ => congrArg L (hw.per ..)
  obtain ⟨f,cf,one,zero,off⟩ := cutoff o s
  let q t x : MatC F G := mtx (fun y => f t • g t x y)
  have e t x : q t x = f t • mtx (g t x) := mtx_smul ..
  have k t (ht : t ∈ slab) : q t = fun x => mtx (g t x) :=
    funext fun x => by rw [e, one t ht, one_smul]
  have a : ContDiff ℝ ∞ (fun z : ℝ × V 3 => q z.1 z.2) := by
    simp only [e]
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t,x⟩
    by_cases ht : t ∈ S
    · refine ((cf.comp contDiff_fst).contDiffAt).smul (cd_mtx fun y => ?_)
      exact ContDiffAt.comp (g := Function.uncurry L)
        (f := fun z : ℝ × V 3 => (cut w z.1 z.2, y)) (t,x)
        (cd t ht x y)
        (((hw.cd.comp (contDiff_fst.tx contDiff_snd)).prodMk contDiff_const).contDiffAt)
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (zero t ht)] with y hy
      rw [hy, zero_smul]
  have r : Macro q :=
    RF.macro_of_fixed a (fun t x j => by rw [e, e, per]) 2
      (fun t w ht hw x => by rw [e, e, off t ht, off w hw, zero_smul, zero_smul])
  refine h.post (.vmul r (fun _ _ => realMatrix_mtx _)) ?_ ?_ (zero_add m)
  · intro t ht
    rw [k t ht]
    apply vmul_store Y (l t) _ (hf t ht)
    rw [← k t ht]
    exact a.continuous.comp (continuous_const.prodMk continuous_id)
  · intro t ht z _ _ _ i c
    rw [k t ht, probe_mtx (l ..), i]

end Runs

end

/-!
## Subsidiary operator

Starting from stored charges, decode both stored residuals.
Using their Bianchi equations deduce an evolution for the stored
charges. Add the spatial torsion Bianchi identity, passed through
a layer with gauge symbol `plug`.

We synthesize using `Runs`, obtaining the action of the principal
symbol on arbitrary probes. For torsion this reduces to a scalar
on using the gauge cancellation. The charge block is the negative
divergence of the Maxwell-decoded envelope.
-/

section

open Fiber

def mixT (m : Mat 4 4) (ξ : V 3) (w : CV LegSp) (c : ℂ) : Tors :=
  (probe c (twist m ξ *ᵥ w), probe c w)

def decode (n : Mat 4 4) (p : SpinSp × HP) : Envelope := EAinv n p.1 p.2

def mixH (m n : Mat 4 4) (ξ : V 3) (w : CV HP) (c : ℂ) : Envelope :=
  decode n (probe c (addition m ξ *ᵥ w), probe c w)

def driftH (m n : Mat 4 4) (ξ : V 3) (w : CV HP) (c : ℂ) : HP :=
  -divergence ξ (mixH m n ξ w (c*ii))

def driftT (ξ : V 3) (w : CV LegSp) (c : ℂ) : LegSp :=
  (-(2 * eucl ξ)) • probe c w

def partT (w : CV Load) := mFst LegSp HP *ᵥ w
def partH (w : CV Load) := mSnd LegSp HP *ᵥ w

def drift (m n : Mat 4 4) (ξ : V 3) (w : CV Load) (c : ℂ) : Load :=
  (driftT ξ (partT w) c, driftH m n ξ (partH w) c)

lemma probe_parts (w : CV Load) (c) :
    probe c w = (probe c (partT w), probe c (partH w)) := by
  rw [partT, partH, probe_mFst, probe_mSnd]

def divT (ξ : V 3) (w : CV LegSp) : CV (V 4) := ii • (mtx (contract3 ξ) *ᵥ w)

lemma probe_divT (m ξ w c) :
    probe c (divT ξ w) = curlDiv ξ (mixT m ξ w (c*ii)) 0 := by
  rw [divT, probe_csmul, probe_mtx (by poly_fam)]
  rfl

variable {m : Mat 4 4} {ξ : V 3}

lemma plugged (g : GaugeIdentities m ξ) (w : CV LegSp) (c) :
    tail (curlDiv ξ (mixT m ξ w (c*ii))) + probe c (plug m ξ *ᵥ divT ξ w)
      = driftT ξ w c := by
  rw [divT, Matrix.mulVec_smul, probe_csmul, mixT, curlDiv, tail_join]
  dsimp only
  rw [g.damps_tors, mul_assoc c, Complex.I_mul_I, mul_neg_one,
    probe_neg, driftT, neg_smul, smul_neg]

lemma dampH (g : GaugeIdentities m ξ) (w : CV HP) (c) :
    driftH m m ξ w c = (-eucl ξ) • probe c w := by
  unfold driftH divergence mixH decode
  dsimp only
  rw [g.damps_charge, mul_assoc c, Complex.I_mul_I, mul_neg_one, probe_neg, neg_smul, smul_neg]

lemma lin_decode (n) : IsLinearMap ℝ (decode n) := by poly_fam

lemma cd_decode [FeedbackAPI] {n} (h : TimeFrame n) (p) :
    ContDiffAt ℝ ∞ (Function.uncurry decode) (n,p) :=
  FeedbackAPI.cd_EAinv _ _ h

namespace Ready

variable {Y : Mfd 3} [Pack Y] {q : Trail} {b : Auxiliary Y} {X : Vel} {A : Amp}
  {ε : ℝ} (g : q.Ready b X A ε) (f : Feedback b X A)

include g

open _root_.Set in
lemma open_frame : IsOpen {t | ∀ x, TimeFrame (q.mm b (tx t x))} := by
  let s := Icc (0 : V 3) (0+1)
  let d := {p : ℝ × V 3 | TimeFrame (q.mm b (tx p.1 p.2))}
  have c : IsOpen d := isOpen_timeFrame.preimage
    (g.sound_mm.cd.continuous.comp (continuous_fst.tx continuous_snd))
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have j : ∀ᶠ t' in 𝓝 t, ∀ x ∈ s, (t', x) ∈ d :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => c.mem_nhds (ht x)
  refine j.mono fun t k x => ?_
  obtain ⟨n,hn⟩ := exists_grid_Icc 0 x
  have r : q.mm b (tx t (x + grid n)) = q.mm b (tx t x) := g.sound_mm.per t x n
  rw [← r]
  exact k _ hn

variable [FIO.API] [QTAPI]
include f

local notation "Run" => Runs Y (cut (q.load b))

lemma residual_T : Run 0 (cut (q.T b))
    (fun t z w => mixT (b.m (tx t z.1)) (b.ξ z.1 z.2) (partT w)) := by
  have s : Run 0 (fun t x => (cut (q.T b) t x).2) (fun _ _ w c => probe c (partT w)) :=
    ((Runs.origin Y (cut (q.load b))).linear (lin_fst LegSp HP)).congr_top
      fun _ _ _ _ _ _ => (probe_mFst ..).symm
  exact (s.gauge f.vel (fun _ ht => (g.T_mix ht).symm)
    (fun _ _ => partT) (fun _ _ _ _ _ _ => rfl)).prod s

variable [GeoAPI] [MaxwellAPI] [FeedbackAPI]

lemma residual_H : Run 0 (cut (q.H b))
    (fun t z w => mixH (b.m (tx t z.1)) (q.mm b (tx t z.1)) (b.ξ z.1 z.2) (partH w)) := by
  have s : Run 0 (fun t x => cut (q.H b) t x 0) (fun _ _ w c => probe c (partH w)) :=
    ((Runs.origin Y (cut (q.load b))).linear (lin_snd LegSp HP)).congr_top
      fun _ _ _ _ _ _ => (probe_mSnd ..).symm
  have u := (s.gauge f.amp (fun _ ht => (g.H_mix ht).symm)
    (fun _ _ => partH) (fun _ _ _ _ _ _ => rfl)).prod s
  have v := u.coeff decode lin_decode g.sound_mm
    (fun t ht => (g.smooth_EA ht).prod
      ((g.sound_H.slice t).toSmoothPer.comp (contDiff_apply ..)))
    g.open_frame (fun _ ht => g.frame ht) (fun _ ht x => cd_decode (ht x))
  refine (v.congr_field (f := cut (q.H b)) ?_).congr_top
    (fun _ _ _ _ _ _ => by simp only [cut, mixH, Auxiliary.eval])
  simpa only [decode, cut] using fun t ht => g.H_decode (t := t) ht

variable [DeliveryAPI]

local notation "dq" => cut (pd 0 (q.load b))

lemma drift_H : Run 1 (fun t x => (dq t x).2)
    (fun t z w => driftH (b.m (tx t z.1)) (q.mm b (tx t z.1)) (b.ξ z.1 z.2) (partH w)) := by
  have h := g.residual_H f
  have d := h.first (symbolic_H b) g.sound_H.slice g.coh_H
  have l := ((g.residual_T f).prod h).coeff (fun d : Spin × Two LorAlg => lowerH d.1 d.2)
    (fun _ => lin_lowerH ..) (g.sound_a.prod g.sound_R)
    (fun t _ => ((g.sound_T.slice t).prod (g.sound_H.slice t)).toSmoothPer)
    isOpen_univ (Set.subset_univ _) (fun _ _ _ _ => cd_lowerH.contDiffAt)
  exact ((d.add_lower l).neg.congr_field (f := fun t x => (dq t x).2)
    (fun _ _ _ => (congrArg Neg.neg (g.flow_H ..)).trans (neg_neg _))).congr_top
      fun _ _ _ _ _ _ => congrArg Neg.neg (top_H ..)

-- The zeroth component is zero identically. We still synthesize that
-- output: we need to post-compose its row to change the principal symbol.

lemma source_T : Run 1 (fun t x => join 0 (dq t x).1)
    (fun t z w c => curlDiv (b.ξ z.1 z.2)
      (mixT (b.m (tx t z.1)) (b.ξ z.1 z.2) (partT w) (c*ii))) := by
  have h := g.residual_T f
  have d := h.first (symbolic_T b) g.sound_T.slice g.coh_T
  have l := (h.prod (g.residual_H f)).coeff lowerT lin_lowerT g.sound_a
    (fun t _ => ((g.sound_T.slice t).prod (g.sound_H.slice t)).toSmoothPer)
    isOpen_univ (Set.subset_univ _) (fun _ _ _ _ => cd_lowerT.contDiffAt)
  exact ((d.add_lower l).congr_field (fun _ _ _ => g.flow_T ..)).congr_top
    fun _ _ _ _ _ _ => top_T ..

variable [PrimitivesAPI]

lemma drift_T : Run 1 (fun t x => (dq t x).1)
    (fun _ z w => driftT (b.ξ z.1 z.2) (partT w)) := by
  have h := g.source_T f
  have l : IsLinearMap ℝ (fun u : Source => u 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have z (t) : gauger b plug t (store Y 0) = store Y 0 := by simp
  have d := (h.linear l).gauge (PrimitivesAPI.well_plug.twoLayer b).toLayer (fun t _ => z t)
    (fun _ z w => divT (b.ξ z.1 z.2) (partT w)) (fun _ _ _ _ _ _ => probe_divT ..)
  exact (((h.linear (lin_tail _)).add d).congr_field
    (fun _ _ _ => (add_zero _).trans (tail_join ..))).congr_top
      fun _ _ _ hz _ _ => plugged (PrimitivesAPI.gauge (b.m_adapt _) (b.ξ_ne _ hz)) ..

lemma evolution : Run 1 dq (fun t z =>
    drift (b.m (tx t z.1)) (q.mm b (tx t z.1)) (b.ξ z.1 z.2)) :=
  (g.drift_T f).prod (g.drift_H f)

end Ready

end

/-!
## Dissipativity of the subsidiary layer

At the background, each block of the subsidiary principal symbol
is negative scalar with rate proportional to auxiliary frequency
magnitude. Hence dissipativity persists in a fixed neighborhood,
uniformly. This uses only smallness of coframe increments, not
smallness of connection or curvature.
-/

section

open SmoothBranching.Ultra

namespace Decay

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]

lemma ip_smul (r : ℝ) (x y : E) :
    Axis.ip x (r • y) = r * Axis.ip x y := by
  rw [Axis.ip, map_smul, dotProduct_smul]
  rfl

lemma ip_self (x : E) : 0 ≤ Axis.ip x x := by
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ip_probe (x y : CV E) :
    Axis.ip (probe 1 x) (probe 1 y) + Axis.ip (probe ii x) (probe ii y) = (star x ⬝ᵥ y).re := by
  simp [Axis.ip, probe_apply, dotProduct, Finset.sum_add_distrib]

open scoped ComplexOrder in
lemma dot_self_re {x : CV E} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re :=
  (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)).1

lemma cont_ip : Continuous (Function.uncurry (Axis.ip (E := E))) :=
  (coords.continuous.comp continuous_fst).dotProduct (coords.continuous.comp continuous_snd)

end

def form (m n : Mat 4 4) (ξ : V 3) (w : CV Load) :=
  Axis.ip (probe 1 w) (drift m n ξ w 1) + Axis.ip (probe ii w) (drift m n ξ w ii)

variable [PrimitivesAPI]

lemma strict {m ξ} (h : Adapt m) (k : ξ ≠ 0) {w} (hw : w ≠ 0) :
    form m m ξ w < 0 := by
  have e := (norm_pos_iff.mpr k).trans_le (norm_le_eucl ξ)
  have one c :
      Axis.ip (probe c w) (drift m m ξ w c) ≤ -eucl ξ * Axis.ip (probe c w) (probe c w) := by
    rw [drift, probe_parts, Axis.ip_prod, Axis.ip_prod (E := LegSp)]
    dsimp only
    rw [driftT, dampH (PrimitivesAPI.gauge h k), ip_smul, ip_smul, mul_add]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (ip_self _)) _
  refine lt_of_le_of_lt (add_le_add (one 1) (one ii)) ?_
  rw [← mul_add, ip_probe]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos e) (dot_self_re hw)

variable [FeedbackAPI]

section
variable {X : Type} [TopologicalSpace X] {x : X}
    {m n : X → Mat 4 4} {ξ : X → V 3} {w : X → CV Load}

section

variable {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
omit [PrimitivesAPI] [FeedbackAPI]

lemma cont {f : X → U} (cf : ContinuousAt f x) {g : U → V}
    (cg : Continuous g) : ContinuousAt (fun y => g (f y)) x :=
  cg.continuousAt.comp cf

lemma cont₂ {f : X → U} (cf : ContinuousAt f x) {g : X → V}
    (cg : ContinuousAt g x) {h : U → V → W}
    (ch : ContinuousAt (Function.uncurry h) (f x, g x)) :
    ContinuousAt (fun y => h (f y) (g y)) x :=
  ch.comp (f := fun y => (f y,g y)) (cf.prodMk cg)

end

lemma cont_drift (cm : ContinuousAt m x) (hm : Adapt (m x))
    (cn : ContinuousAt n x) (hn : TimeFrame (n x))
    (ck : ContinuousAt ξ x) (hk : ξ x ≠ 0) (cw : ContinuousAt w x) (c) :
    ContinuousAt (fun y => drift (m y) (n y) (ξ y) (w y) c) x := by
  have wt : Continuous partT := continuous_const.matrix_mulVec continuous_id
  have wh : Continuous partH := continuous_const.matrix_mulVec continuous_id
  have a : ContinuousAt (fun y => addition (m y) (ξ y)) x :=
    cont₂ cm ck (PrimitivesAPI.well_addition.cd hm hk).continuousAt
  have b := cont₂ a (cont cw wh) (h := Matrix.mulVec)
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt
  have charge := (cont b (probe (c*ii)).continuous).prodMk
    (cont (cont cw wh) (probe (c*ii)).continuous)
  have h : ContinuousAt (fun y => mixH (m y) (n y) (ξ y) (partH (w y)) (c*ii)) x :=
    cont₂ cn charge (cd_decode hn _).continuousAt
  have div : ContDiff ℝ ∞ (Function.uncurry divergence) := by poly_fam
  have e : Continuous (fun ξ : V 3 => -(2 * eucl ξ)) := by unfold eucl; fun_prop
  exact ((cont ck e).smul (cont (cont cw wt) (probe c).continuous)).prodMk
    (cont₂ ck h div.continuous.continuousAt).neg

lemma cont_form (cm : ContinuousAt m x) (hm : Adapt (m x))
    (cn : ContinuousAt n x) (hn : TimeFrame (n x))
    (ck : ContinuousAt ξ x) (hk : ξ x ≠ 0) (cw : ContinuousAt w x) :
    ContinuousAt (fun y => form (m y) (n y) (ξ y) (w y)) x := by
  have d (c) := cont₂ (cont cw (probe c).continuous) (cont_drift cm hm cn hn ck hk cw c)
    cont_ip.continuousAt
  exact (d 1).add (d ii)

end

open _root_.Filter _root_.Set Metric

structure Stable (m n : Mat 4 4) : Prop where
  frame : TimeFrame n
  unit : ∀ ξ ∈ sphere 0 1, ∀ w ∈ sphere 0 1, form m n ξ w < 0

omit [PrimitivesAPI] [FeedbackAPI] in
lemma nonzero {E : Type} [NormedAddCommGroup E] {x : E} (h : x ∈ sphere 0 1) : x ≠ 0 := by
  rintro rfl; simp at h

lemma stable_near {m} (h : Adapt m) :
    ∀ᶠ p in 𝓝 (m,m), Stable p.1 p.2 := by
  have t : ∀ᶠ p in 𝓝 (m,m), ∀ ξ ∈ sphere 0 1, ∀ w ∈ sphere 0 1, form p.1 p.2 ξ w < 0 := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun ξ hx =>
      (isCompact_sphere ..).eventually_forall_of_forall_eventually fun w hw => ?_
    exact (cont_form (x := (((m,m),ξ),w))
      continuousAt_fst.fst.fst h continuousAt_fst.fst.snd h.toTimeFrame
      continuousAt_fst.snd (nonzero hx) continuousAt_snd).eventually
      (gt_mem_nhds (strict h (nonzero hx) (nonzero hw)))
  exact (t.and (continuousAt_snd.eventually h.toTimeFrame.eventually)).mono fun _ k => ⟨k.2,k.1⟩

variable {Y : Mfd 3} [Pack Y] (b : Auxiliary Y)

def Radius (ε : ℝ) : Prop :=
  ∀ t ∈ slab, ∀ x e, ‖e‖ ≤ ε → Stable (b.m (tx t x)) (b.mNew (tx t x) e)

lemma uniform : ∃ ε > 0, Radius b ε := by
  have k : ∀ᶠ e in 𝓝 (0 : Leg), ∀ p ∈ slab ×ˢ Icc 0 (0+1),
      Stable (b.m (tx p.1 p.2)) (b.mNew (tx p.1 p.2) e) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
    have c : Continuous (fun z : Leg × ℝ × V 3 =>
      (b.m (tx z.2.1 z.2.2), b.mNew (tx z.2.1 z.2.2) z.1)) := by
      have h : Continuous (fun z : Leg × ℝ × V 3 => b.m (tx z.2.1 z.2.2)) :=
        b.m_cd.continuous.comp (continuous_snd.fst.tx continuous_snd.snd)
      have l : ContDiff ℝ ∞ legsMat := by poly_fam
      exact h.prodMk (h.add (l.continuous.comp continuous_fst))
    have d := c.continuousAt (x := (0,p))
    simp only [ContinuousAt, b.mNew_zero] at d
    exact d.eventually (stable_near (b.m_adapt _))
  obtain ⟨ε,he,r⟩ := nhds_basis_closedBall.mem_iff.mp k
  refine ⟨ε,he,fun t ht x e h => ?_⟩
  obtain ⟨n,hn⟩ := exists_grid_Icc 0 x
  have s := r (mem_closedBall_zero_iff.mpr h) (t,x + grid n) ⟨ht,hn⟩
  simpa only [Auxiliary.mNew, b.m_per t x n] using s

variable {b} {q : Trail} {X : Vel} {A : Amp} {ε : ℝ}

omit [PrimitivesAPI] [FeedbackAPI]

lemma Radius.stable (r : Radius b ε) (g : q.Good b X A ε) {t} (ht : t ∈ slab) (x) :
    Stable (b.m (tx t x)) (q.mm b (tx t x)) :=
  r _ ht _ _ (g.small ht x)

lemma Radius.ready (r : Radius b ε) (g : q.Good b X A ε) : q.Ready b X A ε :=
  ⟨g,fun ht x => (r.stable g ht x).frame⟩

def quad (P : MatC Load Load) (w : CV Load) := (star w ⬝ᵥ (P *ᵥ w)).re

lemma form_eq {P : MatC Load Load} {m n ξ w}
    (h : ∀ c, probe c (P *ᵥ w) = drift m n ξ w c) :
    quad P w = form m n ξ w := by
  rw [form, ← h, ← h, ip_probe]
  rfl

lemma quad_positive {P w} (h : 0 < quad P w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < quad (r • P) (s • w) := by
  rw [quad, star_smul, star_trivial, Matrix.smul_mulVec, Matrix.mulVec_smul,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, Complex.smul_re,
    Complex.smul_re, Complex.smul_re]
  exact mul_pos hr (mul_pos hs (mul_pos hs h))

lemma normalized {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (h : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere 0 1 := by
  rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

lemma Radius.dissipative (r : Radius b ε) (g : q.Good b X A ε)
    {a : ℝ → PS 3 → MatC Load Load} (l : HomGood 1 a)
    (i : ∀ t ∈ slab, ∀ z : PS 3, z.2 ≠ 0 → ∀ w c,
      probe c (a t z *ᵥ w) = drift (b.m (tx t z.1)) (q.mm b (tx t z.1)) (b.ξ z.1 z.2) w c) :
    ∀ t ∈ slab, ∀ z : PS 3, z.2 ≠ 0 → ∀ w, quad (a t z) w ≤ 0 := by
  rintro t ht ⟨x,η⟩ hk w
  by_cases hw : w = 0
  · simp [quad, hw]
  by_contra! h
  let R := ‖b.ξ x η‖⁻¹
  have k := b.ξ_ne x hk
  have hr : 0 < R := inv_pos.mpr (norm_pos_iff.mpr k)
  have s := quad_positive h hr (inv_pos.mpr (norm_pos_iff.mpr hw))
  have e := ev_const.mp l.hom t x η hk R hr
  rw [Real.rpow_one] at e
  rw [← e, form_eq (i t ht (x,R • η) (smul_ne_zero hr.ne' hk) _)] at s
  have n : b.ξ x (R • η) ∈ sphere 0 1 := by rw [b.ξ_smul]; exact normalized k
  exact s.not_ge ((r.stable g ht x).unit _ n _ (normalized hw)).le

end Decay

end

end Trail

/-!
## Exact growth and propagation

The stored charges of a smooth trail evolve by the synthesized
first-order subsidiary layer, dissipative on a fixed coframe radius.
Uniqueness via sharp Gårding propagates zero charges; readback then
gives the local result.
-/

open Trail

variable [FIO.API] [QTAPI] [DeliveryAPI] [GeoAPI] [MaxwellAPI] [FeedbackAPI] [PrimitivesAPI]

section
variable {Y : Mfd 3} [Pack Y] {b : Auxiliary Y} {D : Set Y}
  {q : Trail} {X : Vel} {A : Amp} {ε : ℝ}

lemma propagate (r : Decay.Radius b ε) (f : Feedback b X A)
    (g : q.Ready b X A ε) (s : Germinates b q D) :
    clean b q := by
  obtain ⟨P, a, l, flow, top⟩ := g.evolution f
  have d : PathDerivOn Trail.slab (fun t => store Y (cut (q.load b) t))
      (fun t => P t (store Y (cut (q.load b) t))) := by
    intro i t ht
    dsimp only
    rw [flow t ht]
    exact pathDerivOn_store Y g.sound_load.cd Trail.slab i t ht
  have z : ∀ t ∈ Trail.slab, store Y (cut (q.load b) t) = 0 :=
    RF.zero_solution (fun t _ => l.front t)
      (r.dissipative g.toGood l.top top)
      (fitsOn_store Y g.sound_load.cd g.sound_load.per isCompact_Icc)
      d (g.initial_zero s)
  exact fun t ht => ⟨(g.residual_T f).goes ht (z t ht), (g.residual_H f).goes ht (z t ht)⟩

end

variable [SecondAPI] [LiftAPI] [CurvatureAPI] [CoreAPI]

public theorem provideGrow : GrowAPI where
  grow {Y} _ {b} D {L H X A} starter feedback := by
    obtain ⟨ε,pos,radius⟩ := Decay.uniform b
    refine ⟨ε, pos, seed_lift starter ?_⟩
    intro seed reg cert q good start
    have ready := radius.ready good
    have s := ready.germinates reg cert start
    exact ready.result (propagate radius feedback ready s) s

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Reduction.provideGrow

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
