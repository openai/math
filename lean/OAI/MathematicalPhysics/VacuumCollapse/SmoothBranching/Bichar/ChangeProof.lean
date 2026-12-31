module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Pullback of weak ray comparison

Contract `ChangeAPI` proved here.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {C : Change} {h b : Met} {c : Corr} {z : V 4} {U W : Set (V 4)}
variable {s t : ℝ} {e : Phase} {n : ℕ∞ω}
variable {ι : Type*} {l : Filter ι} {Ci : ι → Change} {hi bi : ι → Met} {ci : ι → Corr}

namespace Change
open SmoothBranching.Extensions

/-! ## Momentum correction transfer -/

/-- Fiber correction to target momentum. -/
def momentum (C : Change) (h : Met) : Corr :=
  ⟨C.push (C.metric h), C.back h⟩

namespace Ready

lemma fiber (hh : C.Ready h z) : (C.momentum h).Fiber z where
  left := hh.toAt'.back_push'
  right := hh.toAt'.push_back'
  smul := C.push_smul' _ _

lemma regular (hh : C.Ready h z)
    (hd : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ (n+1) C.f x ∧ ContDiffAt ℝ n C.w x ∧
      ContDiffAt ℝ n h (C.f x)) :
    (C.momentum h).Regular n z := by
  unfold Corr.Regular
  filter_upwards [hh.eventually', hd] with x hh hd
  have hg := C.cd_metric' hd.1 hd.2.1 hd.2.2
  exact ⟨hh.fiber, fun _ hp =>
    ⟨hh.toAt'.cd_push' hd.1 hg hp, hh.toAt'.cd_back' hd.1 hd.2.2 hp⟩⟩

lemma regular_one (hh : C.Ready h z) : (C.momentum h).Regular 1 z := by
  apply hh.regular
  filter_upwards [hh.eventually'] with x hh
  exact ⟨hh.toAt'.cd, hh.toAt'.cd_w, hh.target.cd.of_le (by decide)⟩

lemma toFrame_eq (hh : C.Ready h z) (p : V 3) :
    C.toFrame h z p = (C.w z)⁻¹ • C.push (C.metric h) z p := by
  let := invertibleOfNonzero hh.pos.ne'
  rw [toFrame, frame, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hh.toAt'.det_ne),
    invOf_eq_inv, Matrix.transpose_smul, Matrix.smul_mulVec, smul_comm C.σ, sp_smul]
  rfl

end Ready

lemma ofFrame_eq (C : Change) (h : Met) (z : V 4) (q : V 3) :
    C.ofFrame h z q = C.w z • C.back h z q := by
  rw [ofFrame, frame, Matrix.transpose_smul, Matrix.smul_mulVec, smul_comm C.σ, sp_smul]
  rfl

/-- Conditions to transfer from target chart to source chart,
using the macro metric b. -/
structure Good (C : Change) (h b : Met) (c : Corr) (z : V 4) : Prop where
  ready : C.Ready h z
  macroReady : C.Ready b z
  fiber : c.Fiber (C.f z)

namespace Good

variable (hg : C.Good h b c z)
include hg

lemma symm : C.Good b h c.symm z := ⟨hg.macroReady, hg.ready, hg.fiber.symm⟩

lemma fwd (p : V 3) :
    (C.backCorr b h c).fwd z p =
      C.back b z (c.fwd (C.f z) (C.push (C.metric h) z p)) := by
  have hw := hg.ready.pos
  have hw' := inv_nonneg.mpr hw.le
  simp only [backCorr]
  rw [ofFrame_eq, hg.ready.toFrame_eq, hg.fiber.smul hw', back_smul' _ _ _ hw',
    smul_inv_smul₀ hw.ne']

lemma bwd (p : V 3) :
    (C.backCorr b h c).bwd z p =
      C.back h z (c.bwd (C.f z) (C.push (C.metric b) z p)) :=
  hg.symm.fwd p

lemma eq :
    (((C.momentum h).trans (c.over C.f)).trans (C.momentum b).symm).Agree
      (C.backCorr b h c) z :=
  ⟨(funext hg.fwd).symm, (funext hg.bwd).symm⟩

lemma backFiber : (C.backCorr b h c).Fiber z := by
  have hf : (c.over C.f).Fiber z := ⟨hg.fiber.left, hg.fiber.right, hg.fiber.smul⟩
  exact ((hg.ready.fiber.trans hf).trans hg.macroReady.fiber.symm).congr hg.eq

lemma fwd_dilation {r : ℝ} (hd : C.Dilation z r) :
    (C.backCorr b h c).fwd z = c.fwd (C.f z) := by
  funext p
  rw [hg.fwd, hd.back_eq, hg.ready.toAt'.push_dilation' hd,
    hg.fiber.smul (inv_nonneg.mpr hd.pos.le), smul_inv_smul₀ hd.pos.ne']

end Good

lemma Ready.backRegular (hh : C.Ready h z) (hb : C.Ready b z)
    (hd : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ (n+1) C.f x ∧ ContDiffAt ℝ n C.w x ∧
      ContDiffAt ℝ n h (C.f x) ∧ ContDiffAt ℝ n b (C.f x))
    (hc : c.Regular n (C.f z)) :
    (C.backCorr b h c).Regular n z := by
  have h₁ := hh.regular (hd.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have h₂ := hc.over (hd.mono fun _ h => h.1.of_le (self_le_add_right ..))
  have h₃ := hb.regular (hd.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  apply ((h₁.trans h₂).trans h₃.symm).congr
  filter_upwards [hh.eventually', hb.eventually', hh.cd.continuousAt.eventually hc.eventually]
    with x hh hb hc
  exact Good.eq ⟨hh, hb, hc.fiber⟩

structure Pull (l : Filter ι) (Ci : ι → Change) (C : Change) (h : Met)
    (U W : Set (V 4)) : Prop where
  op : IsOpen U
  maps : MapsTo C.f U W
  ready : ∀ z ∈ U, C.Ready h z
  tends : ∀ z ∈ U, TendsAt 2 l Ci C z

namespace Pull

variable (hp : Pull l Ci C h U W)
include hp

lemma base (hh : BaseLimit l hi h W) :
    BaseLimit l (fun i => (Ci i).metric (hi i)) (C.metric h) U :=
  hh.change hp.op hp.maps hp.ready hp.tends

lemma eventually_ready (hh : BaseLimit l hi h W) (hz : z ∈ U) :
    ∀ᶠ y in l ×ˢ 𝓝 z, (Ci y.1).Ready (hi y.1) y.2 :=
  (hp.ready _ hz).stable' (hp.tends _ hz) hh (hp.maps hz)

lemma eventually_good (hh : BaseLimit l hi h W) (hb : BaseLimit l bi h W)
    (hc : TendsCorr l ci Corr.unit W) (z : V 4) (hz : z ∈ U) :
    ∀ᶠ y in l ×ˢ 𝓝 z, (Ci y.1).Good (hi y.1) (bi y.1) (ci y.1) y.2 := by
  filter_upwards [hp.eventually_ready hh hz, hp.eventually_ready hb hz,
    (tendsto_fst.prodMk (hp.tends _ hz).map.tendsto).eventually
      (hc.eventually_regular _ (hp.maps hz))] with y hh hb hc
  exact ⟨hh, hb, hc.fiber⟩

lemma tends_momentum (hh : BaseLimit l hi h W) :
    TendsCorr l (fun i => (Ci i).momentum (hi i)) (C.momentum h) U := by
  refine tendsCorr_of_vertical (fun _ hz => (hp.ready _ hz).regular_one)
    (fun _ hz => (hp.eventually_ready hh hz).mono fun _ h => h.regular_one) ?_
  intro z hz p hn
  have ht := hp.tends _ hz
  exact (hp.ready _ hz).toAt'.tends_push_vert (Ci := Ci ∘ Prod.fst)
    (gi := fun y => (Ci y.1).metric (hi y.1))
    (ht.tendsto_σ.comp tendsto_fst) ht.tends_jac.tendsto
    ((hp.base hh).metric _ hz).tendsto hn

lemma corr (hh : BaseLimit l hi h W) (hb : BaseLimit l bi h W)
    (hc : TendsCorr l ci Corr.unit W) :
    TendsCorr l (fun i => (Ci i).backCorr (bi i) (hi i) (ci i)) Corr.unit U := by
  have h₁ := hp.tends_momentum hh
  have h₂ := hc.over (fun _ hz => (hp.tends _ hz).map.of_le (by decide)) hp.maps
  have h₃ := hp.tends_momentum hb
  apply ((h₁.trans h₂).trans h₃.symm).congr_local
  · intro z hz
    filter_upwards [(hp.ready _ hz).eventually'] with x hh
    exact hh.fiber.cancel_rel Corr.unit
  · exact fun z hz => (hp.eventually_good hh hb hc z hz).mono fun _ h => h.eq

end Pull

/-! ## How flows transfer -/

abbrev Input := ℝ × Phase × ℝ

/-- Lift source ray input and a candidate terminal position
to target ray input. Uses a macro metric. -/
def lift (C : Change) (b : Met) (y : Input × V 3) : Input :=
  (C.time (tx y.1.1 y.1.2.1.1), C.phase (C.metric b) y.1.1 y.1.2.1,
    C.time (tx y.1.2.2 y.2))

/-- Error test for that terminal position. -/
def err (C : Change) (b : Met) (F : Input → V 3) (y : Input × V 3) : V 3 :=
  sp (C.f (tx y.1.2.2 y.2)) - F (C.lift b y)

/-- Reconstruct source terminal phase via target flow. -/
def down (C : Change) (b : Met) (F : Input → Phase) (y : Input × V 3) : Phase :=
  (y.2, C.back b (tx y.1.2.2 y.2) (F (C.lift b y)).2)

/-- Transfer identity for a candidate terminal phase. -/
structure Joins (C : Change) (b : Met) (F : Input → Phase) (a : Input) (d : Phase) : Prop where
  ready : C.Ready b (tx a.2.2 d.1)
  eq : F (C.lift b (a, d.1)) = C.phase (C.metric b) a.2.2 d

variable {F : Input → Phase} {a : Input} {d : Phase} {x : V 3}

namespace Joins

variable (hj : C.Joins b F a d)
include hj

lemma zero : C.err b (Prod.fst ∘ F) (a, d.1) = 0 :=
  sub_eq_zero.mpr (congrArg Prod.fst hj.eq.symm)

lemma full : C.down b F (a, d.1) = d := by
  rw [down, hj.eq, phase]
  exact Prod.ext rfl (hj.ready.toAt'.back_push' d.2)

lemma proj :
    normed (C.down b (normed ∘ F) (a, d.1)) = normed d := by
  conv => rhs; rw [← hj.full]
  unfold down
  set q := (F (C.lift b (a, d.1))).2
  change normed (d.1, C.back b _ ((rad q)⁻¹ • q)) = _
  by_cases he : q = 0
  · rw [he, smul_zero]
  have hr := inv_pos.mpr (rad_pos_iff.mpr he)
  rw [back_smul' _ _ _ hr.le]
  exact normed_rescale hr (d.1, _)

lemma unique {d' : Phase} (hj' : C.Joins b F a d') (hx : d.1 = d'.1) :
    d = d' := hj.full.symm.trans (hx ▸ hj'.full)

end Joins

lemma Good.undress (hg : C.Good h b c (tx s e.1)) :
    c.undress (C.time (tx s e.1)) (C.phase (C.metric b) s e) =
      C.phase (C.metric h) s ((C.backCorr b h c).undress s e) := by
  refine Prod.ext rfl ?_
  rw [Corr.undress_snd, tx_phase]
  simp only [phase, Corr.undress_snd, Corr.undress_fst]
  rw [hg.bwd, hg.ready.toAt'.push_back']

lemma Good.dress (hg : C.Good h b c (tx s e.1)) :
    c.dress (C.time (tx s e.1)) (C.phase (C.metric h) s e) =
      C.phase (C.metric b) s ((C.backCorr b h c).dress s e) :=
  hg.symm.undress

section
variable [CurvatureAPI] [ConformalAPI]

lemma joins_raw (ht : Through (C.metric h) U s e t)
    (hr : ∀ z ∈ U, C.Ready h z) :
    C.Joins h (inputs (ray h)) (s, e, t) (ray (C.metric h) s e t) where
  ready := hr _ ht.finish
  eq := (ht.map_ray fun z hz => (hr z hz).toAt').2

lemma lift_through (ht : Through (C.metric h) U s e t)
    (hr : ∀ z ∈ U, C.Ready h z) (hm : MapsTo C.f U W) :
    C.lift h ((s, e, t), (ray (C.metric h) s e t).1) ∈ throughSet h W :=
  (ht.map_ray fun z hz => (hr z hz).toAt').1.mono hm.image_subset

lemma joins_corr
    (ht : Through (C.metric h) {z | C.Good h b c z}
      s ((C.backCorr b h c).undress s e) t) :
    C.Joins b (inputs (cRay h c)) (s, e, t)
      (cRay (C.metric h) (C.backCorr b h c) s e t) := by
  have hs : C.Good h b c (tx s e.1) := ht.start
  have he : C.Good h b c _ := ht.finish
  have hmap := (ht.map_ray fun _ hz => (Good.ready hz).toAt').2
  refine ⟨he.macroReady, ?_⟩
  change c.dress _ (ray h _ (c.undress _ _) _) = _
  simp only [lift]
  rw [hs.undress]
  exact (congrArg (c.dress _) hmap).trans he.dress

end

/-! ## Continuity -/

structure Local (n : ℕ∞ω) (l : Filter ι) (Ci : ι → Change) (C : Change)
    (bi : ι → Met) (h : Met) (z : V 4) : Prop where
  ready : C.Ready h z
  tends : TendsAt n l Ci C z
  target : TendsCAt n l bi h (C.f z)

lemma Pull.localAt (hp : Pull l Ci C h U W) (hn : n ≤ 2)
    (hb : TendsCOn n l bi h W) (hz : z ∈ U) :
    Local n l Ci C bi h z :=
  ⟨hp.ready _ hz, (hp.tends _ hz).of_le hn, hb _ (hp.maps hz)⟩

lemma Ready.localAt (hr : C.Ready h z) (l : Filter ι) :
    Local 1 l (fun _ => C) C (fun _ => h) h z :=
  ⟨hr, hr.fixed.of_le (by decide), (hr.target.cd.of_le (by decide)).tendsCAt⟩

namespace Local

lemma map (hz : Local n l Ci C bi h z) :
    TendsCAt n l (fun i => (Ci i).f) C.f z :=
  hz.tends.map.of_le (self_le_add_right ..)

lemma phase (hz : Local n l Ci C bi h (tx s e.1)) (he : e.2 ≠ 0) :
    TendsCAt n l (fun i y => (Ci i).phase ((Ci i).metric (bi i)) y.1 y.2)
      (fun y => C.phase (C.metric h) y.1 y.2) (s, e) := by
  have hv := (contDiffAt_fst.tx contDiffAt_snd.fst).tendsCAt (x := (s, e)) (l := l) (n := n)
  have hp := hz.ready.toAt'.tends_push hz.tends (C.tends_metric' hz.tends hz.target) he
  exact ((hv.andThen hz.map).clm (spCLM 3)).prodMk ((hv.prodMk tendsCAt_snd.snd).andThen hp)

private lemma endpoint (n : ℕ∞ω) (l : Filter ι) (a : Input) (x : V 3) :
    TendsCAt n l (fun _ y => tx y.1.2.2 y.2) (fun y => tx y.1.2.2 y.2) (a, x) :=
  (contDiffAt_fst.snd.snd.tx contDiffAt_snd).tendsCAt

variable (hs : Local n l Ci C bi h (tx a.1 a.2.1.1)) (he : a.2.1.2 ≠ 0)
  (hx : Local n l Ci C bi h (tx a.2.2 x))
include hs he hx

lemma lift :
    TendsCAt n l (fun i => (Ci i).lift (bi i)) (C.lift h) (a, x) := by
  have ha := tendsCAt_fst (p := (a, x)) (n := n) (l := l)
  have hv := (contDiffAt_fst.fst.tx contDiffAt_fst.snd.fst.fst).tendsCAt
    (x := (a, x)) (n := n) (l := l)
  exact ((hv.andThen hs.map).apply 0).prodMk
    (((ha.fst.prodMk ha.snd.fst).andThen (hs.phase he)).prodMk
      (((endpoint n l a x).andThen hx.map).apply 0))

lemma err {G : Input → V 3} {Gi : ι → Input → V 3}
    (hg : TendsCAt n l Gi G (C.lift h (a, x))) :
    TendsCAt n l (fun i => (Ci i).err (bi i) (Gi i)) (C.err h G) (a, x) :=
  (((endpoint n l a x).andThen hx.map).clm (spCLM 3)).sub ((hs.lift he hx).andThen hg)

lemma down {Fi : ι → Input → Phase}
    (hf : TendsCAt n l Fi F (C.lift h (a, x))) (hf' : (F (C.lift h (a, x))).2 ≠ 0) :
    TendsCAt n l (fun i => (Ci i).down (bi i) (Fi i)) (C.down h F) (a, x) :=
  tendsCAt_snd.prodMk
    (((endpoint n l a x).prodMk ((hs.lift he hx).andThen hf).snd).andThen
      (hx.ready.toAt'.tends_back hx.tends hx.target hf'))

end Local

/-! ## The final-position equation -/

/-- Solving for final position at given slice time: intersection
is transverse by spacelikeness. -/
lemma At.invertible_position {g : Met} (ha : C.At g h (tx t x))
    {f : ℝ → V 3} {v : V 3} (hf : HasDerivAt f v (C.time (tx t x)))
    (hv : bil (h (C.f (tx t x))) (tx 1 v) (tx 1 v) = 0) :
    (fderiv ℝ (fun y => sp (C.f (tx t y)) - f (C.time (tx t y))) x).IsInvertible := by
  have hd := (txCLE 3).hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have dj := (ha.cd.differentiableAt (by decide)).hasFDerivAt.comp x hd
  have ds := (spCLM 3).hasFDerivAt.comp x dj
  have dt := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.comp x dj
  have derr := ds.sub (hf.hasFDerivAt.comp x dt)
  refine invertible_of_injective ((injective_iff_map_eq_zero _).mpr fun u hu => ?_)
  have de : HasFDerivAt (fun y => sp (C.f (tx t y)) - f (C.time (tx t y))) _ x := derr
  rw [de.fderiv] at hu
  let w := fderiv ℝ C.f (tx t x) (tx 0 u)
  change sp w - w 0 • v = 0 at hu
  have he : w = w 0 • tx 1 v := by
    rw [← tx_smul, mul_one, ← sub_eq_zero.mp hu, tx_sp]
  have hz : bil (g (tx t x)) (tx 0 u) (tx 0 u) = 0 := by
    unfold w at he
    rw [ha.jac_bil, jac_mulVec, he, bil_smul_left, bil_smul_right, hv]
    simp
  rw [← sp_tx 0 u, ha.source.sliced.spacelikeTime _ hz.le rfl, sp_zero]

variable [CurvatureAPI] [ConformalAPI]

def raw (h : Met) := inputs (ray h)

/-- Bundle a limiting segment. -/
structure Segment (C : Change) (h : Met) (U W : Set (V 4)) (a : Input) : Prop where
  op : IsOpen U
  maps : MapsTo C.f U W
  ready : ∀ z ∈ U, C.Ready h z
  through : Through (C.metric h) U a.1 a.2.1 a.2.2

namespace Segment

variable (hs : Segment C h U W a)
include hs

lemma joins : C.Joins h (raw h) a (raw (C.metric h) a) :=
  joins_raw hs.through hs.ready

lemma lift : C.lift h (a, (raw (C.metric h) a).1) ∈ throughSet h W :=
  lift_through hs.through hs.ready hs.maps

lemma lives :
    Lives h (C.time (tx a.1 a.2.1.1)) (C.phase (C.metric h) a.1 a.2.1)
      (C.time (tx a.2.2 (raw (C.metric h) a).1)) :=
  Through.lives hs.lift

lemma invertible :
    (fderiv ℝ (fun x => C.err h (Prod.fst ∘ raw h) (a, x))
      (raw (C.metric h) a).1).IsInvertible := by
  let z := tx a.2.2 (raw (C.metric h) a).1
  let d := raw h (C.lift h (a, (raw (C.metric h) a).1))
  have he : tx (C.time z) d.1 = C.f z := by
    rw [show d = _ from hs.joins.eq]
    exact tx_sp _
  refine hs.joins.ready.toAt'.invertible_position hs.lives.deriv.fst ?_
  change bil (h (C.f z)) _ _ = 0
  rw [← he]
  exact tang_null hs.lives.finish.1.sliced hs.lives.finish.2

omit [CurvatureAPI] [ConformalAPI] in
lemma eventually : ∀ᶠ y in 𝓝 a, Segment C h U W y :=
  (hs.through.eventually hs.op).mono fun _ ht => ⟨hs.op, hs.maps, hs.ready, ht⟩

/-- Neighborhood of each candidate terminal phase where transfer
can only give the true ray. -/
structure Probe (C : Change) (h : Met) (U W : Set (V 4)) (a : Input) (d : Phase) : Prop where
  phase : (a.2.2, d) ∈ phaseOver U
  lift : C.lift h (a, d.1) ∈ throughSet h W
  unique : C.Joins h (raw h) a d → raw (C.metric h) a = d

lemma probe (hw : IsOpen W) :
    ∀ᶠ y in 𝓝 (a, raw (C.metric h) a), Probe C h U W y.1 y.2 := by
  let d := raw (C.metric h) a
  have hp : Tendsto id (𝓝 (a, d)) _ := tendsto_id
  have ha := hp.fst_nhds
  have hph := ha.snd_nhds.snd_nhds.prodMk_nhds hp.snd_nhds
  have hx := ha.prodMk_nhds hp.snd_nhds.fst_nhds
  have hd : ContinuousAt (raw (C.metric h)) a := hs.through.lives.cd1.continuousAt
  have hx' := ha.prodMk_nhds (hd.fst.tendsto.comp ha)
  have h₁ := (hs.ready _ hs.through.start).localAt (pure ())
  have he := hs.through.lives.start.2
  have h₂ := hs.joins.ready.localAt (pure ())
  have hl := (h₁.lift (a := a) he h₂).contDiffAt.continuousAt.tendsto.comp hx
  have hf : ContDiffAt ℝ 1 (Prod.fst ∘ raw h) (C.lift h (a, d.1)) := hs.lives.cd1.fst
  obtain ⟨_, _, _, _, _, _, _, hu⟩ :=
    (h₁.err he h₂ hf.tendsCAt).exists_implicit le_rfl hs.joins.zero hs.invertible
  filter_upwards [ha.eventually hs.eventually, hx.eventually hu, hx'.eventually hu,
    hph.eventually ((isOpen_phaseOver hs.op).eventually_mem hs.through.phase_finish),
    hl.eventually (Through.eventually hs.lift hw)] with y ht h h' hph hl
  exact ⟨hph, hl, fun hj => ht.joins.unique hj ((h' ht.joins.zero).trans (h hj.zero).symm)⟩

omit [CurvatureAPI] [ConformalAPI] in
lemma sub {u : ℝ} (hu : u ∈ uIcc a.1 a.2.2) : Segment C h U W (a.1, a.2.1, u) :=
  ⟨hs.op, hs.maps, hs.ready, hs.through.sub hu⟩

lemma compact (hw : IsOpen W) :
    ∃ K : Set (ℝ × Phase), IsCompact K ∧
      graphRay (C.metric h) a.1 a.2.1 a.2.2 ⊆ interior K ∧
      ∀ q ∈ K, Probe C h U W (a.1, a.2.1, q.1) q.2 := by
  let P : Set (ℝ × Phase) := {q | Probe C h U W (a.1, a.2.1, q.1) q.2}
  have hp : graphRay (C.metric h) a.1 a.2.1 a.2.2 ⊆ interior P := by
    rw [graphRay_subset_iff]
    intro u hu
    refine mem_interior_iff_mem_nhds.mpr ?_
    have hc : Continuous (fun q : ℝ × Phase => ((a.1, a.2.1, q.1), q.2)) := by fun_prop
    exact (hc.continuousAt (x := (u, ray _ _ _ u))).eventually ((hs.sub hu).probe hw)
  obtain ⟨K, hK, hk, hsub⟩ :=
    exists_compact_between hs.through.lives.isCompact_graph isOpen_interior hp
  exact ⟨K, hK, hk, fun q hq => show q ∈ P from interior_subset (hsub hq)⟩

end Segment

/-! ## Zeroth order -/

namespace Pull

variable (hp : Pull l Ci C h U W)
include hp

omit [CurvatureAPI] [ConformalAPI] in
lemma segment (ht : a ∈ throughSet (C.metric h) U) : Segment C h U W a :=
  ⟨hp.op, hp.maps, hp.ready, ht⟩

omit [CurvatureAPI] [ConformalAPI] in
lemma unique (hh : Lite l hi h W) (hs : (a.1, a.2.1) ∈ phaseOver U)
    (hd : Segment.Probe C h U W a d)
    {α : Type*} {m : Filter α} {r : α → ι} {aj : α → Input} {dj : α → Phase}
    (hr : Tendsto r m l) (ha : Tendsto aj m (𝓝 a)) (hdj : Tendsto dj m (𝓝 d))
    (hf : ∃ᶠ j in m, (Ci (r j)).Joins (hi (r j)) (raw (hi (r j))) (aj j) (dj j)) :
    raw (C.metric h) a = d := by
  have ls := hp.localAt (by decide) hh.metric hs.1
  have ld := hp.localAt (by decide) hh.metric hd.phase.1
  have hl := ls.lift hs.2 ld
  have hf₁ := (hl.andThen (hh.flow _ hd.lift)).tendsto
  have hf₂ := (ld.phase hd.phase.2).tendsto
  refine hd.unique ⟨ld.ready, ?_⟩
  exact tendsto_nhds_unique_of_frequently_eq (hf₁.comp (hr.prodMk (ha.prodMk_nhds hdj.fst_nhds)))
    (hf₂.comp (hr.prodMk (ha.snd_nhds.snd_nhds.prodMk_nhds hdj)))
    (hf.mono fun _ h => h.eq)

omit hp in
private lemma reaches_joins {K : Set (ℝ × Phase)} {q : ℝ × Phase}
    (hf : Reaches (C.metric h) s e K q)
    (hr : ∀ x ∈ K, C.Ready h (tx x.1 x.2.1)) :
    C.Joins h (raw h) (s, e, q.1) q.2 := by
  have htr : Through (C.metric h) {z | C.Ready h z} s e q.1 :=
    ⟨hf.1, fun _ hv => hr _ (graphRay_subset_iff.mp hf.2.1 _ hv)⟩
  rw [← hf.2.2]
  exact joins_raw htr (fun _ h => h)

omit hp [CurvatureAPI] [ConformalAPI] in
private lemma liteAt_of_unique {K : Set (ℝ × Phase)}
    (hb : BaseLimit l hi h U)
    (hK : IsCompact K) (hk : graphRay h s e t ⊆ interior K) (hs : K ⊆ phaseOver U)
    (hu : ∀ q ∈ K,
      (∃ᶠ y in (l ×ˢ 𝓝 (s, e, t)) ×ˢ 𝓝 q, Reaches (hi y.1.1) y.1.2.1 y.1.2.2.1 K y.2) →
      ray h s e q.1 = q.2) :
    LiteAt l hi h s e t := by
  have hd : ∀ᶠ i in l, K ⊆ domain (hi i) :=
    hK.eventually_all fun q hq => hb.eventually_domain _ (hs hq)
  have ha := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  have he := tendsto_of_unique (gi := hi ∘ Prod.fst) ha.fst_nhds
    ha.snd_nhds.fst_nhds ha.snd_nhds.snd_nhds hK hk (tendsto_fst.eventually hd)
    (fun q hq _ => hu q hq)
  exact ⟨he.1, he.2⟩

lemma lite (hh : Lite l hi h W) :
    Lite l (fun i => (Ci i).metric (hi i)) (C.metric h) U := by
  have hb := hp.base hh.toBaseLimit
  apply lite_of_at hb
  intro s e t ht
  obtain ⟨K, hK, hk, hu⟩ := (hp.segment (a := (s, e, t)) ht).compact hh.op
  have hr : ∀ᶠ i in l, ∀ q ∈ K, (Ci i).Ready (hi i) (tx q.1 q.2.1) := by
    refine hK.eventually_all fun q hq => ?_
    have hx := tendsto_snd (f := l) (g := 𝓝 q)
    exact (tendsto_fst.prodMk (tendsto_tx₄ hx.fst_nhds hx.snd_nhds.fst_nhds)).eventually
      (hp.eventually_ready hh.toBaseLimit (hu q hq).phase.1)
  have ha := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  apply liteAt_of_unique hb hK hk (fun q hq => (hu q hq).phase)
  intro q hq hf
  have hi' := (tendsto_fst (f := l) (g := 𝓝 (s, e, t))).comp (tendsto_fst (g := 𝓝 q))
  have ha' := ha.comp (tendsto_fst (g := 𝓝 q))
  refine hp.unique (a := (s, e, q.1)) hh ht.phase_start (hu q hq) hi'
    (ha'.fst_nhds.prodMk_nhds
      (ha'.snd_nhds.fst_nhds.prodMk_nhds tendsto_snd.fst_nhds))
    tendsto_snd.snd_nhds ?_
  exact (hf.and_eventually (hi'.eventually hr)).mono fun _ h => reaches_joins h.1 h.2

end Pull

/-! ## Higher comparison

Once C⁰ convergence is known on both sides, the terminal-position
equation lifts to higher convergence. Then reconstruct the terminal
momentum in corrected coordinates. In projective comparison,
everything is computed without needing unprojected convergence.
-/

/-- A transfer problem at an input a. Target and source flows correspond
via macro-metric momentum maps there. We will apply this with flows in
corrected coordinates. -/
structure Transfer (n : ℕ∞ω) (l : Filter ι) (Ci : ι → Change) (C : Change)
    (bi : ι → Met) (h : Met) (U W : Set (V 4))
    (F G : ι → Input → Phase) (a : Input) : Prop where
  one : 1 ≤ n
  segment : Segment C h U W a
  start : Local n l Ci C bi h (tx a.1 a.2.1.1)
  finish : Local n l Ci C bi h (tx a.2.2 (raw (C.metric h) a).1)
  position : Tendsto (fun y => (G y.1 y.2).1) (l ×ˢ 𝓝 a) (𝓝 (raw (C.metric h) a).1)
  joins : ∀ᶠ y in l ×ˢ 𝓝 a, (Ci y.1).Joins (bi y.1) (F y.1) y.2 (G y.1 y.2)

namespace Transfer

variable {F G : ι → Input → Phase} (ht : Transfer n l Ci C bi h U W F G a)
include ht

lemma tends_pos
    (hf : TendsCAt n l (fun i => Prod.fst ∘ F i) (Prod.fst ∘ raw h)
      (C.lift h (a, (raw (C.metric h) a).1))) :
    TendsCAt n l (fun i => Prod.fst ∘ G i) (Prod.fst ∘ raw (C.metric h)) a := by
  have hl := ht.segment.through.lives
  exact (ht.start.err hl.start.2 ht.finish hf).implicit ht.one ht.segment.invertible ht.position
    hl.cd1.continuousAt.fst (ht.joins.mono fun _ h => h.zero)
    (ht.segment.eventually.mono fun _ h => h.joins.zero)

lemma full
    (hf : TendsCAt n l F (raw h) (C.lift h (a, (raw (C.metric h) a).1))) :
    TendsCAt n l G (raw (C.metric h)) a := by
  have hx := tendsCAt_id.prodMk (ht.tends_pos hf.fst)
  have hd := ht.start.down ht.segment.through.lives.start.2 ht.finish hf ht.segment.lives.finish.2
  exact (hx.andThen hd).congr (ht.joins.mono fun _ h => h.full)
    (ht.segment.eventually.mono fun _ h => h.joins.full)

lemma proj
    (hf : TendsCAt n l (fun i => normed ∘ F i) (normed ∘ raw h)
      (C.lift h (a, (raw (C.metric h) a).1))) :
    TendsCAt n l (fun i => normed ∘ G i) (normed ∘ raw (C.metric h)) a := by
  have hx := tendsCAt_id.prodMk (ht.tends_pos hf.fst)
  have he := ht.segment.lives.p_rev.start.2
  have hd := ht.start.down ht.segment.through.lives.start.2 ht.finish hf he
  refine (hx.andThen (hd.post (cd_normed ?_))).congr
    (ht.joins.mono fun _ h => h.proj) (ht.segment.eventually.mono fun _ h => h.joins.proj)
  exact ht.finish.ready.toAt'.back_ne' he

end Transfer

namespace Pull

variable (hp : Pull l Ci C h U W)
include hp

lemma transfer (hh : Lite l hi h W) (hc : TendsCorr l ci Corr.unit W)
    (hb : BaseLimit l bi h W) (hb' : TendsCOn 1 l bi h W)
    (ht : a ∈ throughSet (C.metric h) U) :
    Transfer 1 l Ci C bi h U W (fun i => inputs (cRay (hi i) (ci i)))
      (fun i => inputs (cRay ((Ci i).metric (hi i)) ((Ci i).backCorr (bi i) (hi i) (ci i)))) a := by
  have hl := hp.lite hh
  have hd := hp.corr hh.toBaseLimit hb hc
  have hg := hp.eventually_good hh.toBaseLimit hb hc
  have hs := hp.segment ht
  refine ⟨le_rfl, hs, hp.localAt (by decide) hb' hs.through.start,
    hp.localAt (by decide) hb' hs.through.finish,
    (hl.c_full hd a ht).tendsto.fst_nhds, ?_⟩
  have he := hl.eventually_corrected_sets hd hs.through
    (W := fun i => {z | (Ci i).Good (hi i) (bi i) (ci i) z})
    (fun _ hu => hg _ (hs.through.mem _ hu))
  exact he.mono fun _ h => joins_corr h

lemma weak (hh : Weak l hi ci h W) (hb : BaseLimit l bi h W) (hb' : TendsCOn 1 l bi h W) :
    Weak l (fun i => (Ci i).metric (hi i))
      (fun i => (Ci i).backCorr (bi i) (hi i) (ci i)) (C.metric h) U where
  toLite := hp.lite hh.toLite
  corr := hp.corr hh.toBaseLimit hb hh.corr
  proj := by
    intro a ha
    have ht := hp.transfer hh.toLite hh.corr hb hb' ha
    exact ht.proj (hh.proj _ ht.segment.lift)

lemma plus (hh : Plus l hi ci h W) (hb : BaseLimit l bi h W) (hb' : TendsCOn 1 l bi h W) :
    Plus l (fun i => (Ci i).metric (hi i))
      (fun i => (Ci i).backCorr (bi i) (hi i) (ci i)) (C.metric h) U where
  toWeak := hp.weak hh.toWeak hb hb'
  full := by
    intro a ha
    have ht := hp.transfer hh.toLite hh.corr hb hb' ha
    exact ht.full (hh.full _ ht.segment.lift)

end Pull

end Change

open Change

theorem provideChangeAPI [CurvatureAPI] [ConformalAPI] : ChangeAPI where
  eventually := At.eventually'
  inverse ha := ha.inverse'
  jac_unit ha := isUnit_iff_ne_zero.mpr ha.det_ne
  pull_jac := At.pull_jac'
  oriented ha := ha.oriented'
  wav_push := At.wav_push'
  wav_back := At.wav_back'
  back_push := At.back_push'
  push_back := At.push_back'
  push_smul _ := push_smul' _ _ _
  back_smul _ := back_smul' _ _ _
  push_ne ha := ha.push_ne'
  back_ne ha := ha.back_ne'
  tang_push ha := ha.tang_push'
  push_inverse ha := ha.push_inverse'
  cd_push := fun ha _ hf hg _ hp => ha.cd_push' hf hg hp
  cd_back := fun ha _ hf hg _ hp => ha.cd_back' hf hg hp
  push_dilation ha := ha.push_dilation'
  back_dilation := fun _ _ hd => hd.back_eq _
  map ht ha := (ht.map_ray ha).1
  ray_map ht ha := (ht.map_ray ha).2
  strictMono_time := Through.strictMono_time'
  toAt := Ready.toAt'
  eventually_ready := Ready.eventually'
  backCorr_eq := fun hh _ hb _ hc =>
    let hg := Good.mk hh hb hc
    ⟨funext hg.fwd, funext hg.bwd⟩
  backCorr_dilation := fun hh _ hb _ hc _ hd =>
    let hg := Good.mk hh hb hc
    ⟨hg.fwd_dilation hd, hg.symm.fwd_dilation hd⟩
  backCorr_regular := fun hh _ hb _ hcd _ hc => hh.backRegular hb hcd hc
  cd_metric := fun C _ _ _ => C.cd_metric'
  tends_metric := fun C _ _ _ _ _ _ _ => C.tends_metric'
  stable := fun ha _ _ _ _ _ => ha.stable'
  changeLite := fun ht _ _ ho hm hr _ hc => (Pull.mk ho hm hr hc).lite ht
  changeWeak := fun ht _ _ ho hm hr _ hc _ => (Pull.mk ho hm hr hc).weak ht
  changePlus := fun ht _ _ ho hm hr _ hc _ => (Pull.mk ho hm hr hc).plus ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Bichar.provideChangeAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
