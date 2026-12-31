module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Facts
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Three.GPredCore

/-!
# Observation and control in the processor

## Decoding for the encounter theorem

The specification at normalized base points implies the one in
ordinary base coordinates. Here the index is just the size and
setting.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI
open Filter NC
open scoped FastCore

attribute [local irreducible] Bus.encode

variable {D : Dim}

/-- Array at a physical base, obtained by packing. -/
def physicalBus (S : Setup D) (k : Knobs) (j : ℝ)
    (obs : D.Sensor → NGerm D (Setting.ctx S k).l ℝ) : BusFn D :=
  fun ws n s e b =>
    bus k (Setting.ctx S k) obs (n, s) (S.pack j k n s ws e b)

variable {S : Setup D} {k : Knobs} {j : ℝ}
    {obs : D.Sensor → NGerm D (Setting.ctx S k).l ℝ}

/-- Identification with the bus of the realized processor. -/
theorem physicalBus_eq (n : ℕ) (s : Setting D) (m : CJ.Model D.d D.NB)
    (hm : ∀ i < D.sensorCount, m.obs i = (obs (D.sensor i)).rep (n, s)) :
    ∀ ws, physicalBus S k j obs ws n s = ND.packedBus S k j D.sensorCount n s m ws := by
  intro ws
  funext e b
  let p := S.pack j k n s ws e b
  have h : (fun i : Fin D.sensorCount => (obs (D.sensor i)).rep (n, s) p)
      = fun i : Fin D.sensorCount => m.obs i p :=
    funext fun i : Fin D.sensorCount => congrFun (hm i i.isLt).symm p
  exact congrArg (Bus.encode (k.binDepth n)) h

theorem Readout.busDecode
    (h : Readout k (Setting.ctx S k) (fun i => S.nb j k i.1 i.2) obs)
    (microcode : ℕ) : BusDecode S k j microcode (physicalBus S k j obs) where
  size _ _ := by
    filter_upwards [ceil_mul_small D.sensorCount k.bin 1] with n hn
    intro s _ ws e b _
    exact le_trans (Bus.size_encode _ _) hn
  predict K hK B hB := by
    intro β T w y hn hw rel
    let i (a : β) := (T.n a, (w a).1)
    have ext := Setting.ext_ctx hn hw.fst (rel.mono fun _ r => r.1.toGood)
    obtain ⟨M, hM, sm, mem⟩ := Setup.compact_zeroQ hK
    have ha : ∀ᶠ a in T.l, ∃ p : D.NB,
        Admissible k (Setting.ctx S k) M B (i a) p (w a).2.2 ∧
        (w a).2.1 = bus k (Setting.ctx S k) obs (i a) p ∧
        y a = (S.nb j k (i a).1 (i a).2).cf p := by
      refine rel.mono fun a r => ?_
      obtain ⟨hr, ws, e, b, hb, eb, ey, g⟩ := r
      have hwid : k.decodeWidth (T.n a) ≤ scaleL (T.n a) ^ (-2 * k.A) :=
        Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) <|
          mul_le_mul_of_nonneg_right (by norm_num) (k.lo_pos _).le
      refine ⟨S.pack j k (T.n a) (w a).1 ws e b,
        ⟨rfl, mem j k _ _ hr.toGood _ (hb.pack_mem hwid), ?_⟩, eb, ?_⟩
      · rw [Setup.pack_eq]
        rw [ey] at g
        exact g
      · change _ = (S.nb j k (T.n a) (w a).1).cf _
        rw [Setup.pack, (S.nb_pos ..).cf_pack, S.nb_phys]
        exact ey
    obtain ⟨p, hp⟩ := Filter.skolem.mp ha
    let e : Extension (Setting.ctx S k) :=
      ⟨β, i, T.l, T.inp, T.small, ext.tendsto, ext.inp⟩
    obtain ⟨f, hf, he⟩ := h _ hM sm B hB e p (fun a => (w a).2.2)
      (hp.mono fun _ r => r.1)
      (hw.snd.fst.congr (hp.mono fun _ r => r.2.1)) hw.snd.snd
    refine ⟨f, hf, (hp.and he).mono fun _ r => ?_⟩
    rw [r.1.2.2]
    exact r.2

end OAI.MathematicalPhysics.NewtonianGravity.Three.CI

end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit
open Filter Dim NC Asymptotics
open scoped FastCore Topology

variable {D : Dim} {S : Setup D}

/-- Everything that may vary as later parameters increase.
We need attainment of predictors for all bounded
environments (even after choosing knobs and kit).
We include this choice in the world too, letting
the predictor itself depend on this choice. -/
private structure World (D : Dim) where
  S : Setup D
  k : Knobs
  strong : k.Strong
  K : Kit S k
  A : D.Env
  bounded : D.Bounded S.idx A
  B : ℝ

attribute [local instance] World.strong

private abbrev C (w : World D) := ctx w.S w.k

private def outer (D : Dim) : Outer (World D) where
  l := comap (fun w => w.k.hi 23000) atTop
  diag := ⟨_, tendsto_nat_ceil_atTop.comp tendsto_comap⟩

private theorem slack {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ∀ᶠ w in (outer D).l, w.k.lo 23000 ≤ r ∧ p ≤ w.k.hi 23000 := by
  have t : Tendsto (fun w => w.k.hi 23000) (outer D).l atTop := tendsto_comap
  simp_rw [Knobs.lo_eq_inv]
  exact (t.inv_tendsto_atTop.eventually (ge_mem_nhds hr)).and (t.eventually_ge_atTop p)

variable {ι : Type} {T : Late (World D) ι} {ρ : ι → Row D}

/-- A valid test row for each instance. -/
private structure Test (T : Late (World D) ι) (ρ : ι → Row D) : Prop where
  parameters : T.outer = (Kit.outer D).l
  rate : T.rate = 1
  row : ∀ᶠ w in T.outer, Tendsto ρ (T.fiber w) (C w).l
  size : ∀ i, (ρ i).1 = T.n i
  free : Free T (fun i => (ρ i).2)

private theorem Test.valid (h : Test T ρ) :
    (outer D).Valid C T (fun i => ⟨T.proj i, ρ i⟩) where
  outer := h.parameters.le
  rate := h.rate
  size := .of_forall h.size
  inp := h.free
  index := h.row.mono fun w hw => by
    let j : Row D → (Σ _ : World D, Row D) := fun x => ⟨w, x⟩
    have hj : Tendsto j (C w).l ((C w).l.map j) := le_refl _
    refine (hj.comp hw).congr' ((T.proj_ok w).mono fun i e => ?_)
    dsimp only [Function.comp_apply, j]; rw [e]

private abbrev diagonal {X : Type} (T : Late (World D) ι) (x : World D → ι → X) :=
  fun i => x (T.proj i) i

private theorem freeze {X : Type} (T : Late (World D) ι) (x : World D → ι → X) (w) :
    x w =ᶠ[T.fiber w] diagonal T x :=
  (T.proj_ok w).mono fun i e => congrArg (fun v => x v i) e.symm

private theorem tiny (w : World D) {l : Filter ι}
    (g : Tendsto (fun i => scaleL (ρ i).1) l atTop)
    {E : Type} [NormedAddCommGroup E] {x y : ι → E}
    (h : ∀ᶠ i in l, dist (x i) (y i) ≤ scaleL (ρ i).1 ^ (-100 : ℝ)) :
    (fun i => x i - y i) =o[l] width w.k ρ := by
  have o : (fun i => x i - y i) =O[l] (fun i => scaleL (ρ i).1 ^ (-100 : ℝ)) :=
    .of_bound' (h.mono fun i hi => (dist_eq_norm ..).symm.le.trans (hi.trans (le_abs_self _)))
  exact o.trans_isLittleO (by rates g)

namespace Test

variable (h : Test T ρ)
include h

/-! #### Cheap calculations

We have large ranks on many inputs; to schedule our own
requests we work here at any small positive rate and fixed
power precision, for sufficiently large later knobs.
-/

/-- Evaluating predictors given as `GPred` on normalized
phase or base. -/
private theorem eval {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F] {U : Set E} {x : World D → ι → E}
    (hx : Cheap T (diagonal T x))
    (land : ∀ᶠ w in T.outer, Lands (x w) (T.fiber w) U)
    (f : World D → Row D → E → F)
    (hf : ∀ w, ∃ g : LGerm (C w).l U F, g.Rep (f w) ∧ GEst 1 g ∧
      GPred (C w) (w.k.lo 23000) (w.k.hi 23000) g) :
    Cheap T (diagonal T fun w i => f w (ρ i) (x w i)) := by
  choose g rep est pred using hf
  have hv : GCValid (outer D) C (fun _ => U) T (fun i => ⟨T.proj i, ρ i⟩)
      (diagonal T x) :=
    ⟨h.valid, land.mono fun w hw => hw.congr (freeze T x w), hx⟩
  have cheap : GCheap (outer D) C g :=
    ⟨⟨0, .of_forall fun w => by simpa using! est w⟩,
      fun _ hr p => (slack hr p).mono fun w z => (pred w).mono z.1 z.2⟩
  exact (cheap.compute hv).congr (hv.rep_eq (.of_forall rep))

private theorem operand {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (x : World D → Row D → E)
    (bd : ∀ w, ∃ M, ∀ᶠ i in (C w).l, ‖x w i‖ ≤ M)
    (run : ∀ w, RunsR .nc (C w) (x w)) :
    Cheap T (diagonal T fun w i => x w (ρ i)) :=
  have big : (outer D).Big C := .of_forall fun w => Setting.tendsto_ctx w.S w.k
  (Outer.Cheap.of_runsR (Outer.Moderate.of_bounded big (.of_forall bd))
    (.of_forall run)).compute h.valid

private theorem record : Cheap T (diagonal T fun w i => (w.K.nb (ρ i)).record) := by
  refine h.operand (fun w i => (w.K.nb i).record) (fun w => ?_) (fun w => w.K.socket.precise)
  obtain ⟨_, hl⟩ := w.K.M.valid.limit
  exact (Lands.of_tendsto hl.record (Set.mem_singleton _)).bounded

private theorem rv : Cheap T (diagonal T fun w i => w.k.rv (ρ i).1) := by
  refine h.operand (fun w i => w.k.rv i.1)
    (fun _ => ⟨1, .of_forall fun i => by
      rw [Real.norm_of_nonneg (grain_pos ..).le]; exact grain_le_one ..⟩)
    (fun w => RunsQ.runsR ?_)
  change RunsQ _ _ (fun i => w.k.rv ((C w).n i))
  unfold Knobs.rv grain
  nc

private theorem safe (x : World D → Row D → ℝ)
    (low : ∀ w, ∀ᶠ i in (C w).l, scaleL i.1 ^ (-1 : ℝ) ≤ x w i) :
    T.Safe (fun i => ‖x (T.proj i) (ρ i)‖) :=
  ⟨-1, T.eventually_l.mpr (h.row.mono fun w hw =>
    ((hw.eventually (low w)).and (T.proj_ok w)).mono fun i hi => by
      dsimp only
      rw [hi.2, Late.L, ← h.size]
      exact hi.1.trans (le_abs_self _))⟩

open scoped FastNormed FastBox in
/-- Evaluate a regular profile of the normalized coordinates.
We have NC access to the scale record. For points landing
in the profiled region on each fiber we may postcompose
with an NC function around these centers. -/
private theorem profile {E F : Type} [FastBox E] [Coord E] [FastBox F] [Coord F]
    {x : World D → ι → E} {U : World D → Set E}
    (hx : Cheap T (diagonal T x))
    (land : ∀ᶠ w in T.outer, Lands (x w) (T.fiber w) (U w))
    (f : NBScale D → E → F)
    (reg : ∀ w : World D, ∀ s, NBScale.FamilyLimit (C w).l w.K.nb s → s.idx = w.S.idx →
      ∀ p ∈ U w, s.Regular p f) :
    Cheap T (diagonal T fun w i => f (w.K.nb (ρ i)) (x w i)) := by
  refine ((h.record.pair hx).post_fiber_compact (f := fun w => NBScale.family f w.S.idx)
    ?_).congr (.of_forall fun i => ?_)
  · filter_upwards [h.row, land] with w hw hl
    change Lands (diagonal T fun w i => ((w.K.nb (ρ i)).record, x w i)) (T.fiber w)
        {z | NCAt (NBScale.family f w.S.idx) z}
    apply Lands.congr _ (freeze T _ w)
    intro v hv
    obtain ⟨p, hp, ht⟩ := hl v hv
    obtain ⟨s, hs⟩ := w.K.M.valid.limit
    obtain ⟨i, hi⟩ := ((hw.mono_left hv).eventually hs.idx).exists
    refine ⟨(s.record, p), ?_, (hs.record.comp (hw.mono_left hv)).prodMk_nhds ht⟩
    have eq : s.idx = w.S.idx := hi.symm.trans (w.K.idx _)
    rw [← eq]
    exact reg w s hs eq p hp
  · dsimp only [diagonal]
    rw [← (T.proj i).K.idx (ρ i)]
    rfl

section
variable {a : ι → D.ActPt} (cheap : Cheap T a)
    (place : ∀ᶠ w in T.outer, w.K.Place (T.fiber w) ρ a)
include cheap place

private theorem packed :
    Cheap T (diagonal T fun w i => w.K.packed (ρ i) (a i)) := by
  have l : Cheap T (fun i => scaleL (ρ i).1) :=
    Cheap.L.congr (.of_forall fun i => congrArg scaleL (h.size i).symm)
  have lam := l.inv (h.safe (fun _ i => scaleL i.1) (fun w => by rates (grows w.S w.k)))
  have r := h.record
  have q : Cheap T (diagonal T fun w i => w.k.qPhys (ρ i).1) := by
    refine (lam.div r.snd.snd.snd (h.safe (fun w i => (w.K.nb i).dq)
      (fun w => by rw [nb, w.K.socket.nb]; rates (grows w.S w.k)))).congr
        (.of_forall fun i => ?_)
    let w := T.proj i
    change (scaleL (ρ i).1)⁻¹ / (w.K.nb (ρ i)).dq = _
    rw [div_eq_iff (w.K.pos_nb _).dq.ne', mul_comm, nb, w.K.socket.nb]
    exact (Setup.dq_mul_qPhys ..).symm
  have dj := r.snd.fst.inv (h.safe (fun w i => (w.K.nb i).ell) (fun w => by
    rw [nb, w.K.socket.nb]; rates (grows w.S w.k)))
  have dm := r.snd.snd.fst.inv (h.safe (fun w i => (w.K.nb i).ellμ) (fun w => by
    rw [nb, w.K.socket.nb]; rates (grows w.S w.k)))
  have argsCheap : Cheap T (diagonal T fun w i => args w.k (ρ i) (a i)) :=
    (q.pair cheap.fst).pair cheap.snd
  -- Packing split into three regular profiles, two with
  -- extra inverse-width factors on which we have guards.
  have three (f : NBScale D → D.NBPar × D.Base → D.NB)
      (reg : ∀ s : NBScale D, ∀ z, (s.phys z.1).Good s.idx z.2 → s.Regular z f) :=
    h.profile argsCheap (place.mono fun _ p => p.args_lands) f (fun _ s hs he z hz => reg s z (by
      rw [NBScale.phys, hs.dq, zero_mul, he]; exact hz))
  have a := three NBScale.pack0 (fun _ _ => NBScale.reg_pack0)
  have b := three NBScale.packJ (fun _ _ => NBScale.reg_packJ)
  have c := three NBScale.packM (fun s z _ => NBScale.reg_packM s z)
  exact ((a.add (dj.smul b)).add (dm.smul c)).congr (.of_forall fun _ => (NBScale.pack_sum ..).symm)

private theorem ratio :
    Cheap T (diagonal T fun w i => w.K.r.ratio (ρ i) (w.K.packed (ρ i) (a i))) := by
  refine h.rv.mul (h.eval (h.packed cheap place) (place.mono fun _ p => p.packed)
    (fun w => w.K.r.mult.rep) (fun w => ⟨_, w.K.r.mult.rep_ok, ?_, w.K.pred.mult⟩))
  rw [← sub_add_cancel w.K.r.mult 1]
  exact (w.K.ok.close.gest.mono (by rw [w.K.weights]; rates (grows w.S w.k))).add .one

private theorem act :
    Cheap T (diagonal T fun w i => w.K.act (ρ i) (a i)) := by
  have scale := h.eval (h.packed cheap place) (place.mono fun _ p => p.packed)
    (fun w => w.K.M.sFun) (fun w => ⟨_, w.K.M.s_rep,
      w.K.M.est_s.gest.mono (by rw [w.K.weights]; rates (grows w.S w.k)),
      w.K.socket.model.s.mono (by cost) (by cost)⟩)
  exact (scale.mul (h.ratio cheap place)).pow 2

private theorem jet :
    Cheap T (diagonal T fun w i => w.K.jet (ρ i) (a i)) := by
  have e : T.L = fun i => scaleL (ρ i).1 := funext fun i => congrArg scaleL (h.size i).symm
  -- Derivative by differencing; for uniform estimates
  -- even in later knobs we can use a smaller radius.
  let f (w : World D) i := w.K.act (ρ i)
  have b : AEst T.l a (fun i => T.L i ^ (-2 : ℝ)) (diagonal T f)
      (fun i => T.L i ^ (2 : ℝ)) := by
    refine Late.aEst_of_fiber_pow ?_ (show (-2 : ℝ) < -1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    filter_upwards [place] with w p
    rw [e]
    refine (((p.unit.shrink (by rates p.grows) (by rates p.grows)).mono
      (by rates p.grows))).congr ?_
    exact (tendsto_fst_near.eventually (freeze T f w)).mono fun _ he => congrFun he.symm _
  refine (h.act cheap place).pair (cheap.fderiv b (.rpow _) (.rpow _) (-100)
    (fun y hy he => h.act hy ?_))
  rw [e] at he
  filter_upwards [place, T.eventually_l.mp he] with w p he
  exact p.move (tiny w p.grows he)

end

private theorem base (x : World D → ι → D.NB)
    (hx : Cheap T (diagonal T x)) (land : ∀ᶠ w in T.outer, Lands (x w) (T.fiber w) D.nbDom) :
    Cheap T (diagonal T fun w i => (w.K.nb (ρ i)).base (x w i)) :=
  h.profile (U := fun _ => _) hx land _ (fun _ _ hs _ p hp => (hs.good p hp).reg_base)

private theorem inner {x : ι → D.WArgs} (cheap : Cheap T x)
    (zone : ∀ᶠ w in T.outer, w.K.Zone (T.fiber w) ρ x) (side) :
    Cheap T (diagonal T fun w i => w.K.inner (ρ i).1 (ρ i).2 side (x i)) := by
  have ca : Cheap T (Dim.baseData ∘ x) := cheap.fst.pair cheap.snd.fst
  have place := zone.mono fun _ z => z.place
  have start : Cheap T (diagonal T fun w i => w.K.start (ρ i) (x i)) :=
    (h.packed ca place).pair ((h.ratio ca place).smul cheap.snd.snd)
  let gate (w : World D) (i : Row D) := w.K.r.gauge i (w.K.origin i (.hatch side)).pulse
  have lands := zone.mono fun _ z => z.start
  have step : Cheap T (diagonal T fun w i => gate w (ρ i) (w.K.start (ρ i) (x i))) := by
    refine h.eval start lands gate fun w => ?_
    obtain ⟨g, _, hr⟩ := w.K.gate_gauge (.hatch side)
    refine ⟨_, hr, g.val.est, ?_⟩
    rw [AGerm.Rep.eq' hr (AGerm.safe_rep hr.analytic)]
    cases side
    · exact w.K.pred.ends false
    · exact w.K.pred.ends true
  let out (w : World D) i := w.K.toBottom (ρ i) (.hatch side) (x i)
  have endpt : Cheap T (diagonal T out) := by
    refine h.eval step ?_ (fun w => (w.K.frame side).val.rep)
      (fun w => ⟨_, (w.K.frame side).val.rep_ok, (w.K.frame side).val.est,
        (w.K.frame_good side).pred.mono (by cost) (by cost)⟩)
    filter_upwards [h.row, lands] with w hw hl
    obtain ⟨_, _, hr⟩ := w.K.gate_gauge (.hatch side)
    exact hr.lands hw hl
  exact (h.base (fun w i => (out w i).1) endpt.fst (zone.mono fun _ z =>
    (z.bottom (.hatch side)).map (fun _ _ => continuousAt_fst) (fun _ hp => hp.1))).pair
      ((h.rv.inv (h.safe (fun w i => w.k.rv i.1) (fun w => by rates (grows w.S w.k)))).smul
        endpt.snd)

end Test

/-! #### Bridge to a predictor

Exact NC input is first permitted in a tiny buffer. The
`Place` and `Zone` hypotheses, used for estimates and computation,
absorb this buffer.
-/

section
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private structure RangeOK (n : ℕ) (f : E → F) (x : E) : Prop where
  output : ‖f x‖ ≤ scaleL n ^ (100 : ℝ)
  perturb (y) : dist x y ≤ scaleL n ^ (-100 : ℝ) →
    ‖y‖ ≤ scaleL n ^ (100 : ℝ) ∧
    dist (f x) (f y) ≤ scaleL n ^ ((100 : ℝ) - 1) * dist x y

private theorem range_ok {l : Filter ι} {f : ι → E → F} {x : ι → E}
    (g : Tendsto (fun i => scaleL (ρ i).1) l atTop)
    (hx : Lands x l Set.univ)
    (w : World D) (hf : AEst l x (width w.k ρ) f (fun i => scaleL (ρ i).1)) :
    ∀ᶠ i in l, RangeOK (ρ i).1 (f i) (x i) := by
  obtain ⟨M, hx⟩ := hx.bounded
  have o : (fun i => f i (x i)) =o[l] (fun i => scaleL (ρ i).1 ^ (100 : ℝ)) :=
    hf.isBigO.trans_isLittleO (by rates g)
  obtain ⟨d, hd, C, hC, b⟩ := hf.mov.lip
  have rad : ∀ᶠ i in l, scaleL (ρ i).1 ^ (-100 : ℝ) < d * width w.k ρ i := by rates g [hd]
  have cost : ∀ᶠ i in l, C * |scaleL (ρ i).1| / width w.k ρ i ≤
      scaleL (ρ i).1 ^ ((100 : ℝ) - 1) := by rates g [hC]
  have t : Tendsto (fun i => scaleL (ρ i).1 ^ (100 : ℝ)) l atTop := by rates g
  filter_upwards [o.eventuallyLE, hx, b, rad, cost, t.eventually_ge_atTop (1 + M)]
    with i out hx b rad cost big
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (scaleL.pos _).le _)] at out
  refine ⟨out, fun y h => ?_⟩
  have hy := (dist_comm ..).trans_le h
  constructor
  · rw [← dist_zero_right]
    apply (dist_triangle y (x i) 0).trans
    rw [dist_zero_right]
    exact (add_le_add (hy.trans (Real.rpow_le_one_of_one_le_of_nonpos
      (scaleL.one_le _) (by norm_num))) hx).trans big
  · exact (b _ (Metric.mem_ball_self (dist_nonneg.trans_lt (h.trans_lt rad)))
      _ (hy.trans_lt rad)).trans (mul_le_mul_of_nonneg_right cost dist_nonneg)

/- For a function of variables embedded in WArgs: analysis
on zones (inputs and outputs bounded by fixed powers, analytic
estimates), and cheap computation on-zone, yield the predictor
on the physical range. First obtain on exact input with a buffer.
The estimates absorb uncertainty of operands into that buffer. -/
private theorem bridge [Coord E] [Coord F]
    (f : World D → Row D → E → F) (embedding : E → D.WArgs)
    (lip : ∀ x y, dist (embedding x) (embedding y) ≤ dist x y)
    (analysis : ∀ w : World D, ∀ {ι} {l : Filter ι} {ρ} {x : ι → E},
      w.K.Zone l ρ (embedding ∘ x) →
      Lands x l Set.univ ∧
      AEst l x (width w.k ρ) (fun i => f w (ρ i)) (fun i => scaleL (ρ i).1))
    (compute : ∀ {ι} {T : Late (World D) ι} {ρ : ι → Row D} {x},
      Test T ρ → Cheap T x → (∀ᶠ w in T.outer, w.K.Zone (T.fiber w) ρ (embedding ∘ x)) →
      Cheap T (diagonal T fun w i => f w (ρ i) (x i)))
    {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ∀ᶠ w in (outer D).l, Predict r p 100
      (fun n s x y => w.K.Valid w.A w.B (n, s) (embedding x) ∧ y = f w (n, s) x) := by
  have buffered : ∀ᶠ w in (outer D).l, PredictExact r (p + 1)
      (fun n s x y => ‖x‖ ≤ scaleL n ^ (100 : ℝ) ∧ y = f w (n, s) x ∧
        ∃ z, w.K.Valid w.A w.B (n, s) (embedding z) ∧ dist z x ≤ scaleL n ^ (-100 : ℝ)) := by
    refine eventually_predictExact hr (outer D).diag 100
      (.of_forall fun _ => .of_forall fun _ _ _ _ h => h.1) ?_
    intro ι T hout hrate s x y hs hx valid
    let ρ i := (T.n i, s i)
    have aux : ∀ᶠ w in T.outer, w.K.Zone (T.fiber w) ρ (embedding ∘ x) := by
      filter_upwards [T.eventually_l.mp valid] with w hw
      obtain ⟨z, hz⟩ := Filter.skolem.mp (hw.mono fun _ h => h.2.2)
      have t : w.K.Zone (T.fiber w) ρ (embedding ∘ z) := by
        refine zone (B := w.B) w.bounded ?_ ?_
        · exact T.big w
        filter_upwards [hz, T.proj_ok w] with i hi e
        have good := hi.1
        rwa [e] at good
      exact t.move (tiny w t.place.grows
        (hz.mono fun _ h => (lip ..).trans ((dist_comm ..).trans_le h.2)))
    have test : Test T ρ := ⟨hout, hrate, aux.mono (fun _ h => h.place.row), fun _ => rfl, hs⟩
    exact (compute test hx aux).congr (valid.mono fun _ h => h.2.1.symm)
  filter_upwards [buffered] with w hw
  let l := wide (C w).l (fun i => {x | w.K.Valid w.A w.B i (embedding x)})
  have t : w.K.Zone l Prod.fst (embedding ∘ Prod.snd) :=
    zone w.bounded ((Setting.tendsto_ctx ..).comp wide_fst) wide_mem
  obtain ⟨ld, est⟩ := analysis w t
  have ranges := Setting.eventually_ctx.mp (eventually_wide.mp (range_ok t.place.grows ld w est))
  apply predict_of_lipschitz hw
  · filter_upwards [ranges] with n hn s x y valid
    rw [valid.2]
    exact (hn s valid.1.good x valid.1).output
  · filter_upwards [ranges] with n hn s x y x' valid near
    rw [valid.2]
    have e := (hn s valid.1.good x valid.1).perturb x' near
    exact ⟨_, ⟨e.1, rfl, x, valid.1, near⟩, e.2⟩

end

/-! #### Scheduling the requests -/

private abbrev zeroOffset (x : D.ActPt) : D.WArgs := (x.1, x.2, 0)

private structure Predicts {k : Knobs} (K : Kit S k) (A : D.Env) (B r p : ℝ) : Prop where
  inner (side) : Predict r p 100
    (fun n s x y => K.Valid A B (n, s) x ∧ y = K.inner n s side x)
  jet : Predict r p 100
    (fun n s x y => K.Valid A B (n, s) (zeroOffset x) ∧ y = K.jet (n, s) x)

private theorem both {r} (hr : 0 < r) (p : ℝ) :
    ∀ᶠ w in (outer D).l, w.K.Predicts w.A w.B r p := by
  have inner (side) :=
    bridge (fun w : World D => fun i => w.K.inner i.1 i.2 side) id
      (fun _ _ => le_rfl)
      (fun _ _ _ _ _ z => ⟨z.lands, z.inner_est side⟩)
      (fun h c z => h.inner c z side) hr p
  have jet := bridge (fun w : World D => w.K.jet) zeroOffset
    (fun x y => by
      change max (dist x.1 y.1) (max (dist x.2 y.2) (dist (0 : D.Z) 0)) ≤ _
      rw [dist_self, max_eq_left dist_nonneg]
      exact le_rfl)
    (fun _ _ _ _ _ z => ⟨z.place.lands, z.place.jet⟩)
    (fun h c z => h.jet c (z.mono fun _ h => h.place)) hr p
  filter_upwards [eventually_all.mpr inner, jet] with w a b using ⟨a, b⟩

private theorem predicts (D : Dim) :
    ∀ᶠ k in hierarchy, ∀ (S : Setup D) (K : Kit S k) A, D.Bounded S.idx A → ∀ B,
      K.Predicts A B (k.lo 22000) (k.hi 22000) := by
  refine (hierarchy_split 23000).mpr ?_
  filter_upwards [(hierarchy_split 23000).mp Knobs.eventually_strong] with u hu
  have b := eventually_comap.mp (both (D := D) (u.lo_pos 22000) (u.hi 22000))
  filter_upwards [hu, (tendsto_knob_hi 23000).eventually b] with v hv h S K A ha B
  exact h ⟨S, _, hv, K, A, ha, B⟩ rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit

/-! ### Completing the connector -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit

open Dim Filter
open scoped FastCore

variable {D : Dim} {S : Setup D} {k : Knobs} (K : Kit S k)
    {A : D.Env} {B : ℝ} {s : Setting D} {mc n : ℕ}

private theorem chart_valid (hs : s.Ready S k mc n)
    (x : D.WArgs) (hx : S.Near K.j A n (k.chartWidth n) x.1.1 x.1.2 x.2.1 ∧ ‖x.2.2‖ ≤ B) :
    K.Valid A B (n, s) x := by
  have h : k.chartWidth n ≤ scaleL n ^ (-2 * k.A) :=
    Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _)
      (mul_le_mul_of_nonneg_right (by norm_num) (k.lo_pos _).le)
  exact ⟨hs.toGood, ⟨hx.1.mem, hx.1.mass.trans h, hx.1.spin.trans h⟩, hx.2⟩

private theorem zero_valid (hs : s.Ready S k mc n) (x : D.ActPt)
    (hx : S.Near K.j A n (k.chartWidth n) x.1.1 x.1.2 x.2) :
    K.Valid A 0 (n, s) (zeroOffset x) :=
  K.chart_valid hs _ ⟨hx, (norm_zero).le⟩

section
variable [k.Strong]
    (pred : ∀ A, D.Bounded S.idx A → ∀ B, K.Predicts A B (k.lo 22000) (k.hi 22000))
include pred

-- Limit unfolding of mechanical quantities.
attribute [local irreducible] Dim.slowActual

private theorem charts (mc) : ChartsSpec S k K.j mc K.ch where
  specOn A hA B := by
    filter_upwards [K.geometry B hA] with n h s hs
    constructor
    · intro c w e x hx
      have v := K.chart_valid hs ((w, e), x) hx
      exact (h c s _ _ v v).chartAt
    · intro c w e x y hx hy
      exact (h c s _ _ (K.chart_valid hs ((w, e), x) hx)
        (K.chart_valid hs ((w, e), y) hy)).inj rfl
    · intro g hg c w e x hx hy
      have hb := (h c s _ _ (K.chart_valid hs ((w, e), x) hx)
        (K.chart_valid hs (g.coords ((w, e), x)) hy)).symmetry g hg rfl
      exact ⟨hb.1, hb.2.1⟩
  bounds A hA B := by
    filter_upwards [K.geometry B hA] with n h s hs c w en x hx hz
    have v := K.chart_valid hs ((w, en), x) ⟨hx, hz⟩
    have g := h c s _ _ v v
    exact ⟨g.slow, g.bound⟩
  act A hA := by
    filter_upwards [K.of_tests (K.test_zone 0 hA).place.act_bound] with n h s hs w e b hb
    exact h s _ (K.zero_valid hs ((w, e), b) hb)
  predict A hA :=
    (pred A hA 0).jet.restrict (.of_forall fun _ _ x _ h => ⟨K.zero_valid h.1 x h.2.1, h.2.2⟩)

private theorem innerSpec : InnerSpec S k K.j K.d K.ch K.inner := by
  intro A hA B side
  refine ⟨?_, ?_, (pred A hA B).inner side⟩
  · obtain ⟨C, hC, h⟩ := (K.test_zone B hA).place.interval
    refine ⟨C, hC, ?_⟩
    filter_upwards [K.of_tests h, K.geometry B hA,
      K.of_tests ((K.test_zone B hA).attached side)] with n u e a s x hx
    exact ⟨u s x hx, a s x hx,
      fun g hg hy => ((e (.hatch side) s _ _ hx hy).symmetry g hg rfl).2.2⟩
  · intro E ι _ _ _ l p r n s x hn hx ha hb
    have t : K.Probe l (fun i => (n i, s i)) p r x := ⟨zone hA hn hx, ha, hb⟩
    exact t.bounds side

end

/-- For good knob choices, every processor kit has the
promised guarantees. -/
private theorem connect (D : Dim) : ∀ᶠ k in hierarchy, ∀ (S : Setup D) (K : Kit S k),
    (∀ mc, ChartsSpec S k K.j mc K.ch) ∧ InnerSpec S k K.j K.d K.ch K.inner ∧
      K.Executes := by
  filter_upwards [Knobs.eventually_strong, predicts D] with k s p S K
  exact ⟨K.charts (p S K), K.innerSpec (p S K), K.executes⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Kit

/-!
### Processor assembly (§CL)

We show how to obtain a processor from:
* sequencer/dispatch
* calibrated masked letters
* virtual gates
* sensor decoding
* digital compiler for measured permutations
* a connector theorem, implementing the schedule in physical mechanics
* digital implementation from a ride

Given realizable bottom/fixed installation/socket; sequencer and simulation
compiled before microcode.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open scoped FastCore
open ND

open Filter CJ

variable {D : Dim}

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {σ : ι → NBScale D}

private lemma ND.Nominal.reindex {U m H count} (h : Nominal l σ U m H count) (hρ : Tendsto ρ u l) :
    Nominal u (σ ∘ ρ) (U ∘ ρ) (m ∘ ρ) (H ∘ ρ) count where
  laws := (ADom.tendsto_local_reindex hρ).eventually h.laws
  twin := (ADom.tendsto_local_reindex hρ).eventually h.twin
  obs i hi p hp := (h.obs i hi p hp).reindex hρ
  C p hp t := (h.C p hp t).reindex hρ
  sensor i hi p hp z := (h.sensor i hi p hp z).reindex hρ

private lemma ObsSlope.reindex {q obs} (h : ObsSlope l σ q obs) (hρ : Tendsto ρ u l) :
    ObsSlope u (σ ∘ ρ) (q ∘ ρ) (obs ∘ ρ) :=
  (ADom.tendsto_local_reindex hρ).eventually h

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
open Filter
open scoped FastCore

variable {D : Dim} {S : Setup D} {k : Knobs}

/-- Obtain the processor conclusion from a connected kit and dispatched
implementation. The observation bus and decoding are from CI. -/
private theorem digital (K : Kit S k) (V : Virtual D) (mc : ℕ)
    (w : Row D → List (VGate D.d)) (cut : Row D → ℕ → ℕ)
    (run : ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k mc n →
      CL.Dispatched k n K.F (K.R (n, s)) (w (n, s)) ∧
      CJ.Cuts D.NB (CJ.board S.sidePow k n D.sensorCount) (CJ.bounds k n)
        (V n s) (w (n, s)) (cut (n, s)))
    (chart : ChartsSpec S k K.j mc K.ch)
    (exec : K.Executes) (ci : CI.Works D k) (nd : ND.DigitalFor D k) :
    ∃ bus proc, BusDecode S k K.j mc bus ∧ RunsDigital S k K.j mc V K.ch bus proc := by
  let bus := CI.physicalBus S k K.j K.r.obs
  have see : CI.Ready K.M K.r.problem := by
    apply ci (ctx S k) K.M K.r.drift K.r.f (Setting.tendsto_ctx ..)
      (fun i => congrFun K.socket.model.X i) _ K.ok.input
    rw [K.socket.nb]
    exact .of_forall fun i => Setup.dq_mul_qPhys ..
  have decode : BusDecode S k K.j mc bus := by
    apply CI.Readout.busDecode
    rw [← K.socket.nb]
    exact see.readout (K.pred.problem K.socket.precise)

  -- Restrict to settings with the correct microcode.
  let l := (ctx S k).l ⊓ principal {i | i.2.Ready S k mc i.1}
  have ready : ∀ᶠ i in l, i.2.Ready S k mc i.1 :=
    eventually_inf_principal.mpr (.of_forall fun _ => id)
  have size := (Setting.tendsto_ctx S k).mono_left (show l ≤ _ from inf_le_left)
  have mono : Tendsto id l (ctx S k).l := tendsto_id'.mpr inf_le_left
  have step := ((size.eventually run).and ready).mono fun i h => h.1 i.2 h.2

  -- Apply digital realization here.
  have h := nd S K.j mc V K.ch bus K.pos chart l Prod.fst Prod.snd size ready
    K.r.S K.r.model D.sensorCount w cut
  dsimp only at h
  rw [← K.socket.nb] at h
  obtain ⟨proc, cp, doIt⟩ := h (K.ok.nominal.reindex mono)
    (fun a _ => (see.slope (D.sensor a)).reindex mono)
    (exec l inf_le_left w (step.mono (fun _ => And.left)))
    (step.mono (fun _ => And.right))
    (.of_forall fun i => CI.physicalBus_eq _ _ _ (fun _ _ => rfl))
  refine ⟨bus, fun ws a c n s => proc ws a c (n, s), decode, fun n s => cp (n, s), ?_⟩
  intro K0 hK C hC
  filter_upwards [Setting.eventually_ctx.mp (eventually_inf_principal.mp (doIt K0 hK C hC))]
    with n hn s hs
  exact hn s hs.toGood hs

/-- Processor contract (§T) with inner terminal interface
(§CK.2). The realization by an installation supplying a
`Socket`, and assembly with the terminals, are separate. -/
public theorem contract :
    CG.Contract → CH.Contract → CI.Contract →
    CJ.RuntimeTheorem → ND.DigitalTheorem →
    CL.SequencerTheorem → CL.DispatchTheorem → Contract := by
  intro cg ch ci cj nd seq dispatch D
  filter_upwards [Kit.connect D, cg D, ch D, ci D, cj D.NB D.d D.two_le,
    nd D, seq D (Cmd D.d) Cmd.blank .hatch, dispatch] with k connect g h i j n r d S

  -- Compile a sequencer to the bottom controller.
  obtain ⟨R, r⟩ := r
  have inp : Mask.Input (ctx S k) k Cmd.hatch (fun p => R p.1 p.2) := {
    tends := Setting.tendsto_ctx ..
    easy := r.easy (show NC.Runs .nc (ctx S k) Prod.snd from NC.Runs.inp (C := ctx S k))
    ok := Setting.eventually_ctx.mpr (r.ok.mono fun _ h s _ => h s)
    reset := .of_forall fun _ => r.emit _ _
  }
  obtain ⟨c, good, simulate⟩ := g _ _ inp
  refine ⟨c, good, ?_⟩

  -- For an arbitrary socket this gives calibrated letters; implement
  -- virtual gates with those letters.
  intro V hv j0 pos dock M b socket
  obtain ⟨sim, valid⟩ := simulate (NC.Ext.refl _) M socket.model b socket.bottom
  obtain ⟨F, gates⟩ := h
  obtain ⟨run, ok, pred⟩ := gates.runtime _ M _ socket.model valid.letters
  let K : Kit S k :=
    ⟨j0, pos, c, good, dock, M, b, socket, _, sim, valid, F, gates.easy, run, ok, pred⟩
  obtain ⟨charts, inner, execute⟩ := connect S K

  -- Dispatch measured permutations on the sequencer via microcode.
  obtain ⟨P, packet, sound⟩ := j S.sidePow D.sensorCount
  let w (p : Row D) := P.plan p.1 (V p.1 p.2) (P.extra k p.1)
  let cut (p : Row D) := P.cut p.1 (V p.1 p.2) (P.extra k p.1)
  obtain ⟨mc, work⟩ := d hv packet gates.easy r
  obtain ⟨bus, proc, decode, works⟩ :=
    digital K V mc w cut (by
      filter_upwards [work, sound] with _ hw hs s ready
      obtain ⟨len, extra, disp⟩ := hw s ready.fits ready.microcode_eq
      exact ⟨disp, packet.cuts hs (by rw [hv.length]; apply Knobs.virtualLen_pos) len extra⟩)
      (charts mc) execute i n
  exact ⟨mc, K.ch, bus, proc, K.inner, charts mc, decode, works, inner⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
