module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Strip gauge solver

Applying the gauge changes to the incoming history pair (ADS
`xlocal`). This completes the `Solver` interface.

Along with the main strip estimates from `Roll`, we require:

* continuity in families;
* comparison of residuals before and after the smoother gauge change,
  to rather high precision;
* compatibility with launch geometry on the actual part of the strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology
sb_fix_matrix

open scoped PolyFamily Ultra.Auction
open Ruler Rate CEFE Adapter
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

open RM

/-! ## Continuity in families -/

section
variable {X E F : Type} [TopologicalSpace X] {K : Set X} {t : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth fields in a family with joint continuity of all frame derivatives. -/
structure Band (K : Set X) (t : ℝ) (f : X → ESU → E) : Prop where
  smooth : ∀ x ∈ K, Cm ESU ∞ (f x)
  joins : Map.Joins K t f

namespace Band
variable {f : X → ESU → E} {g : X → ESU → F}

lemma constant {a : ESU → E} (ha : Cm ESU ∞ a) : Band K t (fun _ => a) := by
  refine ⟨fun _ _ => ha,fun w => ?_⟩
  have hw : Cm ESU 0 (Ederivs w a) := ha.frDs ESU.isDFrame w (by rw [zero_add]; exact kInf)
  exact (hw.continuous.comp continuous_snd).continuousOn

lemma pair (h : Band K t f) (j : Band K t g) : Band K t (fun x p => (f x p,g x p)) :=
  ⟨fun _ hx => (h.smooth _ hx).prodMk (j.smooth _ hx),
    fun w => ((h.joins w).prodMk (j.joins w)).congr fun _ hx =>
      ESU.isDFrame.frDs_prodMk w ((h.smooth _ hx.1 _).of_le kInf)
        ((j.smooth _ hx.1 _).of_le kInf)⟩

lemma deriv (h : Band K t f) (i : Fin 4) : Band K t (fun x => Ederiv i (f x)) :=
  ⟨fun _ hx => (h.smooth _ hx).frD ESU.isDFrame i le_rfl,
    fun w => (h.joins (w ++ [i])).congr fun _ _ => (congrFun (frDs_snoc _ w i _) _).symm⟩

lemma dAll (h : Band K t f) : Band K t (fun x => Ed (f x)) :=
  let s : ∀ x ∈ K, Cm ESU ∞ (Ed (f x)) := fun _ hx => Ed_cm (h.smooth _ hx)
  ⟨s, fun w => continuousOn_pi.mpr fun i =>
    ((h.deriv i).joins w).congr fun _ hx =>
      (ESU.isDFrame.frDs_apply w ((s _ hx.1 _).of_le kInf) i).symm⟩

lemma map (h : Band K t f) (P : E → F) (hd : ContDiff ℝ ∞ P) :
    Band K t (fun x p => P (f x p)) := by
  refine ⟨fun _ hx => (h.smooth _ hx).postcomp hd, fun w => ?_⟩
  induction w using List.reverseRecOn generalizing E with
  | nil => exact hd.continuous.comp_continuousOn (h.joins [])
  | append_singleton w i ih =>
    have d : ContDiff ℝ ∞ (fun z : E × E => fderiv ℝ P z.1 z.2) :=
      ((hd.fderiv_right le_rfl).comp contDiff_fst).clm_apply contDiff_snd
    refine (ih (h.pair (h.deriv i)) _ d).congr fun x hx => ?_
    have e : Ederiv i (fun p => P (f x.1 p)) =
        fun p => fderiv ℝ P (f x.1 p) (Ederiv i (f x.1) p) :=
      funext fun _ => frD_postcomp _ ((h.smooth _ hx.1).one _) (hd.differentiable (by decide) _) i
    unfold Ederiv at e
    unfold Ederivs
    rw [frDs_snoc,e]

lemma faceT {u : X → ESU → Frm TAlg} (h : Band K t u) :
    Band K t (fun x => ED₁ (u x)) :=
  (h.pair h.dAll).map
    (fun z i j => z.2 i j - sum4 fun k => ESU.gamma i j k • z.1 k) (by poly_fam)

lemma faceL {u : X → ESU → Frm LorAlg} (h : Band K t u) :
    Band K t (fun x => Ed₁ (u x)) :=
  (h.pair h.dAll).map
    (fun z => d₁ (fun i j => z.2 i j - sum4 fun k => ESU.gamma i j k • z.1 k)) (by poly_fam)

lemma faceTwo {u : X → ESU → Two LorAlg} (h : Band K t u) :
    Band K t (fun x => Ed₂ (u x)) :=
  (h.pair h.dAll).map
    (fun z => d₂ (fun i => z.2 i - two (fun j k => sum4 fun l =>
      ESU.gamma i j l • z.1.get l k + ESU.gamma i k l • z.1.get j l))) (by poly_fam)

lemma split {u : X → ESU → Split} (h : Band K t u) :
    Band K t (fun x => splitDeriv (u x)) :=
  (h.map Split.I contDiff_fst).dAll.pair
    (((h.map Split.U contDiff_snd.fst).faceT.map d₁ (by poly_fam)).pair
      ((h.map Split.b contDiff_snd.snd.fst).faceTwo.pair
        (h.map Split.a contDiff_snd.snd.snd).faceL))

variable {u : X → ESU → Phase}

lemma grad {a : X → ESU → Frm TAlg} (h : Band K t a) :
    Band K t (fun x => connGrad (a x)) :=
  (h.faceT.pair h).map (fun z i j => z.1 i j + (ESU.A₀ i).br (z.2 j)) (by poly_fam)

lemma graph (h : Band K t u) :
    Band K t (fun x => graph (u x)) :=
  h.pair (h.map Phase.a contDiff_fst).grad

lemma res (h : Band K t u) :
    Band K t (fun x => residual (u x)) :=
  let j : Band K t (fun x => toSplit (u x)) :=
    ((Band.constant I₀_cm).pair h).map rep (by poly_fam)
  (j.pair j.split).map (fun z => z.1.resDiv z.2 0) (by poly_fam)

lemma paper [StagePt] (h : Band K t u) (hp : Cm ESU ∞ pump) :
    Band K t (fun x => paper (u x)) :=
  ((h.pair (Band.constant hp)).map _ (contDiff_fst.sub contDiff_snd)).graph

lemma joins_mono (h : Band K t f) {s : ℝ} (hs : s ≤ t) : Map.Joins K s f :=
  fun w => (h.joins w).mono fun _ x => ⟨x.1,le_trans x.2.1 hs,x.2.2⟩

end Band
end

variable [Request] [Design]

open Years in
lemma spinsFamily [Moment] [StagePt] [Dial] [Primitive] [Kinematics] [Map.Picard]
    (f : Control → ESU → Phase)
    (h : ∀ w ∈ controlSet, Sailed (spun (f w)))
    (hj : Map.Joins controlSet (time 12) f) :
    Family (fun w => (spun (f w)).dst) := by
  have r := (h (0,0) ⟨⟨le_rfl,zero_le_one⟩,Metric.mem_closedBall_self zero_le_one⟩).ready
  have g : Band controlSet (time 7) (fun w => (spun (f w)).dst) :=
    ⟨fun w hw => (h w hw).toRunning.smooth,
      (Map.Picard.family r.ambient compact_controlSet (f:=f)
        (fun w hw => (h w hw).ready.source) hj (r.span last)
        (fun w hw => (h w hw).sol) r2_pos (fun w hw => (h w hw).margin)).2.2⟩
  have ht : time 6 ≤ time 7 := time_mono.monotone (by norm_num)
  refine ⟨g.joins_mono ht,?_,?_⟩
  · rw [Function.comp_def]
    exact (g.paper r.back.smooth).joins_mono ht
  · rw [Function.comp_def]
    exact g.res.joins_mono ht

/-! ## Geometry -/

section
variable [Moment] [StagePt] [Kinematics] [Primitive]

def overlay (a : Diptych) : Diptych where
  quiet := (spun a.quiet).dst
  live := (spun a.live).dst
  pale := (spun a.quiet).pass a.pale
  exit := (spun a.live).pass a.pale

abbrev polarD (P : ESU → V 4) (p : ESU) := Matrix.of fun i j => Ederiv j P p i

abbrev actual := iSlab (Icc (time (-1)) (time 6))

omit [Kinematics] [Primitive] [StagePt] in
lemma through {p} (hp : p ∈ actual) : p ∈ iSlab (Iic (time 7)) :=
  ⟨hp.1.2.trans (time_mono.monotone (by norm_num)),hp.2⟩

namespace Sailed
variable {l : Lap} (h : Sailed l)
include h

lemma six [Map.Picard] : Running l (time 6) :=
  h.toRunning.mono ⟨time_mono.monotone (by norm_num),time_mono.monotone (by norm_num)⟩

variable [ChangeAPI]

lemma smoothPass {P : ESU → V 4} (hp : Cm ESU ∞ P) : Cm ESU ∞ (l.pass P) :=
  fun _ => (hp _).comp _ (cdAt_moved le_rfl (h.sol.cm _))

lemma reaches {p} (hp : p ∈ actual) :
    moved l.σ p ∈ iSlab (Icc (time (-3)) (time 12)) := by
  have d := h.toRunning.maps (through hp)
  refine ⟨⟨?_,d.1⟩,d.2⟩
  have y : ESU.log p ∈ mat (time 7) :=
    mapsLog ⟨⟨le_trans (time_mono.monotone (by norm_num)) hp.1.1,(through hp).1⟩,hp.2⟩
  have e : l.y (ESU.log p) = ESU.log (moved l.σ p) :=
    congrArg (ESU.log ∘ moved l.σ) (halfEL hp.2)
  have j := (eye_le _).trans (h.close _ y)
  rw [e, Pi.sub_apply, fstLog, fstLog, abs_le] at j
  have lo := hp.1.1
  unfold time at *
  linarith [r2_pos]

lemma actualBook [Map.Picard] (g : Book (time (-3)) (time 12) l.src) :
    Book (time (-1)) (time 6) l.dst :=
  Map.Picard.book h.ready.ambient h.ready.source (h.ready.span h.six.top) h.six.sol
    (fun _ hp => g.actual _ (h.reaches hp))

lemma wall {p} (hp : p ∈ actual) (hz : ESU.z p = 0) : moved l.σ p = p := by
  rw [moved,h.sol.wall _ (through hp).1 hz,via_zero]

lemma z {p} (hp : p ∈ actual) :
    Cartan.factor (rotor (l.σ p)) * ESU.z (moved l.σ p) = ESU.z p :=
  z_via (h.sol.fixes _ (through hp))

lemma chain {P : ESU → V 4} (hg : Cm ESU ∞ P) {p} (hp : p ∈ actual) :
    polarD (l.pass P) p =
      polarD P (moved l.σ p) * jacWarp (l.σ p) (connDiff₀ l.σ p) := by
  ext i j
  have d := h.sol.cm.one p
  have g := ESU.isDFrame.frD_comp (fr:=ESU.frame) (hg.one _)
    (cdAt_moved (by decide) d) j
  rw [frJac,jac_moved d (h.sol.small _ (through hp))] at g
  change frD ESU _ j (fun y => P (moved l.σ y)) p i = _
  rw [g,Finset.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma geometry [SplitAPI] [RawAPI] {P : ESU → V 4} (hg : Cm ESU ∞ P)
    {p} (hp : p ∈ actual) {m : Mat 4 4}
    (hm : (ESU.z (moved l.σ p) ^ 2)⁻¹ • (l.src (moved l.σ p)).metric =
      pull m (polarD P (moved l.σ p))) :
    (ESU.z p ^ 2)⁻¹ • (l.dst p).metric = pull m (polarD (l.pass P) p) := by
  rw [h.chain hg hp,pull_mul,← hm,smul_pull,Lap.dst,metric_gauging,smul_smul,
    ← h.z hp,mul_pow,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (factor_pos _).ne'),mul_one]

end Sailed
end

section
open Years WGeo

variable [Scene] [Dial] [Fleet] [Stage] [Launch.Decks] [Wave.Puffer] [Yard] [Voyage] [UIdx]
variable [Kinematics] [Primitive] [ChangeAPI] [SplitAPI] [RawAPI] [Map.Picard]

lemma valid {w : Control} {a : Diptych} (tag : Tagged (-8) (-3) 12 w a) (e : a.exit = a.pale)
    (g : Sailed (spun a.quiet)) (h : Sailed (spun a.live)) :
    Tagged (-9) (-1) 6 w (overlay a) ∧ Gauged (time 6) (overlay a).live := by
  let l := spun a.live
  refine ⟨⟨g.six.ledger (time_mono (by norm_num)),h.actualBook tag.live,
    g.smoothPass tag.pale,h.smoothPass tag.pale,
    fun p hp => ⟨g.untouched p hp,h.untouched p hp⟩,
    fun b => congrArg (fun f => (spun f).dst) (tag.same b),?_⟩,h.six.sol.gauged⟩
  intro p hp
  have m := tag.dock _ (h.reaches hp)
  rw [e] at m
  obtain ⟨d,f,k,t⟩ := m
  have fp := factor_pos (l.σ p)
  have v : ESU.z (moved l.σ p) = 0 ↔ ESU.z p = 0 := by
    rw [← h.z hp,mul_eq_zero]
    exact (or_iff_right fp.ne').symm
  refine ⟨d,f.trans v,fun hz => ?_,fun hz => ?_⟩
  · exact (k (v.mpr hz)).trans (congrArg (fun y => Yard.mark (ESU.stereo y)) (h.wall hp hz))
  · rw [← h.z hp] at hz
    exact h.geometry tag.pale hp (t (pos_of_mul_pos_right hz fp.le))

end

lemma spun_src [Moment] [StagePt] [Primitive] [Kinematics] (f : ESU → Phase) :
    (spun f).src = f := rfl

/-! ## Finer comparison for the smoother residual

Sampled residual versus unmoved: movement has price `m` with losses in M;
the residual being sampled *itself* has that price, yielding `m²` on the
difference.

Output residual versus sampled: the exact transformation is near
identity, with the same saving. Here we use, crucially, that the pump's
potential vanishes identically.
-/

section
omit [Request] [Design]

abbrev Bead := (TAlg × Frm TAlg) × Frag × Frag

def bendV (z : Bead) : Frm TAlg := z.1.2 + (fun i => (ESU.A₀ i).br z.1.1)

variable [Kinematics] [TransformAPI]

def reel (z : Bead) := belt ((z.1.1,jacWarp z.1.1 (bendV z)),z.2.1,z.2.2)

def Lap.bead (l : Lap) (x : V 4) : Bead :=
  ((l.s x,read (Ed l.σ) x),l.signal x,(l.dstAt x).c)

def Lap.adjust (l : Lap) (x) :=
  ((reel (l.bead x) - reel 0) (l.resIn x,(l.resIn x).F)).1

variable [ChangeAPI]

lemma smooth_reel : ContDiff ℝ ∞ reel := by
  have hd : ContDiff ℝ ∞ bendV := by poly_fam
  exact smooth_belt.comp ((contDiff_fst.fst.prodMk
    (smooth_jacWarp.comp (contDiff_fst.fst.prodMk hd))).prodMk contDiff_snd)

lemma reel_zero : reel 0 = .id ℝ _ := by
  have h : IsLinearMap ℝ bendV := by poly_fam
  change belt ((0,jacWarp 0 (bendV 0)),0,0) = _
  rw [h.map_zero,jacWarp_zero,belt_zero]

lemma Fly.adjust [SplitAPI] [RawAPI] [GeoExterior] {l : Lap} {x}
    (h : Fly l x) : l.resOut x = l.adjust x + l.resIn x := by
  have j := h.err 1
  simp only [wetErr,one_smul] at j
  have eq : reel (l.bead x) = belt ((l.s x,l.J x),(l.srcAt x).c,(l.dstAt x).c) := by
    unfold reel
    apply congrArg
    rfl
  rw [← eq] at j
  have d : l.resOut x = (reel (l.bead x) (l.resIn x,(l.resIn x).F)).1 :=
    congrArg Prod.fst j
  rw [Lap.adjust,reel_zero,sub_apply,ContinuousLinearMap.id_apply,
    Prod.fst_sub,sub_add_cancel]
  exact d

end

variable [Scene] {x : Hy (V 4)}

section
open SmoothBranching.Extensions
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma anchor [Sparse] {f : Hy (V 4 → E)} {g : E → F} (h : AllJetAt rope m f x)
    (hd : ContDiff ℝ ∞ g) :
    AllJetAt rope m (fun y => g (f y) - g 0) x := by
  have a : Arrives 0 (f x) := Arrives.nil (b:=rope) (by aprice [(h 0).val,mFine])
  intro k
  have b : PairAt rope k m f (fun _ => 0) x x :=
    PairAt.of_right .zero (by aprice [mFine]) (by simpa using h k)
  exact (b.comp_left (PairAt.of_near (hd.contDiffAt.of_le
    (show (k:ℕ∞ω)+1 ≤ ∞ from kInf)) a tendsto_const_nhds b.val)).sub_jet

lemma slabJet {A : Hy ℝ} {f g : Hy (V 4 → E)}
    (hx : Ev (x ∈ mat (time 7))) (hd : Ev (ContDiffAt ℝ ∞ f x))
    (hg : AllJetAt rope A g x) (he : Ev (EqOn f g (mat (time 7)))) :
    AllJetAt rope A f x := by
  intro k
  refine JetAt.of_bound (hg k).bound ?_
  filter_upwards [hx,hd,(hg k).cd,he] with i y d c e
  have a := d.of_le (kInf (k:=k))
  have h := freqPlate (starts last) y (Eventually.of_forall fun _ hy => e hy)
  exact ⟨a,isClosed_le continuous_fst continuous_snd |>.mem_of_frequently_of_tendsto
    (h.mono fun _ j => show jnorm k f _ ≤ jnorm k g _ from (jnorm_congr j).le)
    (a.continuousAt_jnorm.prodMk c.continuousAt_jnorm)⟩

lemma dotJet {u : Hy (V 4 → E →L[ℝ] F)} {v : Hy (V 4 → E)}
    (hu : AllJetAt rope m u x) (hv : AllJetAt rope m v x) :
    AllJetAt rope (m^2) (fun y => u y (v y)) x :=
  fun k => ((hu k).clm_apply (hv k) (.const k)).mono (by aprice [])

end

section
variable [Sparse] [Stage] [Kinematics] [Primitive] [ChangeAPI]
variable {l : Hy Lap}

namespace FlatRun
variable (h : FlatRun l) (hx : Ev (x ∈ mat (time 7)))
include h hx

lemma sample {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (hf : Across (plate fabric) fun z => AllJetAt rope m f z) :
    AllJetAt rope m (f ∘ l.y) x :=
  fun k => (h.pair hx k).left.comp_left (hf (h.sailed.land hx) k) (.const k)

lemma fineSample {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (hf : Across (plate fabric) fun z => AllJetAt rope m f z) :
    AllJetAt rope (m^2) (f ∘ l.y - f) x := by
  have g : Across (plate fabric) fun z => AllJetAt rope 1 (fun y => m⁻¹ • f y) z :=
    fun _ hz k => (hf hz k).ruTimes (by aprice [mFine])
  intro k
  refine ((h.increment g hx k).ruTimes (s:=m) (by aprice [])).congr ?_
  filter_upwards [mFine.1] with i y
  apply Eventually.of_forall
  intro z
  change _ = m • (m⁻¹ • f (l.y z) - m⁻¹ • f z)
  rw [← smul_sub,smul_inv_smul₀ y.ne']
  rfl

omit [ChangeAPI] in
lemma edParam : AllJetAt rope m (read (Ed l.σ)) x := by
  intro k
  have d : Fine x l.σ := h.sailed.mono fun g => g.sol.cm _
  have y := yardDish (topFabric hx)
  have v := (h.param hx (k+1)).fderiv
  refine JetAt.pi (fun i => ?_)
  exact (shiftJet (z:=x) (X:=id) (k:=k) y d (.of_forall rfl) (.id (dishBound y))).mp v i

variable [StageOK]

omit h hx [ChangeAPI] [Primitive] [Kinematics] [Sparse] in
lemma potential {f : Hy (ESU → Phase)} (hf : AllJetAt rope m (read (f - pump)) x) :
    AllJetAt rope m (fun y => (read f y).c) x := by
  intro k
  refine (hf k).snd.snd.fst.congr (StageOK.background.mono fun g => ?_)
  refine Eventually.of_forall fun z => ?_
  change _ = (read f z).c - (pump (ESU.exp z)).c
  rw [g.c_zero,sub_zero]

lemma bead : AllJetAt rope m l.bead x :=
  fun k =>
    ((h.param hx k).prodMk (h.edParam hx k)).prodMk
      ((h.sample hx (fun _ z => potential (h.calm.phase z)) k).prodMk
        (potential (h.phase hx) k))

variable [TransformAPI]

lemma adjusts : AllJetAt rope (m^2) l.adjust x := by
  have r : AllJetAt rope m l.resIn x := h.sample hx h.calm.err
  have d : AllJetAt rope m (fun y => (l.resIn y,(l.resIn y).F)) x :=
    fun k => (r k).prodMk (r k).snd.fst
  have s := smooth_reel
  unfold Lap.adjust
  generalize reel = L at s ⊢
  exact fun k => (dotJet (anchor (h.bead hx) s) d k).fst

variable [SplitAPI] [GeoExterior] [RawAPI]

theorem finer :
    AllJetAt rope (m^2) (read (residual l.dst - residual l.src)) x := by
  have r : AllJetAt rope (m^2) (l.resIn - read (residual l.src)) x :=
    h.fineSample hx h.calm.err
  have d : AllJetAt rope (m^2)
      (fun y => l.adjust y + (l.resIn y - read (residual l.src) y)) x :=
    fun k => (h.adjusts hx k).add (r k)
  refine slabJet hx ?_ d ?_
  · exact (h.sailed.fly hx).mono fun a =>
      cd_read (((residual_cm a.cm).sub (residual_cm a.src)) _)
  · filter_upwards [h.sailed] with i a
    intro y hy
    have eq := (a.toRunning.fly hy).adjust
    simp only [Lap.resOut,Lap.resIn,read,Function.comp_apply,Pi.sub_apply] at eq ⊢
    rw [eq,add_sub_assoc]

omit h hx [Stage] [StageOK] [Primitive] [Kinematics]
  [ChangeAPI] [TransformAPI] [SplitAPI] [GeoExterior] [RawAPI] in
private lemma coarsen {a b : Hy (ESU → Res)}
    (hf : AllJetAt rope (m^2) (read (b - a)) x) (ha : AllJetAt rope m (read a) x) :
    AllJetAt rope m (read b) x :=
  fun k => (((hf k).mono (by aprice [mFine])).add (ha k)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

lemma res :
    AllJetAt rope m (read (residual l.dst)) x :=
  coarsen (h.finer hx) (h.calm.err (topFabric hx))

end FlatRun
end

/-! ## The stitched pair -/

open Years WGeo

section
variable [Dial] [Fleet] [Stage] [Launch.Decks] [Wave.Puffer] [Yard] [Voyage]
variable {a : Hy Album}

lemma contrast (ha : Ungauged a) {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    Contrast (a w).pale (a w).quiet (a w).live := by
  have t : Ev (Tagged (-8) (-3) 12 w (a w)) :=
    (ha.valid.and hw).mono fun g => (g.1 _ g.2).1
  exact {
    pale := ⟨t.mono (fun g => g.pale),fun _ hx => (ha.price hw hx).1.2.2⟩
    calm := {
      raw := t.mono (fun g => RawInput.of g.quiet (fun _ u => (g.before _ u).1))
      phase := fun _ hx => (ha.price hw hx).1.1
      err := fun _ hx => (ha.price hw hx).1.2.1
    }
    raw := t.mono (fun g => RawInput.of g.live (fun _ u => (g.before _ u).2))
    prices := fun _ hx => (ha.price hw hx).2
  }

variable [Kinematics] [Primitive] [Map.Picard] [ChangeAPI] [SplitAPI] [RawAPI]
variable [Sparse] [StageOK] [TransformAPI] [GeoExterior]

theorem stitched (ha : Ungauged a)
    (ht : ∀ w : Hy Control, Ev (w ∈ controlSet) →
      Twill (a w).pale (spun (a w).quiet) (spun (a w).live)) :
    Stitched a (fun w => overlay (a w)) := by
  have hv : Ev (∀ w ∈ controlSet,
      Sailed (spun (a w).quiet) ∧ Sailed (spun (a w).live)) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      (ht w hw).flat.sailed.and (ht w hw).sailed
  constructor
  · filter_upwards [ha.valid,hv] with i t u
    exact fun w hw => valid (t w hw).1 (t w hw).2 (u w hw).1 (u w hw).2
  · filter_upwards [ha.cont,hv] with i g u
    exact ⟨spinsFamily _ (fun w hw => (u w hw).1) g.1,
      spinsFamily _ (fun w hw => (u w hw).2) g.2⟩
  · intro w hw x hx
    have t := ht w hw
    have g := t.flat
    unfold Quote SmoothQuote Diptych.opt
    simp only [overlay]
    have hf := g.finer hx
    simp only [spun_src] at hf
    exact ⟨⟨⟨g.phase hx, g.res hx, g.faint t.pale hx⟩, fun k => (t.prices hx k).bill⟩,
      t.toll hx, g.movement t.pale hx, hf⟩

end

theorem gaugeSolver [Sparse] [Dial] [Fleet] [Stage] [StageOK]
    [Launch.Decks] [Wave.Puffer] [Yard] [Soft.Geo.Match]
    [Kinematics] [Primitive] [Map.Picard] [ChangeAPI] [SplitAPI] [RawAPI]
    [TransformAPI] [GeoExterior] [EdgeAPI] [ReflectionAPI] [PrimitivePhysical]
    [Recovery] : Solver where
  stitch _ ha := ⟨_,stitched ha (fun _ hw => (contrast ha hw).twill)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Shuttle.gaugeSolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle
