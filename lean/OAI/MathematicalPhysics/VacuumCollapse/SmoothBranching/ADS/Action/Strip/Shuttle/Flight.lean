module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Kernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Through the strip

Bootstrap and completion argument for a gauge change (ADS strip initiation,
`xlocal`). We use a baseline problem whose solution is already in hand,
with milder costs; we prove estimates across to another problem,
and infer that the latter is solvable through the whole strip.

The main argument `Flight.paid` assumes an existing solution, on any
prefix of the strip. Start from the agreement with the pump.
If up to a given time the prices hold with loss, we show them without
loss on the interior. Thus we close the bootstrap by continuity.
The improvement uses local steps from `Crossing`, interspersed with
non-local steps (recovery by retarded kernel operators).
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

open scoped Ultra.Auction
open Ruler Rate CEFE Adapter
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

open RM

variable [Request] [Design]

section
variable [Moment]

/-- Initial end of the strip. -/
abbrev start := time (-9)

lemma first : start ∈ tops :=
  ⟨le_rfl,time_mono.monotone (by norm_num)⟩

lemma beforeOld : start ≤ time (-8) := time_mono.monotone (by norm_num)

lemma beforeEnd {t : ℝ} (ht : t ∈ tops) : t < time 12 :=
  ht.2.trans_lt (time_mono (by norm_num))

lemma memSlab {t x} (hx : x ∈ mat t) : ESU.exp x ∈ iSlab (Iic t) :=
  ⟨hx.1.2,(mapsExp hx).2⟩

lemma reachTime {t} (ht : t ∈ tops) {x y : V 4} (hx : x ∈ mat t)
    (hy : ‖y - x‖ ≤ r2) : y 0 ∈ fabric ∧ y 0 ≤ time 12 - r2 := by
  have hlo := hx.1.1
  have hhi := hx.1.2.trans ht.2
  have : |y 0 - x 0| ≤ r2 := (eye_le _).trans hy
  rw [abs_le] at this
  have hp := r2_pos
  refine ⟨⟨?_,?_⟩,?_⟩ <;> unfold time at * <;> linarith

variable [StagePt]

/-- Eligible problem for a gauge change. -/
structure Ready (f : ESU → Phase) : Prop where
  pos : 0 < start
  back : Background pump
  source : Map.Source (time 12) f
  old : ∀ p : ESU, p.1 ≤ time (-8) → f p = pump p

namespace Ready
variable {f : ESU → Phase} (h : Ready f) {t : ℝ}
include h

lemma ambient : Map.Ambient := ⟨h.back.smooth,h.back.good,h.back.c_zero⟩

lemma span (ht : t ∈ tops) : t ∈ Ico 0 (time 12) :=
  ⟨h.pos.le.trans ht.1,beforeEnd ht⟩

lemma initial [Kinematics] [Primitive] [Map.Picard] (ht : t ∈ tops) (hu : t ≤ time (-8)) :
    Map.Solution (time 12) f t 0 0 :=
  Map.Picard.initial h.ambient h.source (h.span ht)
    (fun p hp => h.old p (le_trans hp.1 hu))

end Ready

variable [Kinematics] [Primitive]

structure Running (l : Lap) (t : ℝ) : Prop where
  ready : Ready l.src
  top : t ∈ tops
  sol : Map.Solution (time 12) l.src t l.σ l.c

namespace Running
variable {l : Lap} {t s : ℝ} (h : Running l t)
include h

section
variable [ChangeAPI]

lemma maps {p} (hp : p ∈ iSlab (Iic t)) :
    moved l.σ p ∈ iSlab (Iic (time 12)) := by
  refine ⟨(h.sol.early p hp).le, ?_⟩
  have hn : 0 ≤ ESU.z p := hp.2
  rw [← z_via (h.sol.fixes p hp)] at hn
  exact nonneg_of_mul_nonneg_right hn (factor_pos _)

lemma land {x} (hx : x ∈ mat t) (hy : ‖l.y x - x‖ ≤ r2) :
    l.y x ∈ plate fabric :=
  ⟨(reachTime h.top hx hy).1,(mapsLog (h.maps (memSlab hx))).2⟩

lemma fly [SplitAPI] {x} (hx : x ∈ mat t) : Fly l x := by
  have g := h.ready.source
  have hp := memSlab hx
  have hq := h.maps hp
  have he : l.srcAt x = l.src (l.land x) := congrArg _ (halfEL hq.2)
  exact {
    chart := source hx
    reach := halfSrc hq.2
    sigma := h.sol.cm
    c := h.sol.cm_c
    src := g.smooth
    fixes := closure_mono (interior_mono (fun p => h.sol.fixes p)) (slab_thick _ hp)
    fixesAt := h.sol.fixes _ hp
    small := h.sol.small _ hp
    det := by rw [he]; exact g.det _ hq
    good := by rw [he]; exact g.good _ hq
  }

end

variable [Map.Picard]

lemma mono (hs : s ∈ Icc start t) : Running l s :=
  ⟨h.ready,trimTops h.top hs,Map.Picard.mono h.sol hs.2⟩

lemma ledger {s} (hj : t < s) : Book s t l.dst :=
  Map.Picard.book h.ready.ambient h.ready.source (h.ready.span h.top) h.sol
    (fun _ hp => (not_le_of_gt hj (hp.1.1.trans hp.1.2)).elim)

lemma book : Book (time 12) t l.dst := h.ledger (beforeEnd h.top)
lemma smooth : Cm ESU ∞ l.dst := h.book.smooth

lemma var [Recovery] : PhaseVariation t (l.dst - pump) :=
  phase_variation_of_book h.ready.back h.book

lemma gauged [Recovery] : HalfGauged t (l.dst - pump) :=
  (gauged_iff h.var.smooth).mp h.sol.gauged

lemma earlier (hs : s ∈ Icc start t) (hu : s ≤ time (-8)) :
    EqOn l.σ 0 (iSlab (Iic s)) ∧ EqOn l.c 0 (iSlab (Iic s)) := by
  have g := h.mono hs
  exact Map.Picard.uniq h.ready.ambient h.ready.source (h.ready.span g.top) g.sol
    (h.ready.initial g.top hu)

lemma early : OldZero l.σ ∧ OldZero l.c :=
  h.earlier ⟨le_rfl,h.top.1⟩ beforeOld

omit [Map.Picard] in
lemma was : EqOn l.src pump (iSlab (Iic start)) :=
  fun p hp => h.ready.old p (le_trans hp.1 beforeOld)

variable [ChangeAPI]

lemma rooted {p} (hp : p ∈ iSlab (Iic start)) : moved l.σ p = p := by
  rw [moved,h.early.1 hp]
  exact via_zero p

lemma was_y {x} (hx : x ∈ mat start) : l.y x = x := by
  change ESU.log (moved l.σ _) = _
  rw [h.rooted (memSlab hx)]
  exact halfLE hx

lemma was_signal {x} (hx : x ∈ mat start) : l.signal x = 0 := by
  change (l.src (ESU.exp (l.y x))).c = _
  rw [h.was_y hx,h.was (memSlab hx),h.ready.back.c_zero]

variable [SplitAPI]

lemma was_dst : EqOn l.dst pump (iSlab (Iic start)) := by
  have he : EqOn l.c (fun p => (l.src p).c) (iSlab (Iic start)) :=
    h.early.2.trans (fun p hp =>
      ((congrArg Phase.c (h.was hp)).trans (h.ready.back.c_zero p)).symm)
  refine EqOn.trans ?_ h.was
  intro p hp
  exact gauging_id h.sol.cm h.sol.cm_c h.ready.source.smooth (slab_thick _)
    h.early.1 he hp (by rw [h.was hp]; exact h.ready.back.good p)

end Running

/-! ### A pair of runs -/

structure Tandem (l r : Lap) (t : ℝ) : Prop where
  left : Running l t
  right : Running r t

namespace Tandem

variable {l r : Lap} {t : ℝ} (h : Tandem l r t)
include h

lemma top : t ∈ tops := h.left.top

lemma fly [ChangeAPI] [SplitAPI] {x} (hx : x ∈ mat t) :
    Fly l x ∧ Fly r x := ⟨h.left.fly hx,h.right.fly hx⟩

variable [Map.Picard]

lemma mono {s} (hs : s ∈ Icc start t) : Tandem l r s := ⟨h.left.mono hs,h.right.mono hs⟩

lemma zero_param : EqOn r.σ l.σ (iSlab (Iic start)) :=
  EqOn.trans h.right.early.1 (EqOn.symm h.left.early.1)

section
variable [ChangeAPI]

lemma zero_y : EqOn r.y l.y (mat start) :=
  fun _ hx => (h.right.was_y hx).trans (h.left.was_y hx).symm

lemma zero_signal : EqOn r.signal l.signal (mat start) :=
  fun _ hx => (h.right.was_signal hx).trans (h.left.was_signal hx).symm

variable [SplitAPI]

lemma zero_dst : EqOn r.dst l.dst (iSlab (Iic start)) :=
  h.right.was_dst.trans h.left.was_dst.symm

lemma zero_res : EqOn (residual r.dst) (residual l.dst) (iSlab (Iic start)) :=
  residual_congr h.right.smooth h.left.smooth (slab_thick _) h.zero_dst

lemma zero_U : EqOn r.U l.U (iSlab (Iic start)) :=
  high_congr h.right.smooth h.left.smooth (slab_thick _) h.zero_dst

lemma zero_curlU : EqOn r.curlU l.curlU (iSlab (Iic start)) :=
  highDiff₂_congr (high_cm h.right.smooth) (high_cm h.left.smooth) (slab_thick _) h.zero_U

lemma zero_curlA : EqOn r.curlA l.curlA (iSlab (Iic start)) :=
  connDiff_congr h.right.smooth.fst h.left.smooth.fst (slab_thick _)
    (fun _ hx => congrArg Phase.a (h.zero_dst hx))

end

variable [Recovery]

lemma var : PhaseVariation t (r.dst - l.dst) := by
  rw [← sub_sub_sub_cancel_right _ _ pump]
  exact phase_variation_sub h.right.var h.left.var

lemma gauged : HalfGauged t (r.dst - l.dst) := by
  rw [← sub_sub_sub_cancel_right _ _ pump]
  exact halfGauged_sub h.right.var.smooth h.left.var.smooth h.right.gauged h.left.gauged

variable [SplitAPI]

lemma recoveryC {x} (hx : x ∈ weave t) :
    (r.dstAt x - l.dstAt x).c =
      read (halfC₂ (r.U - l.U)) x := by
  have hh := h.gauged.potential (weave_slab hx)
  rw [high_sub h.right.smooth h.left.smooth] at hh
  exact hh

lemma recoveryF {x} (hx : x ∈ weave t) :
    (r.dstAt x - l.dstAt x).F =
      read (halfC₃ (r.curlU - l.curlU)) x - read (halfR₂ (r.U - l.U)) x := by
  have hd : highDiff₂ (high r.dst - high l.dst) = r.curlU - l.curlU :=
    funext fun _ =>
      highDiff₂_sub ((high_cm h.right.smooth).one _) ((high_cm h.left.smooth).one _)
  have hh := recover_F h.var h.gauged (weave_slab hx)
  rw [high_sub h.right.smooth h.left.smooth,hd] at hh
  exact hh

lemma recoveryA {x} (hx : x ∈ weave t) :
    read r.a x - read l.a x = read (halfA₂ (r.curlA - l.curlA)) x := by
  have he : (fun p => ((r.dst - l.dst) p).a) = r.a - l.a := rfl
  have hd : connDiff (r.a - l.a) = r.curlA - l.curlA :=
    funext fun _ => connDiff_sub (a:=r.a) (b:=l.a) (h.right.smooth.fst.one _) (h.left.smooth.fst.one _)
  have hh := recover_conn h.var h.gauged (weave_slab hx)
  rw [he,hd] at hh
  exact hh

end Tandem
end

section
/-! ## Funding and flight -/

variable [Scene]

section

lemma toMat' {T : Hy ℝ} {x : Hy (V 4)} (hx : Ev (x ∈ weave T)) : Ev (x ∈ mat T) :=
  hx.mono fun g => toMat _ g

lemma toLast {T : Hy ℝ} {x : Hy (V 4)} (ht : Ev (T ∈ tops)) (hx : Ev (x ∈ mat T)) :
    Ev (x ∈ mat (time 7)) :=
  (ht.and hx).mono fun ⟨g,u⟩ => ⟨⟨u.1.1,u.1.2.trans g.2⟩,u.2⟩

end

variable [Stage] [Kinematics] [Primitive]

/-- Resources required, given a baseline gauge change through the
whole strip, to solve and price a new problem `f`. -/
structure Funded (l : Hy Lap) (f : Hy (ESU → Phase)) (k : ℕ)
    (q Q : Hy (V 4 → ℝ)) (n ν : Hy ℝ) : Prop where
  base : Ev (Running l (time 7))
  ready : Ev (Ready f)
  scales : Scales n ν
  cells : Across (mat (time 7)) (Cell q)
  opt : Across (mat (time 7)) fun x => Ev (Q ∘ l.y =ᶠ[𝓝 x] q)
  mild : YardJet Q
  silk : Across (mat (time 7)) (Silk l)
  light : Light l.src
  prices : Across (plate fabric) (Bill Q n ν l.src f (k+1))

structure Flight (l r : Hy Lap) (T : Hy ℝ) (k : ℕ)
    (q Q : Hy (V 4 → ℝ)) (n ν : Hy ℝ) : Prop extends Funded l r.src k q Q n ν where
  tandem : Ev (Tandem l r T)

variable {l r : Hy Lap} {T R : Hy ℝ} {k : ℕ} {q Q : Hy (V 4 → ℝ)} {n ν : Hy ℝ}
  {x : Hy (V 4)}

lemma Funded.flight [Map.Picard] (h : Funded l r.src k q Q n ν)
    (ht : Ev (T ∈ tops)) (hr : Ev (Map.Solution (time 12) r.src T r.σ r.c)) :
    Flight l r T k q Q n ν := by
  refine ⟨h,?_⟩
  filter_upwards [ht,h.base,h.ready,hr] with i t g a b
  exact ⟨g.mono t,⟨a,t,b⟩⟩

namespace Flight

variable (h : Flight l r T k q Q n ν)
include h

lemma mono [Map.Picard] (hr : Ev (R ∈ Icc start T)) : Flight l r R k q Q n ν :=
  ⟨h.toFunded,(h.tandem.and hr).mono fun ⟨g,t⟩ => g.mono t⟩

lemma top : Ev (T ∈ tops) := h.tandem.mono Tandem.top

lemma shaft : Shaft q n ν T :=
  ⟨h.scales,h.top,fun _ hx => h.cells (toLast h.top hx)⟩

lemma matFly [ChangeAPI] [SplitAPI] :
    Across (mat T) (fun x => Ev (Fly l x ∧ Fly r x)) :=
  fun _ hx => (h.tandem.and hx).mono fun ⟨g,y⟩ => g.fly y

lemma interior {P : Hy (V 4 → Prop)} (hx : Ev (x ∈ weave T))
    (hp : Ev (Tandem l r T → ∀ y ∈ weave T, P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  filter_upwards [hx,h.tandem,hp] with i y g j
  exact (weave_open.eventually_mem y).mono fun _ u => j g _ u

lemma early {P : Hy (V 4 → Prop)} (hx : Ev (x ∈ weave T)) (hu : Ev (x 0 < start))
    (hp : Ev (Tandem l r T → ∀ y ∈ mat start, P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  filter_upwards [hx,hu,h.tandem,hp] with i y t g j
  have : x ∈ weave start := ⟨⟨y.1.1,t⟩,y.2⟩
  exact (weave_open.eventually_mem this).mono fun _ u => j g _ (toMat _ u)

lemma spool {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Hy (ESU → E)} (hf : Ev (Tandem l r T →
      Cm ESU ∞ a ∧ Cm ESU ∞ b ∧ EqOn a b (iSlab (Iic start)))) : Spool (a - b) := by
  have hv := h.tandem.and hf
  exact ⟨hv.mono fun ⟨g,j⟩ => (j g).1.sub (j g).2.1,
    hv.mono fun ⟨g,j⟩ _ u => sub_eq_zero.mpr ((j g).2.2 u)⟩

variable [ChangeAPI] [SplitAPI]

section
variable [Sparse]

def post (hx : Ev (x ∈ weave T)) : Post :=
  ⟨q,n,ν,x,h.scales,h.shaft.spot hx⟩

lemma cross (hx : Ev (x ∈ weave T)) (hb : Tab l r k q n ν purse x) :
    Crossing l r (h.post hx) k Q := by
  have v := toMat' hx
  have u := toLast h.top v
  have d := h.silk u
  have dl : Ev (‖l.y x - x‖ ≤ r2) := by
    have : ‖l.y x - x‖ ≲[coin] r2 ^ 2 := (d.map 0).val
    aprice [this,r2Fine]
  have al : Ev (l.y x ∈ plate fabric) := by
    filter_upwards [h.tandem,v,dl] with i g m j using g.left.land m j
  have dr := hb.small coinPurse.le le_rfl h.scales (h.cells u) d
  have ar : Ev (r.y x ∈ plate fabric) := by
    filter_upwards [h.tandem,v,dr] with i g m j using g.right.land m j.1
  refine ⟨?_,?_,al,ar,h.opt u,h.mild,h.light,h.prices ar,d,hb⟩
  · exact h.interior hx (.of_forall (fun g _ y => (g.fly (toMat _ y)).1))
  · exact h.interior hx (.of_forall (fun g _ y => (g.fly (toMat _ y)).2))

lemma meter [RawAPI] : Metered coin (mat T) (Tab l r k q n ν) :=
  metered h.scales (cells_boxes h.scales h.shaft.cells) h.matFly k

end

/-! ### Inputs of the gain steps vanish initially -/

variable [Map.Picard]

lemma spoolU : Spool (r.U - l.U) :=
  h.spool (.of_forall (fun g => ⟨high_cm g.right.smooth,high_cm g.left.smooth,g.zero_U⟩))

lemma spoolCurlU : Spool (r.curlU - l.curlU) :=
  h.spool (.of_forall (fun g =>
    ⟨highDiff₂_cm (high_cm g.right.smooth),highDiff₂_cm (high_cm g.left.smooth),g.zero_curlU⟩))

lemma spoolCurlA : Spool (r.curlA - l.curlA) :=
  h.spool (.of_forall (fun g =>
    ⟨connDiff_cm g.right.smooth.fst,connDiff_cm g.left.smooth.fst,g.zero_curlA⟩))

omit [ChangeAPI] [SplitAPI] in
lemma backedParam : Backed T (r.s - l.s) :=
  (h.spool (.of_forall (fun g => ⟨g.right.sol.cm,g.left.sol.cm,g.zero_param⟩))).backed

lemma backedMap : Backed T (r.y - l.y) :=
  ⟨fun _ hx => (h.matFly (toMat' hx)).mono fun ⟨f,g⟩ => g.cd_y.sub f.cd_y,
   fun _ hx hu => h.early hx hu (.of_forall (fun g _ y => sub_eq_zero.mpr (g.zero_y y)))⟩

lemma backedSignal : Backed T (r.signal - l.signal) :=
  ⟨fun _ hx => (h.matFly (toMat' hx)).mono fun ⟨f,g⟩ => g.cd_signal.sub f.cd_signal,
   fun _ hx hu => h.early hx hu (.of_forall (fun g _ y => sub_eq_zero.mpr (g.zero_signal y)))⟩

variable [Sparse] [RawAPI]

lemma initial : Across (mat start) (Tab l r k q n ν coin) := by
  have g := h.mono (R:=start) (h.top.mono fun t => ⟨le_rfl,t.1⟩)
  refine g.meter.sew g.top (fun x hx => Tab.trivial ?_ ?_ ?_ ?_)
  · exact g.interior hx (.of_forall (fun j _ y => j.zero_y (toMat _ y)))
  · exact g.interior hx (.of_forall (fun j _ y => j.zero_dst (weave_slab y)))
  · exact g.interior hx (.of_forall (fun j _ y => j.zero_param (weave_slab y)))
  · exact g.interior hx (.of_forall (fun j _ y => j.zero_res (weave_slab y)))

/-! ### The gain steps -/

variable [Recovery] [ReflectionAPI] [PrimitivePhysical]

section
variable (hb : Across (weave T) (Tab l r k q n ν purse))
include hb

omit [Recovery] [ReflectionAPI] [PrimitivePhysical] in
lemma lead {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {O : (ESU → PeakForm) → ESU → G} (ho : Gain O) :
    Across (weave T) (fun x => Mid coin k q r2 n x ν (read (O (r.U - l.U)))) :=
  ho.spike h.shaft h.spoolU h.backedSignal (fun _ hx => (h.cross hx (hb hx)).spike)

variable [GeoExterior] [TransformAPI]

/-- Recovery of potential and split curvature: three terms.
On `curlU` we just pay directly (gain of width; the result has Leak
price). On the two terms on `U`, integrate by parts on the spike.
Once we have those fields, algebra already gives the whole phase
with no-loss Mid price (in particular, connection in our bootstrap
is already cheaper than this). -/
lemma phase (hx : Ev (x ∈ weave T)) : Cord (h.post hx) k mid l.dstAt r.dstAt := by
  have d := h.cross hx (hb hx)
  have e : Due (h.post hx) k leak (read (halfC₃ (r.curlU - l.curlU))) :=
    gainC₃.pay h.shaft h.spoolCurlU (fun _ hy => (h.cross hy (hb hy)).curlU) hx
  refine d.phase (Tight.prodMk ?_ ?_)
  · exact (h.lead hb gainC₂ hx).congr
      (h.interior hx (.of_forall (fun g _ y => g.recoveryC y)))
  · exact ((due_raise (s:=mid) e (by decide)).sub (h.lead hb gainR₂ hx)).congr
      (h.interior hx (.of_forall (fun g _ y => g.recoveryF y)))

lemma conn (hx : Ev (x ∈ weave T)) : Low coin k q r2 n x ν (read r.a - read l.a) :=
  (gainA₂.pay h.shaft h.spoolCurlA
    (fun _ hy => (h.cross hy (hb hy)).curlA (h.phase hb hy)) hx).congr
    (h.interior hx (.of_forall (fun g _ y => g.recoveryA y)))

lemma param (hx : Ev (x ∈ weave T)) : Low coin k q r2 n x ν (r.s - l.s) :=
  h.shaft.recover h.backedParam
    (fun _ hy => (h.cross hy (hb hy)).vertical (h.phase hb hy)) hx

lemma der (hx : Ev (x ∈ weave T)) : Low coin k q r2 n x ν (fderiv ℝ (r.y - l.y)) :=
  (h.cross hx (hb hx)).der (h.conn hb hx) (h.param hb hx)

/-- Also improve displacements. Once differentiated displacement
is priced, we integrate vertically to get the values; then, working
on a jet probe, we also get prices through one higher order. -/
lemma displacement (hx : Ev (x ∈ weave T)) :
    Low coin (k+1) q r2 n x (r2 * ν) (r.y - l.y) := by
  have v : Low coin k q r2 n x (ν * r2) (r.y - l.y) := by
    refine h.shaft.recover h.backedMap (fun y hy => ?_) hx
    exact ((h.der hb hy).map (ContinuousLinearMap.apply ℝ _ up)).mono
      (by change ν ≲[coin] ν*r2 / waist q n y; aprice [h.scales.facts q y])
  refine ((h.der hb hx).step ((h.shaft.spot hx).val v) ?_).mono (by aprice [])
  exact h.interior hx (.of_forall (fun g _ y =>
    let fg := g.fly (toMat _ y)
    (fg.2.cd_y.sub fg.1.cd_y).differentiableAt (by decide)))

lemma improve : Across (mat T) (Tab l r k q n ν coin) :=
  h.meter.sew h.top fun _ hx =>
    let d := h.cross hx (hb hx)
    ⟨h.displacement hb hx,(h.phase hb hx).delta,h.conn hb hx,h.param hb hx,
      d.res,d.row.delta,h.der hb hx⟩

end

variable [GeoExterior] [TransformAPI]

/-- Charging a gauge change. -/
theorem paid : Across (mat T) (Tab l r k q n ν coin) := by
  refine h.meter.bootstrap coinPurse
    (h.top.mono fun g => ⟨starts first,g.1⟩) h.initial (fun _ hs hb => ?_)
  exact (h.mono hs).improve (fun _ hx => hb (toMat' hx))

end Flight

end

/-! ## Regularity and completion -/

omit [Request] [Design] in
lemma lockList {k : ℕ} {w : Hy (List (Fin 4))} (hw : Ev (w.length ≤ k)) :
    ∃ v : List (Fin 4), v.length ≤ k ∧ Ev (w = v) := by
  have : Ev (w ∈ frWords 4 k) := hw.mono fun g => mem_frWords.mpr g
  simpa only [mem_frWords] using lockFinite this

section
variable [Moment]

lemma oldWords [SplitAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : Cm ESU ∞ f) (ho : OldZero f) (w : List (Fin 4)) :
    OldZero (Ederivs w f) := by
  have hz : Cm ESU ∞ (0 : ESU → E) := cm_const
  have hf' : Cm ESU 0 (Ederivs w f) := hf.frDs ESU.isDFrame w (by rw [zero_add]; exact kInf)
  have hz' : Cm ESU 0 (Ederivs w (0 : ESU → E)) := hz.frDs ESU.isDFrame w (by rw [zero_add]; exact kInf)
  have h := dense_congr hf'.continuous hz'.continuous (frDs_congr _ w) (slab_thick _) ho
  unfold Ederivs at h
  rw [frDs_zero] at h
  exact h

abbrev ceiling : ℝ := (m ^ 6)⁻¹

variable [Kinematics]

def Margin (l : Lap) (t : ℝ) :=
  Map.Regular (time 12) t l.σ l.c r2 ceiling

variable [StagePt] [Primitive]

lemma Running.margin [SplitAPI] [ChangeAPI] [Map.Picard]
    {l : Lap} {t} (h : Running l t)
    (hr : r2 ≤ radius - r2)
    (hq : ∀ x ∈ mat t, ‖l.y x - x‖ ≤ r2 ∧ ‖l.s x‖ ≤ r2)
    (hw : ∀ w : List (Fin 4), w.length ≤ 5 → ∀ x ∈ mat t,
      ‖Ederivs w l.σ (ESU.exp x)‖ ≤ ceiling ∧
      ‖Ederivs w l.c (ESU.exp x)‖ ≤ ceiling) :
    Margin l t := by
  have cut {p} (hp : p ∈ iSlab (Iic t)) :
      p ∈ iSlab (Iic start) ∨ (∃ x ∈ mat t, p = ESU.exp x) := by
    rcases le_total p.1 start with hy|hy
    · exact .inl ⟨hy,hp.2⟩
    · exact .inr ⟨_,mapsLog ⟨⟨(starts first).le.trans hy,hp.1⟩,hp.2⟩,(halfEL hp.2).symm⟩
  constructor
  · intro p hp
    refine le_trans ?_ hr
    rcases cut hp with g|⟨x,hx,rfl⟩
    · rw [h.early.1 g,Pi.zero_apply,norm_zero]
      exact r2_pos.le
    · exact (hq x hx).2
  · intro p hp
    rcases cut hp with g|⟨x,hx,rfl⟩
    · rw [h.rooted g]
      refine le_trans g.1 ?_
      unfold start time
      linarith [r2_pos]
    · exact (reachTime h.top hx (hq x hx).1).2
  · intro w wl p hp
    rcases cut hp with g|⟨x,hx,rfl⟩
    · rw [oldWords h.sol.cm h.early.1 w g,oldWords h.sol.cm_c h.early.2 w g]
      have hc : 0 ≤ ceiling := by unfold ceiling; positivity
      simpa using hc
    · exact hw w wl x hx

end

variable [Scene] [Stage] [Kinematics] [Primitive] [Sparse]
variable [SplitAPI] [ChangeAPI] [RawAPI] [GeoExterior] [TransformAPI]
variable [Recovery] [ReflectionAPI] [PrimitivePhysical] [Map.Picard]

variable {l r : Hy Lap} {T : Hy ℝ} {q Q : Hy (V 4 → ℝ)} {n ν : Hy ℝ}

lemma Flight.margin (h : Flight l r T 5 q Q n ν) : Ev (Margin r T) := by
  have hr : Ev (r2 ≤ radius - r2) := by aprice [radius_pos,r2Fine]
  have hq : Ev (∀ x ∈ mat T, ‖r.y x - x‖ ≤ r2 ∧ ‖r.s x‖ ≤ r2) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (h.paid hx).small le_rfl coinPurse.le h.scales
        (h.shaft.cells hx) (h.silk (toLast h.top hx))
  have hw : Ev (∀ w : List (Fin 4), w.length ≤ 5 → ∀ x ∈ mat T,
      ‖Ederivs w r.σ (ESU.exp x)‖ ≤ ceiling ∧
      ‖Ederivs w r.c (ESU.exp x)‖ ≤ ceiling) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun wl =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨v,hv,he⟩ := lockList wl
    have hh := (h.paid hx).crude h.scales (h.shaft.cells hx) (h.silk (toLast h.top hx))
      ((h.matFly hx).mono fun g => g.2) v hv
    filter_upwards [he,hh] with i hi hj
    rw [hi]
    exact hj
  filter_upwards [h.tandem,hr,hq,hw] with i hg rr qq ww using hg.right.margin rr qq ww

theorem Funded.complete {f : Hy (ESU → Phase)} (h : Funded l f 5 q Q n ν) :
    Ev (∃ σ c, Map.Solution (time 12) f (time 7) σ c) := by
  have hm : Ev (∀ t ∈ tops, ∀ σ c, Map.Solution (time 12) f t σ c →
      Margin ⟨f,σ,c⟩ t) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_forall.mpr fun _ =>
      ev_forall.mpr fun _ => ev_imp.mpr fun g => (Funded.flight h ht g).margin
  filter_upwards [h.ready,hm] with i g m
  exact Map.Picard.complete g.ambient g.source (beforeEnd last) ⟨g.pos.le,last.1⟩
    ⟨_,_,g.initial first beforeOld⟩ r2_pos m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle
