module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Twin gauge changes

Strip initiation for reversal (ADS `xlocal`). We now apply the gauge
change result from `Flight` twice. First from the pump to a comparatively
smooth field (ordinary costs suffice), then from there to a potentially
wilder one (with the sharp conormal profile).

To apply the result at all orders, the key is
that only pricing—not the gauge change itself—depends on order.
We define once and for all an operation `spun` of putting an input
into gauge.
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

open SmoothBranching.Extensions
open scoped Ultra.Auction
open Ruler Rate CEFE Adapter
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

open RM

variable [Request] [Design]

/-! ## Selecting solutions

We want the selected output untouched, initially, on the full sphere
(not just physical half). We may normalize a solution to ensure this,
since off-half values of gauge parameters are free.
-/

section
variable [Moment] [StagePt] [Primitive] [Kinematics]

structure Cut (l : Lap) : Prop extends Running l (time 7) where
  untouched : ∀ p : ESU, p.1 ≤ start → l.dst p = pump p

structure Sailed (l : Lap) : Prop extends Cut l where
  margin : Margin l (time 7)
  close : ∀ x ∈ mat (time 7), ‖l.y x - x‖ ≤ r2

lemma Sailed.land [ChangeAPI] {l : Lap} (h : Sailed l) {x}
    (hx : x ∈ mat (time 7)) : l.y x ∈ plate fabric :=
  h.toRunning.land hx (h.close _ hx)

/-- Gauge change, fixed choice as a function of source alone. -/
def spun (f : ESU → Phase) : Lap :=
  let w := Classical.epsilon (fun w : (ESU → _) × (ESU → _) => Cut ⟨f,w.1,w.2⟩)
  ⟨f,w.1,w.2⟩

variable [SplitAPI] [Recovery]

omit [Kinematics] [Request] [Design] [Moment] in
private lemma sameGauge (ha : Cm ESU ∞ pump) {t : ℝ} {u v : ESU → Phase}
    (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) (he : EqOn u v (iSlab (Iic t)))
    (hg : Gauged t v) : Gauged t u := by
  have h := (gauged_iff (hv.sub ha)).mp hg
  have e : EqOn (u - pump) (v - pump) (iSlab (Iic t)) :=
    fun _ x => congrArg (· - _) (he x)
  refine (gauged_iff (hu.sub ha)).mpr ⟨?_,?_⟩
  · exact (gain_halfA₁.through (fun _ x => congrArg Phase.a (e x))).trans h.conn
  · have d := high_congr (hu.sub ha) (hv.sub ha) (slab_thick _) e
    exact EqOn.trans (fun _ x => congrArg Phase.c (e x))
      (h.potential.trans (gain_halfC₂.through d.symm))

variable [Map.Picard] [RawAPI] [ChangeAPI]

private lemma rechoose {l : Lap} {t : ℝ} (h : Running l t)
    {σ : ESU → TAlg} {c : ESU → Frag} (hs : Cm ESU ∞ σ) (hc : Cm ESU ∞ c)
    (es : EqOn σ l.σ (iSlab (Iic t))) (ec : EqOn c l.c (iSlab (Iic t))) :
    Running ⟨l.src,σ,c⟩ t := by
  have em : EqOn (moved σ) (moved l.σ) (iSlab (Iic t)) :=
    fun p hp => congrArg (via · p) (es hp)
  have ed : EqOn (gauging σ c l.src) l.dst (iSlab (Iic t)) := by
    intro p hp
    unfold Lap.dst gauging resplit changeRaw
    rw [es hp,ec hp,em hp,connDiff₀_congr hs h.sol.cm (slab_thick _) es hp,
      highDiff_congr hc h.sol.cm_c (slab_thick _) ec hp]
  have old : iSlab (Iic 0) ⊆ iSlab (Iic t) :=
    fun _ x => ⟨le_trans x.1 (h.ready.pos.le.trans h.top.1),x.2⟩
  have wall {p : ESU} (t' : p.1 ≤ t) (z : ESU.z p = 0) :
      p ∈ iSlab (Iic t) := ⟨t',z.ge⟩
  have hg := sameGauge h.ready.back.smooth
    (cm_gauging hs hc h.ready.source.smooth) h.smooth ed h.sol.gauged
  refine ⟨h.ready,h.top,?_⟩
  change Map.Solution _ l.src _ σ c
  exact {
    cm := hs
    cm_c := hc
    zero := (es.mono old).trans h.sol.zero
    zero_c := (ec.mono old).trans h.sol.zero_c
    fixes := fun p hp => by rw [es hp]; exact h.sol.fixes _ hp
    wall := fun p t' z => (es (wall t' z)).trans (h.sol.wall _ t' z)
    trace := fun p t' z => by rw [ec (wall t' z)]; exact h.sol.trace _ t' z
    small := fun p hp => by rw [es hp]; exact h.sol.small _ hp
    early := fun p hp => by rw [em hp]; exact h.sol.early _ hp
    gauged := hg
  }

lemma choose {l : Lap} (h : Running l (time 7)) : Cut (spun l.src) := by
  refine Classical.epsilon_spec
    (p:=fun w : (ESU → _) × (ESU → _) => Cut ⟨l.src,w.1,w.2⟩) ?_
  obtain ⟨s,hs,ht⟩ := exists_between (show start < time (-8) from time_mono (by norm_num))
  let v (p : ESU) := Real.smoothTransition ((p.1 - s) / (time (-8) - s))
  have hd : Cm ESU ∞ v :=
    ESU.cm_fst.postcomp
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  let I := {p : ESU | p.1 < s}
  have hv {p} (hp : p ∈ I) : v p = 0 := by
    have hp : p.1 < s := hp
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.le) (sub_nonneg.mpr ht.le)
  have hd' : 0 < time (-8) - s := sub_pos.mpr ht
  let σ (p) := v p • l.σ p
  let c (p) := v p • l.c p
  have es {p : ESU} (hp : p ∈ ESU.half) : σ p = l.σ p ∧ c p = l.c p := by
    rcases le_total p.1 (time (-8)) with u|u
    · have r := h.earlier ⟨beforeOld,time_mono.monotone (by norm_num)⟩ le_rfl
      simp [σ,c,r.1 ⟨u,hp⟩,r.2 ⟨u,hp⟩]
    · have : v p = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd').mpr (by linarith))
      simp [σ,c,this]
  have hsmooth : Cm ESU ∞ σ := hd.smul h.sol.cm
  have csmooth : Cm ESU ∞ c := hd.smul h.sol.cm_c
  have r := rechoose h hsmooth csmooth
    (fun _ x => (es x.2).1) (fun _ x => (es x.2).2)
  refine ⟨(σ,c),r,?_⟩
  have eq : EqOn l.src pump I :=
    fun p x => h.ready.old p ((show p.1 < s from x).trans ht).le
  have z : EqOn c (fun p => (l.src p).c) I := by
    intro p x
    simp [c,hv x,eq x,h.ready.back.c_zero]
  intro p hp
  have y : p ∈ I := lt_of_le_of_lt hp hs
  have ho : IsOpen I := isOpen_lt continuous_fst continuous_const
  exact (gauging_id hsmooth csmooth h.ready.source.smooth
    (by rw [ho.interior_eq]; exact subset_closure)
    (fun _ x => by simp [σ,hv x]) z y
    (by rw [eq y]; exact h.ready.back.good _)).trans (eq y)

end

section
variable [Scene] [Stage] [Kinematics] [Primitive] [Map.Picard]
variable {l : Hy Lap} {q Q : Hy (V 4 → ℝ)} {n ν : Hy ℝ} {f : Hy (ESU → Phase)}

lemma Funded.swim {k : ℕ} (h : Funded l f k q Q n ν) (hs : Ev (Sailed (spun f))) :
    Flight l (spun f) (time 7) k q Q n ν :=
  Funded.flight h (.of_forall last) (hs.mono fun g => g.sol)

variable [Sparse] [SplitAPI] [ChangeAPI] [RawAPI] [Recovery] [ReflectionAPI]
variable [GeoExterior] [TransformAPI] [PrimitivePhysical]

theorem Funded.sailed (h : Funded l f 5 q Q n ν) : Ev (Sailed (spun f)) := by
  have d : Ev (Cut (spun f)) := by
    filter_upwards [h.complete,h.ready] with i w a
    obtain ⟨σ,c,g⟩ := w
    exact choose (l:=⟨f,σ,c⟩) ⟨a,last,g⟩
  have r : Flight l (spun f) (time 7) 5 q Q n ν :=
    Funded.flight h (.of_forall last) (d.mono fun g => g.sol)
  have close : Ev (∀ x ∈ mat (time 7), ‖(spun f).y x - x‖ ≤ r2) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      ((r.paid hx).small le_rfl coinPurse.le h.scales (h.cells hx)
        (h.silk hx)).mono fun z => z.1
  filter_upwards [d,r.margin,close] with i a b c using ⟨a,b,c⟩

end

/-! ## Eligibility -/

section
variable [Moment] [StagePt]

def still : Lap := ⟨pump,0,0⟩

structure RawInput (f : ESU → Phase) : Prop where
  book : Book (time 12+1) (time 12) f
  old : ∀ p : ESU, p.1 ≤ time (-8) → f p = pump p

lemma RawInput.of {f : ESU → Phase} {t} (hb : Book t (time 12) f)
    (ho : ∀ p : ESU, p.1 ≤ time (-8) → f p = pump p) : RawInput f :=
  ⟨{ hb with actual := fun _ hp => (not_lt_of_ge (hp.1.1.trans hp.1.2) (lt_add_one _)).elim },ho⟩

lemma RawInput.pumpOk [EdgeAPI] (h : Background pump) : RawInput pump :=
  ⟨⟨h.smooth,fun _ _ => rfl,fun p _ => h.good p,
    fun p _ _ => by rw [sub_self]; exact EdgeAPI.edge_zero p,
    fun _ hp => (not_lt_of_ge (hp.1.1.trans hp.1.2) (lt_add_one _)).elim⟩,
    fun _ _ => rfl⟩

variable [Kinematics] [ChangeAPI] [SplitAPI]

lemma still_dst (h : Background pump) : still.dst = pump :=
  funext fun p => gauging_id cm_const cm_const h.smooth
    (s:=univ) (by simp) (fun _ _ => rfl) (fun p _ => (h.c_zero p).symm)
    (mem_univ p) (h.good p)

omit [Request] [Design] [Moment] [SplitAPI] in
lemma still_y {x} (hx : x ∈ dish) : still.y =ᶠ[𝓝 x] id := by
  have v := (isOpen_lt continuous_ρ continuous_const).eventually_mem (source hx)
  exact v.mono fun z hz =>
    (congrArg ESU.log (via_zero (ESU.exp z))).trans (ESU.log_exp hz)

end

omit [Request] [Design] in
lemma solder_ok {z : Hy Phase} (ha : Arrives 0 z.a) : Ev (z.solder.det ≠ 0) :=
  (ha.push smooth_S.continuous.continuousAt.matrix_det).tendsto.eventually_ne
    (by simp [S_zero])

variable [Scene] {x : Hy (V 4)}

lemma mfact [Sparse] : Ev (0 < M) ∧ M ≺[strap] 1 ∧ r2 ≐[strap] 1 ∧ coin < strap :=
  ⟨.of_forall M_pos,MSmall,r2Pay,coinStrap⟩

lemma yardDish [Sparse] (hx : Ev (x ∈ plate fabric)) : Ev (x ∈ dish) :=
  ((fabricDish.and hx).mono fun u => u.1 u.2)

lemma topFabric (hx : Ev (x ∈ mat (time 7))) : Ev (x ∈ plate fabric) :=
  hx.mono fun g => matFabric last g

section
variable [Sparse] [Stage] [StageOK]

lemma pumpDet : Ev (∀ p, (pump p).solder.det ≠ 0) := by
  refine ev_forall.mpr fun p => solder_ok ?_
  have h : Ev (‖pump p‖ ≤ M ^ (0.483 : ℝ)) :=
    (StageOK.small []).mono fun g => g _
  have d := Arrives.nil (x:=pump p) (b:=strap) (by aprice [h,mfact])
  exact d.push continuous_fst.continuousAt

lemma ready {f : Hy (ESU → Phase)} (hf : Ev (RawInput f))
    (ha : Across (plate fabric) fun z => Arrives 0 (read f z).a) :
    Ev (Ready f) := by
  have d : Ev (∀ z ∈ plate fabric, (read f z).solder.det ≠ 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => solder_ok (ha hz)
  filter_upwards [hf,start_pos,StageOK.background,d,pumpDet] with i g p b dd pd
  refine ⟨p,b,⟨g.book,?_⟩,g.old⟩
  intro y hy
  rcases le_total y.1 (time (-8)) with u | u
  · rw [g.old y u]; exact pd _
  · have m : y ∈ iSlab fabric :=
      ⟨⟨le_trans (time_mono.monotone (by norm_num)) u,hy.1⟩,hy.2⟩
    have eq : read f (ESU.log y) = f y := congrArg _ (halfEL hy.2)
    rw [← eq]
    exact dd _ (mapsLog m)

lemma stillRun [EdgeAPI] [Kinematics] [Primitive] [Map.Picard] :
    Ev (Running still (time 7)) := by
  filter_upwards [StageOK.background,pumpDet,start_pos] with i g d h
  have a := RawInput.pumpOk g
  have u : Ready pump := ⟨h,g,⟨a.book,fun p _ => d p⟩,a.old⟩
  exact ⟨u,last,Map.Picard.initial u.ambient u.source (u.span last) (fun _ _ => rfl)⟩

end

/-! ## The smoother input -/

section
variable [Stage]

abbrev Afloat [Kinematics] [Primitive] (l : Hy Lap) := Ev (Sailed l)

structure Calm (f : Hy (ESU → Phase)) : Prop where
  raw : Ev (RawInput f)
  phase : Across (plate fabric) fun x => AllJetAt rope m (read (f - pump)) x
  err : Across (plate fabric) fun x => AllJetAt rope m (read (residual f)) x

/-- Costs in the smoother problem: phases and gauge changes.
(The more delicate residual comparison is separate.) -/
structure FlatRun [Kinematics] [Primitive] (l : Hy Lap) : Prop where
  calm : Calm l.src
  sailed : Afloat l
  phase : Across (mat (time 7)) fun x => AllJetAt rope m (read (l.dst - pump)) x
  param : Across (mat (time 7)) fun x => AllJetAt rope m l.s x
  map : Across (mat (time 7)) fun x => AllJetAt rope m (l.y - id) x

end

variable [Sparse]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}

lemma tiny (h : AllJetAt rope m f x) : AllJetAt coin (r2 ^ 2) f x :=
  fun j => (h j).cashAway (by aprice [mFine])

lemma paleTiny (h : AllJetAt coin (M ^ (0.35 : ℝ)) f x) :
    AllJetAt coin (r2 ^ 2) f x :=
  fun j => (h j).mono (by aprice [mfact])

omit [Sparse] in
lemma stillJet : AllJetAt coin (r2 ^ 2) (fun _ => (0 : E)) x :=
  fun _ => .const (by simp; aprice [])

end

lemma eyeCell (hx : Ev (x ∈ plate fabric)) : Cell optic x :=
  opticCell (φ:=id) hx (.of_forall contDiffAt_id)
    (fun j => (stillJet j).congr (.of_forall (Eventually.of_forall fun _ => sub_self _)))

section
variable [Stage] [StageOK] {f : Hy (ESU → Phase)}

lemma pumpTiny (hx : Ev (x ∈ plate fabric)) :
    AllJetAt coin (r2 ^ 2) (read pump) x :=
  fun j => (pump_price (yardDish hx) j).mono (by aprice [mfact])

lemma phaseTiny (hx : Ev (x ∈ plate fabric)) (hf : AllJetAt rope m (read (f - pump)) x) :
    AllJetAt coin (r2 ^ 2) (read f) x :=
  fun j => ((tiny hf j).add (pumpTiny hx j)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

lemma Calm.light (h : Calm f) : Light f :=
  fun _ hx => ⟨phaseTiny hx (h.phase hx),smallMild (tiny (h.err hx))⟩

lemma Calm.ready (h : Calm f) : Ev (Ready f) :=
  Shuttle.ready h.raw (fun _ hx =>
    (smallHere (h.light hx).1).push continuous_fst.continuousAt)

lemma FlatRun.silk [Kinematics] [Primitive] {l : Hy Lap} (h : FlatRun l) :
    Across (mat (time 7)) (Silk l) :=
  fun _ hx => ⟨phaseTiny (topFabric hx) (h.phase hx),tiny (h.param hx),tiny (h.map hx)⟩

omit [Sparse] [Stage] [StageOK] in
lemma readMinus {a b : Hy (ESU → Res)} (ha : AllJetAt rope m (read a) x)
    (hb : AllJetAt rope m (read b) x) :
    AllJetAt rope m (read (a - b)) x :=
  fun j => (ha j).sub (hb j)

section

variable [WGeo.Yard] [Soft.Geo.Match]

lemma pumpErr (hx : Ev (x ∈ plate fabric)) :
    AllJetAt rope m (read (residual pump)) x :=
  fun j => ((residue_price (yardDish hx) 1 j).mono_budget coinRope.le).mono (by aprice [])

lemma pumpLight : Light pump :=
  fun _ hx => ⟨pumpTiny hx,smallMild (tiny (pumpErr hx))⟩

lemma Calm.prices (h : Calm f) (k : ℕ) :
    ∃ ν : Hy ℝ, Scales r2 ν ∧ Across (plate fabric) (Bill optic r2 ν pump f k) := by
  obtain ⟨ν,s,hf⟩ := calm_fuse (k:=k) (fun _ hx =>
    (h.phase hx k).prodMk (readMinus (h.err hx) (pumpErr hx) k))
  refine ⟨_,s,fun x hx => ?_⟩
  have q := ((eyeCell hx).spot s).tight (hf hx)
  have d : ν ≲[coin] ν / waist optic r2 x := by aprice [s.facts optic x]
  have z : ν ≲[coin] ν / r2 / waist optic r2 x := by aprice [s.facts optic x]
  exact ⟨q.fst.mono d,q.fst.fst,q.snd.mono z,
    q.snd.snd.fst.mono (by aprice [r2Fine])⟩

variable [EdgeAPI] [Kinematics] [Primitive] [Map.Picard] [ChangeAPI] [SplitAPI]

/-- Funding the smoother problem. Here the minimum width is the whole
strip scale; thus the phase for conormal pricing is immaterial and we
just use `optic`. The price parameter `ν` depends on the order needed; it
may have polynomial losses in `M` relative to `m`. -/
lemma Calm.funded (h : Calm f) (k : ℕ) :
    ∃ ν : Hy ℝ, Funded still f k optic optic r2 ν := by
  obtain ⟨ν,s,hf⟩ := h.prices (k+1)
  refine ⟨ν,stillRun,h.ready,s,(fun _ hx => eyeCell (topFabric hx)),?_,
    (fun _ hx => (eyeCell hx).vertical.phase),?_,pumpLight,hf⟩
  · exact fun _ hx => (yardDish (topFabric hx)).mono fun y =>
      (still_y y).mono fun _ e => congrArg optic e
  · intro x hx
    exact {
      phase := fun j => (pumpTiny (topFabric hx) j).congr
        (StageOK.background.mono fun g => by rw [Lap.dstAt,still_dst g])
      param := stillJet
      map := fun j => (stillJet j).congr ((yardDish (topFabric hx)).mono fun y =>
        (still_y y).mono fun _ e => sub_eq_zero.mpr e)
    }

variable [RawAPI] [Recovery] [ReflectionAPI]
variable [GeoExterior] [TransformAPI] [PrimitivePhysical]

theorem Calm.spool (h : Calm f) : FlatRun (spun f) := by
  obtain ⟨ν,hf⟩ := h.funded 5
  have g := hf.sailed
  refine ⟨h,g,?_,?_,?_⟩
  all_goals
    intro x hx k
    obtain ⟨a,hk⟩ := h.funded k
    have t := (hk.swim g).paid hx
    apply calm_unfuse hk.scales (hk.cells hx)
  · refine t.bill.phase.congr ?_
    filter_upwards [StageOK.background] with i g
    change read ((spun f).dst - pump) =ᶠ[𝓝 x] read ((spun f).dst - still.dst)
    rw [still_dst g]
  · have d : a ≲[coin] a / waist optic r2 x := by aprice [hk.scales.facts optic x]
    exact (t.param.mono d).congr (.of_forall (Eventually.of_forall fun _ => (sub_zero _).symm))
  · have d : r2 * a ≲[coin] a / waist optic r2 x := by aprice [hk.scales.facts optic x]
    exact ((((hk.cells hx).spot hk.scales).lower t.map k.le_succ).mono d).congr
      ((yardDish (topFabric hx)).mono fun y => EventuallyEq.sub .rfl (still_y y).symm)

end

end

/-! ## The coordinate for conormal pricing -/

/-- A point map near identity to the rather mild accuracy M^.35. -/
abbrev Faint (P : Hy (ESU → V 4)) (x : Hy (V 4)) :=
  AllJetAt coin (M ^ (0.35 : ℝ)) (read P - id) x

structure Pale (P : Hy (ESU → V 4)) : Prop where
  smooth : Ev (Cm ESU ∞ P)
  faint : Across (plate fabric) (Faint P)

abbrev cleft [Moment] (P : ESU → V 4) := optic ∘ read P

variable {P : Hy (ESU → V 4)}

lemma Pale.cells (h : Pale P) : Across (plate fabric) (Cell (cleft P)) :=
  fun _ hx => opticCell hx (h.smooth.mono fun g => cd_read (g _))
    (paleTiny (h.faint hx))

lemma Pale.mild (h : Pale P) : YardJet (read P) :=
  fun _ hx => mapMild (yardDish hx) (paleTiny (h.faint hx))

variable [Kinematics]

def Lap.pass (l : Lap) (P : ESU → V 4) := P ∘ moved l.σ

variable [Stage] [Primitive] {l : Hy Lap}

namespace Afloat

omit [Sparse]
variable [ChangeAPI] (h : Afloat l)
include h

lemma land (hx : Ev (x ∈ mat (time 7))) : Ev (l.y x ∈ plate fabric) :=
  (h.and hx).mono fun a => a.1.land a.2

lemma smooth (hp : Ev (Cm ESU ∞ P)) :
    Ev (Cm ESU ∞ (l.pass P)) :=
  (h.and hp).mono fun a p =>
    (a.2 _).comp p (cdAt_moved le_rfl (a.1.sol.cm p))

variable [SplitAPI]

lemma fly (hx : Ev (x ∈ mat (time 7))) : Ev (Fly l x) :=
  (h.and hx).mono fun a => a.1.toRunning.fly a.2

lemma pass (hx : Ev (x ∈ mat (time 7))) :
    Ev (read (l.pass P) =ᶠ[𝓝 x] read P ∘ l.y) :=
  (h.fly hx).mono fun a => a.exp_y.symm.fun_comp P

lemma cleft (hx : Ev (x ∈ mat (time 7))) :
    Ev (cleft P ∘ l.y =ᶠ[𝓝 x] cleft (l.pass P)) :=
  (h.pass (P:=P) hx).mono fun e => e.symm.fun_comp optic

end Afloat

namespace FlatRun

variable (h : FlatRun l)
include h

lemma pair (hx : Ev (x ∈ mat (time 7))) (k : ℕ) :
    PairAt rope k m l.y id x x :=
  PairAt.of_right (.id (dishBound (yardDish (topFabric hx)))) (by aprice [mFine])
    (h.map hx k)

variable [ChangeAPI]

lemma increment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (V 4 → E)} (hg : Across (plate fabric) fun y => AllJetAt rope 1 g y)
    (hx : Ev (x ∈ mat (time 7))) :
    AllJetAt rope m (g ∘ l.y - g) x := by
  intro k
  have f := h.pair hx k
  refine (f.comp_left (q:=g) (r:=g) (PairAt.of_segment ?_ f.val)).sub_jet
  intro y hy
  refine hg ?_ _
  filter_upwards [h.sailed.land hx,topFabric hx,hy] with i a b e
  exact (convexPlate (convex_Icc ..)).segment_subset a b e

variable [SplitAPI]

lemma movement (hp : Pale P) (hx : Ev (x ∈ mat (time 7))) :
    AllJetAt rope m (read (l.pass P - P)) x :=
  fun k => (h.increment (fun _ y j => (hp.mild y j).mono_budget coinRope.le) hx k).congr
    ((h.sailed.pass hx).mono fun e => e.sub .rfl)

lemma faint (hp : Pale P) (hx : Ev (x ∈ mat (time 7))) :
    Faint (l.pass P) x := by
  have d : m ≺[rope] M ^ (0.35 : ℝ) := by aprice [mFine,Mpower 0.35]
  exact fun k => (((h.movement hp hx k).cashAway d).add (hp.faint (topFabric hx) k)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma cells (hp : Pale P) : Across (mat (time 7)) (Cell (cleft (l.pass P))) :=
  fun _ hx => opticCell (topFabric hx)
    ((h.sailed.smooth hp.smooth).mono fun g => cd_read (g _))
    (paleTiny (h.faint hp hx))

end FlatRun

/-! ## The sharper input -/

structure Contrast (P : Hy (ESU → V 4)) (f g : Hy (ESU → Phase)) : Prop where
  pale : Pale P
  calm : Calm f
  raw : Ev (RawInput g)
  prices : Across (plate fabric) fun x => ∀ k, Bill (cleft P) m m f g k x

/-- Two solutions together with all-order prices. -/
structure Twill (P : Hy (ESU → V 4)) (l r : Hy Lap) : Prop where
  pale : Pale P
  flat : FlatRun l
  sailed : Afloat r
  prices : Across (mat (time 7)) fun x =>
    ∀ k, Tab l r k (cleft (l.pass P)) m m coin x

namespace Contrast

variable [StageOK] {f g : Hy (ESU → Phase)}

omit [Kinematics] [Primitive] in
lemma ready (h : Contrast P f g) : Ev (Ready g) := by
  refine Shuttle.ready h.raw (fun x hx => ?_)
  let p : Post := ⟨cleft P,m,m,x,sharpScales,(h.pale.cells hx).spot sharpScales⟩
  have d := (h.calm.light hx).1
  have c : Cord p 0 low (fun y => (read f y).a) (fun y => (read g y).a) :=
    ⟨fun j => (smallMild d j).fst,(h.prices hx 0).conn⟩
  exact c.arrives ((smallHere d).push continuous_fst.continuousAt)

variable [ChangeAPI] [SplitAPI]

/-- Funding the sharp problem. The minimum width is now `m`; and we
really do need our phase to be transformed correctly. This is the
point of carrying around the pale point map, whose new state is
`l.pass P` after the first solve. Its pullback of `optic` (`cleft`)
is our phase. -/
lemma funded (h : Contrast P l.src g) (hl : FlatRun l) (k : ℕ) :
    Funded l g k (cleft (l.pass P)) (cleft P) m m where
  base := hl.sailed.mono fun a => a.toRunning
  ready := h.ready
  scales := sharpScales
  cells := hl.cells h.pale
  opt := fun _ hx => hl.sailed.cleft hx
  mild := fun _ hx => (h.pale.cells hx).vertical.phase
  silk := hl.silk
  light := h.calm.light
  prices := fun _ hx => h.prices hx (k+1)

variable [WGeo.Yard] [Soft.Geo.Match] [EdgeAPI]
variable [RawAPI] [Recovery] [ReflectionAPI] [Map.Picard]
variable [GeoExterior] [TransformAPI] [PrimitivePhysical]

theorem twill (h : Contrast P f g) : Twill P (spun f) (spun g) := by
  have hl := h.calm.spool
  have hd := Contrast.funded h hl
  have hs := (hd 5).sailed
  exact ⟨h.pale,hl,hs,fun _ hx k => ((hd k).swim hs).paid hx⟩

end Contrast

/-- Additional prices for differentiated point maps. A movement after
postcomposition still has Move price, by the ordinary smoothness of the
pale map. Its first derivative still has Low price: this uses more than
just differentiating that estimate. -/
theorem Twill.toll [ChangeAPI] [SplitAPI] {r : Hy Lap}
    (h : Twill P l r) (hx : Ev (x ∈ mat (time 7))) (k : ℕ) :
    MapBill (cleft (l.pass P)) (read (r.pass P - l.pass P)) k x := by
  let p : Post := ⟨_,_,_,_,sharpScales,(h.flat.cells h.pale hx).spot sharpScales⟩
  have t := h.prices hx k
  have m₁ := mapMild (yardDish (topFabric hx)) (tiny (h.flat.map hx))
  have d : Cord p k move l.y r.y := ⟨m₁,p.spot.lower t.map k.le_succ⟩
  have stays (u : Hy (V 4)) (hu : Ev (u ∈ segment ℝ (r.y x) (l.y x))) :
      AllJetAt coin 1 (read P) u := by
    apply h.pale.mild
    filter_upwards [h.sailed.land hx,h.flat.sailed.land hx,hu] with i a b c
    exact (convexPlate (convex_Icc ..)).segment_subset a b c
  have e : Ev (read (r.pass P - l.pass P) =ᶠ[𝓝 x] read P ∘ r.y - read P ∘ l.y) :=
    ((h.sailed.pass (P:=P) hx).and (h.flat.sailed.pass hx)).mono fun a => a.1.sub a.2
  refine ⟨(d.compose stays).delta.congr e,?_⟩
  have diff : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ r.y y ∧ DifferentiableAt ℝ l.y y) := by
    filter_upwards [h.sailed.fly hx,h.flat.sailed.fly hx] with i a b
    have hi : 1 ≤ (∞ : ℕ∞ω) := by decide
    filter_upwards [(a.cd_y.of_le hi).eventually (by decide),
      (b.cd_y.of_le hi).eventually (by decide)] with y c g
    exact ⟨c.differentiableAt (by decide),g.differentiableAt (by decide)⟩
  have j : Cord p k low (fderiv ℝ l.y) (fderiv ℝ r.y) :=
    ⟨fun i => (m₁ (i+1)).fderiv,
      t.der.congr (diff.mono fun g => g.mono fun _ z => (fderiv_sub z.1 z.2).symm)⟩
  have b := (d.toRate low).compose (L:=fderiv ℝ (read P)) (fun u hu i => (stays u hu (i+1)).fderiv)
  refine ((b.map (ContinuousLinearMap.compL ℝ _ _ _)).app j).delta.congr ?_
  filter_upwards [h.pale.smooth,e,diff] with i g a t
  refine (a.fderiv (𝕜:=ℝ)).trans ?_
  have v (y) : DifferentiableAt ℝ (read P) y := (cd_read (g _)).differentiableAt (by decide)
  filter_upwards [t] with y c
  rw [fderiv_sub ((v _).comp y c.1) ((v _).comp y c.2),
    fderiv_comp _ (v _) c.1,fderiv_comp _ (v _) c.2]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle
