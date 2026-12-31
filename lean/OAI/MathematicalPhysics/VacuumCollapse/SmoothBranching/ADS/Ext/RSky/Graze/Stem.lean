module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Persistence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Infrastructure for equatorial grazing

Two parts: scalar implicit functions and setting wages for
coordinate reversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve ZoomCalc.ZMove

/-!
# A scalar implicit function tool

For the grazing launches and the motion of crossings we solve a number
of scalar equations on short intervals. We use a particularly simple
criterion: liftability + strict endpoint signs + bounded positive
derivative. Here we prove liftability, arc and transfer properties
of the implicit function.
-/

section

open ZoomCalc Set Filter

variable [Zoom]

/-- A root on a prescribed interval. Also used for the raw representative. -/
def peg {D : Type} [Preorder D] [Zero D] (l r : D) (f : D → D) : D :=
  @Classical.epsilon D ⟨l⟩ (fun x => x ∈ Icc l r ∧ f x = 0)

omit [Zoom] in
theorem peg_root {D : Type} [Preorder D] [Zero D] {l r : D} {f : D → D}
    (h : ∃ x ∈ Icc l r, f x = 0) : peg l r f ∈ Icc l r ∧ f (peg l r f) = 0 :=
  Classical.epsilon_spec h

structure Hinge (l r : K) (f : K → K) : Prop where
  lr : l < r
  left : f l < 0
  right : 0 < f r
  lift : LiftsOn f (Icc l r)
  good : ∀ x ∈ Icc l r, ∃ d ∈ Icc (1/100 : K) 100, HasDifZ f x 1 d

variable {l r x y : K} {f : K → K}

namespace Hinge

variable (h : Hinge l r f)
include h

theorem good_dif (hx : x ∈ Icc l r) :
    difZ f x 1 ∈ Icc (1/100 : K) 100 ∧ HasDifZ f x 1 (difZ f x 1) := by
  obtain ⟨d,hd,hh⟩ := h.good x hx
  rw [hh.difZ]
  exact ⟨hd,hh⟩

variable [IntegrationTheory]

private theorem peg_spec : peg l r f ∈ Icc l r ∧ f (peg l r f) = 0 := by
  apply peg_root
  rw [← uIcc_of_le h.lr.le]
  apply intermediate_valueZ
  · simpa only [uIcc_of_le h.lr.le] using h.lift
  exact mem_uIcc_of_le h.left.le h.right.le

theorem mem : peg l r f ∈ Icc l r := h.peg_spec.1

theorem root : f (peg l r f) = 0 := h.peg_spec.2

theorem mem' : peg l r f ∈ Ioo l r :=
  ⟨h.mem.1.lt_of_ne fun e => h.left.ne (by rw [e,h.root]),
   h.mem.2.lt_of_ne fun e => h.right.ne (by rw [← e,h.root])⟩

private theorem sec_lt (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : y < x) :
    ∃ d ∈ Icc (1/100 : K) 100, f x - f y = d * (x-y) := by
  have sub := Icc_subset_Icc hy.1 hx.2
  obtain ⟨z,hz,e⟩ := mean_valueZ hxy (h.lift.mono sub)
    (fun _ hz => (h.good_dif (sub (Ioo_subset_Icc_self hz))).2)
  exact ⟨_,(h.good_dif (sub (Ioo_subset_Icc_self hz))).1,e⟩

theorem sec (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    ∃ d ∈ Icc (1/100 : K) 100, f x - f y = d * (x-y) := by
  rcases lt_trichotomy y x with lt | rfl | gt
  · exact h.sec_lt hx hy lt
  · exact ⟨1,⟨by norm_num,by norm_num⟩, by rw [one_mul, sub_self, sub_self]⟩
  · obtain ⟨d,hd,e⟩ := h.sec_lt hy hx gt
    exact ⟨d,hd,by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩

theorem strict : StrictMonoOn f (Icc l r) := by
  intro x hx y hy hxy
  obtain ⟨d,hd,e⟩ := h.sec hy hx
  rw [← sub_pos,e]
  exact mul_pos (lt_of_lt_of_le (by norm_num) hd.1) (sub_pos.mpr hxy)

theorem uniq (hx : x ∈ Icc l r) (e : f x = 0) : peg l r f = x :=
  h.strict.injOn h.mem hx (h.root.trans e.symm)

theorem err (hx : x ∈ Icc l r) :
    |peg l r f - x| ≤ 100 * |f x| := by
  obtain ⟨d,hd,e⟩ := h.sec hx h.mem
  rw [h.root,sub_zero] at e
  rw [abs_sub_comm,e,abs_mul,← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [mul_comm]
  exact (div_le_iff₀ (by norm_num : (0:K)<100)).mp (hd.1.trans (le_abs_self _))

theorem price_err (hx : x ∈ Icc l r) {p} (hp : Price p (f x)) :
    Price p (peg l r f - x) := by
  have h0 := (Price.ofNat 100).mul hp
  rw [zero_add] at h0
  apply h0.of_abs_le
  rw [abs_mul,abs_of_pos (by norm_num : (0:K) < 100)]
  exact h.err hx

theorem high_err (hx : x ∈ Icc l r) {p} (hp : High p (f x)) :
    High p (peg l r f - x) := by
  obtain ⟨q,hq,hp⟩ := hp
  exact ⟨q,hq,h.price_err hx hp⟩

theorem price_sub (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) {p} (hp : Price p (x-y)) :
    Price p (f x - f y) := by
  obtain ⟨d,hd,e⟩ := h.sec hx hy
  rw [e]
  have pp : Price 0 d := (Price.ofNat 100).of_le (le_trans (by norm_num) hd.1) hd.2
  simpa only [zero_add] using pp.mul hp

end Hinge

theorem peg_arc [IntegrationTheory] [ArcTheory] {p : ℝ} {g : K → K → K}
    (h : ∀ t ∈ delta, Hinge l r (g t))
    (hr : disc p (peg l r (g 0)) ⊆ Icc l r)
    (ha : ∀ y, Arc y → (MapsTo y delta (disc p (peg l r (g 0)))) →
      Arc (fun t => g t (y t)))
    (hp : ∀ t ∈ delta, Price p (g t (peg l r (g 0)))) :
    Arc (fun t => peg l r (g t)) := by
  refine arc_implicit p p g (.const (peg l r (g 0))) ?_ (fun t ht => (h t ht).root)
    (fun _ hy h' => ha _ hy (fun _ ht => h' _ ht)) ?_ ?_
  · rw [mem_disc,sub_self]; exact .zero
  · intro t ht z hz
    have h0 := (h _ zero_mem_delta).mem
    have h1 := (h t ht).price_sub (hr hz) h0 (mem_disc.mp hz).price
    simpa only [sub_add_cancel] using h1.add (hp t ht)
  · exact fun t ht _ hz _ _ => (h t ht).price_err (hr hz)

theorem peg_lifts [IntegrationTheory] {A R : Type} [Reps A R] {s : Set A} {g : A → K → K}
    (h : ∀ a ∈ s, Hinge l r (g a))
    (hl : LiftsOn (fun x : A × K => g x.1 x.2) (s ×ˢ Icc l r)) :
    LiftsOn (fun a => peg l r (g a)) s := by
  let c (y : K) := min r (max l y)
  let f (x : A × K) := g x.1 (c x.2)
  have hc (y) (w : l < r) : c y ∈ Icc l r :=
    ⟨le_min w.le (le_max_left ..), min_le_left ..⟩
  have ll : LiftsOn f (s ×ˢ univ) :=
    hl.comp (LiftsOn.id.fst.pair ((LiftsOn.const r).min ((LiftsOn.const l).max LiftsOn.id.snd)))
      fun x hx => ⟨hx.1,hc _ (h _ hx.1).lr⟩
  refine liftsOn_iff_graph.mpr
    ⟨(DetectOn.lt ll (.const 0)).congr ?_,(DetectOn.lt (.const 0) ll).congr ?_⟩
  · intro x hx
    have hh := h _ hx.1
    unfold f
    rw [← hh.root,hh.strict.lt_iff_lt (hc _ hh.lr) hh.mem]
    simp [c,hh.mem'.2.not_gt,hh.mem'.1]
  · intro x hx
    have hh := h _ hx.1
    unfold f
    rw [← hh.root,hh.strict.lt_iff_lt hh.mem (hc _ hh.lr)]
    simp [c,hh.mem'.2,hh.mem'.1.not_gt]

open Ultra Topology
open scoped FastInstances FastInstances.Normed

section
omit [Zoom]

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

private def Nice (l r : ℝ) (g : R × ℝ → ℝ) (w : R) : Prop :=
  l < r ∧ g (w,l) < 0 ∧ 0 < g (w,r) ∧ ∀ y ∈ Icc l r,
    DifferentiableAt ℝ g (w,y) ∧ fderiv ℝ g (w,y) (0,1) ∈ Icc (1/200) 200

namespace Nice

variable {a b : ℝ} {g : R × ℝ → ℝ} {w : R}

private theorem diff (h : Nice a b g w) {z} (hz : z ∈ Icc a b) :
    HasDerivAt (fun y => g (w,y)) (fderiv ℝ g (w,z) (0,1)) z :=
  ((h.2.2.2 _ hz).1.hasFDerivAt.comp z
    ((hasFDerivAt_const w z).prodMk (hasFDerivAt_id z))).hasDerivAt

private theorem diffOn (h : Nice a b g w) :
    DifferentiableOn ℝ (fun y => g (w,y)) (Icc a b) :=
  fun _ hz => (h.diff hz).differentiableAt.differentiableWithinAt

private theorem peg_ok (h : Nice a b g w) :
    peg a b (fun y => g (w,y)) ∈ Icc a b ∧ g (w,peg a b (fun y => g (w,y))) = 0 :=
  peg_root <| intermediate_value_Icc h.1.le h.diffOn.continuousOn ⟨h.2.1.le,h.2.2.1.le⟩

private theorem slope (h : Nice a b g w) {i j} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b)
    (hij : i ≤ j) : j - i ≤ 200 * (g (w,j) - g (w,i)) := by
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 200), ← one_div_mul_eq_div]
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv h.diffOn.continuousOn
    (h.diffOn.mono interior_subset) ?_ i hi j hj hij
  intro z hz
  rw [(h.diff (interior_subset hz)).deriv]
  exact (h.2.2.2 _ (interior_subset hz)).2.1

private theorem peg_cont (h : ∀ᶠ v in 𝓝 w, Nice a b g v) :
    ContinuousAt (fun v => peg a b (fun y => g (v,y))) w := by
  let p v := peg a b (fun y => g (v,y))
  have h0 := h.self_of_nhds
  obtain ⟨hm,e⟩ : p w ∈ Icc a b ∧ g (w,p w) = 0 := h0.peg_ok
  have hc : ContinuousAt (fun v => g (v,p w)) w :=
    (h0.2.2.2 _ hm).1.continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := hc.tendsto.abs.const_mul 200
  rw [e,abs_zero,mul_zero] at t
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t
  filter_upwards [h] with v hv
  change dist (p v) (p w) ≤ _
  obtain ⟨hm',e'⟩ : p v ∈ Icc a b ∧ g (v,p v) = 0 := hv.peg_ok
  rcases le_total (p w) (p v) with le | le
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr le)]
    apply (hv.slope hm hm' le).trans
    rw [e',zero_sub]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr le)]
    apply (hv.slope hm' hm le).trans
    rw [e',sub_zero]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

end Nice
end

omit [Zoom] in
private theorem slope_unit {L : Hy (ℝ →L[ℝ] ℝ)} {b : Budget}
    (h : Ev (L 1 ∈ Icc (1/200) 200)) : UnitOn b L := by
  let i := ContinuousLinearMap.id ℝ ℝ
  let s := (fun x : ℝ => x • i) '' (Icc (1/200) 200)
  have hs : IsCompact s := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hs' : Ev (L ∈ s) := h.mono fun h' => ⟨_,h',
    ContinuousLinearMap.ext_ring (by rw [smul_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul,mul_one])⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hL⟩ :=
    hs.ultrafilter_le_nhds' (.map @L ultra) hs'
  apply UnitOn.of_near _ hL
  have hn : x ≠ 0 := (lt_of_lt_of_le (by norm_num) hx.1).ne'
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 x hn), ?_⟩
  apply ContinuousLinearMap.ext_ring
  change 1*x = x*1
  rw [mul_comm]

-- As in the Icc representation lemma, every point of the raw interval
-- represents a point of the stage interval.

theorem reads_Icc {u v z : Hy ℝ} (hu : Reads l u) (hv : Reads r v)
    (h : Ev (z ∈ Icc u v)) : ∃ x ∈ Icc l r, Reads x z := by
  have h1 := h.mono fun e => e.1
  have h2 := h.mono fun e => e.2
  have m : Moderate (z-u) :=
    (hv.moderate.sub hu.moderate).of_bound
      (.of_le (h1.mono fun e => sub_nonneg.mpr e)
        (h2.mono fun e => sub_le_sub_right e _))
  have m' : Moderate z := by simpa only [sub_add_cancel] using m.add hu.moderate
  obtain ⟨x,hx⟩ := m'.exists_value
  exact ⟨x,⟨hu.le hx h1,hx.le hv h2⟩,hx⟩

variable {A R : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Reps A R] [RepsCart A R]
  {a : A} {w : Hy R}
  {F : A × K → K} {g : Hy (R × ℝ → ℝ)}
  {u v : Hy ℝ}

omit [Prices A] [Arcs A] [Cart A] in
private theorem slope_vert
    (h : Hinge l r (fun x => F (a,x))) (hx : x ∈ Icc l r) :
    difZ F (a,x) (0,1) ∈ Icc (1/100) 100 := by
  obtain ⟨d,hd,h'⟩ := h.good x hx
  have hv : HasDifZ F (a,x) (0,1) d := by
    simpa [HasDifZ] using h'
  rw [hv.difZ]
  exact hd

variable [TransferTheory]

private theorem nice_ev
    (hu : Reads l u) (hv : Reads r v)
    (h : Hinge l r (fun x => F (a,x)))
    (hd : ∀ x ∈ Icc l r, DrawsAt F g (a,x))
    (hw : Reads a w) : Ev (Nice u v g w) := by
  have L := (hd _ (left_mem_Icc.mpr h.lr.le)).reads (hw.pair hu)
  have T := (hd _ (right_mem_Icc.mpr h.lr.le)).reads (hw.pair hv)
  refine (hu.ev_lt hv h.lr).and ((L.ev_lt .zero h.left).and
    ((Reads.zero.ev_lt T h.right).and ?_))
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨x,hx,hr⟩ := reads_Icc hu hv hz
  have dx := hd x hx
  apply Ev.and
  · have hj := (dx.jet (hw.pair hr) 1).cd
    exact hj.mono fun hc => hc.differentiableAt (by norm_num)
  have hm := dx.reads_difZ (hw.pair hr) (Reads.zero.pair .one)
  have hi := slope_vert h hx
  have L' : Reads (1/200 : K) (1/200) := .div .one (.ofNat 200) (by norm_num)
  have hl := L'.ev_lt hm (lt_of_lt_of_le (by norm_num) hi.1)
  have hr := hm.ev_lt (.ofNat 200) (lt_of_le_of_lt hi.2 (by norm_num))
  exact (hl.and hr).mono fun hh => ⟨hh.1.le,hh.2.le⟩

variable [IntegrationTheory] [CompleteSpace R]

private theorem peg_raw
    (hu : Reads l u) (hv : Reads r v)
    (h : Hinge l r (fun x => F (a,x)))
    (hd : ∀ x ∈ Icc l r, DrawsAt F g (a,x))
    (hw : Reads a w) :
    Reads (peg l r (fun x => F (a,x))) (peg u v (fun y => g (w,y))) ∧
    AllJetAt wide 1 (fun z => peg u v (fun y => g (z,y))) w := by
  let p : Hy (R → ℝ) := fun z => peg u v (fun y => g (z,y))
  have hn := nice_ev hu hv h hd hw
  have hn' : Ev (∀ᶠ z in 𝓝 w, Nice u v g z) :=
    of_eventually_nhdsZ (eventually_nearZ_of_reads (Nice u v g)
      (fun ⦃y⦄ hy => nice_ev (w := y) hu hv h hd hy)) hw
  obtain ⟨x,hx,hr⟩ := reads_Icc hu hv (z := p w) (hn.mono fun e => e.peg_ok.1)
  constructor
  · have e := (hd _ hx).reads (hw.pair hr)
    have ee := e.congr (hn.mono fun h' => h'.peg_ok.2)
    rw [h.uniq hx (ee.uniq Reads.zero)]
    exact hr
  intro n
  have j := ((hd _ hx).jet (hw.pair hr) (n+1)).implicit (g := p) (by omega)
    (slope_unit (hn.mono fun e => (e.2.2.2 _ e.peg_ok.1).2))
    (hn'.mono Nice.peg_cont)
    (hn'.mono fun e => e.mono fun _ h' => h'.peg_ok.2)
  have j' := j.add (.const hr.moderate_norm.bound)
  simpa only [sub_add_cancel] using j'.of_le (.of_forall (Nat.le_succ _))

theorem peg_draws
    (hu : Reads l u) (hv : Reads r v)
    (h : ∀ᶠ z in nhdsZ a, Hinge l r (fun x => F (z,x)) ∧
      ∀ x ∈ Icc l r, DrawsAt F g (z,x)) :
    DrawsAt (fun z => peg l r (fun x => F (z,x)))
      (fun z => peg u v (fun x => g (z,x))) a := by
  refine ⟨_,mem_nhdsZ.mp h,?_,tameZ_iff.mpr ?_⟩
  · exact fun _ hz _ hw => (peg_raw hu hv hz.1 hz.2 hw).1
  · exact fun _ hz _ hw => (peg_raw hu hv hz.1 hz.2 hw).2

end

/-!
# Setting for grazing launches

This section of the construction takes place at a fixed port, independently
of the compact year. We need both arc estimates (for persistent fixed fees)
and some pointwise/low-order bounds uniform in d (even when d is not
infinitesimal). Record our basic assumptions and price and arithmetic
helpers.

For reverting the inherited equatorial coordinate chart we establish
a utility (`Turn`) on elimination in a chamber, preserving the
angular/slow-time wages, periodicities and some low bounds.
-/

section
open ZoomCalc Harbor Ultra Set Filter

variable [Request] [Design] [Block] [Zoom]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

structure Good (p : Port) : Prop extends p.Scale where
  safe : p.Safe
  optic : p.OpticSafe
  book : p.Recorded
  dial : KSolve.Dial p.d p.pow
  spin : p.s = p.pow T.sVal
  mass : p.m = p.pow (s 800)
  cut : p.cutgap ∈ Icc (p.pow (2.2 * s 800)) (p.pow (1.7 * s 800))
  read_spin : Reads p.s (p.atWorld photonWidth)
  read_slow : Reads p.slow (p.atWorld Bell.slow)
  read_cut : Reads p.cutgap (p.atWorld AlmanacTables.gap)
  read_mult : Reads p.multiple (p.atWorld AlmanacTables.multiple)
  mult : IntK p.multiple ∧ 1 ≤ p.multiple

meta section
open Lean Meta Elab Tactic

private def fin? (i : Expr) : Option Nat :=
  if i.isAppOfArity ``OfNat.ofNat 3 then (i.getArg! 1).rawNatLit? else none

private def applyProj (v : Expr) (proj : Expr → Expr) : MetaM (Option Expr) := do
  match_expr (meta := false) v with
  | HAdd.hAdd _ _ _ _ x y =>
    return some (← mkAppM ``HAdd.hAdd #[proj x, proj y])
  | HSub.hSub _ _ _ _ x y =>
    return some (← mkAppM ``HSub.hSub #[proj x, proj y])
  | Neg.neg _ _ x =>
    return some (← mkAppM ``Neg.neg #[proj x])
  | HSMul.hSMul _ _ _ _ a x =>
    return some (← mkAppM ``HSMul.hSMul #[a, proj x])
  | OfNat.ofNat _ n _ =>
    if n.rawNatLit? == some 0 then return some (← mkNumeral (← inferType (proj v)) 0)
    return none
  | _ => return none

/-- Some coordinates used in the sky code. Expects ordinary homogeneous
vector addition etc.; reduces pointwise projections. -/
private partial def reduceSky? (unf : Array Name) (x : Expr) : MetaM (Option Expr) :=
  withIncRecDepth do
  let t := x.consumeMData.headBeta
  if t != x then return some t
  if let .fvar f := x.getAppFn then
    if let some v := (← f.getDecl).value? then return some (mkAppN (← instantiateMVars v) x.getAppArgs)
    return none
  let f := x.getAppFn
  if let some n := f.constName? then
    if unf.contains n then return ← unfoldDefinition? x
    if n == ``Membership.mem then
      let y ← whnf x
      if y != x then return some y
      return none
  if (f.isConstOf ``Prod.fst || f.isConstOf ``Prod.snd) && x.getAppNumArgs ≥ 3 then
    let v := x.getArg! 2
    let pick := if f.isConstOf ``Prod.fst then 2 else 3
    let proj t := mkApp (mkApp2 f (x.getArg! 0) (x.getArg! 1)) t
    let u ←
      if v.isAppOfArity ``Prod.mk 4 then pure (some (v.getArg! pick))
      else if let some w ← applyProj v proj then pure (some w)
      else pure ((← reduceSky? unf v).map proj)
    return u.map (mkAppN · (x.getAppArgs.extract 3))
  if let .app v i := x then
    if f.isConstOf ``vec3 && x.getAppNumArgs == 5 then
      if let some k := fin? i then return some (v.getArg! (k % 3 + 1))
    if f.isConstOf ``vec4 && x.getAppNumArgs == 6 then
      if let some k := fin? i then return some (v.getArg! (k % 4 + 1))
    return ← applyProj v (mkApp · i)
  return none

end

theorem Good.slow {p : Port} (g : Good p) :
    p.m / 10 ≤ p.slow ∧ p.slow ≤ 10 * p.m := g.safe.slow_mem

meta section
open Lean Meta Elab Tactic

@[no_expose] def skyCfg (g : Expr) (unf : Array Name) : MetaM (KSolve.Config × Expr) := do
  let spin ← mkAppM ``Good.spin #[g]
  let mass ← mkAppM ``Good.mass #[g]
  let dial ← mkAppM ``Good.dial #[g]
  return ({
    aliases := #[spin,mass]
    reduce? := fun x => do
      let some y ← reduceSky? (unf.push ``Port.gap |>.push ``width) x | return none
      unless ← withTransparency .all (isDefEq x y) do
        throwError "skyCfg: bad reduction {x} ↝ {y}"
      return some y
    extra := fun x => do
      if x.isAppOf ``Port.slow then return #[← mkAppM ``Good.slow #[g]]
      if x.isAppOf ``Port.cutgap then return #[← mkAppM ``Good.cut #[g]]
      return #[]
  }, dial)

/-- `skies g [..]` ksolve shorthand using `g : Good p`.
Optionally `with [aliases] unfolding names ...`. Assumes ordinary
homogeneous arithmetic (+, −, neg, scalar multiplication), including
for vector expressions parsed before coordinate projection.
-/
scoped syntax &"skies" term:max (" [" term,* "]")?
  (" with " "[" term,* "]")? (" unfolding " ident,*)? : tactic

elab_rules : tactic
  | `(tactic| skies $g $[[$hs,*]]? $[with [$as,*]]? $[unfolding $ns,*]?) =>
    closeMainGoalUsing `skies fun p _ => do
      let g ← elabTerm g none
      let hs ← (hs.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
      let as ← (as.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
      let ns ← (ns.map (·.getElems) |>.getD #[]).mapM fun n =>
        liftM <| realizeGlobalConstNoOverloadWithInfo n
      liftMetaM <| withNewMCtxDepth do
        let (cfg,d) ← skyCfg (← instantiateMVars g) ns
        KSolve.prove (← instantiateMVars p) (← hs.mapM instantiateMVars)
          d { cfg with aliases := cfg.aliases ++ (← as.mapM instantiateMVars) }

end

variable {p : Port} (g : Good p)
include g

theorem Good.spin_pos : 0 < p.s := by skies g
theorem Good.slow_pos : 0 < p.slow := by skies g
theorem Good.cut_pos : 0 < p.cutgap := by skies g
theorem Good.mass_pos : 0 < p.m := by skies g

theorem Good.cost (e) : ExactPrice (p.dw * e) (p.pow e) := g.exact_pow _

theorem Good.lt (e) {x : K} {r} (h : High r x) (w : p.dw * e ≤ r) :
    |x| < p.pow e := by
  simpa only [abs_of_pos (g.dial.pos e)] using (h.mono w).abs_lt (g.cost _).low

theorem Good.lt' (e) {x : K} {r} (h : Price r x) (w : p.dw * e < r) :
    |x| < p.pow e :=
  g.lt _ (h.high w) le_rfl

theorem Good.price {e} {x : K} (h : |x| ≤ p.pow e) :
    Price (p.dw * e) x :=
  (g.cost _).price.of_abs_le (h.trans (le_abs_self _))

theorem Good.spin_cost : ExactPrice (p.dw * T.sVal) p.s := by rw [g.spin]; exact g.cost _

theorem Good.mass_cost : ExactPrice (p.dw * s 800) p.m := by rw [g.mass]; exact g.cost _

theorem Good.slow_cost : ExactPrice (p.dw * s 800) p.slow := by
  have h := (Price.ofNat 10).mul g.mass_cost.price
  rw [zero_add] at h
  refine ⟨h.of_le g.slow_pos.le g.slow.2,?_⟩
  rintro ⟨r,he,hr⟩
  have h := (Price.ofNat 10).mul hr
  rw [zero_add] at h
  exact g.mass_cost.low ⟨r,he,h.of_le g.mass_pos.le (show p.m ≤ 10 * p.slow by skies g)⟩

theorem Good.dw_nonneg : 0 ≤ p.dw := by price [g.dw]

/-! ## Launch coordinates and motion fees

Coordinate order θ (slow time), φ, c (sometimes radius), y (latitude).
-/

omit g

abbrev X := KV 4
abbrev Invoice := X → K
abbrev Raw := Hy (V 4 → ℝ)

/-- Small chamber. -/
abbrev Cabin (r : K) (x : X) : Prop :=
  |x 2 - 0.24| ≤ r ∧ |x 3| ≤ r

abbrev light (p : Port) : ℝ := p.dw * s 360
abbrev deep (p : Port) : ℝ := p.dw * (T.sVal + s 271.5)

/-- A motion allowed on the launches. -/
structure Breeze (p : Port) (x y : X) : Prop where
  time : High (light p) (y 0 - x 0)
  angle : High (light p) (y 1 - x 1)
  radius : High (deep p) (y 2 - x 2)
  lat : High (deep p) (y 3 - x 3)

omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
section
theorem flip {a b : K} {r} (h : High r (a - b)) : High r (b - a) := by
  simpa only [neg_sub] using h.neg

theorem follow {a b c : K} {r} (h : High r (b - a)) (h' : High r (c - b)) :
    High r (c - a) := by
  simpa only [sub_add_sub_cancel] using h'.add h
end

variable {x y z : X}

section
omit [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

theorem Breeze.refl : Breeze p x x := by
  constructor <;> rw [sub_self] <;> exact .zero

theorem Breeze.symm (h : Breeze p x y) : Breeze p y x :=
  ⟨flip h.time, flip h.angle, flip h.radius, flip h.lat⟩

theorem Breeze.trans (h : Breeze p x y) (h' : Breeze p y z) : Breeze p x z :=
  ⟨follow h.time h'.time, follow h.angle h'.angle, follow h.radius h'.radius,
   follow h.lat h'.lat⟩

end

include g

theorem Good.rank : light p ≤ deep p := by price [g.dw]

theorem Good.breeze (h : High (deep p) (y - x)) : Breeze p x y :=
  ⟨(h.apply 0).mono g.rank,(h.apply 1).mono g.rank,h.apply 2,h.apply 3⟩

theorem Good.near (x : X) : ∀ᶠ y in nhdsZ x, Breeze p x y :=
  (disc_mem_nhdsZ (deep p)).mono (fun _ h => g.breeze h)

theorem Good.wide (x : X) : WideZ {y | Breeze p x y} :=
  ⟨deep p, fun _ h _ k => Breeze.trans h (g.breeze k)⟩

/-- An allowance for trimming domains. -/
abbrev edge (p : Port) := p.pow (s 250)

theorem Cabin.grow {r R} (h : Cabin r x) (b : Breeze p x y) (hr : r + edge p ≤ R) :
    Cabin R y := by
  have t : p.dw * s 251 ≤ deep p := by price [g.dw]
  skies g [h,g.lt _ b.radius t, g.lt _ b.lat t,hr]

omit g

/-- A period displacement. -/
def Returns (p : Port) (h : X) : Prop :=
  p.Time (h 0 / p.slow) ∧ (∃ i, IntK i ∧ h 1 = 2*K.pi*i) ∧ h 2 = 0 ∧ h 3 = 0

omit [Morn] [Shed] [Legacy] in
theorem Returns.cabin {v : X} {r} (h : Returns p v) (hx : Cabin r x) :
    Cabin r (x + v) := by
  simpa only [Cabin,Pi.add_apply,h.2.2.1,h.2.2.2,add_zero] using hx

/-- Basic arc/readability contract for a scalar. -/
structure Glint (p : Port) (D : X → Prop) (f : Invoice) (raw : Raw) : Prop where
  wage (x : X) : D x → Hol f {y | Breeze p x y}
  period (x h : X) : D x → Returns p h → f (x + h) = f x
  draw (x : X) : D x → DrawsAt f (p.atWorld raw) x

variable {f : Invoice} {r : Raw} {D : X → Prop}

include g in
theorem Glint.disc (hf : Glint p D f r) (hx : D x) :
    Hol f (disc (deep p) x) :=
  (hf.wage x hx).mono fun _ h => g.breeze h

include g in
theorem Glint.atZ (hf : Glint p D f r) (hx : D x) : HolAt f x := ⟨_,hf.disc g hx⟩

omit [Morn] [Shed] [Legacy] in
theorem Glint.lift (hf : Glint p D f r) : LiftsOn f {x | D x} :=
  ⟨p.atWorld r,fun _ h _ hx => (hf.draw _ h).reads hx⟩

end

section

open ZoomCalc ZoomCalc.Cart Ultra Set Filter

variable [Zoom]

theorem mean [IntegrationTheory] [ArcTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]
    {U : Set A} {f : A → K} {x y : A}
    (hl : LiftsOn f U)
    (hd : ∀ z ∈ U, HolAt f z) (hs : ∀ t ∈ Icc (0:K) 1, x + t • (y - x) ∈ U) :
    ∃ t ∈ Icc (0:K) 1, f y - f x = difZ f (x + t • (y-x)) (y-x) := by
  let g (t : K) := x + t • (y-x)
  have hg (t : K) : HasDifZ g t 1 (y-x) := by
    have h := (HasDifZ.const x).add
      ((HasDifZ.id (x := t) (v := 1)).smul (HasDifZ.const (y-x)))
    simpa using h
  obtain ⟨t,ht,h⟩ := mean_valueZ zero_lt_one
    (hl.comp (show LiftsOn g _ from by unfold g; zmove) (fun t h => hs t h))
    (fun t ht => (hg t).comp (hd _ (hs _ (Ioo_subset_Icc_self ht))))
  exact ⟨t,Ioo_subset_Icc_self ht,by simpa [g] using h⟩

theorem Cabin.segment {x y : X} {r t : K}
    (hx : Cabin r x) (hy : Cabin r y) (ht : t ∈ Icc (0:K) 1) :
    Cabin r (x + t • (y-x)) := by
  constructor
  · change |x 2 + t*(y 2-x 2) - 0.24| ≤ r
    ksolve [hx.1,hy.1,ht.1,ht.2]
  · change |x 3 + t*(y 3-x 3)| ≤ r
    ksolve [hx.2,hy.2,ht.1,ht.2]

variable [GenericTheory]

theorem component {n : ℕ} (x : KV n) (i : Fin n) : |x i| ≤ size x :=
  abs_coord_le_size x (show Index (KV n) from ⟨i,()⟩)

theorem sup_le {n : ℕ} {x : KV n} {r : K} (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) :
    size x ≤ r :=
  size_le_iff.mpr ⟨hr,by rintro ⟨i,⟨⟩⟩; exact h i⟩

theorem four {x : X} {r : K} :
    size x ≤ r ↔ |x 0| ≤ r ∧ |x 1| ≤ r ∧ |x 2| ≤ r ∧ |x 3| ≤ r := by
  constructor
  · exact fun h => ⟨(component x 0).trans h,(component x 1).trans h,
      (component x 2).trans h,(component x 3).trans h⟩
  · rintro ⟨a,b,c,d⟩
    apply sup_le ((abs_nonneg _).trans a)
    intro i; fin_cases i
    exact a
    exact b
    exact c
    exact d

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Normalize a vector (without losing prices). -/
theorem scaled (x : A) : ∃ v, size v ≤ 1 ∧ size x • v = x := by
  rcases (size_nonneg x).eq_or_lt with h | h
  · obtain rfl := size_eq_zero.mp h.symm
    exact ⟨0, by rw [size_zero]; exact zero_le_one, smul_zero _⟩
  · refine ⟨(size x)⁻¹ • x, ?_, smul_inv_smul₀ h.ne' _⟩
    rw [size_smul,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

end

end

open ZoomCalc ZoomCalc.Cart Ultra Harbor Set Filter

/-! ## Reverting one coordinate

Our equatorial chamber changes are near the identity. Invert by
one coordinate at a time, carrying along some low derivative and
angular drift estimates. Their drift (with **no** locality in angles)
is at high precision. Use this also to recover the same fees across
each reversion.
-/

variable [Request] [Design] [Block] [Zoom]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

abbrev nib (p : Port) := p.pow (s 290)
abbrev lineCost (p : Port) (k : K) := k * p.pow (s 258)
abbrev spinCost (p : Port) (k : K) := k * p.pow (1.88 * s 800)
abbrev reach (p : Port) := p.pow (s 260)
abbrev orderOK (k : K) := 1 ≤ k ∧ k ≤ 1e10

structure Fresh (p : Port) (r k : K) (f : Invoice) (raw : Raw) : Prop
    extends Glint p (Cabin r) f raw where
  tiny (x : X) : Cabin r x → |f x| ≤ nib p
  slope (x v : X) : Cabin r x → v 0 = 0 →
    |difZ f x v| ≤ lineCost p k * size v
  drift (x y : X) : Cabin r x → x 2 = y 2 → x 3 = y 3 →
    |f x - f y| ≤ spinCost p k

variable {p : Port} (g : Good p) {r k : K} {f : Invoice} {raw : Raw}
variable {x y : X}

include g

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

omit [GenericTheory] in
theorem Fresh.spatial (h : Fresh p r k f raw)
    (hx : Cabin r x) (hy : Cabin r y) (ht : y 0 = x 0) :
    |f y - f x| ≤ lineCost p k * size (y-x) := by
  obtain ⟨t,ht',e⟩ := mean h.toGlint.lift (fun _ => h.atZ g)
    (x := x) (y := y) (fun _ => hx.segment hy)
  rw [e]
  apply h.slope _ _ (hx.segment hy ht')
  exact sub_eq_zero.mpr ht

/-- Coarse change: spatial change plus angular drift. -/
theorem Fresh.span (h : Fresh p r k f raw)
    (hx : Cabin r x) (hy : Cabin r y) (hk : orderOK k)
    {c : K} (h2 : |y 2 - x 2| ≤ c) (h3 : |y 3 - x 3| ≤ c) :
    |f y - f x| ≤ spinCost p k + lineCost p k * c := by
  let z := vec4 (x 0) (x 1) (y 2) (y 3)
  apply (abs_sub_le _ (f z) _).trans
  apply add_le_add (h.drift _ z hy rfl rfl)
  refine (h.spatial g hx (show Cabin r z from hy) rfl).trans
    (mul_le_mul_of_nonneg_left (four.mpr ?_) (by skies g [hk]))
  skies g [h2,h3]

theorem Fresh.motion (h : Fresh p r k f raw) (hk : orderOK k)
    (hx : Cabin (r - edge p) x) (b : Breeze p x y) :
    High (deep p) (f y - f x) := by
  have stay {z} := fun (hz : Breeze p x z) => hx.grow g hz (R := r) (by skies g)
  rcases g.dw with de | de
  · let a := T.sVal + s 271.5
    have hs := h.span g (stay .refl) (stay b) hk (g.lt a b.radius le_rfl).le
      (g.lt a b.lat le_rfl).le
    apply (g.price (e := a + s 252) ?_).high
    · unfold a; price [de]
    · refine hs.trans ?_
      skies g [hk]
  have bh : High (deep p) (y - x) := by
    apply high_pi_iff.mpr
    intro i; fin_cases i
    · exact b.time.mono (by price [de])
    · exact b.angle.mono (by price [de])
    · exact b.radius
    · exact b.lat
  apply ((h.disc g (stay .refl)).high_sub_disc
    (fun z hz => g.price (h.tiny z (stay (g.breeze hz)))) bh mem_disc_self bh).mono
  price [de]

omit g

section
variable {S : Type} [Field S] [LinearOrder S]
variable (a : S) (e : Fin 4 → S) (F : (Fin 4 → S) → S)

def undoError (x : Fin 4 → S) (t : S) : S :=
  t + F (x + t • e)

def undo (x : Fin 4 → S) : S :=
  peg (-a) a (undoError e F x)

def back (x : Fin 4 → S) : Fin 4 → S :=
  x + undo a e F x • e

end

abbrev retreat (p : Port) (e : X) (f : Invoice) := back (reach p) e f

abbrev retreatR [UIdx] (e : V 4) (f : V 4 → ℝ) := back (d ^ (s 260 : ℝ)) e f

/-- Inputs for reverting a shift. -/
structure Turn (p : Port) (r k : K) (f : Invoice) (raw : Raw) (e : X) : Prop
    extends Fresh p r k f raw where
  nk : orderOK k
  unit : size e ≤ 1
  e0 : e 0 = 0

abbrev cut (p : Port) (r : K) := Cabin (r - edge p)
abbrev cut₂ (p : Port) (r : K) := Cabin (r - 2 * edge p)
abbrev cut₃ (p : Port) (r : K) := Cabin (r - 3 * edge p)
abbrev cut₄ (p : Port) (r : K) := Cabin (r - 4 * edge p)

namespace Turn

variable {e : X} {t : K} (h : Turn p r k f raw e)

include g h

omit [ArcTheory] [IntegrationTheory] in
theorem slides {R} (hx : cut p R x) (ht : t ∈ Icc (-reach p) (reach p)) :
    Cabin R (x + t • e) := by
  have ⟨_,_,ec,ed⟩ := four.mp h.unit
  constructor
  · skies g [hx.1,ht,ec]
  · skies g [hx.2,ht,ed]

omit [IntegrationTheory] in
theorem hinge (hx : cut p r x) : Hinge (-reach p) (reach p) (undoError e f x) := by
  unfold undoError
  have ht : -reach p < reach p := by skies g
  refine ⟨ht,?_,?_,?_,fun t hm => ?_⟩
  · skies g [h.tiny _ (h.slides g hx (left_mem_Icc.mpr ht.le))]
  · skies g [h.tiny _ (h.slides g hx (right_mem_Icc.mpr ht.le))]
  · refine LiftsOn.id.add (h.toGlint.lift.comp ?_ (fun t hm => h.slides g hx hm))
    zmove
  · have hs := h.slides g hx hm
    have m : HasDifZ (fun t => x + t • e) t 1 e := by
      simpa using (HasDifZ.const x).add
        ((HasDifZ.id (x := t) (v := 1)).smul (HasDifZ.const e))
    refine ⟨_,?_,HasDifZ.id.add (m.comp (h.atZ g hs))⟩
    have small : |difZ f (x + t • e) e| ≤ lineCost p k :=
      (h.slope _ _ hs h.e0).trans (mul_le_of_le_one_right (by skies g [h.nk]) h.unit)
    skies g [h.nk,small]

theorem root (hx : cut p r x) :
    undo (reach p) e f x + f (retreat p e f x) = 0 :=
  (h.hinge g hx).root

theorem fits (hx : cut p r x) : Cabin r (retreat p e f x) :=
  h.slides g hx (h.hinge g hx).mem

theorem tiny_undo (hx : cut p r x) : |undo (reach p) e f x| ≤ nib p := by
  rw [eq_neg_of_add_eq_zero_left (h.root g hx),abs_neg]
  exact h.tiny _ (h.fits g hx)

theorem right (hx : cut p r x) :
    retreat p e f x + f (retreat p e f x) • e = x := by
  nth_rw 1 [retreat,back]
  rw [add_assoc,← add_smul,h.root g hx,zero_smul,add_zero]

theorem left (hx : Cabin r x) (hy : cut p r (x + f x • e)) :
    retreat p e f (x + f x • e) = x := by
  have hv : x + f x • e + (-f x) • e = x := by rw [neg_smul,add_neg_cancel_right]
  unfold retreat back undo
  rwa [(h.hinge g hy).uniq (x := -f x)
    (by skies g [h.tiny _ hx]) (by unfold undoError; rw [hv,neg_add_cancel])]

theorem period_back {v} (hx : cut p r x) (hr : Returns p v) :
    retreat p e f (x + v) = retreat p e f x + v := by
  have hb := h.hinge g (hr.cabin hx)
  have hu : undo (reach p) e f (x + v) = undo (reach p) e f x := by
    refine hb.uniq (h.hinge g hx).mem ?_
    unfold undoError
    rw [add_right_comm]
    change _ + f (retreat p e f x + v) = 0
    rw [h.period _ _ (h.fits g hx) hr]
    exact h.root g hx
  unfold retreat back
  rw [hu,add_right_comm]

open scoped FastInstances FastInstances.Normed in
theorem draw_back [TransferTheory] {u : Hy (V 4)}
    (hx : cut₂ p r x) (he : Reads e (p.atWorld u)) :
    DrawsAt (retreat p e f)
      (p.atWorld (retreatR u raw)) x := by
  refine DrawsAt.id.add (DrawsAt.smul ?_ (.const he))
  refine peg_draws (F := fun z : X × K => undoError e f z.1 z.2)
    (g := p.atWorld (fun z => undoError u raw z.1 z.2))
    (g.reads_pow _).neg (g.reads_pow _) ?_
  filter_upwards [g.near x] with z bz
  have hz : cut p r z := hx.grow g bz (by skies g)
  refine ⟨h.hinge g hz,fun t ht => ?_⟩
  have i := DrawsAt.id (a := (z,t))
  have j := i.fst.add (i.snd.smul (.const he))
  exact i.snd.add ((h.draw _ (h.slides g hz ht)).comp
    (f := fun x : X × K => x.1 + x.2 • e) (a := (z,t)) j)

omit [ArcTheory] [GenericTheory] [IntegrationTheory] h g
  [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
private theorem same (b : Breeze p x y) (v : X) : Breeze p (x+v) (y+v) := by
  constructor
  · simpa using b.time
  · simpa using b.angle
  · simpa using b.radius
  · simpa using b.lat

omit [ArcTheory] [IntegrationTheory] in
theorem breeze_slide {t s : K} (b : Breeze p x y) (hb : High (deep p) (s-t)) :
    Breeze p (x + t • e) (y + s • e) := by
  refine (same b _).trans (g.breeze ?_)
  rw [add_sub_add_left_eq_sub,← sub_smul]
  have pe : Price 0 e := price_size.mp (Price.one.of_le (size_nonneg _) h.unit)
  simpa only [add_zero] using hb.smul_price pe

theorem motion_resid (hx : cut₂ p r x) (b : Breeze p x y) :
    High (deep p) (undoError e f y (undo (reach p) e f x)) := by
  have hx' : cut p r x := by skies g [hx]
  have hm := h.motion g h.nk (x := retreat p e f x)
    (h.slides (R := r-edge p) g (by skies g [hx]) (h.hinge g hx').mem)
    (same b (undo (reach p) e f x • e))
  rw [undoError,← sub_zero (undo .. + _),← h.root g hx',add_sub_add_left_eq_sub]
  exact hm

theorem motion_back (hx : cut₂ p r x) (b : Breeze p x y) :
    Breeze p (retreat p e f x) (retreat p e f y) :=
  h.breeze_slide g b
    ((h.hinge g (hx.grow g b (by skies g))).high_err
      (h.hinge g (hx.grow g .refl (by skies g))).mem
      (h.motion_resid g hx b))

theorem hol_undo (hx : cut₃ p r x) :
    Hol (undo (reach p) e f) {y | Breeze p x y} := by
  intro z az hz
  have stay {t} (ht : t ∈ delta) : cut₂ p r (z t) :=
    hx.grow g (hz ht) (by skies g)
  have zcut {t} (ht : t ∈ delta) : cut p r (z t) := by skies g [stay ht]
  have hz' {t} (ht : t ∈ delta) : Breeze p (z 0) (z t) :=
    (Breeze.symm (hz zero_mem_delta)).trans (hz ht)
  have s := stay zero_mem_delta
  refine peg_arc (p := deep p) (fun t ht => h.hinge g (zcut ht)) ?_ ?_
    (fun _ ht => (h.motion_resid g s (hz' ht)).price)
  · intro t ht
    change High (deep p) (t - undo (reach p) e f (z 0)) at ht
    skies g [g.lt (ADS.s 270) ht (by price [g.dw]),
      h.tiny_undo g (zcut zero_mem_delta)]
  · intro y ay hy
    exact ay.add (h.wage _ (h.fits g (zcut zero_mem_delta))
      (az.add (ay.smul (.const e))) (fun _ ht => h.breeze_slide g (hz' ht) (hy ht)))

theorem hol_back (hx : cut₃ p r x) :
    Hol (retreat p e f) {y | Breeze p x y} :=
  Hol.id.add ((h.hol_undo g hx).smul (.const e))

theorem tangent (hx : cut₃ p r x) (v : X) :
    HasDifZ (retreat p e f) x v (v + difZ (undo (reach p) e f) x v • e) := by
  have hu : HolAt (undo (reach p) e f) x :=
    ⟨_, (h.hol_undo g hx).mono (fun _ => g.breeze)⟩
  refine HasDifZ.id.add ?_
  simpa using (hu.hasDifZ v).smul (HasDifZ.const e)

theorem force (hx : cut₃ p r x) (v : X) (hv : v 0 = 0) :
    let d := v + difZ (undo (reach p) e f) x v • e
    d 0 = 0 ∧ size d ≤ 2 * size v := by
  let u := undo (reach p) e f
  let q := difZ u x v
  intro d
  have hf := h.fits g (show cut p r x by skies g [hx])
  have he : (fun y => f (retreat p e f y)) =ᶠ[nhdsZ x] fun y => -u y := by
    filter_upwards [g.near x] with y b
    exact eq_neg_of_add_eq_zero_right (h.root g (hx.grow g b (by skies g)))
  have hu : HolAt u x := ⟨_,(h.hol_undo g hx).mono (fun _ => g.breeze)⟩
  have eq : difZ f (retreat p e f x) d = -q :=
    (((h.tangent g hx v).comp (h.atZ g hf)).congr he).uniq (hu.hasDifZ v).neg
  have h0 : d 0 = 0 := by skies g [hv,h.e0]
  have t : |q| ≤ 0.25 * size d := by
    rw [← abs_neg, ← eq]
    exact (h.slope _ d hf h0).trans
      (mul_le_mul_of_nonneg_right (by skies g [h.nk]) (size_nonneg d))
  have m : size d ≤ size v + |q| := by
    refine (size_add_le v (q • e)).trans (add_le_add le_rfl ?_)
    rw [size_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) h.unit
  exact ⟨h0,by ksolve [size_nonneg v,m,t]⟩

theorem fresh [TransferTheory] {u : Hy (V 4)}
    (he : Reads e (p.atWorld u)) {a : Invoice} {b : Raw}
    (ha : Fresh p r k a b)
    {s' k' : K} (hs : s' ≤ r - 3 * edge p) (hk : 2 * k ≤ k') :
    Fresh p s' k' (fun x => a (retreat p e f x)) (fun x => b (retreatR u raw x)) := by
  have c₃ {x} (hx : Cabin s' x) : cut₃ p r x := by ksolve [hx,hs]
  have c₂ {x} (hx : Cabin s' x) : cut₂ p r x := by skies g [hx,hs]
  have c₁ {x} (hx : Cabin s' x) : cut p r x := by skies g [hx,hs]
  have fits {x} (hx : Cabin s' x) := h.fits g (c₁ hx)
  refine ⟨⟨?_,?_,?_⟩, fun x hx => ha.tiny _ (fits hx), ?_,?_⟩
  · intro x hx z az hz
    refine ha.wage _ (fits hx) (h.hol_back g (c₃ hx) az hz) ?_
    exact fun t ht => h.motion_back g (c₂ hx) (hz ht)
  · intro x v hx hr
    rw [h.period_back g (c₁ hx) hr,ha.period _ _ (fits hx) hr]
  · intro x hx
    exact (ha.draw _ (fits hx)).comp (h.draw_back g (c₂ hx) he)
  · intro x v hx hv
    rw [((h.tangent g (c₃ hx) v).comp (ha.atZ g (fits hx))).difZ]
    obtain ⟨d0,ds⟩ := h.force g (c₃ hx) v hv
    refine (ha.slope _ _ (fits hx) d0).trans
      ((mul_le_mul_of_nonneg_left ds (by skies g [h.nk])).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by skies g [hk]) (size_nonneg v)
  · intro x y hx h2 h3
    have hy : Cabin s' y := by skies g [hx,h2,h3]
    let B := retreat p e f
    let w := undo (reach p) e f
    let c := |w x - w y|
    have hc : 0 ≤ c := abs_nonneg _
    have hc' (i : Fin 4) (hi : x i = y i) : |B x i - B y i| ≤ c := by
      change |x i + w x * e i - (y i + w y * e i)| ≤ _
      rw [hi,add_sub_add_left_eq_sub, ← sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((component e i).trans h.unit)
    have hq : c = |f (B x) - f (B y)| := by
      unfold c w
      rw [eq_neg_of_add_eq_zero_left (h.root g (c₁ hx)),
          eq_neg_of_add_eq_zero_left (h.root g (c₁ hy)),← neg_sub',abs_neg]
    have t : c ≤ spinCost p k + lineCost p k * c :=
      hq.le.trans (h.span g (fits hy) (fits hx) h.nk (hc' _ h2) (hc' _ h3))
    refine (ha.span g (fits hy) (fits hx) h.nk (hc' _ h2) (hc' _ h3)).trans ?_
    have s'' : lineCost p k * c ≤ 0.25 * c :=
      mul_le_mul_of_nonneg_right (by skies g [h.nk]) hc
    have k'' : 2 * spinCost p k ≤ spinCost p k' := by skies g [hk]
    ksolve [s'',t,hc,k'']

end Turn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze
