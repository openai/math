module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCurveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Disk Weyl comparisons: qualitative

We bridge the curvature polynomial, including its variation, to ordinary
coordinate curvature and derivatives. Fields smooth near a point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Fig

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open _root_.Filter Cal Ext.EE
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

variable {g h : Rep} {x : V 4}

theorem real_weyl (hs : niceM g x) (hn : (g x).det ≠ 0) :
    Spot.weyl g x = Coord.weyl g x := by
  have s : Coord.schouten g x = Spot.schouten g x := by
    rw [Coord.schouten, ← Spot.ricci_real hs hn, ← Spot.scalar_real hs hn]
    change _ = half • Spot.ricci g x -
      (algebraMap ℚ ℝ 12⁻¹ * Spot.scalar g x) • g x
    rw [Spot.half_real, smul_sub, smul_smul, map_inv₀, map_ofNat, one_div,
      show 2⁻¹ * (Spot.scalar g x / 6) = 12⁻¹ * Spot.scalar g x by ring]
  have k (a b : Mat 4 4) : kulkarni a b = kul a b := by
    funext
    unfold kulkarni kul
    ring
  rw [Coord.weyl, ← Spot.riemann_real hs hn, s, k]
  rfl

private theorem lin_congr (hg : niceM g x) (hh : niceM h x) {i j : Rep}
    (hi : g =ᶠ[𝓝 x] i) (hj : h =ᶠ[𝓝 x] j) :
    Spot.linWeyl g h x = Spot.linWeyl i j x := by
  rw [Spot.linWeyl, Spot.linWeyl, hi.self_of_nhds, hj.self_of_nhds,
    Spot.dm_congr hg hi, Spot.dm_congr hh hj,
    Spot.ddm_congr hg hi, Spot.ddm_congr hh hj]

section

variable [GeoCurveTheory]

theorem bg_metric (x) : Spot.IsMetricAt bg x :=
  Spot.isMetricAt_real.mpr (Eventually.of_forall GeoCurveTheory.bg_metric)

theorem vary {F : ℝ → Rep} (hs : SmoothNear (Function.uncurry F) (0, x))
    (hz : F 0 =ᶠ[𝓝 x] bg) (hd : (fun y => deriv (fun t => F t y) 0) =ᶠ[𝓝 x] g) :
    niceM g x ∧ HasDerivAt (fun t => Coord.weyl (F t) x) (Spot.linWeyl bg g x) 0 := by
  have h := niceJointM_real.mpr hs
  have hn : (F 0 x).det ≠ 0 := hz.self_of_nhds.symm ▸ (bg_metric x).det_ne
  have hg := h.diffTime.space
  have e : (fun y => dotM (fun t => F t y) 0) =ᶠ[𝓝 x] g := by
    refine EventuallyEq.trans ?_ hd
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hs.eventually).mono
      fun y hy => dotM_real (niceJointM_real.mpr hy).time
  refine ⟨hg.congr e, ?_⟩
  have er : (fun t => Coord.weyl (F t) x) =ᶠ[𝓝 0] (fun t => Spot.weyl (F t) x) := by
    have cn : ContinuousAt (fun t => (F t x).det) 0 :=
      continuous_id.matrix_det.continuousAt.comp (niceAtM_real.mp h.time).continuousAt
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hs.eventually,
      cn.eventually_ne hn] with t ht hn
    exact (real_weyl (niceJointM_real.mpr ht).space hn).symm
  rw [← lin_congr h.space hg hz e]
  refine HasDerivAt.congr_of_eventuallyEq ?_ er
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mpr fun k => hasDerivAt_pi.mpr fun l => ?_
  rw [← Spot.dot_weyl h hn, dot_real]
  exact (niceAt_real.mp (Spot.niceJoint_weyl h hn i j k l).time).differentiableAt.hasDerivAt

theorem vary_line (hs : niceM g x) :
    HasDerivAt (fun t : ℝ => Coord.weyl (bg + t • g) x) (Spot.linWeyl bg g x) 0 := by
  apply (vary (F := fun t => bg + t • g) ?_ ?_ ?_).2
  · exact (continuous_snd.continuousAt.eventually (niceM_real.mp hs)).mono fun y hy =>
      ((GeoCurveTheory.bg_metric y.2).contDiffAt.comp y contDiffAt_snd).add
        (contDiffAt_fst.smul (hy.comp y contDiffAt_snd))
  · simp
  · exact Eventually.of_forall fun y => by
      simpa only [one_smul, Pi.add_apply, Pi.smul_apply] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (g y)).const_add (bg y)).deriv

end

variable {f : V 4 → V 4} {a : V 4 → ℝ}

def wear (f : V 4 → V 4) (a : V 4 → ℝ) (g : Rep) : Rep :=
  fun x => a x ^ 2 • pull (g (f x)) (jacmat f x)

variable [Theory]

theorem coord_pull (hf : SmoothNear f x) (hn : (jacmat f x).det ≠ 0)
    (hg : Spot.IsMetricAt g (f x)) :
    Spot.IsMetricAt (Coord.pullback f g) x ∧
    Coord.weyl (Coord.pullback f g) x =
      pullFour (jacmat f x) (Coord.weyl g (f x)) := by
  have s := niceV_real.mpr hf
  have ch : Spot.IsChartAt f x := ⟨s, by rw [Spot.Jac_real s]; exact hn⟩
  have p := hg.pull ch
  have e : Spot.pull f g =ᶠ[𝓝 x] Coord.pullback f g :=
    s.eventually.mono fun _ hy => Spot.pull_real hy g
  have q := p.congr e
  refine ⟨q, ?_⟩
  rw [← real_weyl hg.nice hg.det_ne, ← real_weyl q.nice q.det_ne,
    show jacmat f x = Spot.jac ℝ f x by rw [Spot.jac, Spot.Jac_real s]; rfl,
    ← ch.weyl_pull hg]
  rw [Spot.weyl, Spot.weyl, Spot.dm_congr p.nice e, Spot.ddm_congr p.nice e, e.self_of_nhds]

theorem wear_bg [GeoCurveTheory] [ConformalAPI] (hf : SmoothNear f x)
    (ha : SmoothNear a x) (fn : (jacmat f x).det ≠ 0) (an : a x ≠ 0) :
    Coord.weyl (wear f a bg) x = 0 := by
  obtain ⟨p,w⟩ := coord_pull hf fn (bg_metric _)
  have q : Spot.IsMetricAt (fun y => a y ^ 2 • Coord.pullback f bg y) x :=
    ⟨niceM_real.mpr ((ha.and (niceM_real.mp p.nice)).mono fun _ h => (h.1.pow 2).smul h.2),
      p.eventually_isSymm.mono fun _ h => h.smul _,
      by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ an)) p.det_ne⟩
  have l : (2 : ℕ∞ω) ≤ ∞ := by decide
  calc _
    _ = a x ^ 2 • Coord.weyl (Coord.pullback f bg) x :=
      (q.real.of_le l).conformal_weyl (p.real.of_le l) (ha.contDiffAt.of_le l)
        an (Eventually.of_forall fun _ => rfl)
    _ = 0 := by
      rw [w, GeoCurveTheory.bg_weyl]
      funext i j k l
      simp [pullFour]

end

/-! ## The coordinate jet polynomial/rational -/

section

open _root_.Filter Cal Ext.EE
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

abbrev J := Mat 4 4 × (Fin 4 → Mat 4 4) × (Fin 4 → Fin 4 → Mat 4 4)

def W (p : J) : T4 4 := weyl p.1 p.1⁻¹ p.2.1 p.2.2

def jet (g : Rep) (x : V 4) : J := (g x, Spot.dm g x, Spot.ddm g x)

private def smoothRel (p : J) : Ext.EE.Rel ℝ (J → ℝ) where
  r _ _ f := ContDiffAt ℝ 2 f p
  mono h _ := h
  add := ContDiffAt.add
  mul := ContDiffAt.mul
  neg := ContDiffAt.neg
  zero := contDiffAt_const
  one := contDiffAt_const
  half := contDiffAt_const

theorem smooth {p : J} (hn : p.1.det ≠ 0) : ContDiffAt ℝ 2 W p := by
  have g : ContDiffAt ℝ 2 Prod.fst p := contDiffAt_fst
  have h : ContDiffAt ℝ 2 Prod.snd p := contDiffAt_snd
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => ?_
  exact (smoothRel p).weyl_pi (p := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
    (g' := (·.1)) (u' := (·.1⁻¹)) (dg' := (·.2.1)) (ddg' := (·.2.2))
    (show ContDiffAt ℝ 2 (fun _ => algebraMap ℚ ℝ 12⁻¹) p from contDiffAt_const)
    g.matrix_elem (g.matrix_inv hn).matrix_elem
    (fun i => (contDiffAt_pi.mp h.fst i).matrix_elem)
    (fun i j => (contDiffAt_pi.mp (contDiffAt_pi.mp h.snd i) j).matrix_elem) i j k l

variable {g h : Rep} {x : V 4}

theorem nice_smul (a : ℝ) (hs : niceM g x) : niceM (a • g) x :=
  niceM_real.mpr ((niceM_real.mp hs).mono fun _ h => contDiffAt_const.smul h)

theorem jet_add (hg : niceM g x) (hh : niceM h x) :
    jet (g + h) x = jet g x + jet h x :=
  Prod.ext rfl (Prod.ext (Spot.dm_add hg hh) (Spot.ddm_add hg hh))

theorem jet_sub (hg : niceM g x) (hh : niceM h x) :
    jet (g - h) x = jet g x - jet h x :=
  Prod.ext rfl (Prod.ext (Spot.dm_sub hg hh) (Spot.ddm_sub hg hh))

theorem jet_smul (a : ℝ) (hs : niceM g x) : jet (a • g) x = a • jet g x :=
  Prod.ext rfl (Prod.ext (Spot.dm_const_smul a hs) (Spot.ddm_const_smul a hs))

variable [GeoCurveTheory]

def lin (x : V 4) : J →L[ℝ] T4 4 := fderiv ℝ W (jet bg x)

theorem first (hs : niceM g x) :
    lin x (jet g x) = Spot.linWeyl bg g x := by
  apply HasDerivAt.unique _ (vary_line hs)
  let z (t : ℝ) := jet bg x + t • jet g x
  have e : z 0 = jet bg x := by simp [z]
  have hn : (z 0).1.det ≠ 0 := by rw [e]; exact (bg_metric x).det_ne
  have d : HasDerivAt z (jet g x) 0 :=
    one_smul ℝ (jet g x) ▸ ((hasDerivAt_id' 0).smul_const (jet g x)).const_add _
  rw [lin, ← e]
  refine ((((smooth hn).differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt _ d).congr_of_eventuallyEq ?_
  have c : ContinuousAt (fun t => (z t).1.det) 0 :=
    continuous_id.matrix_det.continuousAt.comp d.continuousAt.fst
  filter_upwards [c.eventually_ne hn] with t ht
  have he : z t = jet (bg + t • g) x := by
    rw [jet_add (bg_metric x).nice (nice_smul t hs), jet_smul t hs]
  rw [Function.comp_apply, he]
  rw [he] at ht
  exact (real_weyl ((bg_metric x).nice.add (nice_smul t hs)) ht).symm

end

/-!
# Disk Weyl comparisons: quantitative

On the tube and to second-order errors, compact Weyl agrees with its
variation at empty. Furthermore this leading term is unaffected
by a comparably small gauge.

The comparisons apply *up to and including* the wall. We use Taylor
estimates on the jet rational from above. No need to control
the metric extension at a displaced point outside the tube.
-/

open Ultra.Extensions

open _root_.Filter Cal Ext.EE Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

variable {a b : Hy ℝ}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : Hy E}

/-- Hypervector size modulo constants. -/
abbrev Size (a : Hy ℝ) (x : Hy E) := ‖x‖ ≲ a

theorem Size.change (h : Size a x) (e : Ev (x = y)) : Size a y :=
  Bound.congr h (e.mono fun h => congrArg _ h) (.of_forall rfl)

theorem Size.add (hx : Size a x) (hy : Size a y) : Size a (x+y) :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (Bound.add hx hy)

theorem Size.sub (hx : Size a x) (hy : Size a y) : Size a (x-y) :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))) (Bound.add hx hy)

theorem Size.apply [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : Size a L) (x' : Size b x) : Size (a*b) (L x) :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x))) (Bound.mul h x')

theorem Size.near {p : E} (h : Size a (x-y)) (hy : Near (𝓝 p) y) (ha : a ≺ 1) :
    Near (𝓝 p) x := by
  have d : Near (𝓝 0) (x-y) := by
    refine Metric.tendsto_nhds.mpr fun _ e => ?_
    simpa [Ev] using (h.trans_strict ha).lt_mul e
  simpa using d.add hy

theorem Size.of_near {p : E} (h : Near (𝓝 p) x) : Size 1 x := by
  obtain ⟨C,-,e⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, e.mono fun e => by simpa using e.le⟩

theorem Size.exists_near [ProperSpace E] (h : Size 1 x) : ∃ p, Near (𝓝 p) x :=
  let ⟨_,e⟩ := bound_one_iff.mp h
  exists_near_of_norm_le (e.mono fun e => (le_abs_self _).trans e)

end

theorem quadratic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x y : Hy E} {p : E} {f : E → F} (hf : ContDiffAt ℝ 2 f p)
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) (h : Size a (x-y)) :
    Size (a*a) (f x - f y - fderiv ℝ f y (x-y)) := by
  have hd : Size a (chord f (x,y) - chord f (y,y)) := by
    refine Budget.bound_base.mp (PairAt.of_near (k := 0) ?_ (hx.prodMk hy) (hy.prodMk hy) ?_).val
    · refine contDiffAt_chord ?_ (by decide)
      simpa [one_add_one_eq_two] using hf
    · apply Budget.bound_base.mpr
      simpa [Prod.norm_def] using h
  refine (hd.apply h).change ?_
  have e := eventually_chord_apply_sub (x := p) (y := p) (f := f)
    (by simpa using hf.of_le (by decide : (1:ℕ∞ω) ≤ 2))
  exact ((hx.prodMk hy).ev e).mono fun e => by
    rw [sub_apply, e, chord_diag]

local notation "B" => Budget.base

variable {x : Hy (V 4)} {g : Hy Rep}

theorem jet_size (h : JetAt B 2 a g x) (hs : Ev (niceM g x)) :
    Size a (jet g x) := by
  let q : Hy (V 4 → J) := fun y => (g y, (fun i => pd i g y), (fun i j => pd i (pd j g) y))
  have hq : JetAt B 0 a q x :=
    JetAt.prodMk (h.of_le (.of_forall (Nat.zero_le _)))
      (JetAt.prodMk
        (JetAt.pi fun i => (JetAt.pd (k := 1) i h).of_le (.of_forall (Nat.zero_le _)))
        (JetAt.pi fun i => JetAt.pi fun j => JetAt.pd i (JetAt.pd j h)))
  refine Size.change (Budget.bound_base.mp hq.val) (hs.mono fun hs =>
    Prod.ext rfl (Prod.ext (funext fun i => (Spot.dm_real hs i).symm)
      (funext fun i => funext fun j => (Spot.ddm_real hs i j).symm)))

theorem translate (hx : Ev (x ∈ tube)) :
    ∃ p : V 4, Near (𝓝 p) (tx (-x 0) 0 + x) := by
  obtain ⟨q,-,h⟩ := isCompact_disk.exists_near (x := (sp x)) hx
  refine ⟨tx 0 q, tendsto_pi_nhds.mpr (Fin.cases ?_ (fun i => ?_))⟩
  · simp
  · simpa [sp] using tendsto_pi_nhds.mp h i

section
variable [GeoCurveTheory]

private theorem near_bg (hx : Ev (x ∈ tube)) :
    ∃ p : J, p.1.det ≠ 0 ∧ Near (𝓝 p) (jet bg x) := by
  obtain ⟨q,n⟩ := translate hx
  have c := (GeoCurveTheory.bg_metric q).contDiffAt
  have j : JetAt B 2 1 bg x :=
    (JetAt.comp_add_left (tx (-x 0) 0)
      (JetAt.of_near (c.of_le (by decide)) n)).congr
      (.of_forall (Eventually.of_forall fun _ => by simp [bg, sp_add]))
  obtain ⟨p,np⟩ := (jet_size j (.of_forall (bg_metric x).nice)).exists_near
  have e : p.1 = bg q := np.fst.unique ((n.map c.continuousAt).congr
    (.of_forall (by intro; change _ = bg x; simp [bg, sp_add])))
  refine ⟨p, ?_, np⟩
  rw [e]; exact (bg_metric q).det_ne

theorem size_lin (hx : Ev (x ∈ tube)) {z : Hy J} (hz : Size a z) :
    Size a (lin x z) := by
  obtain ⟨p,hn,np⟩ := near_bg hx
  have h := np.map ((smooth hn).continuousAt_fderiv (by decide))
  simpa [lin] using (Size.of_near h).apply hz

/-- The empty jet is a zero of `W`, so to second-order error we
just need a linear map. -/
theorem approx (hx : Ev (x ∈ tube)) (ha : a ≺ 1)
    (hg : JetAt B 2 a (g-bg) x) (hs : Ev (niceM g x)) :
    Ev ((g x).det ≠ 0) ∧
      Size (a*a) (Coord.weyl g x - lin x (jet (g-bg) x)) := by
  obtain ⟨p,pn,np⟩ := near_bg hx
  have s : Size a (jet g x - jet bg x) :=
    (jet_size hg (hs.mono fun h => h.sub (bg_metric x).nice)).change
      (hs.mono fun h => jet_sub h (bg_metric x).nice)
  have n := s.near np ha
  have e : Ev ((g x).det ≠ 0) :=
    n.fst.ev (continuous_id.matrix_det.continuousAt.eventually_ne pn)
  refine ⟨e, (quadratic (smooth pn) n np s).change ?_⟩
  filter_upwards [hs,e] with i hi he
  have z : W (jet bg x) = 0 :=
    (real_weyl (bg_metric x).nice (bg_metric x).det_ne).trans (GeoCurveTheory.bg_weyl x)
  rw [jet_sub hi (bg_metric x).nice, z, sub_zero, ← real_weyl hi he]
  rfl

theorem approx_line (hx : Ev (x ∈ tube)) (ha : a ≺ 1)
    (hg : JetAt B 2 a (g-bg) x) (hs : Ev (niceM g x))
    {k : Hy Rep} {t : Hy ℝ} (hk : Ev (niceM k x))
    (he : JetAt B 2 (a*a) (g-bg-t • k) x) :
    Size (a*a) (Coord.weyl g x - t • Spot.linWeyl bg k x) := by
  have h := size_lin hx (jet_size he ((hs.and hk).mono fun h =>
    (h.1.sub (bg_metric x).nice).sub (nice_smul t h.2)))
  refine ((approx hx ha hg hs).2.add h).change ?_
  filter_upwards [hs,hk] with i s q
  rw [jet_sub (g := g-bg) (s.sub (bg_metric x).nice) (nice_smul t q), jet_smul t q,
    map_sub, map_smul, first q]
  exact sub_add_sub_cancel _ _ _

end

structure Warp (a : Hy ℝ) (f : Hy (V 4 → V 4)) (u : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  tiny : a ≺ 1
  nz : Ev (a ≠ 0)
  jac : JetAt B 3 a (f-id) x
  scale : JetAt B 2 a (u-1) x
  diffeo : Ev (SmoothNear f x)
  gain : Ev (SmoothNear u x)

namespace Warp

variable {f : Hy (V 4 → V 4)} {u : Hy (V 4 → ℝ)}
variable (w : Warp a f u x)
include w

private theorem frame :
    PairAt B 3 a (fun y => f y - x) (fun y => y - x) x x := by
  have j : JetAt B 3 1 (fun _y => (_y : V 4)) (-x+x) :=
    (JetAt.of_near (k := 3) contDiffAt_id (Near.const 0)).congr_point
      (.of_forall (neg_add_cancel x).symm)
  apply PairAt.of_right _ (Budget.bound_base.mpr w.tiny.bound)
  · exact w.jac.congr (.of_forall (Eventually.of_forall fun _ => sub_sub_sub_cancel_right ..))
  · exact (j.comp_add_left (-x)).congr
      (.of_forall (Eventually.of_forall fun _ => sub_eq_neg_add ..))

private theorem frameJac : PairAt B 2 a (jacmat f) (jacmat id) x x := by
  have h := PairAt.fderiv (k := 2) w.frame
  simp only [show ∀ (g : V 4 → V 4) z, fderiv ℝ (fun y => g y - z) = fderiv ℝ g from
    fun _ _ => funext fun _ => fderiv_sub_const _] at h
  exact h.map (matCL 4 4).symm.toContinuousLinearMap

theorem jac_ne : Ev ((jacmat f x).det ≠ 0) := by
  have h := Budget.bound_base.mp w.frameJac.val
  simp only [jacmat_id] at h
  have n := Size.near h (.const _) w.tiny
  exact n.ev (continuous_id.matrix_det.continuousAt.eventually_ne (by simp))

theorem scale_ne : Ev (u x ≠ 0) := by
  have n := Size.near (x := u x) (Budget.bound_base.mp w.scale.val) (.const 1) w.tiny
  exact n.mem (compl_singleton_mem_nhds one_ne_zero)

private theorem action_plain
    (hg : ∀ y : Hy (V 4), Ev (y ∈ segment ℝ (f x) x) → JetAt B 3 1 g y) :
    JetAt B 2 a (wear f u g - g) x := by
  have p := PairAt.of_segment (k := 2) hg w.jac.val
  have q : PairAt B 2 a (g ∘ f) g x x :=
    PairAt.comp_sub (f := f) (g := id) x x p (w.frame.of_le (by decide))
  have r : PairAt B 2 a u 1 x x :=
    PairAt.of_right (JetAt.const (.const _)) (Budget.bound_base.mpr w.tiny.bound) w.scale
  let A (p : ℝ × Mat 4 4 × Mat 4 4) := p.1^2 • pull p.2.1 p.2.2
  have z := (r.prodMk (q.prodMk w.frameJac)).map_smooth
    (q := A) ((contDiff_fst.pow 2).smul
      ((contDiff_snd.snd.matrix_transpose.matrix_mul contDiff_snd.fst).matrix_mul contDiff_snd.snd))
  refine z.sub_jet.congr (.of_forall (Eventually.of_forall fun y => ?_))
  simp [A, wear, jacmat_id, pull_one]

theorem action
    (hg : ∀ y : Hy (V 4), Ev (y ∈ segment ℝ (f x) x) → JetAt B 3 a g y) :
    JetAt B 2 (a*a) (wear f u g - g) x := by
  have h := w.action_plain (g := a⁻¹ • g) fun y hy =>
    ((hg y hy).const_smul (.refl (a⁻¹))).mono
      (Budget.bound_base.mpr (.of_ev_eq (w.nz.mono fun h => inv_mul_cancel₀ h)))
  refine (h.const_smul (.refl a)).congr (w.nz.mono fun h => Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, wear, pull, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub, smul_comm ((u y)^2) (a⁻¹), smul_inv_smul₀ h]

theorem nice (hg : Ev (niceM g (f x))) : Ev (niceM (wear f u g) x) := by
  filter_upwards [hg, w.diffeo, w.gain] with i hg hf hu
  have c := (niceM_real.mp hg).comp hf
  apply niceM_real.mpr
  filter_upwards [hf,hu,c] with y h k l
  have j : ContDiffAt ℝ ∞ (jacmat f) y := h.jacmat (by decide)
  exact (k.pow 2).smul ((j.matrix_transpose.matrix_mul l).matrix_mul j)

variable [GeoCurveTheory] [Theory] [ConformalAPI]

/-- Small transform: second-order accuracy of the metric comparison
in the new gauge gives second-order agreement of Weyl *in the same
disk coordinates, without further changes of frame or point*. -/
theorem compare {k : Hy Rep} (hx : Ev (x ∈ tube))
    (hg : JetAt B 2 a (g-bg) x) (gs : Ev (niceM g x))
    (hk : ∀ y : Hy (V 4), Ev (y ∈ segment ℝ (f x) x) → JetAt B 3 a (k-bg) y)
    (ks : Ev (niceM k x)) (he : JetAt B 2 (a*a) (g - wear f u k) x) :
    Size (a*a) (Coord.weyl g x - Coord.weyl k x) := by
  -- Replace the transform on the perturbation by the identity,
  -- retaining the transformed empty metric b exactly.
  let b : Hy Rep := wear f u bg
  have bs : Ev (niceM b x) := w.nice (.of_forall (bg_metric _).nice)
  have bz : Ev (Coord.weyl b x = 0) := by
    filter_upwards [w.diffeo,w.gain,w.jac_ne,w.scale_ne] with i hf hu fn un
    exact wear_bg hf hu fn un
  have d : JetAt B 2 (a*a) (g-bg-(b-bg)-(k-bg)) x := by
    refine (he.add (w.action hk)).congr (.of_forall (Eventually.of_forall fun y => ?_))
    simp only [Pi.sub_apply, b, wear, pull, mul_sub, sub_mul, smul_sub]
    abel
  have j : JetAt B 2 a (k-bg) x :=
    (hk x (.of_forall (right_mem_segment ..))).of_le (.of_forall (by intro; decide))
  have hb : JetAt B 2 a (b-bg) x := by
    have m : (a*a) ≲ a := by simpa using w.tiny.bound.mul (.refl a)
    refine ((hg.sub j).sub (d.mono (Budget.bound_base.mpr m))).congr ?_
    exact .of_forall (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; abel)
  -- Subtract Taylor formulas.
  have de : Ev (niceM (g-bg-(b-bg)-(k-bg)) x) := by
    filter_upwards [gs,bs,ks] with i g b k
    have q := (bg_metric x).nice
    exact ((g.sub q).sub (b.sub q)).sub (k.sub q)
  refine ((((approx hx w.tiny hg gs).2.sub (approx hx w.tiny hb bs).2).sub
    (approx hx w.tiny j ks).2).add (size_lin hx (jet_size d de))).change ?_
  filter_upwards [bz,gs,bs,ks] with i z ng nb nk
  have q := (bg_metric x).nice
  have g1 : niceM (g-bg) x := ng.sub q
  have b1 : niceM (b-bg) x := nb.sub q
  have k1 : niceM (k-bg) x := nk.sub q
  rw [jet_sub (g := g-bg-(b-bg)) (g1.sub b1) k1, jet_sub g1 b1, map_sub, map_sub, z]
  abel

end Warp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Fig
