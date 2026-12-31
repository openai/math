module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Graph
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Probe
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.CConvRules.AutoCConv
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Two.Join
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Spin

open Filter Set Metric
open scoped Topology ContDiff FastNormed FastBox

set_option maxSynthPendingDepth 3

open Density

variable {d : ℕ}

local instance : FastBox (Center d) := {}

local instance : FastBox (Half d) := {}

open scoped FastBoxCLM

/-!
## 1. From a zero-binding test to a genuine join

Suppose we have candidate returns near a pair of ports; at zero binding,
we have a link between them given by a (limiting) crossed passage.
The crossed passage on the ports is given in cross form: input center,
input and output binding as arguments; output center and the two
negative phase readings as values.

To get a genuine join we simultaneously make the passage genuine
and engage the two winds. The point of doing it for **fixed** zero-binding
test first is that any amount of ill-conditioning can be overcome:
it suffices to pass strict tests, particularly the detection of spin,
at such a link. Below, `Through` is the zero-binding test relation,
`Test` records spin sensitivity and `transfer` transfers it to a genuine
join (`SpinRank` conclusion).

To turn on the winds, shared bindings must be set to the respective
`wb` for the phase gaps; these depend smoothly on all data including the
wind dial (including at zero dial). Consequently a two-wind link requires
only two binding conditions and one center condition. At dial zero
we need these to be transverse. We use that we already have a graph of
zero-binding solutions for arbitrary wide inputs. Thus it suffices
that these conditions are nondegenerate on varying the two root points
arbitrarily, which follows from invertibility of the spatial derivative
of each port access.
-/

section

/-- Spin and endpoints. -/
abbrev Cell (d : ℕ) := ℝ × PC d

def param (T : Setup) (j : ℝ) : Param := Param.ofMass j T.m

structure Scene (P : Plant d) (k : ℕ) (T : Setup) (j : ℝ) : Prop extends BaseOK P k where
  good : T.Good
  energy : T.h = -1/2
  total : T.m.total = 1
  ref : param T j = P.p

/-- An access restricted to fixed masses. -/
structure Foot (P : Plant d) (T : Setup) (j : ℝ) (b : Bool)
    (f : Cell d → Port d) (x : Rn d) : Prop where
  smooth : ContDiffAt ℝ 2 f (j, 0, x)
  full : (fderiv ℝ (fun w => f (j, w)) (0, x)).IsInvertible
  works : ∃ g, Works P b T.main g x ∧ f = fun w => g (param T w.1, w.2)

-- Sending response to the receiving wide variable.
def response (F : Cell d → Rn d) (j : ℝ) : Rn d →L[ℝ] Rn d :=
  fderiv ℝ (fun u => F (j, 0, u)) 0

def wt (P : Plant d) (T : Setup) (j : ℝ) : ℝ := P.χ (param T j)

/-- For both ordinary and weighted narrow readings, the response varies with spin. -/
def Test (a : ℝ → ℝ) (X : Cell d → PC d) (j : ℝ) : Prop :=
  deriv (response fun z => (X z).1) j ≠ 0 ∧
  deriv (response fun z => a z.1 • (X z).1) j ≠ 0

def send (f : Cell d → Port d) (z : Cell d × PC d) : Port d :=
  f (z.1.1, z.1.2.1, z.2.1)

def recv (g : Cell d → Port d) (z : Cell d × PC d) : Port d :=
  g (z.1.1, z.1.2.2, z.2.2)

/-- Zero-binding test between accesses along some narrow family.
The crossed passage linking their ports is a limit of genuine ones. -/
def Through (T : Setup) (j : ℝ) (U V : Cell d → Port d) : Prop :=
  let z := (j, (U (j, 0)).1, (0 : Pair))
  ∃ (F : ℝ → Cross d) (F' : ℕ → ℝ → Cross d),
    (∀ᶠ w in 𝓝 (j, 0), (U w).2.1 = 0 ∧ (V w).2.1 = 0 ∧
      (F w.1 ((U w).1, 0)).1 = (V w).1) ∧
    CConv ∞ atTop z (fun n w => F' n w.1 w.2) (fun w => F w.1 w.2) ∧
    ∃ s ∈ 𝓝 z, ∀ᶠ n in atTop, Density.Probe.Actual T (F' n) (𝓝ˢ s)

variable {P : Plant d} {k : ℕ} {T : Setup} {j : ℝ}

theorem cp : AnalyticAt ℝ (param T) j := by
  unfold param Param.ofMass; cd

theorem Scene.weight (s : Scene P k T j) :
    ContDiffAt ℝ 2 (wt P T) j ∧ 0 < wt P T j :=
  have h := s.ref.symm ▸ s.analytic
  ⟨(h.comp cp).contDiffAt, by unfold wt; rw [s.ref]; exact s.positive⟩

variable {f g : Cell d → Port d} {X : Cell d → PC d}

theorem Scene.foot (s : Scene P k T j) {b : Bool} {x : Rn d}
    {A : Match.Branch d} (h : A.OnPlaque P b T.main x) :
    Foot P T j b (fun z => A.limit P b (param T z.1, z.2)) x := by
  have a := s.toBaseOK.arm h
  have hc := a.cd.of_le (m := 2) (by exact_mod_cast (show 2 ≤ k + 1 by have := s.order; omega))
  refine ⟨?_, ?_, _, a.toWorks, rfl⟩
  · cd [hc, cp (j := j) (T := T)]
    rw [s.ref]
  · dsimp only
    rw [s.ref]
    exact a.jac.2

theorem Foot.eventually {b : Bool} {x : Rn d} (h : Foot P T j b f x) :
    ∀ᶠ y in 𝓝 x, Foot P T j b f y := by
  have hc := h.smooth
  obtain ⟨g, hg, eq⟩ := h.works
  have c : ContinuousAt (fun y => (j, (0 : Rn d), y)) x :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  have cj : ContDiffAt ℝ 1 (fun y => fderiv ℝ (fun w => f (j, w)) (0, y)) x := by cd [hc]
  filter_upwards [c.eventually (hc.eventually (by decide)), persists cj h.full, hg.eventually]
    with y hy hf hw using ⟨hy, hf, g, hw, eq⟩

/-! ### Spin sensitivity via a genuine test -/

theorem no_test {G : Loc d → Rn d} {F : Cell d → Rn d}
    (hc : ContDiffAt ℝ 2 G (param T j, 0))
    (hi : Invisible G (param T j) ej)
    (eq : F =ᶠ[𝓝 (j, 0)] fun z => G (param T z.1, z.2)) :
    deriv (response F) j = 0 := by
  have hp := cp (T := T) (j := j)
  have hF : ContDiffAt ℝ 2 F (j, 0) := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ eq
    cd [hc, hp]
  have hr : DifferentiableAt ℝ (response F) j := by
    unfold response; cd [hF]; rfl
  refine ContinuousLinearMap.ext fun u => ?_
  have c := continuousAt_id (x := j)
  have e : (fun i => response F i u) =ᶠ[𝓝 j]
      fun i => fderiv ℝ G (param T i, 0) (0, 0, u) := by
    filter_upwards [(c.prodMk continuousAt_const).eventually eq.eventually_nhds,
      (hp.continuousAt.prodMk continuousAt_const).eventually (hc.eventually (by decide))]
      with i ei hci
    have e' : (fun v => F (i, 0, v)) =ᶠ[𝓝 0] fun v => G (param T i, 0, v) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually ei
    rw [response, e'.fderiv_eq]
    fd lhs [hci]
    rfl
  have dh := AutoDiff.diffEq ℝ e 1
  unfold param Param.ofMass at hc dh
  fd [hr, hc] at dh
  rw [(hc.isSymmSndFDerivAt (by simp)).eq] at dh
  exact dh.trans (congrArg (fun x => x.2 (0, u)) ((invisible_iff hc).mp hi))

theorem via_genuine (s : Scene P k T j)
    (hf : Foot P T j false f (X (j, 0)).1)
    (hg : Foot P T j true g (X (j, 0)).2)
    (hc : ContDiffAt ℝ 2 X (j, 0))
    (ht : Test (wt P T) X j)
    (hl : Link T.main (𝓝 (j, 0)) (fun z => param T z.1)
      (fun z => send f (z, X z)) (fun z => recv g (z, X z))) :
    SpinRank P k := by
  obtain ⟨_, hs, rfl⟩ := hf.works
  obtain ⟨_, hr, rfl⟩ := hg.works
  obtain ⟨J, hJ, eq⟩ := s.toBaseOK.solve s.ref cp.contDiffAt (hc.of_le (by decide)) hs hr hl
  have hj := (hJ.two s.order).fst
  have hw := (s.analytic.contDiffAt.comp (P.p, 0) contDiffAt_fst).smul hj
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [← s.ref] at hj ⊢
    intro hi
    apply ht.1
    apply no_test hj hi
    filter_upwards [eq] with z hz
    rw [hz]
  · rw [← s.ref] at hw ⊢
    intro hi
    apply ht.2
    apply no_test hw hi
    filter_upwards [eq] with z hz
    rw [hz]
    rfl

theorem persists_test {a : ℝ → ℝ} {Y : ℕ → Cell d → PC d}
    (ha : ContDiffAt ℝ 2 a j) (hc : CConv 2 atTop (j, 0) Y X)
    (ht : Test a X j) :
    ∀ᶠ n in atTop, Test a (Y n) j := by
  have e {F : Cell d → Rn d} {G : ℕ → Cell d → Rn d}
      (hd : CConv 2 atTop (j, 0) G F)
      (hn : deriv (response F) j ≠ 0) :
      ∀ᶠ n in atTop, deriv (response (G n)) j ≠ 0 := by
    have h : CConv 1 atTop j (fun n => response (G n)) (response F) := by
      unfold response
      cd [hd]
      rfl
    exact (h.deriv (k' := 0) (by decide)).tendsto_center.eventually (eventually_ne_nhds hn)
  refine (e hc.fst ht.1).and (e ?_ ht.2)
  cd [ha, hc]
  decide

/-! ### Transversality criterion -/

-- If we have solved for all wide inputs, the derivative of residual in
-- the narrows is full rank as soon as the derivative in all variables is.
theorem jac_full {E H : Type} [FastBox E] [FastBox H]
    {R : E × E → H} {Y : E → E}
    (hc : DifferentiableAt ℝ R (0, Y 0)) (hY : DifferentiableAt ℝ Y 0)
    (hs : Function.Surjective (fderiv ℝ R (0, Y 0)))
    (he : (fun u => R (u, Y u)) =ᶠ[𝓝 0] fun _ => 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ H) :
    (fderiv ℝ (fun x => R (0, x)) (Y 0)).IsInvertible := by
  let L := fderiv ℝ (fun x => R (0, x)) (Y 0)
  suffices h : Function.Surjective L.toLinearMap from Symp.isInvertible_of_injective
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr h) hd
  rintro b
  obtain ⟨⟨u, v⟩, huv⟩ := hs b
  have h := AutoDiff.diffEq ℝ he u
  fd [hc, hY] at h
  refine ⟨v - fderiv ℝ Y 0 u, ?_⟩
  change fderiv ℝ _ _ _ = b
  fd [hc]
  vector [h, huv]

-- Test the crossed passage with given entry and exit readings.
def query (a b : Port d) : Port d :=
  (a.1, a.2.1, b.2.1)

def base (a b c : Port d) : Port d :=
  (b.1 - c.1, a.2.1, b.2.1)

def ideal (F : ℝ → Cross d) (f g : Cell d → Port d)
    (z : Cell d × PC d) : Port d :=
  let a := send f z
  let b := recv g z
  base a b (F z.1.1 (query a b))

theorem ideal_jac {F : Cross d} {U V : PC d → Port d} {Y : PC d → PC d}
    (hY : DifferentiableAt ℝ Y 0)
    (hU : Match.Regular U (0, (Y 0).1)) (hV : Match.Regular V (0, (Y 0).2))
    (hF : DifferentiableAt ℝ F (query (U (0, (Y 0).1)) (V (0, (Y 0).2)))) :
    let R (z : PC d × PC d) :=
      let a := U (z.1.1, z.2.1)
      let b := V (z.1.2, z.2.2)
      base a b (F (query a b))
    ((fun u => R (u, Y u)) =ᶠ[𝓝 0] fun _ => 0) →
      (fderiv ℝ (fun x => R (0, x)) (Y 0)).IsInvertible := by
  intro R he
  refine jac_full ?_ hY ?_ he ?_
  · unfold R base query
    unfold query at hF
    cd [hU.1, hV.1, hF] <;> rfl
  · rintro ⟨z, r, s⟩
    let add := (fderiv ℝ F (query (U (0, (Y 0).1)) (V (0, (Y 0).2))) (0, r, s)).1
    obtain ⟨⟨x, u⟩, hu⟩ := hU.2.surjective (0, r, 0)
    obtain ⟨⟨y, v⟩, hv⟩ := hV.2.surjective (z + add, s, 0)
    refine ⟨((x, y), u, v), ?_⟩
    unfold R base query
    fd [hU.1, hV.1, hF]
    · rw [hu, hv]
      exact Prod.ext (add_sub_cancel_right z add) rfl
    all_goals rfl
  · obtain ⟨e, _⟩ := hU.2
    exact e.toLinearEquiv.finrank_eq

/-! ### Turning on the winds -/

open Wind

def wind_residual (p η : Pair) (a b c : Port d) : Port d :=
  base a b c - (0, wb p η (c.2.1 - a.2.2), wb p η (b.2.2 - c.2.2))

-- Genuine wind matches.
def Winds (p : Pair) (a b : Port d) (F : Cross d) : Prop :=
  Connects p a (F.src (query a b)) ∧ Connects p (F.dst (query a b)) b

theorem winds {p η : Pair} {a b : Port d} {F : Cross d} (hm : IsMesh η) :
    let c := F (query a b)
    Safe p η (c.2.1 - a.2.2) → Safe p η (b.2.2 - c.2.2) →
      wind_residual p η a b c = 0 → Winds p a b F := by
  intro c ha hb he
  obtain ⟨center, both⟩ := Prod.mk.inj (sub_eq_zero.mp he)
  obtain ⟨a', b'⟩ := Prod.mk.inj both
  have h1 := Matches.mk a' ha
  have h2 := Matches.mk b' hb
  exact ⟨⟨rfl, rfl, h1.pos hm, h1.phase hm⟩,
    sub_eq_zero.mp center, rfl, h2.pos hm, h2.phase hm⟩

theorem one_wind {E : Type} [FastBox E] {x : E}
    {g : ℕ → E → ℝ} {f : E → ℝ}
    {p : Pair} (hp : Pos p) (hc : CConv 2 atTop x g f) :
    CConv 2 atTop x (fun n y => wb p (mesh n) (g n y)) (fun _ => 0) ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 x, Safe p (mesh z.1) (g z.1 z.2) := by
  have h : ContDiffAt ℝ 2 (fun z : Pair × ℝ => wb p z.1 z.2) (0, f x) :=
    contDiffAt_wb contDiffAt_const contDiffAt_fst contDiffAt_snd (hp.safe_zero (f x))
  refine ⟨?_, (hp.safe_zero _).eventually tendsto_const_nhds
    (tendsto_mesh.comp tendsto_fst) hc.tendsto⟩
  cd [h, hc, tendsto_mesh]
  · decide
  · exact funext fun y => wb_zero p (f y)

theorem interpolate {p : Pair} (hp : Pos p)
    {a b : Cell d × PC d → Port d} {z : Cell d × PC d}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    {F : ℝ → Cross d} {G : ℕ → ℝ → Cross d}
    (hc : CConv 2 atTop (z.1.1, query (a z) (b z)) (fun n t => G n t.1 t.2)
      (fun t => F t.1 t.2)) :
    let R n y := wind_residual p (mesh n) (a y) (b y) (G n y.1.1 (query (a y) (b y)))
    CConv 2 atTop z R (fun y => base (a y) (b y) (F y.1.1 (query (a y) (b y)))) ∧
    ∀ᶠ w in atTop ×ˢ 𝓝 z, R w.1 w.2 = 0 → Winds p (a w.2) (b w.2) (G w.1 w.2.1.1) := by
  intro R
  let g n (y : Cell d × PC d) := G n y.1.1 (query (a y) (b y))
  let f (y : Cell d × PC d) := F y.1.1 (query (a y) (b y))
  have h : CConv 2 atTop z g f := by
    unfold g f query
    unfold query at hc
    cd [hc, ha, hb]
    decide
  have a' := cConv_fixed (l := atTop (α := ℕ)) (ha.eventually (by decide))
  have b' := cConv_fixed (l := atTop (α := ℕ)) (hb.eventually (by decide))
  obtain ⟨ca, sa⟩ := one_wind hp (h.snd.fst.sub a'.snd.snd)
  obtain ⟨cb, sb⟩ := one_wind hp (b'.snd.snd.sub h.snd.snd)
  constructor
  · have hc' : CConv 2 atTop z (fun n y => base (a y) (b y) (g n y))
        (fun y => base (a y) (b y) (f y)) := by
      unfold base; cd [a', b', h]
    have full : CConv 2 atTop z R (fun y => base (a y) (b y) (f y) - 0) :=
      hc'.sub (cConv_zero.prodMk (ca.prodMk cb))
    simp only [sub_zero] at full
    exact full
  · filter_upwards [sa, sb, tendsto_fst.eventually (eventually_gt_atTop 0)]
      with w hu hv hw using winds (isMesh_mesh hw) hu hv

theorem link (s : Scene P k T j) {U V : Cell d → Port d} {F : ℝ → Cross d}
    (hF : Density.Probe.Actual T F (𝓝 (j, query (U (j, 0)) (V (j, 0)))))
    (hw : ∀ᶠ z in 𝓝 (j, 0), Winds T.par (U z) (V z) (F z.1)) :
    Link T.main (𝓝 (j, 0)) (fun z => param T z.1) U V := by
  intro hp hu hv
  let q z := query (U z) (V z)
  have hc : ∀ᶠ z in 𝓝 (j, 0), ContinuousAt (fun z => (z.1, q z)) z := by
    filter_upwards [hu, hv] with z ha hb
    exact continuousAt_fst.prodMk (ha.1.fst.prodMk (ha.1.snd.fst.prodMk hb.1.snd.fst))
  have path := hF.path.comp hc.self_of_nhds hc
  simp only [portScale_one] at path
  unfold Match.shore Match.safe at *
  have hm (r : ℝ) : (param T r).mass = T.m := Param.mass_ofMass _ s.total
  simp only [← s.energy, hm] at hu ⊢
  have send := s.good.seam.flow_connects
    (m := fun _ => T.m) (h := fun _ => T.h) (j := Prod.fst)
    (x := U) (y := fun z => (F z.1).src (q z))
    (hu.mono fun _ hz => ⟨continuousAt_const, continuousAt_const, continuousAt_fst, hz⟩)
    (hw.mono fun _ hz => hz.1)
  have pos : ∀ᶠ _ in 𝓝 (j, (0 : PC d)), T.m.Pos := Eventually.of_forall fun _ => s.good.pos
  refine (send.trans path.flow pos s.dim).trans ?_ pos s.dim
  apply s.good.seam.flow_connects
  · filter_upwards [path.cont, path.safe] with z h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2, h2.2⟩
  · exact hw.mono fun _ hz => hz.2

/-- Approximate a test germ of linked narrow solutions by solutions
with the full physical link. -/
theorem approximate (s : Scene P k T j)
    (hf : Foot P T j false f (X (j, 0)).1)
    (hg : Foot P T j true g (X (j, 0)).2)
    (hX : ContDiffAt ℝ 2 X (j, 0))
    (ht : Through T j (fun z => send f (z, X z)) (fun z => recv g (z, X z))) :
    ∃ Y, CConv 2 atTop (j, 0) Y X ∧
      ∀ᶠ n : ℕ in atTop, Link T.main (𝓝 (j, 0)) (fun z => param T z.1)
        (fun z => send f (z, Y n z)) (fun z => recv g (z, Y n z)) := by
  let z₀ := (j, (0 : PC d))
  let a := send f
  let b := recv g
  let q w := query (a w) (b w)
  let w₀ := (z₀, X z₀)
  have ca : ContDiffAt ℝ 2 a w₀ := by
    unfold a send w₀ z₀; cd [hf.smooth]; rfl
  have cb : ContDiffAt ℝ 2 b w₀ := by
    unfold b recv w₀ z₀; cd [hg.smooth]; rfl
  obtain ⟨F, G, he, hc, L, hL, hG⟩ := ht
  have qzero (w) (ha : (a w).2.1 = 0) (hb : (b w).2.1 = 0) :
      q w = ((a w).1, 0) := Prod.ext rfl (Prod.ext ha hb)
  have h0 := he.self_of_nhds
  have eq : (j, (a w₀).1, (0 : Pair)) = (j, q w₀) := Prod.ext rfl (qzero _ h0.1 h0.2.1).symm
  rw [eq] at hc hL

  -- Limiting graph and regularity.
  have sol : ∀ᶠ z in 𝓝 z₀, ideal F f g (z, X z) = 0 := by
    filter_upwards [he] with z hz
    let w := (z, X z)
    change base (a w) (b w) (F z.1 (q w)) = 0
    rw [qzero w hz.1 hz.2.1]
    exact Prod.ext (sub_eq_zero.mpr hz.2.2.symm) (Prod.ext hz.1 hz.2.1)
  have reg : (fderiv ℝ (fun x => ideal F f g (z₀, x)) w₀.2).IsInvertible := by
    refine ideal_jac (Y := fun u => X (j, u)) (F := F j)
      (by cd [hX]) ⟨by cd [hf.smooth], hf.full⟩ ⟨by cd [hg.smooth], hg.full⟩
      ?_ ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually sol)
    cd [hc.contDiffAt]
    rfl
  obtain ⟨hconv, hw⟩ :=
    interpolate s.good.par_pos ca cb (hc.of_le (by decide))
  let R n y := wind_residual T.par (mesh n) (a y) (b y) (G n y.1.1 (q y))
  have ex : ∃ Y, ImplicitConv 2 atTop z₀ w₀.2 R (ideal F f g) Y X :=
    ⟨_, CConv.implicit_graph hconv (by decide) hX.continuousAt sol reg⟩
  obtain ⟨Y, h⟩ := ex
  refine ⟨Y, h.conv, ?_⟩
  have cq : ContDiffAt ℝ 2 q w₀ := by unfold q query; cd [ca, cb]
  have t := tendsto_snd.prodMk_nhds h.conv.tendsto
  have center : ∀ᶠ n in atTop, (j, q (z₀, Y n z₀)) ∈ L :=
    (tendsto_const_nhds.prodMk_nhds (cq.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds h.conv.tendsto_center))).eventually hL
  have winds := h.solves.mp ((tendsto_fst.prodMk t).eventually hw)
  filter_upwards [hG, center, winds.curry] with n hG' hz hw'
  exact link s (hG'.mono (nhds_le_nhdsSet hz)) hw'

/-- Transfer a spin sensitivity test to a genuine return. -/
theorem transfer (s : Scene P k T j)
    (hf : Foot P T j false f (X (j, 0)).1)
    (hg : Foot P T j true g (X (j, 0)).2)
    (hc : ContDiffAt ℝ 2 X (j, 0))
    (ht : Test (wt P T) X j)
    (h : Through T j (fun z => send f (z, X z)) (fun z => recv g (z, X z))) :
    SpinRank P k := by
  obtain ⟨Y, hY, hl⟩ := approximate s hf hg hc h
  suffices h : ∀ᶠ _ : ℕ in atTop, SpinRank P k from h.exists.choose_spec
  filter_upwards [hl, persists_test s.weight.1 hY ht, hY.eventually_contDiffAt.curry,
    hY.tendsto_center.fst_nhds.eventually hf.eventually,
    hY.tendsto_center.snd_nhds.eventually hg.eventually]
    with n hl' ht' hc' hf' hg'
  exact via_genuine s hf' hg' hc'.self_of_nhds ht' hl'

end

/-!
## 2. Connecting across a long dwell

From probe passages and plaque shots at their two
ends, construct zero-binding solutions for large dwell times. The two shots
cross respectively the stable and unstable graphs. Consequently the shooting
residual for the long dwell tends to a block-diagonal regular one.
-/

section

/-! ### Hitting a limiting graph -/

abbrev Target (d : ℕ) := ℝ × Half d

/-- Data read on an access: a coordinate along a stable or unstable axis,
a binding value and a coordinate along the opposite axis. -/
structure Face (d : ℕ) where
  free : Cell d → Half d
  hit : Cell d → Target d

def miss (q : Target d) (u : Half d) : Target d := (q.1, q.2 - u)

def error (A : Face d) (h : ℝ × Half d → Half d) (z : Cell d) : Target d :=
  miss (A.hit z) (h (z.1, A.free z))

/-- A regular hit by an access on a limiting graph `h`, at spin `j`,
wide zero, narrow `x`. Moreover (allowing the wide coordinate to vary)
we can slide the contact point freely — stated differentially. -/
structure Aim (A : Face d) (h : ℝ × Half d → Half d) (j : ℝ) (x : Rn d) : Prop where
  free : ContDiffAt ℝ 2 A.free (j, 0, x)
  hit : ContDiffAt ℝ 2 A.hit (j, 0, x)
  smooth : ContDiffAt ℝ 2 (error A h) (j, 0, x)
  match_zero : error A h (j, 0, x) = 0
  regular : (fderiv ℝ (fun y => error A h (j, 0, y)) x).IsInvertible
  slide (u : Half d) : ∃ v : PC d,
    fderiv ℝ (error A h) (j, 0, x) (0, v) = 0 ∧ fderiv ℝ A.free (j, 0, x) (0, v) = u

/-- Choose a line in each pair that varies the second coordinate in `G` axes. -/
theorem lines (hd : d = 2 ∨ d = 3) (G : Axes d) (hg : Aligned d G) :
    ∃ e n : Pair, e ≠ 0 ∧ n ≠ 0 ∧ ∀ u : Half d, Match.line d e n u = G (0, u) := by
  have aux (M : Pair ≃L[ℝ] Pair) : M (0, 1) ≠ 0 ∧ ∀ r : ℝ, r • M (0, 1) = M (0, r) := by
    constructor
    · simp
    · intro r
      rw [← map_smul]
      congr 1
      simp
  rcases hd with rfl | rfl
  · exact ⟨_, _, (aux G).1, (aux G).1, (aux G).2⟩
  · obtain ⟨E, N, eq⟩ := hg
    refine ⟨_, _, (aux E).1, (aux N).1, fun (u : Pair) => ?_⟩
    rw [eq]
    exact Prod.ext ((aux E).2 u.1) ((aux N).2 u.2)

def switched (G : Axes d) : Axes d :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans G

theorem aligned_switched (hd : d = 2 ∨ d = 3) {G : Axes d}
    (hg : Aligned d G) : Aligned d (switched G) := by
  rcases hd with rfl | rfl
  · trivial
  · obtain ⟨E, N, eq⟩ := hg
    let swap := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    exact ⟨swap.trans E, swap.trans N, fun s u => eq u s⟩

def coord (c : ℝ → Center d) (G : Axes d) (j : ℝ) (p : Center d) : SplitCoord d :=
  G.symm (p - c j)

def face (c : ℝ → Center d) (G : Axes d) (f : Cell d → Port d) : Face d where
  free z := (coord c G z.1 (f z).1).1
  hit z := ((f z).2.1, (coord c G z.1 (f z).1).2)

variable {P : Plant d} {k : ℕ} {T : Setup} {j : ℝ}
  {G : Axes d} {c : ℝ → Center d} {h : ℝ × Half d → Half d}

theorem aim {x : Rn d} {b : Bool} {f : Cell d → Port d}
    (hf : Foot P T j b f x) (hc : ContDiffAt ℝ 2 c j) :
    let A := face c G f
    ContDiffAt ℝ 2 h (j, A.free (j, 0, x)) →
      error A h (j, 0, x) = 0 →
      (fderiv ℝ (fun y => error A h (j, 0, y)) x).IsInvertible → Aim A h j x := by
  intro A hh hz hi
  have hw : ContDiffAt ℝ 2 A.free (j, 0, x) := by
    dsimp only [A, face, coord]; cd [hc, hf.smooth]
  have ht : ContDiffAt ℝ 2 A.hit (j, 0, x) := by
    dsimp only [A, face, coord]; cd [hc, hf.smooth]
  refine ⟨hw, ht, ?_, hz, hi, ?_⟩
  · unfold error miss; cd [hw, ht, hh]
  · intro u
    let a := fderiv ℝ h (j, A.free (j, 0, x)) (0, u)
    obtain ⟨v, hv⟩ := hf.full.surjective (G (u, a), 0, 0)
    fd [hf.smooth] at hv
    have dw : fderiv ℝ A.free (j, 0, x) (0, v) = u := by
      dsimp only [A, face, coord]; fd [hc, hf.smooth]
      rw [hv, map_zero, sub_zero, G.symm_apply_apply]
    have dt : fderiv ℝ A.hit (j, 0, x) (0, v) = (0, a) := by
      dsimp only [A, face, coord]; fd [hc, hf.smooth]
      rw [hv, map_zero, sub_zero, G.symm_apply_apply]
    refine ⟨v, ?_, dw⟩
    unfold error miss; fd [hw, ht, hh]
    rw [dw, dt]
    exact Prod.ext rfl (sub_self a)

variable {Q : Density.Probe d}

theorem access (s : Scene P k T j) (hits : Match.Hits P T.main T.r)
    (hq : Q.Good T j) (hg : Aligned d G) (b : Bool)
    (hh : ∀ᶠ z in 𝓝 (j, 0), ContDiffAt ℝ ∞ h z)
    (h0 : h (j, 0) = 0) {V : Set (Half d)} (hv : V ∈ 𝓝 0) :
    ∃ (f : Cell d → Port d) (x : Rn d), Foot P T j b f x ∧
      Aim (face Q.center G f) h j x ∧ (face Q.center G f).free (j, 0, x) ∈ V := by
  let c₀ := Q.center j
  have planar : Center.pair2 d c₀ = 0 := by
    rcases s.dim with rfl | rfl
    · rfl
    · exact hq.planar
  let g := coord Q.center G j
  let test p := (g p).2 - h (j, (g p).1)
  have gz : g c₀ = 0 := by rw [show g c₀ = G.symm (c₀ - c₀) from rfl, sub_self, map_zero]
  have tz : test c₀ = 0 := by unfold test; rw [gz]; exact sub_eq_zero.mpr h0.symm
  have cg : ContDiffAt ℝ 1 g c₀ := by unfold g coord; cd
  have h' : ContDiffAt ℝ ∞ h (j, (g c₀).1) := by rw [gz]; exact hh.self_of_nhds
  have ct : ContDiffAt ℝ 1 test c₀ := by unfold test; cd [cg, h']
  obtain ⟨e, n, he, hn, line⟩ := lines s.dim G hg
  have hi : ((fderiv ℝ test c₀).comp (Match.line d e n)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ContinuousLinearMap.ext fun u => ?_⟩
    have dg : fderiv ℝ g c₀ (Match.line d e n u) = (0, u) := by
      rw [line]
      unfold g coord; fd
      rw [G.symm_apply_apply]
    rw [ContinuousLinearMap.comp_apply]
    unfold test; fd [cg, h']
    rw [dg]; exact ((congrArg (u - ·) (map_zero _)).trans (sub_zero u)).symm
  have tg : Tendsto (fun p => (g p).1) (𝓝 c₀) (𝓝 0) := by
    have t := cg.continuousAt.tendsto; rw [gz] at t; exact t.fst_nhds
  obtain ⟨A, x, ha, ⟨hv', hh'⟩, hz, ht, hr⟩ :=
    hits b hq.inside planar tz ct he hn hi _
      ((tg.eventually hv).and ((tendsto_const_nhds.prodMk_nhds tg).eventually hh))
  let f (z : Cell d) := A.limit P b (param T z.1, z.2)
  have eq y : f (j, 0, y) = A.read P b y := by dsimp [f]; rw [s.ref]; rfl
  have hf : Foot P T j b f x := s.foot ha
  refine ⟨f, x, hf, aim hf (hq.smooth_center.self_of_nhds.of_le (by decide)) ?_ ?_ ?_, ?_⟩
  all_goals simp only [error, face, eq]
  · exact hh'.of_le (by decide)
  · exact Prod.ext hz ht
  · exact hr.2
  · exact hv'

/-! ### The boundary matching system -/

abbrev Boundary (d : ℕ) := ℝ × SplitCoord d

def split (Q : Density.Probe d) (z : Boundary d) : SplitCoord d :=
  (Q.unstable (z.1, z.2.2), Q.stable (z.1, z.2.1))

-- Volume rate around the prescribed endpoints `z`.
def Rate (Q : Density.Probe d) (z : Boundary d) : Prop :=
  (∀ᶠ y in 𝓝 z, ∀ n, 0 < (Q.across n y).det) ∧
  ∃ f : ℝ → ℝ, deriv f z.1 < 0 ∧
    CConv 1 atTop z (fun n y => Real.log (Q.across n y).det / n) (fun y => f y.1)

structure Near (Q : Density.Probe d) (T : Setup) (z : Boundary d) : Prop where
  conv : CConv 2 atTop z Q.ends (split Q)
  rate : Rate Q z
  runs : ∀ᶠ y in 𝓝 z, ∀ n : ℕ, 0 < n → Q.Runs T n y

def incoming (w : Cell d × PC d) : Cell d := (w.1.1, w.1.2.1, w.2.1)

def outgoing (w : Cell d × PC d) : Cell d := (w.1.1, w.1.2.2, w.2.2)

-- Where to query the probe.
def ends (A B : Face d) (w : Cell d × PC d) : Boundary d :=
  (w.1.1, A.free (incoming w), B.free (outgoing w))

/-- Want the incoming and outgoing data to agree with probe readings. -/
def residual (Q : Density.Probe d) (A B : Face d) (n : ℕ) (w : Cell d × PC d) :=
  let v := Q.ends n (ends A B w)
  (miss (A.hit (incoming w)) v.2, miss (B.hit (outgoing w)) v.1)

def separated (Q : Density.Probe d) (A B : Face d) (w : Cell d × PC d) :=
  (error A Q.stable (incoming w), error B Q.unstable (outgoing w))

/-- A converging family of probe solutions. -/
structure Solutions (Q : Density.Probe d) (A B : Face d) (j : ℝ)
    (Y : ℕ → Cell d → PC d) (X : Cell d → PC d) : Prop where
  left : Aim A Q.stable j (X (j, 0)).1
  right : Aim B Q.unstable j (X (j, 0)).2
  probe : CConv 2 atTop (ends A B ((j, 0), X (j, 0))) Q.ends (split Q)
  rate : Rate Q (ends A B ((j, 0), X (j, 0)))
  conv : CConv 2 atTop (j, 0) Y X
  limit : ∀ᶠ z in 𝓝 (j, 0), separated Q A B (z, X z) = 0
  solves : ∀ᶠ w in atTop ×ˢ 𝓝 (j, 0), residual Q A B w.1 (w.2, Y w.1 w.2) = 0

variable {A B : Face d} {Y : ℕ → Cell d → PC d} {X : Cell d → PC d}

def boundary (A B : Face d) (X : Cell d → PC d) (z : Cell d) : Boundary d :=
  ends A B (z, X z)

theorem Solutions.c_boundary (h : Solutions Q A B j Y X) :
    CConv 2 atTop (j, 0) (fun n => boundary A B (Y n)) (boundary A B X) := by
  unfold boundary ends incoming outgoing
  cd [h.conv, h.left.free, h.right.free] <;> first | rfl | decide

theorem diagonal {x : PC d} {M N : Rn d → Target d}
    (hm : Match.Regular M x.1) (hn : Match.Regular N x.2) :
    (fderiv ℝ (fun w => (M w.1, N w.2)) x).IsInvertible := by
  obtain ⟨e, he⟩ := hm.2
  obtain ⟨f, hf⟩ := hn.2
  refine ⟨e.prodCongr f, ContinuousLinearMap.ext fun v => ?_⟩
  fd [hm.1, hn.1]; rw [← he, ← hf]; rfl

theorem solve {x : PC d} (ha : Aim A Q.stable j x.1)
    (hb : Aim B Q.unstable j x.2)
    (hn : Near Q T (ends A B ((j, 0), x))) :
    ∃ Y X, Solutions Q A B j Y X ∧ X (j, 0) = x := by
  have cv : CConv 2 atTop ((j, 0), x) (residual Q A B) (separated Q A B) := by
    unfold residual miss ends incoming outgoing
    cd [ha.free, ha.hit, hb.free, hb.hit, hn.conv] <;> first | rfl | decide
  have eq : separated Q A B ((j, 0), x) = 0 :=
    Prod.ext ha.match_zero hb.match_zero
  have hi : (fderiv ℝ (fun w => separated Q A B ((j, 0), w)) x).IsInvertible :=
    diagonal ⟨by cd [ha.smooth], ha.regular⟩ ⟨by cd [hb.smooth], hb.regular⟩
  have : ∃ Y X, ImplicitConv 2 atTop (j, 0) x (residual Q A B) (separated Q A B) Y X :=
    ⟨_, _, cv.implicit (by decide) eq hi⟩
  obtain ⟨Y, X, h⟩ := this
  obtain rfl := h.center
  exact ⟨Y, X, ⟨ha, hb, hn.conv, hn.rate, h.conv, h.limit, h.solves⟩, rfl⟩

/-! ### Choosing accesses on both sides near probe center -/

def west (Q : Density.Probe d) := face Q.center Q.axes
def east (Q : Density.Probe d) := face Q.center (switched Q.axes)

theorem near (hq : Q.Good T j) :
    ∀ᶠ p in 𝓝 (0 : SplitCoord d), Near Q T (j, p) := by
  obtain ⟨f, hf, cv⟩ := hq.rate
  have c : ContinuousAt (fun p => (j, p)) (0 : SplitCoord d) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually hq.conv.eventually,
    c.eventually hq.det_pos.eventually_nhds,
    c.eventually cv.eventually, c.eventually hq.runs.eventually_nhds]
    with p hc hp hcv hr
  exact ⟨hc.of_le (by decide), ⟨hp, f, hf, hcv⟩, hr⟩

theorem accesses (s : Scene P k T j) (hits : Match.Hits P T.main T.r)
    (hq : Q.Good T j) :
    ∃ f g Y X,
      Solutions Q (west Q f) (east Q g) j Y X ∧
      Foot P T j false f (X (j, 0)).1 ∧ Foot P T j true g (X (j, 0)).2 ∧
      Near Q T (boundary (west Q f) (east Q g) X (j, 0)) := by
  obtain ⟨U, hu, V, hv, sub⟩ := mem_nhds_prod_iff.mp (near hq)
  obtain ⟨f, x, hf, ha, hx⟩ :=
    access s hits hq hq.aligned false hq.stable_smooth hq.stable_zero hu
  obtain ⟨g, y, hg, hb, hy⟩ :=
    access s hits hq (aligned_switched s.dim hq.aligned) true
      hq.unstable_smooth hq.unstable_zero hv
  have hn : Near Q T (ends (west Q f) (east Q g) ((j, 0), x, y)) :=
    sub (a := (_, _)) ⟨hx, hy⟩
  obtain ⟨Y, X, h, eq⟩ := solve (x := (x, y)) ha hb hn
  refine ⟨f, g, Y, X, h, ?_⟩
  unfold boundary
  rw [eq]
  exact ⟨hf, hg, hn⟩

variable {f g : Cell d → Port d} {n : ℕ}

theorem agrees {w : Cell d × PC d}
    (eq : residual Q (west Q f) (east Q g) n w = 0) :
    let z := ends (west Q f) (east Q g) w
    (send f w).2.1 = 0 ∧ (recv g w).2.1 = 0 ∧
    Q.entry n z = (send f w).1 ∧ Q.exit n z = (recv g w).1 := by
  intro z
  let i := z.1
  let h := coord Q.center Q.axes i
  have hc (p) : Q.chart i (h p) = p := by
    unfold Density.Probe.chart h coord
    rw [Q.axes.apply_symm_apply, add_sub_cancel]
  obtain ⟨⟨hi, hv⟩, ho, hu⟩ := (Prod.mk.inj eq) |>.imp Prod.mk.inj Prod.mk.inj
  refine ⟨hi, ho, ?_, ?_⟩
  · refine Eq.trans (congrArg (Q.chart i) ?_) (hc _)
    exact Prod.ext rfl (sub_eq_zero.mp hv).symm
  · refine Eq.trans (congrArg (Q.chart i) ?_) (hc _)
    exact Prod.ext (sub_eq_zero.mp hu).symm rfl

theorem through
    (hs : ∀ᶠ z in 𝓝 (j, 0), residual Q (west Q f) (east Q g) n (z, X z) = 0)
    (hc : ContinuousAt (boundary (west Q f) (east Q g) X) (j, 0))
    (hr : Q.Runs T n (boundary (west Q f) (east Q g) X (j, 0))) :
    Through T j (fun z => send f (z, X z)) (fun z => recv g (z, X z)) := by
  obtain ⟨F, G, eq, cv, works⟩ := hr
  have he : Q.entry n (boundary _ _ X (j, 0)) = (send f (_, X (j, 0))).1 :=
    (agrees hs.self_of_nhds).2.2.1
  rw [he] at cv works
  refine ⟨F, G, ?_, cv, works⟩
  filter_upwards [hs, hc.eventually eq] with z hs' eq'
  obtain ⟨a, b, p, q⟩ := agrees hs'
  exact ⟨a, b, p ▸ eq'.trans q⟩

/-- Thus to detect spin it suffices to read it on the boundary matching
solutions (for all sufficiently large dwell lengths). -/
theorem via_dwell (s : Scene P k T j) (hits : Match.Hits P T.main T.r)
    (hq : Q.Good T j)
    (read : ∀ A B Y X, Solutions Q A B j Y X → ∀ᶠ n in atTop, Test (wt P T) (Y n) j) :
    SpinRank P k := by
  obtain ⟨f, g, Y, X, h, hf, hg, hn⟩ := accesses s hits hq
  suffices h : ∀ᶠ _ : ℕ in atTop, SpinRank P k from h.exists.choose_spec
  filter_upwards [read _ _ _ _ h, h.solves.curry,
    h.conv.tendsto_center.fst_nhds.eventually hf.eventually,
    h.conv.tendsto_center.snd_nhds.eventually hg.eventually,
    h.c_boundary.tendsto_center.eventually hn.runs,
    h.c_boundary.eventually_contDiffAt.curry, h.conv.eventually_contDiffAt.curry,
    eventually_gt_atTop 0]
    with n ht hs hf' hg' hr hc hc' pn
  exact transfer s hf' hg' hc'.self_of_nhds ht
    (through hs hc.self_of_nhds.continuousAt (hr n pn))

end

/-!
## 3. Reading a long dwell against the accesses

Consider the transmission (sending narrow response to receiving wide)
along our probe solutions. Differentiating just the sending residual gives
a simple factorization. The middle factor is the unstable transmission in
the probe; its normalized logdet tends to a limit varying strictly with spin.
And the outer factors, coming from the accesses, converge through first derivatives and stay
full-rank. So the same holds for a minor of the full product. Consequently
such a dwell passes spin detection (both ordinary and weighted).
-/

section

variable {j : ℝ}

/-! ### Reading a changing rate via a minor -/

section

variable {E H : Type} [FastBox E] [FastBox H]

def logvol (M : H →L[ℝ] H) := Real.log M.det

-- Nonvanishing derivative of limiting rate.
def Varies (G : ℕ → ℝ → H →L[ℝ] H) (j : ℝ) : Prop :=
  (∀ᶠ z in atTop ×ˢ 𝓝 j, (G z.1 z.2).det ≠ 0) ∧
  ∃ f : ℝ → ℝ, deriv f j ≠ 0 ∧
    CConv 1 atTop j (fun n i => logvol (G n i) / n) f

theorem logvol_comp {M N : H →L[ℝ] H} (hm : M.det ≠ 0) (hn : N.det ≠ 0) :
    (M.comp N).det ≠ 0 ∧ logvol (M.comp N) = logvol M + logvol N := by
  unfold logvol
  rw [show (M.comp N).det = _ from LinearMap.det_comp M.toLinearMap N.toLinearMap]
  exact ⟨mul_ne_zero hm hn, Real.log_mul hm hn⟩

theorem logvol_cd {M : H →L[ℝ] H} (hm : M.det ≠ 0) :
    ContDiffAt ℝ 1 logvol M :=
  smooth_det.contDiffAt.log hm

theorem slow {M : ℕ → ℝ → H →L[ℝ] H} {m : ℝ → H →L[ℝ] H}
    (hc : CConv 1 atTop j M m)
    (hz : m j = .id ℝ H) :
    (∀ᶠ z in atTop ×ˢ 𝓝 j, (M z.1 z.2).det ≠ 0) ∧
    CConv 1 atTop j (fun n i => logvol (M n i) / n) (fun _ => 0) := by
  have nz : (m j).det ≠ 0 := by
    rw [hz, show (ContinuousLinearMap.id ℝ H).det = 1 from LinearMap.det_id]
    exact one_ne_zero
  constructor
  · exact ((smooth_det (n := 1)).continuous.continuousAt.tendsto.comp hc.tendsto).eventually
      (eventually_ne_nhds nz)
  · simp only [div_eq_mul_inv]
    cd [hc, logvol_cd nz, tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)]
    · decide
    · exact funext fun _ => mul_zero _

theorem slow_both {M N G : ℕ → ℝ → H →L[ℝ] H} {m n : ℝ → H →L[ℝ] H}
    (hc : CConv 1 atTop j M m) (hc' : CConv 1 atTop j N n)
    (hm : m j = .id ℝ H) (hn : n j = .id ℝ H)
    (hv : Varies G j) :
    Varies (fun k i => (M k i).comp ((G k i).comp (N k i))) j := by
  obtain ⟨nz, f, hf, cv⟩ := hv
  obtain ⟨ml, mc⟩ := slow hc hm
  obtain ⟨nl, nc⟩ := slow hc' hn
  refine ⟨?_, f, hf, (mc.add (cv.add nc)).congr ?_ ?_⟩
  · filter_upwards [ml, nl, nz] with z a b c using
      (logvol_comp a (logvol_comp c b).1).1
  · filter_upwards [ml, nl, nz] with z a b c
    rw [(logvol_comp a (logvol_comp c b).1).2, (logvol_comp c b).2, add_div, add_div]
  · simp

theorem read_varies
    {V : ℕ → ℝ → E} {G : ℕ → ℝ → H →L[ℝ] H}
    (hv : ∀ᶠ n in atTop, DifferentiableAt ℝ (V n) j)
    {minor : E → H →L[ℝ] H} (hc : ContDiff ℝ 1 minor)
    (he : ∀ᶠ n in atTop, ∀ᶠ i in 𝓝 j, minor (V n i) = G n i)
    (hr : Varies G j) :
    ∀ᶠ n in atTop, deriv (V n) j ≠ 0 := by
  obtain ⟨nz, f, hf, cv⟩ := hr
  have t := (cv.deriv (k' := 0) (by decide)).tendsto_center
  filter_upwards [hv, he, nz.curry, t.eventually (eventually_ne_nhds hf)]
    with n hd eq nz' var
  intro h
  let F x := logvol (minor x) / n
  have d : DifferentiableAt ℝ F (V n j) := by
    have ne : (minor (V n j)).det ≠ 0 := eq.self_of_nhds ▸ nz'.self_of_nhds
    unfold F; cd [hc, logvol_cd ne]
  apply var
  have eq' : (fun i => logvol (G n i) / n) =ᶠ[𝓝 j] fun i => F (V n i) := by
    filter_upwards [eq] with i ei; rw [← ei]
  rw [eq'.deriv_eq]; fd [hd, d]
  change fderiv ℝ F _ (deriv (V n) j) = 0
  rw [h, map_zero]

/-- If an output factors through a square transmission with changing
volume rate, it varies too, provided the flanking factors converge in C¹
and remain full-rank. -/
theorem read_factor
    {V : ℕ → ℝ → E →L[ℝ] E} {G : ℕ → ℝ → H →L[ℝ] H}
    {L : ℕ → ℝ → H →L[ℝ] E} {l : ℝ → H →L[ℝ] E}
    {R : ℕ → ℝ → E →L[ℝ] H} {r : ℝ → E →L[ℝ] H}
    (hv : ∀ᶠ n in atTop, DifferentiableAt ℝ (V n) j)
    (hr : Varies G j)
    (hc : CConv 1 atTop j L l) (hc' : CConv 1 atTop j R r)
    (hi : Function.Injective (l j)) (hs : Function.Surjective (r j))
    (he : ∀ᶠ n in atTop, ∀ᶠ i in 𝓝 j,
      V n i = (L n i).comp ((G n i).comp (R n i))) :
    ∀ᶠ n in atTop, deriv (V n) j ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : E →L[ℝ] H, a.comp (l j) = .id ℝ H := by
    obtain ⟨a, ha⟩ := (l j).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hi)
    exact ⟨a.toContinuousLinearMap, ContinuousLinearMap.ext fun u => DFunLike.congr_fun ha u⟩
  obtain ⟨b, hb⟩ := (r j).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let minor (v : E →L[ℝ] E) := a.comp (v.comp b)
  have hm : ContDiff ℝ 1 minor :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hl : CConv 1 atTop j (fun n i => a.comp (L n i)) (fun i => a.comp (l i)) := by
    cd [hc]
  have hk : CConv 1 atTop j (fun n i => (R n i).comp b) (fun i => (r i).comp b) := by
    cd [hc']
  refine read_varies hv hm ?_ (slow_both hl hk ha hb hr)
  filter_upwards [he] with n hn
  filter_upwards [hn] with i hz
  rw [hz]; rfl

end

variable {Q : Density.Probe d} {A B : Face d} {Y : ℕ → Cell d → PC d} {X : Cell d → PC d}

/-! ### Factors -/

-- Exit boundary value (unstable coordinate).
def tail (B : Face d) (X : Cell d → PC d) (z : Cell d) : Half d :=
  B.free (outgoing (z, X z))

-- Right factor: its response to the receiving wide input.
def right (B : Face d) (X : Cell d → PC d) (i : ℝ) : Rn d →L[ℝ] Half d :=
  fderiv ℝ (fun y => tail B X (i, 0, y)) 0

theorem right_full (h : Solutions Q A B j Y X) :
    CConv 1 atTop j (fun n => right B (Y n)) (right B X) ∧
    Function.Surjective (right B X j) := by
  refine ⟨?_, fun u => ?_⟩
  · have ht : CConv 2 atTop (j, 0) (fun n => tail B (Y n)) (tail B X) :=
      h.c_boundary.snd.snd
    unfold right
    cd [ht]; rfl
  -- Slide the receiving hit in direction `u` using wide and narrow
  -- variations. By regularity this narrow variation is exactly
  -- the response of the limiting narrow solution.
  obtain ⟨⟨v, w⟩, he, hu⟩ := h.right.slide u
  have eq : (fun z => error B Q.unstable (outgoing (z, X z))) =ᶠ[𝓝 (j, 0)] fun _ => 0 :=
    h.limit.mono fun _ hz => (Prod.mk.inj hz).2
  unfold outgoing at eq
  have dh := AutoDiff.diffEq ℝ eq (0, 0, v)
  fd [h.right.smooth, h.conv.contDiffAt] at dh
  have dx : (fderiv ℝ X (j, 0) (0, 0, v)).2 = w := by
    apply h.right.regular.injective
    fd [h.right.smooth]
    vector [dh, he]
  refine ⟨v, ?_⟩
  unfold right tail outgoing
  fd [h.right.free, h.conv.contDiffAt]
  rw [dx]
  exact hu
  all_goals rfl

-- Middle factor: probe transmission.
def middle (Q : Density.Probe d) (A B : Face d) (Y : ℕ → Cell d → PC d) (n : ℕ) (i : ℝ) :=
  Q.across n (boundary A B (Y n) (i, 0))

theorem middle_varies (h : Solutions Q A B j Y X) :
    Varies (middle Q A B Y) j := by
  have c : CConv 1 atTop j (fun n i => boundary A B (Y n) (i, 0))
      (fun i => boundary A B X (i, 0)) := by cd [h.c_boundary]
  obtain ⟨nz, f, hf, cv⟩ := h.rate
  refine ⟨?_, f, hf.ne, c.post cv⟩
  filter_upwards [c.tendsto.eventually nz] with z hz using (hz _).ne'

-- Sending residual as a function of (spin, exit boundary, sending narrow),
-- always taking sending wide zero.
def front (Q : Density.Probe d) (A : Face d) (n : ℕ) (p : ℝ × Half d × Rn d) :=
  let z := (p.1, (0 : Rn d), p.2.2)
  miss (A.hit z) (Q.ends n (p.1, A.free z, p.2.1)).2

def site (B : Face d) (X : Cell d → PC d) (i : ℝ) :=
  (i, tail B X (i, 0), (X (i, 0)).1)

def jac (Q : Density.Probe d) (A B : Face d) (n : ℕ) (X : Cell d → PC d) (i : ℝ) :=
  fderiv ℝ (fun x => front Q A n (i, tail B X (i, 0), x)) (X (i, 0)).1

-- Left factor: response to sending mismatch via this Jacobian, weighted.
def left (r : ℝ) (J : Rn d →L[ℝ] Target d) : Half d →L[ℝ] Rn d :=
  r • J.inverse.comp (.inr ℝ _ _)

theorem front_conv (h : Solutions Q A B j Y X) :
    CConv 2 atTop (site B X j) (front Q A)
      (fun p => error A Q.stable (p.1, 0, p.2.2)) := by
  unfold front miss
  cd [h.left.hit, h.left.free, h.probe] <;> first | rfl | decide

theorem tail_conv (h : Solutions Q A B j Y X) :
    CConv 2 atTop (j, 0) (fun n => tail B (Y n)) (tail B X) :=
  h.c_boundary.snd.snd

theorem jac_conv (h : Solutions Q A B j Y X) :
    ∃ J, CConv 1 atTop j (fun n => jac Q A B n (Y n)) J ∧ (J j).IsInvertible := by
  refine ⟨fun i => fderiv ℝ (fun x => error A Q.stable (i, 0, x)) (X (i, 0)).1,
    ?_, h.left.regular⟩
  unfold jac
  cd [front_conv h, tail_conv h, h.conv]
  rfl

theorem left_full {a : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a j) (hp : a j ≠ 0)
    (h : Solutions Q A B j Y X) :
    ∃ l, CConv 1 atTop j (fun n i => left (a i) (jac Q A B n (Y n) i)) l ∧
      Function.Injective (l j) := by
  obtain ⟨J, hc, hi⟩ := jac_conv h
  refine ⟨fun i => left (a i) (J i), ?_, fun x y he => ?_⟩
  · unfold left
    cd [ha, hc, hi.contDiffAt_map_inverse (n := 1)] <;> decide
  · have eq : (J j).inverse (0, x) = (J j).inverse (0, y) :=
      smul_right_injective _ hp he
    exact (Prod.mk.inj (hi.inverse.injective eq)).2

/-! ### Transmission identity -/

theorem transmit {F : ℝ × Half d × Rn d → Target d}
    {t : Rn d → Half d} {x : Rn d → Rn d} {G : Half d →L[ℝ] Half d}
    (r : ℝ)
    (hc : DifferentiableAt ℝ F (j, t 0, x 0))
    (ht : DifferentiableAt ℝ t 0) (hx : DifferentiableAt ℝ x 0)
    (he : ∀ᶠ y in 𝓝 0, F (j, t y, x y) = 0)
    (hg : ∀ v, fderiv ℝ (fun u => F (j, u, x 0)) (t 0) v = (0, -(G v))) :
    let J := fderiv ℝ (fun z => F (j, t 0, z)) (x 0)
    J.IsInvertible → fderiv ℝ (fun y => r • x y) 0 =
      (left r J).comp (G.comp (fderiv ℝ t 0)) := by
  intro J hi
  refine ContinuousLinearMap.ext fun v => ?_
  have dh := AutoDiff.diffEq ℝ he v
  fd [hc, ht, hx] at dh
  specialize hg (fderiv ℝ t 0 v)
  fd lhs [hc] at hg
  fd lhs [hx]
  refine (congrArg (r • ·) (hi.inverse_apply_eq.mpr ?_)).symm
  change (0, G (fderiv ℝ t 0 v)) = _
  unfold J
  fd rhs [hc]
  vector [dh, hg]

theorem across {n : ℕ} {t : Half d} {x : Rn d}
    (hp : ContDiffAt ℝ 2 (Q.ends n) (j, A.free (j, 0, x), t)) (v : Half d) :
    fderiv ℝ (fun u => front Q A n (j, u, x)) t v =
      (0, -(Q.across n (j, A.free (j, 0, x), t) v)) := by
  unfold front miss Density.Probe.across
  fd [hp]

def weighted (a : ℝ → ℝ) (X : Cell d → PC d) :=
  response fun z => a z.1 • (X z).1

theorem factors (a : ℝ → ℝ) (h : Solutions Q A B j Y X) :
    ∀ᶠ n in atTop, ∀ᶠ i in 𝓝 j, weighted a (Y n) i =
      (left (a i) (jac Q A B n (Y n) i)).comp
        ((middle Q A B Y n i).comp (right B (Y n) i)) := by
  have c : Tendsto (fun i => (i, (0 : PC d))) (𝓝 j) (𝓝 (j, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨J, hc, hi⟩ := jac_conv h
  have ij : ∀ᶠ z in atTop ×ˢ 𝓝 j, (jac Q A B z.1 (Y z.1) z.2).IsInvertible :=
    hc.tendsto.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have hs : CConv 2 atTop j (fun n => site B (Y n)) (site B X) := by
    unfold site; cd [tail_conv h, h.conv]
  have cf := (tendsto_fst.prodMk hs.tendsto).eventually (front_conv h).eventually_contDiffAt
  have cp := (tendsto_fst.prodMk h.c_boundary.tendsto).eventually h.probe.eventually_contDiffAt
  filter_upwards [h.solves.curry, h.conv.eventually_contDiffAt.curry,
    (tail_conv h).eventually_contDiffAt.curry, ij.curry, cf.curry, cp.curry]
    with n he hx ht hm hf hp
  filter_upwards [c.eventually he.eventually_nhds, c.eventually hx, c.eventually ht, hm, hf,
    c.eventually hp] with i he' hx' ht' hm' hf' hp'
  refine transmit (j := i) (F := front Q A n)
    (t := fun y => tail B (Y n) (i, 0, y)) (x := fun y => (Y n (i, 0, y)).1)
    (a i) (hf'.differentiableAt (by decide)) (by cd [ht']; rfl) (by cd [hx']; rfl) ?_
    (across hp') hm'
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually he'] with y hy
  exact (Prod.mk.inj hy).1

theorem changing {a : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a j) (hp : a j ≠ 0)
    (h : Solutions Q A B j Y X) :
    ∀ᶠ n in atTop, deriv (weighted a (Y n)) j ≠ 0 := by
  obtain ⟨l, hc, hi⟩ := left_full ha hp h
  obtain ⟨hc', hs⟩ := right_full h
  refine read_factor ?_ (middle_varies h) hc hc' hi hs (factors a h)
  filter_upwards [h.conv.eventually_contDiffAt.curry] with n hn
  unfold weighted response
  cd [ha, hn.self_of_nhds]
  rfl

/-- The spin test. -/
public theorem detects {P : Plant d} {k : ℕ} {T : Setup}
    (h₀ : BaseOK P k) (ht : T.Good) (he : T.h = -1/2) (hm : T.m.total = 1)
    (hp : P.p = Param.ofMass j T.m)
    (hits : Match.Hits P T.main T.r) (hq : Q.Good T j) :
    SpinRank P k := by
  have s : Scene P k T j := ⟨h₀, ht, he, hm, hp.symm⟩
  refine via_dwell s hits hq fun A B Y X h => ?_
  have ordinary := changing contDiffAt_const one_ne_zero h
  simp only [weighted, one_smul] at ordinary
  exact ordinary.and (changing s.weight.1 s.weight.2.ne' h)

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Spin
