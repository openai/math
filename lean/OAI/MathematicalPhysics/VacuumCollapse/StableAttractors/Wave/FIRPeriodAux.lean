module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.SeamJets
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Classical period principle on a cylinder

Implementation for `Period`, `Retarded`, following [V, E2].

* Apply quasi-compactness to stability (`Stage.transfer`).
* Classical observed Dies test for stability. Test arbitrary unstable
  eigenvectors against chains from fast-decaying Fourier data. Point
  evaluations through the period are continuous linear maps on data
  of sufficiently high order (`See`). They see chains and eigenmodes
  alike; apply `QuasiCompact.isStable_of_obs`.
* Noncharacteristic seam recursion and delayed channels.
* Forced solution on a chain (`Ready.chain`). Use a retarded series
  for seam states; then classical high-regularity Cauchy. Cylinder
  gluing. Apply in the periodic case.
* Uniqueness and past-zero variants.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Torus
open scoped Topology
open FIR

variable {ι : Type} [Fintype ι] {bc : Boundary} {D : Set (X 3)}
  {t u r s : ℝ} {b c : LinearBlock ι} {k m : ℕ} {h j : X 4 → ι → ℝ}

/-! ## Levels and transfer -/

namespace LinearBlock

/-- A legitimate return level. -/
structure Stage (b : LinearBlock ι) (k : ℕ) (bc : Boundary) (D : Set (X 3)) (t u s : ℝ) :
    Prop extends b.CylValid k bc D t u where
  high : 200 ≤ k
  lower : 1 ≤ s
  upper : s + 10 ≤ k

namespace CylValid
variable (v : b.CylValid k bc D t u) (hk : 200 ≤ k)
include v hk

lemma one : Stage b k bc D t u 1 :=
  ⟨v, hk, le_rfl, by exact_mod_cast show 1 + 10 ≤ k by omega⟩

lemma ten : Stage b k bc D t u 10 :=
  ⟨v, hk, by norm_num, by exact_mod_cast show 10 + 10 ≤ k by omega⟩

variable (mk : m + 30 ≤ k)
include mk

lemma high_stage : Stage b k bc D t u (m + 10 : ℕ) :=
  ⟨v, hk, by exact_mod_cast show 1 ≤ m + 10 by omega,
    by exact_mod_cast show m + 10 + 10 ≤ k by omega⟩

end CylValid

lemma Stable.limit (hs : b.Stable s bc D t u) (x : (Y ι).Space s) :
    Tendsto (fun n : ℕ => (b.mono s bc D t u ^ n) x) atTop (𝓝 0) :=
  ((show Continuous (fun A : SeamOp ι s => A x) by fun_prop).tendsto _).comp (IsStable.tendsto hs)

namespace Stage
variable (d : Stage b k bc D t u s)
include d

lemma lift : ∃ c, Lift k bc D t u b c := d.toCylValid.lift d.high

lemma dom (l : Lift k bc D t u b c) : c.DomValid s bc D t u := l.dom d.lower d.upper

lemma left : t ∈ Icc t u := left_mem_Icc.mpr d.lt.le
lemma right : u ∈ Icc t u := right_mem_Icc.mpr d.lt.le

section
variable [DecidableEq ι] (hd : b.CylDecay 100 D t u s)
include hd

lemma quasi_at {a : ℋ (LinearBlock ι)} (ha : Ev (a.CylValid k bc D t u))
    (hc : BlockCv k (cyl D t u) a b) :
    QuasiCompactAt (fun i => (@a i).mono s bc D t u) curU (b.mono s bc D t u) 1 := by
  obtain ⟨_, _, e, l, h⟩ := d.toCylValid.lift_cv d.high ha hc
  obtain ⟨_, g, _⟩ := l.decay hd
  have dom := e.mono fun l => l.dom d.lower d.upper
  have r := robust_of_block (dom.mono fun x => x.toTorValid) (d.dom l).toTorValid d.lt
    d.high d.upper h (g.ready.mono (subset_univ _)) g.agree
  rw [(d.dom l).mono_of_match l.agree]
  exact quasi_congr (g.quasi (d.dom l) dom r)
    ((dom.and e).mono fun p => (p.1.mono_of_match p.2.agree).symm)

lemma quasi : QuasiCompact (b.mono s bc D t u) 1 :=
  (d.quasi_at hd (.of_forall fun _ => d.toCylValid) d.toValid.cv).base

/-- Stability at level `r` ⇒ stability at `s`, provided the latter return is
quasi-compact (here from decay). For `r ≤ s`, exclude unstable eigenvectors by
mapping them down. For `s ≤ r`, get dense decay by restriction to higher data. -/
lemma transfer (e : Stage b k bc D t u r) (hs : b.Stable r bc D t u) :
    b.Stable s bc D t u := by
  obtain ⟨_, l⟩ := d.lift
  rcases le_total r s with h | h
  · refine (d.quasi hd).isStable_of_no_eigen fun z hz x hx => (Y ι).incl_injective h ?_
    rw [map_zero]
    apply IsStable.no_eigen hs hz
    rw [← l.incl (d.dom l) (e.dom l), hx, map_smul]
  · refine (d.quasi hd).isStable_of_dense ((dense_incl h).mono ?_)
    rintro _ ⟨x, rfl⟩
    have lim := (((Y ι).incl h).continuous.tendsto _).comp (hs.limit x)
    rw [map_zero] at lim
    refine lim.congr fun n => ?_
    simp only [Function.comp_apply, FunLike.coe_pow_eq_iterate]
    exact Function.Semiconj.iterate_right (l.incl (e.dom l) (d.dom l) h) n x

end

lemma real : Function.Commute ((Y ι).reality s).conj (b.mono s bc D t u) := by
  obtain ⟨_, l⟩ := d.lift
  rw [(d.dom l).mono_of_match l.agree]
  exact (d.dom l).comp_bar

lemma unique (hh : ClassicalSol b.resid 2 bc D t u h)
    (he : cylTrace bc D h t = 0) : EqOn h 0 (cyl D t u) :=
  d.lift.choose_spec.trace_zero_unique hh he

end Stage

/-- A wave from datum x. The actual initial trace is its projection. -/
structure Play (b : LinearBlock ι) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (x : (Y ι).Space s) (h : X 4 → ι → ℝ) : Prop
    extends ClassicalSol b.resid 2 bc D t u h where
  start : cylTrace bc D h t = bc.cut D x.val

variable {x : (Y ι).Space s}

lemma Play.finish (hh : Play b bc D t u x h) (d : Stage b k bc D t u s) :
    cylTrace bc D h u = (b.mono s bc D t u x).val := by
  obtain ⟨_, l⟩ := d.lift
  exact l.trace_mono (d.dom l) hh.toClassicalSol x hh.start

/-- Trace recurrence criterion. -/
lemma stitch (hd : CylDomain D) (lt : t < u)
    (hh : CylReg 2 bc D t u h) (hj : CylReg 2 bc D t u j) {x : State ι}
    (he : cylTrace bc D h u = x) (he' : cylTrace bc D j t = bc.cut D x) :
    ∀ y ∈ D, h (X.cons u y) = j (X.cons t y) ∧ pd 0 h (X.cons u y) = pd 0 j (X.cons t y) := by
  subst x
  have r := right_mem_Icc.mpr lt.le
  rw [hh.cut hd lt r] at he'
  have e := (hh.eq_trace hd lt r hj lt (left_mem_Icc.mpr lt.le)).mp he'.symm
  exact fun _ hy => ⟨e.1 hy, e.2 hy⟩

namespace Stage

variable (d : Stage b k bc D t u s)
include d

/-- A chain is governed by powers of the return on any initial datum projecting
to its starting state. -/
lemma chain {m' : ℕ∞} (hm : 2 ≤ m') {f : ℕ → X 4 → ι → ℝ}
    (hf : ClassicalChain b.resid m' bc D t u f)
    (he : cylTrace bc D (f 0) t = bc.cut D x.val) (i : ℕ) :
    Play b bc D t u ((b.mono s bc D t u ^ i) x) (f i) := by
  have hc i := (hf.sol i).lower hm
  induction i with
  | zero => rw [pow_zero]; exact ⟨hc _, he⟩
  | succ i ih =>
    refine ⟨hc _, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, ← ih.finish d, (hc _).cylReg.cut d.domain d.lt d.right]
    symm
    exact ((hc i).cylReg.eq_trace d.domain d.lt d.right (hc _).cylReg d.lt d.left).mpr
      ⟨fun _ => hf.seam i _, fun _ => hf.seam_vel i _⟩

lemma fast (hs : 10 ≤ s) (hx : ((Y ι).reality s).conj x = x) : ∃ h, Play b bc D t u x h := by
  have high := d.high
  obtain ⟨_, _, sol⟩ := d.toCylValid.solver high (n := 10) (by decide) (by omega)
  obtain ⟨_, hh, _, he⟩ := sol.hom ⟨_, x.2.lower (by exact_mod_cast hs)⟩
    (HScale.Space.ext (congrArg (·.val) hx))
  exact ⟨_, hh.lower (by decide), he⟩

end Stage

/-- Realize those powers as an actual classical chain, controlling size per block. -/
lemma Stage.play_chain {n : ℕ} (d : Stage b k bc D t u n)
    {x : (Y ι).Space n} (hx : ((Y ι).reality n).conj x = x) (hn : 6 ≤ n)
    {m' : ℕ∞} (hm : m' ≤ (n - 3 : ℕ)) :
    ∃ f, ClassicalChain b.resid m' bc D t u f ∧ cylTrace bc D (f 0) t = bc.cut D x.val ∧
      ∃ C, ∀ i, JetsBd m' (f i) (cyl D t u) (C * ‖(b.mono n bc D t u ^ i) x‖) := by
  obtain ⟨_, _, sol⟩ := d.toCylValid.solver d.high hn (by exact_mod_cast d.upper)
  let y (i : ℕ) := (b.mono n bc D t u ^ i) x
  have z : y (0 : ℕ) = x := by simp [y]
  have step i : y (i + 1) = b.mono n bc D t u (y i) := by unfold y; rw [pow_succ']; rfl
  have hy i : ((Y ι).reality n).conj (y i) = y i := by
    simp only [y, FunLike.coe_pow_eq_iterate, d.real.iterate_right i _, hx]
  choose f hf j e using fun i => sol.hom _ (hy i)
  have p i : Play b bc D t u (y i) (f i) :=
    ⟨(hf i).lower (by exact_mod_cast show 2 ≤ n - 3 by omega), e i⟩
  have st i := stitch d.domain d.lt (p i).cylReg (p (i + 1)).cylReg
    (by rw [(p i).finish d, step]) (e _)
  exact ⟨_, ⟨fun i => (hf i).lower hm, fun i _ h => (st i _ h).1,
    fun i _ h => (st i _ h).2⟩, (e 0).trans (by rw [z]), _, fun i => (j i).lower hm⟩

/-! ## Observations and the stable return test -/

lemma evaluator (hs : 10 ≤ s) (k : Option (Fin 4)) (i : ι) (z : X 3) :
    ∃ A : (Y ι).Space s →L[ℂ] ℂ, ∀ x, A x = syn (x.val.jet k i) z := by
  obtain ⟨C, _, g⟩ := cBd_syn_of_bd 3 0 (s := s - 1) (by push_cast; linarith)
  have op := Y.op_jet s k i
  have sm (x : (Y ι).Space s) := (op.has x.2).tor_summable (by push_cast; linarith)
  let L : (Y ι).Space s →ₗ[ℂ] ℂ :=
    { toFun := fun x => syn (x.val.jet k i) z
      map_add' := fun x y => by
        rw [show (x + y).val = x.val + y.val from rfl, op.add x.2 y.2, syn_add (sm x) (sm y)]
        rfl
      map_smul' := fun c x => by
        rw [show (c • x).val = c • x.val from rfl, op.smul c x.2, syn_smul]; rfl }
  refine ⟨L.mkContinuous C fun x => ?_, fun _ => rfl⟩
  exact (g (by simpa using op.bd x.bd)).bound [] le_rfl z

def look : Bool → (X 4 → ι → ℝ) → X 4 → ι → ℝ
  | false => id
  | true => pd 0

/-- Observation maps for position and velocity, tested on real data. -/
structure See (b : LinearBlock ι) (bc : Boundary) (D : Set (X 3)) (t u s : ℝ) where
  eval : Bool → X 4 → ι → (Y ι).Space s →L[ℂ] ℂ
  val : ∀ {x h}, Play b bc D t u x h → ∀ w z, z ∈ cyl D t u → ∀ i,
    eval w z i x = look w h z i

lemma Stage.see (d : Stage b k bc D t u s) (hs : 10 ≤ s) : Nonempty (See b bc D t u s) := by
  obtain ⟨c, l⟩ := d.lift
  choose A e using evaluator (ι := ι) hs
  let R r := clm (Y ι) s (c.returnRaw bc D t u r)
  refine ⟨⟨fun w z i => A (if w then some 0 else none) i z.tail ∘L R (z 0), ?_⟩⟩
  intro x h hh w z hz i
  have tr : cylTrace bc D h (z 0) = (R (z 0) x).val :=
    (l.trace_sol hh.toClassicalSol hh.start hz.1).trans
      (BOp.val ((d.dom l).return_bd hz.1) x).symm
  have cut := hh.cylReg.cut d.domain d.lt hz.1
  rw [tr] at cut
  have p := hh.cylReg.point d.domain d.lt hz.1 ((R _ x).2.lower (by linarith))
    (fun _ => cut) (tr.trans cut.symm) hz.2
  simp only [slice, X.cons_tail] at p
  rw [ContinuousLinearMap.comp_apply, e]
  cases w
  · exact congrArg (fun q => q.1 i) p
  · exact congrArg (fun q => q.2 i) p

lemma Stage.decays (d : Stage b k bc D t u 10) (hs : b.Stable 10 bc D t u) :
    Dies b.resid 30 bc D t u := by
  obtain ⟨o⟩ := d.see le_rfl
  intro f hf z hz
  have hh := (hf.sol 0).cylReg
  have hx := hh.high (n := 30) (by decide) d.domain d.lt d.left
  let x : (Y ι).Space 10 := ⟨_, hx.lower (by norm_num)⟩
  have p := d.chain (x := x) (by decide) hf
    ((hh.lower (by decide)).cut d.domain d.lt d.left).symm
  refine tendsto_pi_nhds.mpr fun i => ?_
  have lim := ((Complex.continuous_re.comp (o.eval false z i).continuous).tendsto _).comp
    (hs.limit x)
  simp only [Function.comp_apply, map_zero, Complex.zero_re] at lim
  refine lim.congr fun n => ?_
  simp only [Function.comp_apply, o.val (p n) false _ hz, Complex.ofReal_re]
  rfl

lemma trace_match (hd : CylDomain D) (lt : t < u) (hr : r ∈ Icc t u)
    (hh : CylReg 2 bc D t u h) (hj : CylReg 2 bc D t u j)
    (he : EqOn h j (cyl D t u)) :
    cylTrace bc D h r = cylTrace bc D j r :=
  (hh.eq_trace hd lt hr hj lt hr).mpr
    ⟨fun _ hz => he (cyl_cons hr hz), fun _ hz =>
      hd.pds_cyl lt hh.smooth hj.smooth he (w := [0]) (by decide) (cyl_cons hr hz)⟩

lemma trace_vanish (hd : CylDomain D) (lt : t < u) (hh : CylReg 2 bc D t u h)
    (he : EqOn h 0 (cyl D t u)) (hr : r ∈ Icc t u) : cylTrace bc D h r = 0 :=
  (trace_match hd lt hr hh .zero he).trans (trace_zero hd lt hr)

namespace See

variable (d : Stage b k bc D t u s) (o : See b bc D t u s)
include d

/-- The observers agree across the seam (first on real data by realization, then
by complexification). -/
lemma next (hs : 10 ≤ s) (w) {y} (hy : y ∈ D) (i) (x : (Y ι).Space s) :
    o.eval w (X.cons u y) i x = o.eval w (X.cons t y) i (b.mono s bc D t u x) := by
  have real {x} (hx : ((Y ι).reality s).conj x = x) :
      o.eval w (X.cons u y) i x = o.eval w (X.cons t y) i (b.mono s bc D t u x) := by
    obtain ⟨_, hh⟩ := d.fast hs hx
    obtain ⟨_, hj⟩ := d.fast (x := b.mono s bc D t u x) hs (by rw [d.real, hx])
    rw [o.val hh _ _ (cyl_cons d.right hy), o.val hj _ _ (cyl_cons d.left hy)]
    have e := stitch d.domain d.lt hh.cylReg hj.cylReg (hh.finish d) hj.start y hy
    cases w
    · exact congrArg (fun a => (a i : ℂ)) e.1
    · exact congrArg (fun a => (a i : ℂ)) e.2
  let R := (Y ι).reality s
  rw [← R.re_add_I_im x]
  simp only [map_add, map_smul, real (R.re x).2, real (R.im x).2]

/-- See an unstable eigenvector as a classical mode; if it vanishes in `W`,
the mode vanishes by detection, hence so does the vector (`z ≠ 0`). -/
lemma detect (hs : 10 ≤ s) {W : Set (X 4)} (hw : W ⊆ cyl D t u)
    (hdet : ∀ z h j, ClassicalMode b.resid 2 bc D t u z h j → 1 ≤ ‖z‖ →
      (∀ x ∈ W, h x = 0 ∧ j x = 0) → ∀ x ∈ cyl D t u, h x = 0 ∧ j x = 0)
    (z : ℂ) (hz : 1 ≤ ‖z‖) (hx : b.mono s bc D t u x = z • x)
    (ho : ∀ p ∈ W, ∀ i, o.eval false p i x = 0) : x = 0 := by
  let R := (Y ι).reality s
  obtain ⟨h, hh⟩ := d.fast hs (R.re x).2
  obtain ⟨j, hj⟩ := d.fast hs (R.im x).2
  have e w {p} (hp : p ∈ cyl D t u) i :
      o.eval w p i x = Complex.mk (look w h p i) (look w j p i) := by
    rw [← R.re_add_I_im x, map_add, map_smul, o.val hh _ _ hp, o.val hj _ _ hp]
    apply Complex.ext <;> simp
  have seam w : MultiplierSeam z D t u (look w h) (look w j) := by
    intro y hy
    have q i := o.next d hs w hy i x
    simp only [hx, map_smul, e w (cyl_cons d.left hy), e w (cyl_cons d.right hy)] at q
    refine ⟨funext fun i => by simpa using congrArg Complex.re (q i), funext fun i => ?_⟩
    rw [add_comm]
    simpa using congrArg Complex.im (q i)
  have dead := hdet z h j ⟨hh.toClassicalSol, hj.toClassicalSol, seam false, seam true⟩ hz
    (fun p hp => by
      have q i := (e false (hw hp) i).symm.trans (ho p hp i)
      exact ⟨funext fun i => congrArg Complex.re (q i), funext fun i => congrArg Complex.im (q i)⟩)
  have kill {y h} (hh : Play b bc D t u (s := s) y h) (he : EqOn h 0 (cyl D t u)) :
      b.mono s bc D t u y = 0 :=
    HScale.Space.ext ((hh.finish d).symm.trans (trace_vanish d.domain d.lt hh.cylReg he d.right))
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  refine (smul_eq_zero.mp ?_).resolve_left nz
  rw [← hx, ← R.re_add_I_im x, map_add, map_smul, kill hh (fun _ hp => (dead _ hp).1),
    kill hj (fun _ hp => (dead _ hp).2), smul_zero, add_zero]

end See

/-- Observation criterion (exported as `stable_of_observed`). -/
lemma Stage.observed [DecidableEq ι] (d : Stage b k bc D t u s)
    (hd : b.CylDecay 100 D t u s) (hs : 10 ≤ s)
    {W : Set (X 4)} (hw : W ⊆ cyl D t u)
    (hm : 2 ≤ m) (hm' : m + 30 ≤ k)
    (hdec : ∀ h, ClassicalChain b.resid m bc D t u h →
      ∀ x ∈ W, Tendsto (h · x) atTop (𝓝 0))
    (hdet : ∀ z h j, ClassicalMode b.resid 2 bc D t u z h j → 1 ≤ ‖z‖ →
      (∀ x ∈ W, h x = 0 ∧ j x = 0) → ∀ x ∈ cyl D t u, h x = 0 ∧ j x = 0) :
    b.Stable s bc D t u := by
  obtain ⟨o⟩ := d.see hs
  refine (d.quasi hd).isStable_of_obs (fun i : W × ι => o.eval false i.1 i.2) ?_
    (fun _ z hz he ho => o.detect d hs hw hdet z hz he fun p hp i => ho (⟨p, hp⟩, i))
  -- Dense test vectors: fast real data produce classical chains by
  -- working at a sufficiently high integer level. The observers see
  -- them at the original level regardless of level difference.
  let n := m + 10
  have g : Stage b k bc D t u n :=
    d.toCylValid.high_stage d.high hm'
  have decay {x : (Y ι).Space s} (hx : (Y ι).Fast x.val) (hr : (Y ι).bar x.val = x.val)
      (p : W) (i : ι) :
      Tendsto (fun j : ℕ => o.eval false p i ((b.mono s bc D t u ^ j) x)) atTop (𝓝 0) := by
    obtain ⟨_, f, e, _⟩ := g.play_chain (x := ⟨_, hx _⟩) (HScale.Space.ext hr) (by omega)
      (m' := m) (by exact_mod_cast show m ≤ n - 3 by omega)
    have c := d.chain (x := x) (by exact_mod_cast hm) f e
    have h := ((tendsto_pi_nhds.mp (hdec _ f p p.2)) i).ofReal
    rw [Pi.zero_apply, Complex.ofReal_zero] at h
    exact h.congr fun j => (o.val (c j) false p (hw p.2) i).symm
  let R := (Y ι).reality s
  let fast := {x : (Y ι).Space s | (Y ι).Fast x.val ∧ (Y ι).bar x.val = x.val}
  have dense (x : R.real) : x.val ∈ closure fast := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy, fy, ry⟩ := fast_approx x.val hε
    exact ⟨y, ⟨fy, ry x.2⟩, by rwa [dist_comm, dist_eq_norm]⟩
  intro x
  rw [← R.re_add_I_im x]
  refine map_mem_closure₂ (f := fun y z => y + Complex.I • z)
    (by unfold Function.uncurry; fun_prop) (dense (R.re x)) (dense (R.im x)) ?_
  rintro y hy z hz ⟨p, i⟩
  simpa only [map_add, map_smul, smul_zero, add_zero] using
    (decay hy.1 hy.2 p i).add ((decay hz.1 hz.2 p i).const_smul Complex.I)

end LinearBlock

/-! ## Cylinder seams

Matching of values and velocities implies matching of all jets through
the solution regularity by noncharacteristic jet recursion. If a channel
has nonzero sensor, delay makes its actuator flat at the initial seam;
hence by seam conditions also at the terminal seam. If it has zero
sensor, its contribution vanishes identically.
-/

namespace FIR
section

variable {E : Type}

abbrev dt (s : ℝ) : X 4 := X.cons s 0

def T (s : ℝ) (f : X 4 → E) (x : X 4) := f (x + dt s)

lemma dt_add (t u : ℝ) : dt (t + u) = dt t + dt u := by rw [← X.cons_add, zero_add]

lemma T_T (s r : ℝ) (f : X 4 → E) : T s (T r f) = T (s + r) f := by
  funext
  simp only [T, dt_add, add_assoc]

lemma T_zero (f : X 4 → E) : T 0 f = f := by funext; simp [T, dt]

lemma tail_dt (x : X 4) (s) : (x + dt s).tail = x.tail := by simp [dt]

lemma head_dt (x : X 4) (s) : (x + dt s) 0 = x 0 + s := by simp [dt]

lemma step (t u) (y : X 3) : X.cons t y + dt (u - t) = X.cons u y := by
  rw [← X.cons_add, add_zero, add_sub_cancel]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} {f g : X 4 → E} {y : X 3}

lemma pd_T (i) : pd i (T s f) = T s (pd i f) :=
  pd_comp_add_right ..

lemma pds_T (w) : pds w (T s f) = T s (pds w f) :=
  pds_comp_add_right ..

lemma step_jet (t u : ℝ) (f : X 4 → E) (w) :
    pds w (T (u - t) f) (X.cons t y) = pds w f (X.cons u y) := by rw [pds_T, T, step]

lemma cd_T {x} (h : CAt n f (x + dt s)) : CAt n (T s f) x :=
  h.comp (f := fun z => z + dt s) x (contDiffAt_id.add contDiffAt_const)

lemma step_cd : CAt n (T (u - t) f) (X.cons t y) ↔ CAt n f (X.cons u y) :=
  ⟨fun h => by
    have j := cd_T (x := X.cons u y) (s := t - u) (by rw [step]; exact h)
    rwa [T_T, show t - u + (u - t) = 0 by ring, T_zero] at j,
   fun h => cd_T (by rw [step]; exact h)⟩

/-- Jet agreement at corresponding points of the terminal and initial slices. -/
abbrev Link (n : ℕ∞) (t u : ℝ) (y : X 3) (f g : X 4 → E) :=
  JEq (X.cons t y) n (T (u - t) f) g

lemma self_link (lt : t < u) (hy : y ∈ D) (h : COn n f (cyl D t u)) (hj : JetsSeam n D t u f) :
    Link n t u y f f :=
  ⟨step_cd.mpr (h _ (cyl_cons (right_mem_Icc.mpr lt.le) hy)),
    h _ (cyl_cons (left_mem_Icc.mpr lt.le) hy), fun w hw =>
      (step_jet ..).trans (hj w hw y hy).symm⟩

lemma link_replace {a b : X 4 → E}
    (hd : CylDomain D) (lt : t < u) (hy : y ∈ D)
    (h : Link n t u y f g)
    (ha : CAt n a (X.cons u y)) (hb : CAt n b (X.cons t y))
    (e : EqOn a f (cyl D t u)) (e' : EqOn b g (cyl D t u)) :
    Link n t u y a b := by
  refine ⟨step_cd.mpr ha, hb, fun w hw => ?_⟩
  have mem {r} (hr : r ∈ Icc t u) := (hd.regular_cyl lt).ge (cyl_cons hr hy)
  have j := h.jets w hw
  rw [step_jet] at j
  rw [step_jet, pds_eq_boundary (mem (right_mem_Icc.mpr lt.le)) e.eventuallyEq_nhdsWithin w
      (ha.lower hw) ((step_cd.mp h.left).lower hw), j]
  exact (pds_eq_boundary (mem (left_mem_Icc.mpr lt.le)) e'.eventuallyEq_nhdsWithin w
    (hb.lower hw) (h.right.lower hw)).symm

end

lemma link_signal {f : LF ι} (v : f.Valid k (cyl D t u))
    (hd : CylDomain D) (lt : t < u) (mk : m ≤ k)
    {y} (hy : y ∈ D) (js : JetsSeam m D t u f.act) :
    Link m t u y (hear f h • f.act) (hear f j • f.act) := by
  by_cases he : ∀ x, f.sensor x = 0
  · have z h : hear f h = 0 := by simp [hear, he, dot_zero]
    simp only [z, zero_smul]
    exact JEq.refl contDiffAt_const
  obtain ⟨x, hx⟩ := not_forall.mp he
  have xs := subset_tsupport f.sensor hx
  have xi := v.sensorSupp xs
  rw [interior_cyl] at xi
  have h0 : Continuous (fun z : X 4 => z 0) := by fun_prop
  have near := h0.continuousWithinAt (s := cyl D t u) (x := X.cons t y)
    |>.tendsto.eventually (gt_mem_nhds (by simpa using xi.1.1))
  have l := self_link lt hy (v.actCD.lower (by exact_mod_cast mk)) js
  have r : Link m t u y (hear f h • f.act) (hear f h • f.act) :=
    l.post (p := fun x => hear f h • x) (contDiffAt_id.const_smul (hear f h))
  have c : CAt m (hear f j • f.act) (X.cons t y) := l.right.const_smul (hear f j)
  refine r.trans ⟨r.right, c, fun w hw =>
    pds_eq_boundary ((hd.regular_cyl lt).ge (cyl_cons (left_mem_Icc.mpr lt.le) hy))
      ?_ w (r.right.lower hw) (c.lower hw)⟩
  filter_upwards [self_mem_nhdsWithin, near] with z hz hz'
  have : f.act z = 0 := by_contradiction fun ne => (v.delay x xs z hz ne).not_gt hz'
  simp [this]

end FIR

namespace LinearBlock

abbrev Data (ι : Type) := Coeff ι × Jet ι ×
  (Fin 3 → Fin 4 → ι → ℝ) × (ι → ℝ) × (ι → ℝ)

def rhs (d : Data ι) : ι → ℝ :=
  let a := d.1
  let z := d.2.2.1
  (d.2.2.2.1 + d.2.2.2.2) +
  (Cauchy.principal (ι → ℝ) a.1 z + Cauchy.lower ℝ ι a.2 d.2.1)

lemma rhs_cd (x : Data ι) : CAt m rhs x := by
  unfold CAt rhs
  fun_prop

variable {p q : X 4 → ι → ℝ}

def forceData (b : LinearBlock ι) (h p : X 4 → ι → ℝ) (x : X 4) : Data ι :=
  (b.eqn x, (jet2 h x).1, fun i j => pds [i.succ, j] h x, p x, b.signal (fun f => hear f h) x)

lemma eq_rhs (e : EqOn (b.resid h) p (cyl D t u)) :
    EqOn (pds [0, 0] h) (rhs ∘ b.forceData h p) (cyl D t u) := by
  intro x hx
  have a := e hx
  rw [resid_eq, freeResid, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at a
  exact a

lemma link_pi {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    {a b : X 4 → I → E} {n : ℕ∞} {y}
    (l : ∀ i, Link n t u y (fun x => a x i) (fun x => b x i)) :
    Link n t u y a b :=
  JEq.pi l

namespace CylValid

variable (v : b.CylValid k bc D t u) (mk : m ≤ k) (js : b.Seam m D t u)
include v mk js

lemma signal_link {y} (hy : y ∈ D) :
    Link m t u y (b.signal fun f => hear f h) (b.signal fun f => hear f j) := by
  let F h x (i : b.Index) := hear (b.chan i) h • (b.chan i).act x
  have l : Link m t u y (F h) (F j) :=
    link_pi fun i => link_signal (v.channels _ (b.chan_mem i)) v.domain v.lt mk hy
      (js.act _ (b.chan_mem i))
  rw [funext (signal_apply _), funext (signal_apply _)]
  exact l.post (p := fun z => ∑ i, z i) (by unfold CAt; fun_prop)

/-- Join two consecutive solutions. The recurrence needed by `jEq_seam` asks for
the two-time-derivative jet in terms of known jets; solve the equation for it
with `rhs`, having obtained coefficient, field, forcing and feedback jet matches. -/
lemma join (hh : COn m h (cyl D t u)) (hj : COn m j (cyl D t u))
    (eh : EqOn (b.resid h) p (cyl D t u)) (ej : EqOn (b.resid j) q (cyl D t u))
    (seam : ∀ y ∈ D, h (X.cons u y) = j (X.cons t y) ∧
      pd 0 h (X.cons u y) = pd 0 j (X.cons t y))
    (l : ∀ y ∈ D, Link m t u y p q) :
    ∀ w : List (Fin 4), w.length ≤ m → ∀ y ∈ D,
      pds w h (X.cons u y) = pds w j (X.cons t y) := by
  suffices L : ∀ y ∈ D, Link m t u y h j from fun w hw y hy =>
    (step_jet ..).symm.trans ((L y hy).jets w (by exact_mod_cast hw))
  have e {y} (hy : y ∈ D) := hh _ (cyl_cons (right_mem_Icc.mpr v.lt.le) hy)
  have g {y} (hy : y ∈ D) := hj _ (cyl_cons (left_mem_Icc.mpr v.lt.le) hy)
  refine jEq_seam (regular_dom v.domain).ge (fun _ hy => step_cd.mpr (e hy)) (fun _ => g) ?_ ?_
  · intro y hy
    rw [pd_T, T, T, FIR.step t u]
    exact seam y hy
  intro n hn y hy L L1 L2
  have low : (n : ℕ∞) ≤ m := le_trans le_self_add hn
  rw [pds_T]
  have jet : Link n t u y (fun x => (jet2 h x).1) (fun x => (jet2 j x).1) := by
    refine link_pi ?_
    rintro (_|i)
    · exact L
    · simp only [jet2_some]; have si := L1 i; rw [pd_T] at si; exact si
  have z : Link n t u y (fun x (i : Fin 3) k => pds [i.succ, k] h x)
      (fun x (i : Fin 3) k => pds [i.succ, k] j x) :=
    link_pi fun i => link_pi fun k => by have si := L2 i k; rw [pds_T] at si; exact si
  have a := self_link v.lt hy (v.eqnCD.lower (by exact_mod_cast mk)) js.eqn
  have data : Link n t u y (b.forceData h p) (b.forceData j q) :=
    (a.lower low).prodMk (jet.prodMk (z.prodMk
      (((l y hy).prodMk (v.signal_link mk js hy)).lower low)))
  refine link_replace v.domain v.lt hy ?_ ((e hy).pds _ hn)
    ((g hy).pds _ hn) (eq_rhs eh) (eq_rhs ej)
  exact data.post (rhs_cd _)

end CylValid
end LinearBlock

/-! ## Recurrence for the forced chain

Solve on the whole line by a retarded series for the seam recurrence.
The same argument applies to

* uniformly bounded forcing with stable return (periodic or not),
* forcing with past cutoff, without stability,
* more generally, stable return and a nondecreasing weight.

Deterministic choices preserve periodicity for free.
-/

namespace FIR

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `D` dominant for the retarded recurrence, for datum sizes `B`. Unlike `Gain`,
allows unstable return `M` with past cutoff. -/
def Cost (M : E →L[ℂ] E) (B : ℤ → ℝ) (i : ℤ) (D : ℝ) :=
  ∀ n : ℕ, ∑ j ∈ Finset.range n, ‖M ^ j‖ * B (i - j - 1) ≤ D

def Gain (M : E →L[ℂ] E) (G : ℝ) :=
  ∀ n : ℕ, ∑ j ∈ Finset.range n, ‖M ^ j‖ ≤ G

variable {M : E →L[ℂ] E} {B : ℤ → ℝ} {G C : ℝ}

lemma Gain.cost (h : Gain M G) (i : ℤ) (hc : 0 ≤ C) (hb : ∀ j < i, B j ≤ C) :
    Cost M B i (G * C) := by
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_right (h n) hc)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb _ (by omega)) (norm_nonneg _)

lemma gain_rate {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : 0 < C) :
    ∃ G > 0, ∀ M : E →L[ℂ] E, (∀ n : ℕ, ‖M ^ n‖ ≤ C * q ^ n) → Gain M G := by
  refine ⟨max 1 (∑' i : ℕ, C * q ^ i), by positivity, fun M h n => ?_⟩
  have s := (summable_geometric_of_lt_one hq.le hq').mul_left C
  exact (Finset.sum_le_sum fun i _ => h i).trans
    ((s.sum_le_tsum _ fun _ _ => by positivity).trans (le_max_right ..))

lemma gain_stable (h : IsStable M) : ∃ G > 0, Gain M G := by
  obtain ⟨_, _, hq, hq', hc, he⟩ := h.exp_bound
  obtain ⟨_, hG, f⟩ := gain_rate (E := E) hq hq' hc
  exact ⟨_, hG, f M he⟩

lemma cost_past (M : E →L[ℂ] E) (hb : ∀ i, 0 ≤ B i) (k : ℤ) (hz : ∀ i < k, B i = 0) :
    ∃ D : ℤ → ℝ, (∀ i, Cost M B i (D i)) ∧ ∀ i ≤ k, D i = 0 := by
  let f (i : ℤ) (j : ℕ) := ‖M ^ (j : ℕ)‖ * B (i - j - 1)
  refine ⟨fun i => ∑' j, f i j, fun i n => ?_, fun i hi => ?_⟩
  · have s : Summable (f i) := summable_of_ne_finset_zero (s := Finset.range (i - k).toNat)
      (fun j hj => by unfold f; rw [hz _ (by simp at hj; omega), mul_zero])
    exact s.sum_le_tsum _ fun _ _ => mul_nonneg (norm_nonneg _) (hb _)
  · have e (j : ℕ) : f i j = 0 := by unfold f; rw [hz _ (by omega), mul_zero]
    simp [e]

/-- Solve by convolution; absolutely summable by the cost hypothesis. -/
lemma recurrence [CompleteSpace E] {e : ℤ → E} {D : ℤ → ℝ}
    (hc : 0 ≤ C) (hb : ∀ i, ‖e i‖ ≤ C * B i) (hd : ∀ i, Cost M B i (D i))
    (R : Reality E) (hm : Function.Commute R.conj M) (he : ∀ i, R.conj (e i) = e i) :
    ∃ x : ℤ → E, (∀ i, R.conj (x i) = x i) ∧ (∀ i, ‖x i‖ ≤ C * D i) ∧
      (∀ i, x (i + 1) = M (x i) + e i) ∧
      ∀ n, Function.Periodic e n → Function.Periodic x n := by
  let f (i : ℤ) (j : ℕ) := (M ^ j) (e (i - j - 1))
  have h i n : ∑ j ∈ Finset.range n, ‖f i j‖ ≤ C * D i := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hd i n) hc)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ((M ^ j).le_opNorm _).trans ?_
    rw [mul_left_comm C]
    gcongr
    apply hb
  have s i := summable_of_sum_range_le (fun _ => norm_nonneg _) (h i)
  refine ⟨fun i => ∑' j, f i j, fun i => ?_, fun i => ?_, fun i => ?_, fun n p i => ?_⟩
  · rw [R.conj.map_tsum (s i).of_norm]
    refine tsum_congr fun j => ?_
    simp only [f, FunLike.coe_pow_eq_iterate, hm.iterate_right j _, he]
  · exact (norm_tsum_le_tsum_norm (s i)).trans ((s i).tsum_le_of_sum_range_le (h i))
  · beta_reduce
    rw [(s (i + 1)).of_norm.tsum_eq_zero_add, M.map_tsum (s i).of_norm, add_comm]
    refine congrArg₂ (· + ·) (tsum_congr fun j => ?_) (by simp [f])
    dsimp only [f]
    rw [pow_succ', show i + 1 - (j + 1 : ℕ) = i - j by omega]
    rfl
  · refine tsum_congr fun j => ?_
    dsimp [f]
    rw [show i + n - j - 1 = i - j - 1 + n by omega, p]

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X 4 → E} {n : ℕ∞}

abbrev Tube (D : Set (X 3)) := {x : X 4 | x.tail ∈ D}

/-- Restrict a global field to block number `i`, expressed on the base block. -/
abbrev piece (t u : ℝ) (p : X 4 → E) (i : ℤ) := T (i * (u - t)) p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma piece_shift (t u : ℝ) (p : X 4 → E) (i : ℤ) :
    T (u - t) (piece t u p i) = piece t u p (i + 1) := by
  unfold piece
  rw [T_T]
  congr 1
  push_cast
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma piece_period {n : ℤ} (h : Function.Periodic p (dt (n * (u - t)))) :
    Function.Periodic (piece t u p) n := by
  intro i
  funext x
  unfold piece T
  rw [Int.cast_add, add_mul, dt_add, ← add_assoc, h]

lemma locate (lt : t < u) {x : X 4} (hx : x ∈ Tube D) :
    ∃ i : ℤ, ∃ z ∈ cyl D t u, t < z 0 ∧ x = z + dt (i * (u - t)) := by
  obtain ⟨i, hi⟩ := (existsUnique_sub_zsmul_mem_Ioc (sub_pos.mpr lt) (x 0) t).exists
  rw [zsmul_eq_mul, add_sub_cancel] at hi
  refine ⟨i, x - dt (i * (u - t)), ⟨?_, ?_⟩, ?_, (sub_add_cancel ..).symm⟩
  · simpa [dt] using Ioc_subset_Icc_self hi
  · simpa [dt] using hx
  · simpa [dt] using hi.1

lemma inTube {z : X 4} (hz : z ∈ Tube D) (s : ℝ) : z + dt s ∈ Tube D := by
  simpa [Tube, tail_dt]

structure Global (n : ℕ∞) (bc : Boundary) (D : Set (X 3)) (p : X 4 → E) : Prop where
  smooth : COn n p (Tube D)
  supp : bc = .supp → ∀ x : X 4, x.tail ∉ D → p x = 0

lemma piece_cd (hp : COn n p (Tube D)) (t u : ℝ) (i : ℤ) :
    COn n (piece t u p i) (cyl D t u) :=
  fun _ hz => cd_T (hp _ (inTube hz.2 _))

lemma Global.lower (hp : Global n bc D p) {m : ℕ∞} (le : m ≤ n) : Global m bc D p :=
  ⟨hp.smooth.lower le, hp.supp⟩

lemma Global.part (hp : Global n bc D p) (t u : ℝ) (i : ℤ) :
    CylReg n bc D t u (piece t u p i) :=
  ⟨piece_cd hp.smooth t u i, fun e _ hz => hp.supp e _ (by rw [tail_dt]; exact hz.2)⟩

lemma piece_link (hp : COn n p (Tube D)) (t u : ℝ) (i : ℤ) {y} (hy : y ∈ D) :
    Link n t u y (piece t u p i) (piece t u p (i + 1)) := by
  unfold Link
  rw [piece_shift]
  exact JEq.refl (cd_T (hp _ (inTube (by simpa [Tube]) _)))

lemma piece_bd {B : ℝ} (hp : JetsBd n p (Tube D) B) (t u : ℝ) (i : ℤ) :
    JetsBd n (piece t u p i) (cyl D t u) B :=
  ⟨piece_cd hp.smooth t u i, fun w hw _ hz => by
    rw [piece, pds_T]; exact hp.bound w hw _ (inTube hz.2 _)⟩

lemma piece_total {B : ℝ} (lt : t < u) (hp : COn n p (Tube D))
    (hb : ∀ i, JetsBd n (piece t u p i) (cyl D t u) B) : JetsBd n p (Tube D) B := by
  refine ⟨hp, fun w hw x hx => ?_⟩
  obtain ⟨i, _, hz, _, rfl⟩ := locate lt hx
  simpa only [piece, pds_T, T] using (hb i).bound w hw _ hz

lemma global_all (hp : ∀ t u, CylReg n bc D t u p) : Global n bc D p :=
  ⟨fun x hx => (hp _ _).smooth x ⟨⟨le_rfl, le_rfl⟩, hx⟩,
    fun e x hx => (hp _ _).supported e x ⟨⟨le_rfl, le_rfl⟩, hx⟩⟩

def price (n : ℕ∞) (p : X 4 → E) (W : Set (X 4)) :=
  sInf {B | 0 ≤ B ∧ JetsBd n p W B}

lemma price_le {B : ℝ} {W : Set (X 4)} (h : JetsBd n p W B) (hb : 0 ≤ B) :
    price n p W ≤ B :=
  csInf_le (s := {B | 0 ≤ B ∧ JetsBd n p W B}) ⟨0, fun _ h => h.1⟩ ⟨hb, h⟩

lemma price_bd {W : Set (X 4)} (hp : COn m p W) (hc : IsCompact W) :
    0 ≤ price m p W ∧ JetsBd m p W (price m p W) := by
  have ne : {B | 0 ≤ B ∧ JetsBd m p W B}.Nonempty :=
    ((eventually_ge_atTop 0).and (JetsBd.eventually_compact hp hc)).exists
  exact ⟨le_csInf ne (fun _ h => h.1), hp,
    fun w hw x hx => le_csInf ne (fun _ h => h.2.bound w hw x hx)⟩

lemma jets_match (hd : CylDomain D) (lt : t < u) {q : X 4 → E} {B : ℝ}
    (hp : JetsBd n p (cyl D t u) B) (hq : COn n q (cyl D t u))
    (he : EqOn q p (cyl D t u)) : JetsBd n q (cyl D t u) B :=
  ⟨hq, fun w hw _ hz => by rw [hd.pds_cyl lt hq hp.smooth he hw hz]; exact hp.bound w hw _ hz⟩

end
end FIR

namespace LinearBlock

/-! ## Forced solution -/

/-- Assumptions for solving forced chains to order m. -/
structure Ready (b : LinearBlock ι) (k m : ℕ) (bc : Boundary) (D : Set (X 3)) (t u C : ℝ) :
    Prop extends b.Stage k bc D t u (m + 10 : ℕ) where
  many : 2 ≤ m
  seam : b.Seam m D t u
  pos : 0 < C
  solver : b.Solver (m + 10) bc D t u C

namespace Ready

variable {C : ℝ} (rdy : b.Ready k m bc D t u C)
include rdy

lemma many' : (2 : ℕ∞) ≤ m := by exact_mod_cast rdy.many

lemma enough : m ≤ k := by
  have : m + 10 + 10 ≤ k := by exact_mod_cast rdy.upper
  omega

open Function

local notation "N" => (m + 10 : ℕ)

/-- `Ready` + cost hypothesis ⇒ solve the forced equation with forcing `p i` in
block `i`, preserving bounds and periods. `x` (per piece) is a datum matching
the seam trace and controlled by the cost up to this seam. -/
lemma chain {p : ℤ → X 4 → ι → ℝ} {B A : ℤ → ℝ}
    (hp : ∀ i, CylReg N bc D t u (p i))
    (hb : ∀ i, 0 ≤ B i ∧ JetsBd N (p i) (cyl D t u) (B i))
    (hl : ∀ i y, y ∈ D → Link m t u y (p i) (p (i + 1)))
    (hc : ∀ i, Cost (b.mono N bc D t u) B i (A i)) :
    ∃ g, Global m bc D g ∧ (∀ i,
      JetsBd m (piece t u g i) (cyl D t u) (C * (C * A i + B i)) ∧
      EqOn (b.resid (piece t u g i)) (p i) (cyl D t u) ∧
      ∃ x : (Y ι).Space N, ((Y ι).reality N).conj x = x ∧ ‖x‖ ≤ C * A i ∧
        cylTrace bc D (piece t u g i) t = bc.cut D x.val) ∧
      ∀ n, Periodic p n → Periodic g (dt (n * (u - t))) := by
  -- Make deterministic choices as functions of force and datum, not of block index.
  have atPrice := fun {q : X 4 → ι → ℝ} (h : CylReg N bc D t u q) =>
    price_bd h.smooth (rdy.domain.compact_cyl t u)
  choose! e er eb get using fun q h => rdy.solver (p := q) h (atPrice h).1 (atPrice h).2
  choose! F reg bd eq start finish using get
  have le i := price_le (hb i).2 (hb i).1
  have nn := rdy.pos.le
  have eb' i : ‖e (p i)‖ ≤ C * B i :=
    (eb _ (hp i)).trans (mul_le_mul_of_nonneg_left (le i) nn)
  -- Solve the seam recurrence; assemble the solution per block.
  obtain ⟨x, xr, xb, st, xp⟩ :=
    recurrence nn eb' hc ((Y ι).reality N) rdy.real (fun i => er _ (hp i))
  let f i := F (p i) (x i)
  have mn : (m : ℕ∞) ≤ (N - 3 : ℕ) := by exact_mod_cast show m ≤ N - 3 by omega
  have ureg i : CylReg m bc D t u (f i) := (reg _ (hp i) _ (xr i)).lower mn
  have lo i := (ureg i).lower rdy.many'
  have E i : EqOn (b.resid (f i)) (p i) (cyl D t u) := eq _ (hp i) _ (xr i)
  have S i : cylTrace bc D (f i) t = bc.cut D (x i).val := start _ (hp i) _ (xr i)
  have matchPair i := stitch rdy.domain rdy.lt (lo i) (lo (i + 1))
    (by rw [st]; exact finish _ (hp i) _ (xr i)) (S (i + 1))
  -- Glue; transport conclusions along equality on the cylinder.
  obtain ⟨g, gg, ge, gper⟩ := rdy.domain.glue rdy.lt ureg fun i =>
    rdy.toCylValid.join rdy.enough rdy.seam (ureg _).smooth (ureg _).smooth
      (E _) (E _) (matchPair i) (hl i)
  have G := global_all gg
  refine ⟨g, G, fun i => ?_, fun n hn => gper n fun i => ?_⟩
  · have P := G.part t u i
    have pe : EqOn (piece t u g i) (f i) (cyl D t u) := fun _ => ge i _
    have plo := P.lower rdy.many'
    have be := rdy.toCylValid.resid_match (.refl _) plo.smooth (lo i).smooth pe
    refine ⟨jets_match rdy.domain rdy.lt ?_ P.smooth pe, be.trans (E i), x i, xr i, xb i,
      (trace_match rdy.domain rdy.lt rdy.left plo (lo i) pe).trans (S i)⟩
    exact ((bd _ (hp i) _ (xr i)).lower mn).mono
      (mul_le_mul_of_nonneg_left (add_le_add (xb i) (le i)) nn)
  · unfold f
    rw [hn, xp n (fun j => congrArg e (hn j))]

end Ready

/-- Solve periodic problems with estimate constant `K`, independent of period length;
period `0` is also allowed (arbitrary bounded forcing). -/
structure Repeater (b : LinearBlock ι) (m : ℕ) (bc : Boundary) (D : Set (X 3)) (t u K : ℝ) :
    Prop where
  solve : ∀ (n : ℤ) (p : ℤ → X 4 → ι → ℝ) (B : ℝ), 0 ≤ B → Function.Periodic p n →
    (∀ i, CylReg (m + 20) bc D t u (p i)) →
    (∀ i, JetsBd (m + 20) (p i) (cyl D t u) B) →
    (∀ i y, y ∈ D → Link m t u y (p i) (p (i + 1))) →
    ∃ g, Global m bc D g ∧ JetsBd m g (Tube D) (K * B) ∧
      Function.Periodic g (dt (n * (u - t))) ∧
      ∀ i, EqOn (b.resid (piece t u g i)) (p i) (cyl D t u)

lemma Ready.repeater {C G : ℝ} (r : b.Ready k m bc D t u C)
    (hg : Gain (b.mono (m + 10 : ℕ) bc D t u) G) : Repeater b m bc D t u (C * (C * G + 1)) where
  solve n p B nn hp reg bd join := by
    have le : ((m + 10 : ℕ) : ℕ∞) ≤ m + 20 := by exact_mod_cast show m + 10 ≤ m + 20 by omega
    obtain ⟨g, w, f, per⟩ := r.chain (B := fun _ => B)
      (fun i => (reg i).lower le) (fun i => ⟨nn, (bd i).lower le⟩) join
      (fun i => hg.cost i nn fun _ _ => le_rfl)
    refine ⟨g, w, piece_total r.lt w.smooth fun i => ?_, per n hp, fun i => (f i).2.1⟩
    rw [mul_assoc, add_mul, one_mul, mul_assoc C G]
    exact (f i).1

namespace CylValid
variable (v : b.CylValid k bc D t u) (hk : 200 ≤ k)
include v hk

variable (hm : 2 ≤ m) (mk : m + 30 ≤ k)
include mk hm

lemma ready (js : b.Seam m D t u) : ∃ C, b.Ready k m bc D t u C := by
  obtain ⟨_, pos, s⟩ := v.solver hk (n := m + 10) (by omega) (by omega)
  exact ⟨_, v.high_stage hk mk, hm, js, pos, s⟩

lemma repeater (js : b.Seam m D t u) (hs : b.Stable (m + 10) bc D t u) :
    ∃ K > 0, b.Repeater m bc D t u K := by
  obtain ⟨_, r⟩ := v.ready hk hm mk js
  obtain ⟨_, pos, g⟩ := gain_stable (show b.Stable (m + 10 : ℕ) bc D t u by simpa)
  have := r.pos
  exact ⟨_, by positivity, r.repeater g⟩

variable {a : ℋ (LinearBlock ι)}
  (ha : Ev (a.CylValid k bc D t u)) (hc : BlockCv k (cyl D t u) a b)
  (hj : Ev (a.Seam m D t u))
include ha hc hj

lemma ready_at : ∃ C > 0, Ev (a.Ready k m bc D t u C) := by
  obtain ⟨_, _, e, l, h⟩ := v.lift_cv hk ha hc
  have d := v.high_stage hk mk
  have c₁ := e.mono fun g => (g.dom d.lower d.upper).toTorValid
  have c₂ := (d.dom l).toTorValid
  have c := TorCv.of_block c₁ c₂ v.lt hk d.upper h
  have n : 6 ≤ m + 10 := by omega
  obtain ⟨_, nn, bds⟩ := ((eventually_ge_atTop 0).and
    (synth_ev (n := m + 10) v.lt (by omega) e h (c.tor_bounds c₁ c₂))).exists
  obtain ⟨_, pos, s⟩ := SynthBd.solver v.domain v.lt bc ι n nn
  exact ⟨_, pos, ((ha.and hj).and bds).mono fun f =>
    ⟨f.1.1.high_stage hk mk, hm, f.1.2, pos, s f.2⟩⟩

lemma repeater_at [DecidableEq ι] (hd : b.CylDecay 100 D t u (m + 10)) (hs : b.Stable 1 bc D t u) :
    ∃ K > 0, Ev (a.Repeater m bc D t u K) := by
  obtain ⟨_, pos, e⟩ := v.ready_at hk hm mk ha hc hj
  have d := v.high_stage hk mk
  have dd : b.CylDecay 100 D t u (m + 10 : ℕ) := by simpa
  obtain ⟨_, _, hq, hq', pos', eb⟩ :=
    (d.quasi_at dd ha hc).uniform_exp_bound (d.transfer dd (v.one hk) hs)
  obtain ⟨_, pos'', g⟩ := gain_rate (E := (Y ι).Space (m + 10 : ℕ)) hq hq' pos'
  exact ⟨_, by positivity, (e.and eb).mono fun f => f.1.repeater (g _ f.2)⟩

end CylValid

/-! ## Uniqueness

For a bi-infinite chain, low-level traces evolve by the return operator.
Hence uniqueness given periodicity and stability, or given past vanishing.
-/

structure TwoSided (b : LinearBlock ι) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (f : ℤ → X 4 → ι → ℝ) : Prop where
  sol : ∀ i, ClassicalSol b.resid 2 bc D t u (f i)
  seam : ∀ i, ∀ y ∈ D, f i (X.cons u y) = f (i + 1) (X.cons t y) ∧
    pd 0 (f i) (X.cons u y) = pd 0 (f (i + 1)) (X.cons t y)

namespace TwoSided
variable {f : ℤ → X 4 → ι → ℝ}
variable (g : TwoSided b bc D t u f) (d : Stage b k bc D t u 1)

def x (i : ℤ) : (Y ι).Space 1 :=
  ⟨_, (g.sol i).cylReg.has d.domain d.lt d.left⟩

lemma step (i : ℤ) : g.x d (i + 1) = b.mono 1 bc D t u (g.x d i) := by
  have r i := (g.sol i).cylReg
  have p : Play b bc D t u (g.x d i) (f i) :=
    ⟨g.sol i, ((r i).cut d.domain d.lt d.left).symm⟩
  refine HScale.Space.ext (Eq.trans (Eq.symm ?_) (p.finish d))
  exact ((r i).eq_trace d.domain d.lt d.right (r (i + 1)) d.lt d.left).mpr
    ⟨fun _ hy => (g.seam i _ hy).1, fun _ hy => (g.seam i _ hy).2⟩

lemma add (i : ℤ) (n : ℕ) : g.x d (i + n) = (b.mono 1 bc D t u ^ n) (g.x d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, step, ih, pow_succ']
    rfl

lemma vanish (i : ℤ) : EqOn (f i) 0 (cyl D t u) ↔ g.x d i = 0 :=
  ⟨fun e => HScale.Space.ext (trace_vanish d.domain d.lt (g.sol i).cylReg e d.left),
    fun e => d.unique (g.sol i) (congrArg (·.val) e)⟩

include g d

lemma stable_zero (hs : b.Stable 1 bc D t u) {n : ℕ} (hn : 0 < n)
    (hp : Function.Periodic f (n : ℤ)) (i : ℤ) : EqOn (f i) 0 (cyl D t u) := by
  refine (g.vanish d i).mpr ((IsStable.pow hs hn).fixed_eq_zero ?_)
  rw [← add]
  exact HScale.Space.ext (congrArg (cylTrace bc D · t) (hp i))

lemma past_zero (hp : ∀ᶠ i in atBot, EqOn (f i) 0 (cyl D t u)) (i : ℤ) :
    EqOn (f i) 0 (cyl D t u) := by
  obtain ⟨j, hj, le⟩ := (hp.and (eventually_le_atBot i)).exists
  rw [g.vanish d i, show i = j + (i - j).toNat by omega, add, (g.vanish d j).mp hj, map_zero]

end TwoSided

lemma CylValid.diff (v : b.CylValid k bc D t u) (hh : COn 2 h (Tube D)) (hj : COn 2 j (Tube D))
    (hz : bc = .supp → EqOn h j {x | x.tail ∉ D})
    (he : ∀ i : ℤ, EqOn (b.resid (piece t u h i)) (b.resid (piece t u j i)) (cyl D t u)) :
    TwoSided b bc D t u (piece t u (h - j)) := by
  have g : Global 2 bc D (h - j) :=
    ⟨fun x hx => (hh x hx).sub (hj x hx), fun e _ hx => sub_eq_zero.mpr (hz e hx)⟩
  constructor
  · intro i
    have p := g.part t u i
    exact ⟨p.smooth, p.supported, fun _ hx =>
      (v.toValid.resid_sub (piece_cd hh t u i) (piece_cd hj t u i) hx).trans
        (sub_eq_zero.mpr (he i hx))⟩
  intro i y hy
  rw [← piece_shift]
  have e := step_jet (y := y) t u (piece t u (h - j) i)
  exact ⟨(e []).symm, (e [0]).symm⟩

end LinearBlock

namespace FIR
section
variable {E : Type} {f g : X 4 → E}

lemma piece_eq (lt : t < u) (he : ∀ i, EqOn (piece t u f i) (piece t u g i) (cyl D t u)) :
    EqOn f g (Tube D) := by
  intro x hx
  obtain ⟨i, _, hz, _, rfl⟩ := locate lt hx
  exact he i hz

def Early (D : Set (X 3)) (θ : ℝ) := {x : X 4 | x 0 ≤ θ ∧ x.tail ∈ D}

lemma early_idx (lt : t < u) (θ : ℝ) : ∃ n : ℤ, t + n * (u - t) ≤ θ := by
  refine ⟨⌊(θ - t) / (u - t)⌋, ?_⟩
  rw [← le_sub_iff_add_le', ← le_div_iff₀ (sub_pos.mpr lt)]
  exact Int.floor_le _

lemma piece_early (lt : t < u) (n : ℤ) :
    EqOn f g (Early D (t + n * (u - t))) ↔
      ∀ i < n, EqOn (piece t u f i) (piece t u g i) (cyl D t u) := by
  have le := sub_nonneg.mpr lt.le
  constructor
  · intro h i hi z hz
    apply h
    have r : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr hi)
    exact ⟨by rw [head_dt]; linarith [hz.1.2, mul_le_mul_of_nonneg_right r le], inTube hz.2 _⟩
  · intro h x hx
    obtain ⟨i, _, hz, ht, rfl⟩ := locate lt hx.2
    refine h i ?_ hz
    by_contra! hi
    have e := hx.1
    rw [head_dt] at e
    linarith [mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ i by exact_mod_cast hi) le]

end
end FIR

namespace LinearBlock

variable {p : X 4 → ι → ℝ}

lemma Ready.retarded {C : ℝ} (r : b.Ready k m bc D t u C)
    (hp : Global (m + 10 : ℕ) bc D p)
    {n : ℤ} (hz : EqOn p 0 (Early D (t + n * (u - t)))) :
    ∃ g, Global m bc D g ∧ EqOn g 0 (Early D (t + n * (u - t))) ∧
      ∀ i, EqOn (b.resid (piece t u g i)) (piece t u p i) (cyl D t u) := by
  have reg := hp.part t u
  have bd i := price_bd (reg i).smooth (r.domain.compact_cyl ..)
  have z i (hi : i < n) := le_antisymm
    (price_le (jets_match r.domain r.lt JetsBd.zero (reg i).smooth
      ((piece_early r.lt n).mp hz i hi)) le_rfl) (bd i).1
  obtain ⟨_, c, w⟩ := cost_past (b.mono (m + 10 : ℕ) bc D t u) (fun i => (bd i).1) n z
  have le : (m : ℕ∞) ≤ (m + 10 : ℕ) := by simp
  obtain ⟨g, h, f, _⟩ := r.chain reg bd (fun i _ => piece_link (hp.lower le).smooth t u i) c
  refine ⟨g, h, (piece_early r.lt n).mpr ?_, fun i => (f i).2.1⟩
  intro i hi x hx
  have low := (f i).1.bound [] (by simp) x hx
  rw [z i hi, w i hi.le, mul_zero, add_zero, mul_zero] at low
  exact norm_le_zero_iff.mp low

lemma Seam.lower {k m : ℕ∞} (js : b.Seam k D t u) (le : m ≤ k) : b.Seam m D t u :=
  ⟨fun w hw => js.eqn w (hw.trans le), fun f hf w hw => js.act f hf w (hw.trans le)⟩

lemma CylValid.forward (v : b.CylValid k bc D t u) (hk : 200 ≤ k)
    {F : (X 4 → ι → ℝ) → X 4 → ι → ℝ}
    (hF : ∀ {y}, CylReg 2 bc D t u y → EqOn (b.resid y) (F y) (cyl D t u))
    (hc : ∀ (i : ℤ) y, piece t u (F y) i = F (piece t u y i))
    (js : b.Seam k D t u) (hp : Global 200 bc D p)
    {n : ℤ} (hz : EqOn p 0 (Early D (t + n * (u - t)))) :
    ∃ g, Global 100 bc D g ∧ EqOn g 0 (Early D (t + n * (u - t))) ∧ EqOn (F g) p (Tube D) := by
  obtain ⟨_, r⟩ := v.ready hk (m := 100) (by decide) (by omega)
    (js.lower (by exact_mod_cast show 100 ≤ k by omega))
  obtain ⟨g, reg, z, f⟩ := r.retarded (hp.lower (by decide)) hz
  refine ⟨g, reg, z, piece_eq v.lt (fun i => ?_)⟩
  rw [hc]
  exact (hF ((reg.part t u i).lower (by decide))).symm.trans (f i)

end LinearBlock

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
