module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Descent
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Chamber.Variation.EstimatesAtHighRegularity
import OAI.Analysis.VectorCalculus.RayIntegrals


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open LP Chamber Variation

variable {d : Rigging} {k : ℕ}

/-- Euler problem data varying along a real segment:
initial impulse `q` and incident scan `s`. -/
structure Race (d : Rigging) (k : ℕ) where
  q : Plane
  s : Scan
  Λ : VortexLayer.Carriers
  launch : q.Good d k
  entry (u : ℝ) : |u| ≤ 1 → EulerData d.p d.plan Λ k (s.pt u)
  ok : d.OK
  weight : Weight d.p (high k)

namespace Race

/-! ## Fees -/
section

/-- High slab budget powers fit in the next budget. -/
def Voucher (p : TierBudgets) (i n : ℕ) : Prop :=
  p.bond i ^ n ≤ p.bond (i + 1)

open Filter

lemma Voucher.eventually (i n : ℕ) : ∀ᶠ p in funded, Voucher p i n :=
  (Weight.eventually n).mono fun _ h => h.lift _ _ (by omega)

variable [KernelTheory] [Chamber.RealTheory]

/-- Fees for energy and stability. -/
class Keys (p : TierBudgets) (k : ℕ) : Prop where
  v : Voucher p 113001 (Chamber.high_real (tier k 190)).choose
  m : Voucher p 114000 ((covector_high (tier k 180)).choose + 1)
  s : Voucher p 120000 ((scalar_high (tier k 156)).choose + 1)
  vortex : Voucher p 116000 (slopes vortex_stable (tier k 170)).choose
  covector : Voucher p 117000 (slopes covector_stable (tier k 160)).choose
  scalar : Voucher p 121000 (slopes scalar_stable (tier k 150)).choose

lemma Keys.eventually (k : ℕ) : ∀ᶠ p in funded, Keys p k := by
  have h := Voucher.eventually
  exact (h _ _).mp <| (h _ _).mp <| (h _ _).mp <|
    (h _ _).mp <| (h _ _).mp <| (h _ _).mono fun _ => Keys.mk

end

/-! ## Provisioning -/

variable (r : Race d k)

/-- Incident velocity including background. -/
def inc (u : ℝ) := (r.s.pt u).ambient d.plan
def feed (u : ℝ) : Feed ℝ d.L d.s := ⟨r.q.atParam u, r.inc u, 0⟩

/-- Physical fields, evolved from `s`. -/
def pool : Pool where
  ν := 0
  v u := (r.feed u).v
  w u := (r.feed u).w
  m u := impulse d.L 0 (r.feed u).v 0 d.s (r.q.atParam u)

lemma init (u) : r.pool.m u d.s = r.q.atParam u := impulse_initial

lemma curl_init (u) : r.pool.w u d.s = curl (r.q.atParam u) := (r.feed u).init

lemma zero_ok : |(0 : ℝ)| ≤ 1 := by norm_num
lemma one_ok : |(1 : ℝ)| ≤ 1 := by norm_num

include r

variable {u t : ℝ}

lemma runway (ht : t ∈ d.plan.deep) : Runway d ⟨d.s, t⟩ :=
  ⟨r.ok, r.ok.rs, ht.1, ht.2⟩

lemma last : d.f ∈ d.plan.deep := ⟨r.ok.sf, le_rfl⟩

lemma clip (n : ℕ) (hn : n ≤ high k := by tierfee) : Clip d.L n :=
  (r.weight.down n hn).clip r.ok

lemma m_init : Slopes (tier k 200) (fun u => r.pool.m u d.s) univ (d.p.tierBudget 270000) := by
  simp_rw [r.init]
  exact (affine r.q.m r.q.δ r.launch.bound (fun _ _ => rfl)).weaken (by payfund [])

lemma w_init :
    Slopes (tier k 196) (fun u => r.pool.w u d.s) univ (d.p.tierBudget 271000) := by
  simp_rw [r.curl_init, ← r.init]
  exact (curling (r.m_init.order (by tierfee))).weaken (by
    payfund [(r.weight.down (tier k 196)).order])

lemma seed (hu : |u| ≤ 1) :
    Band true d.L univ (tier k 200) (fun _ => r.q.atParam u) (d.p.tierBudget 269000) :=
  Band.still (r.clip _) (r.launch.reg u hu) (r.launch.bound u hu)

lemma initial (hu : |u| ≤ 1) :
    Band true d.L univ (tier k 196) (fun _ => r.pool.w u d.s) (d.p.tierBudget 271000) :=
  Band.still (r.clip _) (by rw [r.curl_init]; exact (r.launch.reg u hu).curl)
    (r.w_init.slice hu)

lemma draft (hu : |u| ≤ 1) :
    Draft d d.plan.deep (high k) (r.s.pt u).w (d.p.tierBudget 170100) := by
  have h := r.entry u hu
  refine Draft.data r.ok r.weight (by tierfee) (fun _ ht => ht.2) h.reg h.div (fun t ht => ?_)
  rw [fee_warm (r.ok.gb_lt.trans_le (r.ok.b_s.trans ht.1))]
  exact h.jet t ht _

lemma inc_ok (hu : |u| ≤ 1) :
    Band false d.L d.plan.deep (high k) (r.inc u) (d.p.tierBudget 112000) ∧
      ∀ t ∈ d.plan.deep, coordDivergence (r.inc u t) = 0 := by
  simpa [wind, Function.comp_def] using! (r.draft hu).wind (by payfund []) r.weight isCompact_Icc

lemma length (ht : t ∈ d.plan.deep) : t - d.s ≤ 4 := by
  have g := (r.runway ht).good
  have lo : 0 ≤ d.s := g.lo
  have hi : t ≤ 1 := g.hi
  linarith

/-- Low fee is fixed; energy estimates cost another bond. -/
def slab (r : Race d k) (ht : t ∈ d.plan.deep) (i : ℕ)
    (hi : 113000 ≤ i := by decide) : Slab where
  start := d.s
  stop := t
  L := d.L
  ν := 0
  K := d.p.bond i
  G := d.p.tierBudget 113000
  order := ht.1
  length := r.length ht
  positive := r.ok.length_pos
  viscosity := le_rfl
  budget := by pay []
  one := by pay []
  size := r.ok.lengthShort.trans (cashMono d.p (by omega))
  inverse := by pay [r.ok.length_lower]
  growth := by rw [← d.p.bond_eq]; exact cashMono d.p (by omega)

/-!
## Entry into the last descent

For the base estimates and later variation.
-/

lemma torch : Torch d d.n.T d.T ⟨d.s, d.f⟩ :=
  r.ok.torchT r.ok.rs le_rfl

lemma ct (ht : t ∈ d.plan.deep) : Continuous (d.tfire t) :=
  (r.torch.mask.reg.slice t ht).smooth.continuous

/-- Entry conditions, covering either the trivial or actual tangent
by representing its initial datum by a difference. -/
lemma gate (hu : |u| ≤ 1) (z : Bundle)
    (m : z.m d.s = r.q.atParam u) (w : z.w d.s = curl (r.q.atParam u))
    (B : z.B d.s = 0) {a b} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (g : z.g d.s = r.q.atParam a - r.q.atParam b) :
    EulerIn d z d.s where
  active x := by
    have R := r.ok.r_at_s
    constructor
    · rw [m]; exact (r.launch.size u hu x).1.trans (by payfund [R])
    · rw [g]; exact (norm_sub_le ..).trans ((add_le_add (r.launch.size a ha x).1
        (r.launch.size b hb x).1).trans (by payfund [R]))
    · rw [w]; exact (r.launch.size u hu x).2.trans (by payfund [R])
    · rw [B, Pi.zero_apply]; payfund [R]
  support x hx := by
    have l : d.tfire d.s x < 1 := hx.trans_lt (by norm_num)
    have e : r.q.atParam u =ᶠ[nhds x] 0 :=
      ((r.ct ⟨le_rfl, r.ok.sf⟩).continuousAt.eventually (gt_mem_nhds l)).mono
        (r.launch.support u hu)
    constructor
    · simp [m, e.eq_of_nhds]
    · simp [g, r.launch.support _ ha x l, r.launch.support _ hb x l]
    · simp [w, curl_op.congr e, curl_op.zero]
    · simp [B]

open Fall

abbrev pair (r : Race d k) (u : ℝ) (tan : Bool) := r.pool.pair u tan
abbrev air (r : Race d k) (u : ℝ) (tan : Bool) := r.pool.push u tan

lemma dry (u : ℝ) (tan : Bool) : (r.air u tan).ν' = 0 := by
  cases tan
  · exact rfl
  · exact congrFun deriv_zero u

/-- Low estimates transferred along an evolution and its tangent (if enabled). -/
structure Span (r : Race d k) (u t : ℝ) (c : Bool) (B : LP.Field ℝ) :
    Prop extends reach : Reach d ⟨d.s, t⟩ 0 (r.air u c) (r.pair u c) B where
  exit : ∀ z ∈ Icc d.s t, EulerOut d ((r.pair u c).pack B) z

lemma span [KernelTheory] [Tax d.p]
    (hu : |u| ≤ 1) (ht : t ∈ d.plan.deep) (c : Bool) (B : LP.Field ℝ)
    (lie : (r.pair u c).Lie (r.air u c) (Icc d.s t))
    (pass : Passive 0 (r.pool.v u) ((r.pair u c).source (r.air u c)) B (Icc d.s t))
    (push : (r.air u c).Reg d.L (Icc d.s t) 10 (d.p.bond 130000))
    (high : (r.pair u c).High d.L (Icc d.s t) 10 (d.p.bond 130000))
    (band : Band true d.L (Icc d.s t) 10 B (d.p.bond 130000))
    (start : B d.s = 0)
    {a b} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (initial : (r.pair u c).m' d.s = r.q.atParam a - r.q.atParam b)
    {v' : VF ℝ}
    (draft : Draft d d.plan.deep (LayerGeneration.high k) v' (d.p.tierBudget 171000))
    (current : EqOn (r.air u c).v' (induced d.L v' (r.pair u c).w') (Icc d.s t)) :
    r.Span u t c B := by
  have hs : Icc d.s t ⊆ d.plan.deep := Icc_subset_Icc_right ht.2
  have supply : Supply d (r.air u c) (r.pair u c) (Icc d.s t) :=
    Supply.from_incident rfl current (((r.draft hu).mono hs).weaken (by payfund []))
      (draft.mono hs)
  have stage : Stage d ⟨d.s, t⟩ 0 (r.air u c) (r.pair u c) B :=
    ⟨r.runway ht, r.ok.gs, push, ⟨le_rfl, by pay []⟩,
      by change |(0 : ℝ) - _| ≤ _; simp, by simp [r.dry],
      supply, lie.gauged high push band pass, high, band⟩
  have h := stage.euler rfl le_rfl (r.gate hu _ (r.init u) (r.curl_init u) start ha hb
    (show pot _ (B d.s) = _ by rw [start, pot, grad_op.zero, add_zero, initial]))
  exact ⟨h.1, h.2⟩

end Race

/-!
## Continuation through the Euler leg

The weak guard supports exponential energy bounds, so the low-order
bootstrap (`Fall`) operates inside them.
Then it also improves the guard.
-/

namespace Race

/-- Regular chamber evolution. -/
structure Window (r : Race d k) (u t : ℝ) : Prop where
  range : |u| ≤ 1
  time : t ∈ d.plan.deep
  runs : (r.feed u).Runs (tier k 195) t

/-- Vorticity low norm and unit jet of order one. -/
def test (r : Race d k) (u W M t : ℝ) : Prop :=
  (∀ x, ‖r.pool.w u t x‖ ≤ W) ∧ bcNorm 1 (r.pool.w u t) ≤ M

abbrev guardAt (r : Race d k) (u : ℝ) :=
  r.test u (d.p.tierBudget 145000)⁻¹ (d.p.bond 120000)

/-- Weak bootstrap hypothesis. -/
structure Ready (r : Race d k) (u t : ℝ) : Prop extends r.Window u t where
  guard : ∀ z ∈ Icc d.s t, r.guardAt u z

variable {r : Race d k} {u t z : ℝ}

lemma Window.sub (h : r.Window u t) : Icc d.s t ⊆ d.plan.deep :=
  Icc_subset_Icc_right h.time.2

lemma Window.stop (h : r.Window u t) (hz : z ∈ Icc d.s t) : r.Window u z :=
  ⟨h.range, h.sub hz, h.runs.mono hz.2⟩

namespace Ready

variable [KernelTheory] [Fall.Tax d.p] (h : r.Ready u t)
include h

omit [KernelTheory] [Fall.Tax d.p] in
lemma low_w (z) (hz : z ∈ Icc d.s t) (x) : ‖r.pool.w u z x‖ ≤ d.p.tierBudget 113000 :=
  ((h.guard z hz).1 x).trans (by payfund [])

/-- The logarithmic estimate controls the velocity gradient at low cost. -/
lemma low (z) (hz : z ∈ Icc d.s t) (x) :
    ‖fderiv ℝ (r.pool.v u z) x‖ ≤ d.p.tierBudget 113000 ∧ coordDivergence (r.pool.v u z) x = 0 := by
  have hw : SpatiallyPeriodic 1 d.L (r.pool.w u z) :=
    (h.runs.cx.slice z hz).of_le (by tierfee)
  have i := r.inc_ok h.range
  have j := (i.1.down 1).jet (h.sub hz) x trivial
  have dm := j.smooth.differentiableAt (by simp)
  have db := (hw.biotSavart i.1.pos).smooth.differentiable one_ne_zero x
  change ‖fderiv ℝ (r.inc u z + biotSavart d.L (r.pool.w u z)) x‖ ≤ _ ∧
    coordDivergence (r.inc u z + biotSavart d.L (r.pool.w u z)) x = 0
  rw [fderiv_add dm db, coordDivergence_op.add_pi dm db, i.2 z
    (h.sub hz), coordDivergence_biotSavart hw.smooth (.inl i.1.pos)]
  have g := h.guard z hz
  have l := Fall.logGradient r.ok ((hw.jetOn i.1.pos).weaken
    (g.2.trans (by payfund []))) (by payfund []) g.1 x
  exact ⟨(norm_add_le ..).trans ((add_le_add (j.fderiv_le one_pos le_rfl) l).trans
    (by payfund [])), by simp⟩

lemma div (z) (hz : z ∈ Icc d.s t) : coordDivergence (r.pool.v u z) = 0 :=
  funext fun x => (h.low z hz x).2

lemma low_v (z) (hz : z ∈ Icc d.s t) (x) :
    ‖fderiv ℝ (r.pool.v u z) x‖ ≤ d.p.tierBudget 113000 := (h.low z hz x).1

variable [Chamber.RealTheory] [Keys d.p k]

/-- High energy: exponential cost only in the low budget. -/
lemma w : Band true d.L (Icc d.s t) (tier k 190) (r.pool.w u) (d.p.bond 113002) := by
  let s := r.slab h.time 113000
  have i := (((r.inc_ok h.range).1.mono h.sub).down (tier k 190 + 5))
  have init : bcNorm (tier k 190 + 5) (r.pool.w u d.s) ≤ s.K :=
    (((r.initial h.range).down _).bc (mem_univ 0)).trans
      (show _ ≤ d.p.bond 113000 by payfund [])
  refine Band.ofBc (r.clip _) isCompact_Icc (h.runs.cx.of_le (by tierfee)) (fun z hz => ?_)
  refine ((Chamber.high_real _).choose_spec s.positive s.order s.length s.viscosity s.budget s.one
    s.size s.inverse i.reg .zero (h.runs.cx.of_le (by tierfee)) h.runs.eqn init
    (fun _ ha => (i.bc ha).trans (show _ ≤ d.p.bond 113000 by payfund []))
    (fun _ ha => ((Band.zero (c := false) i.clip).bc ha).trans (by linarith [s.budget]))
    h.low_w h.low_v z hz).trans ?_
  refine le_trans ?_ (Keys.v (k := k))
  change (d.p.bond 113000 * Real.exp (d.p.tierBudget 113000)) ^ _ ≤ _
  rw [← d.p.bond_eq]
  exact pow_le_pow_left₀ (by pay []) (by payfund []) _

lemma v : Band false d.L (Icc d.s t) (tier k 190) (r.pool.v u) (d.p.bond 113100) :=
  ((((r.inc_ok h.range).1.mono h.sub).down (tier k 190)).add h.w.bs.rough).trim
    (by payfund [r.ok.lengthShort, r.ok.length_pos])

lemma drift (n i : ℕ) (hn : n ≤ tier k 190 := by tierfee)
    (hi : 113100 ≤ i := by decide) :
    Drift (r.slab h.time i (by omega)) n (r.pool.v u) :=
  have g := h.v.trim (show _ ≤ d.p.bond i from cashMono d.p (by omega)) hn
  ⟨g.reg, fun _ => g.jet, h.low_v⟩

/-- Scalar or one-form: existence and high slab energy in one step. -/
lemma solve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Problem E} (e : High p)
      (a : Chamber.SolvesReal (TransportEquation p.B) (Chamber.trSelect p.B))
    {n i : ℕ} (fee : Voucher d.p i ((e n).choose + 1))
    {F : LP.Field E} {f}
    (hf : Band true d.L univ (n + 11) (fun _ => f) (d.p.bond i))
    (hF : Band false d.L (Icc d.s t) (n + 11) F (d.p.bond i))
    (hn : n + 11 ≤ tier k 190 := by tierfee) (hi : 113100 ≤ i := by decide) :
    let g := Chamber.trSelect p.B d.L 0 (r.pool.v u) F d.s f
    Band true d.L (Icc d.s t) n g (d.p.bond (i + 1)) ∧
      TransportEquation p.B 0 (r.pool.v u) F g (Icc d.s t) := by
  let s := r.slab h.time i (by omega)
  obtain ⟨reg, eqn⟩ := a (k := n + 5) (by omega) s.positive s.order s.length s.viscosity
    (h.v.down _).reg hF.reg (hf.slice (mem_univ 0))
  have low := reg.of_le (show (n : ℕ∞ω) ≤ _ by ordfee)
  refine ⟨⟨(hf.down n).clip, low.cxRPer s.positive isCompact_Icc, fun _ => low, fun ht => ?_⟩, eqn⟩
  exact ((e n).choose_spec (h.drift _ i (hi := hi)) (hF.down _).reg reg eqn
    (show Bound _ (Chamber.trSelect p.B d.L 0 _ F d.s f d.s) _ by
      rw [Chamber.trSelect_initial]; exact (hf.down _).jet (mem_univ 0))
    (fun _ => (hF.down _).jet) _ ht).weaken ((pow_succ (d.p.bond i) _).symm.trans_le fee)

lemma impulse' :
    Band true d.L (Icc d.s t) (tier k 180) (r.pool.m u) (d.p.bond 114001) ∧
      Impulses 0 (r.pool.v u) 0 (r.pool.m u) (Icc d.s t) :=
  h.solve covector_high Chamber.solve_impulse_real (Keys.m (k := k))
    ((r.seed h.range).trim (by payfund [])) ((Band.zero (r.clip _)).weaken (by pay []))

lemma m : Band true d.L (Icc d.s t) (tier k 180) (r.pool.m u) (d.p.bond 114001) := h.impulse'.1
lemma lie : (r.pool.cargo u).Lie 0 (r.pool.v u) (Icc d.s t) := ⟨h.impulse'.2, h.runs.eqn⟩

lemma curl : ∀ z ∈ Icc d.s t, curl (r.pool.m u z) = r.pool.w u z :=
  Chamber.curl_match r.ok.length_pos h.time.1 le_rfl
    (h.v.down 2).reg .zero (h.m.down 3).cont
    (h.w.two) h.impulse'.2 (h.lie.w.congr_F (fun _ _ => curl_op.zero))
    (by rw [r.init, r.curl_init])

lemma solenoidal (z) (hz : z ∈ Icc d.s t) : coordDivergence (r.pool.w u z) = 0 := by
  rw [← h.curl z hz]
  exact funext fun _ => coordDivergence_curl (((h.m.two).slice z hz).smooth.contDiffAt)

/-- Given these rough bounds, we can run the low-order bootstrap. -/
lemma span : r.Span u t false 0 := by
  refine r.span h.range h.time false 0 (.base h.lie h.curl) (Pair.base_scalar _ 0 _)
    (.base (h.v.trim (by payfund [])) h.div (by pay []))
    (.base (h.m.trim (by payfund [])) (h.w.trim (by payfund [])) (by pay []))
    ((Band.zero (r.clip _)).weaken (by pay [])) rfl zero_ok zero_ok (sub_self _).symm
    (r.draft h.range).zeroGap ?_
  exact fun _ _ => (show (0 : R3 → R3) + biotSavart d.L 0 = 0 by simp [biotSavart_zero]).symm

lemma improve : r.test u (d.p.tierBudget 146000)⁻¹ (d.p.bond 113002) t :=
  ⟨fun x => ((h.span.strong t ⟨h.time.1, le_rfl⟩).w x).trans
    (by payfund [r.ok.r_deep h.time]),
    (h.w.down 1).bc ⟨h.time.1, le_rfl⟩⟩

end Ready

lemma guard_initial (hu : |u| ≤ 1) : r.guardAt u d.s := by
  refine ⟨?_, (((r.initial hu).down 1).bc (mem_univ 0)).trans (by payfund [])⟩
  intro x
  rw [r.curl_init]
  exact (r.launch.size u hu x).2.trans (by payfund [r.ok.r_at_s])

variable [KernelTheory] [Chamber.RealTheory] [Fall.Tax d.p] [Keys d.p k]

/-- Hence eliminate the bootstrap assumption. -/
lemma Window.ready (h : r.Window u t) : r.Ready u t := by
  have hw := h.runs.cx.of_le (show ((1 : ℕ) : ℕ∞ω) ≤ _ by tierfee)
  have pos := r.ok.length_pos
  have b : Buffer (Icc d.s t) (r.test u (d.p.tierBudget 146000)⁻¹ (d.p.bond 113002)) (r.guardAt u) :=
    (Buffer.norm pos hw continuousOn_const continuousOn_const (fun _ _ => by payfund [])).and
      (Buffer.le (hw.continuousOn_bcNorm pos) continuousOn_const continuousOn_const
        (fun _ _ => by payfund []))
  exact ⟨h, fun z hz => b.self hz
    (b.boot (guard_initial h.range) (fun _ ha hh => Ready.improve ⟨h.stop ha, hh⟩) z hz)⟩

/-- In particular the order-one continuation criterion is met. -/
lemma ready (r : Race d k) (hu : |u| ≤ 1) : r.Ready u d.f := by
  refine Window.ready ⟨hu, r.last, Chamber.regular_real (by tierfee) r.ok.length_pos r.ok.sf
    (r.length r.last) le_rfl ((r.inc_ok hu).1.down _).reg .zero ?_
    (d.p.bond 120000) ?_⟩
  · rw [show curl (r.feed u).seed = _ from (r.curl_init u).symm]
    exact ((r.initial hu).down _).slice (mem_univ 0)
  · intro z hz hw
    have g := (Window.ready (r := r) ⟨hu, hz, hw⟩)
    exact (g.guard z ⟨hz.1, le_rfl⟩).2

end Race

/-!
## Real secants through the Euler descent
-/

variable {t : ℝ}

/-- Unit Euler sweep. -/
abbrev arid (n : ℕ) (A : ℝ) : Course := ⟨false, n, A, 1⟩

/-- Package a secant bound. -/
lemma shot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Fam E} {A : ℝ} {S : Set R3}
    (h : Slopes (k + 1) (fun u => f u t) univ A) :
    Shot (arid k A) f t S where
  base _ hu := ((h.slice hu).order (Nat.le_succ k)).subset (subset_univ _)
  tan _ hu := by rw [hu.2 rfl]; exact (h.variation isOpen_univ).subset (subset_univ _)
  error u z hu hz := by
    rw [hu.2 rfl, sub_zero]
    change JetBoundOn k _ _ _ _ (A * z ^ 2)
    rcases eq_or_ne z 0 with rfl | ne
    · simp only [sub_self, zero_smul, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact fun _ _ => JetBoundAt.zero
    rw [← smul_sec0 (fun u => f u t) z, ← smul_sub, ← sq_abs z, pow_two, mul_left_comm]
    exact ((h.error isOpen_univ ne hz).const_smul z).subset (subset_univ _)
  joint _ h := by cases h

lemma arid_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Fam E} {A B C L : ℝ} {I : Set ℝ} {m n : ℕ} {c : Bool}
    (b : ∀ u, |u| ≤ 1 → Band c L I m (f u) B)
    (s : ∀ t ∈ I, Slopes n (fun u => f u t) univ C)
    (ba : B ≤ A := by payfund []) (ca : C ≤ A := by payfund [])
    (km : k ≤ m := by tierfee) (kn : k + 1 ≤ n := by tierfee) :
    Line L (arid k A) I c f :=
  ⟨fun _ hu => (b _ hu).trim ba km, fun _ ht => shot (((s _ ht).order kn).weaken ca)⟩

lemma Band.background {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Problem E} {s : Slab} {w : LP.Field E} {A} {n : ℕ} (b : Band true s.L s.I k w A)
    (a : ∀ t ∈ s.I, p.side s.G (w t)) (h : A ≤ s.K := by simp only [Race.slab]; payfund [])
    (hn : n ≤ k := by tierfee) :
    Background p s n w := ⟨(b.down n).cont, fun _ => (b.trim h).jet, a⟩

namespace Race
variable (r : Race d k)

/-- The customary sacrifice in differentiability and price. -/
lemma trim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} {S A B} {n : ℕ} (h : Slopes k f S A)
    (fee : A ≤ B := by (try simp only [slab]); payfund []) (hn : n ≤ k := by tierfee) :
    Slopes n f S B := (h.order hn).weaken fee

/-- Dispatch a fee for the high stability theorem. -/
lemma dispatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Problem E} (hp : Stable p) {n i : ℕ} (fee : Voucher d.p i (slopes hp n).choose)
    (ht : t ∈ d.plan.deep) (F w : ℝ → LP.Field E) {hi : 113000 ≤ i}
    (h : Family p (r.slab r.last i hi) (n + 25) r.pool.v F w) :
    Slopes n (fun u => r.pool.v u t) univ (d.p.bond (i + 1)) ∧
      Slopes n (fun u => w u t) univ (d.p.bond (i + 1)) :=
  have e := (slopes hp n).choose_spec h t ht
  ⟨e.1.weaken fee, e.2.weaken fee⟩

lemma flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A} (h : (0 : ℝ) ≤ A := by simp only [slab]; pay []) :
    Slopes k (fun _ (_ : R3) => (0 : E)) univ A := (Slopes.const 0).weaken (by simpa)

lemma residual (ht : t ∈ d.plan.deep) :
    Slopes (high k) (fun u => vortex.res d.L (r.pool.v u t) (r.pool.w u t))
      univ (d.p.tierBudget 113000) := by
  have e u : vortex.res d.L (r.pool.v u t) (r.pool.w u t) = r.inc u t :=
    add_sub_cancel_right _ _
  simp_rw [e]
  exact (affine (d.H t + r.s.base.w t) (r.s.tan.w t) (fun _ hu => (r.inc_ok hu).1.jet ht)
    (fun _ _ => (add_assoc ..).symm)).weaken (by payfund [])

variable [KernelTheory] [Chamber.RealTheory] [Fall.Tax d.p] [Keys d.p k]

lemma fluid_slopes (ht : t ∈ d.plan.deep) :
    Slopes (tier k 170) (fun u => r.pool.v u t) univ (d.p.bond 116001) ∧
    Slopes (tier k 170) (fun u => r.pool.w u t) univ (d.p.bond 116001) :=
  r.dispatch vortex_stable (Keys.vortex (k := k)) ht 0 _ (hi := by decide)
    ⟨fun _ hu => (r.ready hu).drift _ _, fun _ _ => .zero,
      fun _ hu => (r.ready hu).w.background
        (fun z hz => ⟨(r.ready hu).solenoidal z hz, (r.ready hu).low_w z hz⟩),
      fun _ hu => (r.ready hu).lie.w,
      trim r.w_init, fun _ _ => flat, fun _ hz => trim (r.residual hz)⟩

lemma m_slopes (ht : t ∈ d.plan.deep) :
    Slopes (tier k 160) (fun u => r.pool.m u t) univ (d.p.bond 117001) :=
  (r.dispatch covector_stable (Keys.covector (k := k)) ht 0 _ (hi := by decide)
    ⟨fun _ hu => (r.ready hu).drift _ _, fun _ _ => .zero,
      fun _ hu => (r.ready hu).m.background (fun _ _ => trivial), fun _ hu => (r.ready hu).lie.m,
      trim r.m_init, fun _ _ => flat, fun _ hz => trim (r.fluid_slopes hz).1⟩).2

abbrev path (d : Rigging) (k : ℕ) := arid (tier k 159) (d.p.bond 118000)

/-- The differentiated physical equations. -/
lemma ledger : r.pool.Ledger d.L (path d k) d.plan.deep where
  order := show 2 ≤ tier k 159 by tierfee
  ν u _ := (differentiableAt_const _).hasDerivAt
  v := arid_line (fun _ hu => (r.ready hu).v) (fun _ ht => (r.fluid_slopes ht).1)
  w := arid_line (fun _ hu => (r.ready hu).w) (fun _ ht => (r.fluid_slopes ht).2)
  m := arid_line (fun _ hu => (r.ready hu).m) (fun _ => r.m_slopes)
  div _ hu := (r.ready hu).div
  curl _ hu := (r.ready hu).curl
  lie _ hu := (r.ready hu).lie

end Race

lemma arid_zero {n A} : (arid n A).bend 0 :=
  ⟨show |(0 : ℝ)| < 1 by simp, Race.zero_ok, fun _ => rfl⟩

lemma arid_zoom {m n : ℕ} {A B} (h : m ≤ n) (w : A ≤ B) : (arid n A).Zoom (arid m B) :=
  ⟨rfl, h, w, fun _ => id, fun _ hu => hu.2 rfl ▸ arid_zero.interior⟩

/-! ## The gauged tangent and its sharp low estimates -/

namespace Race

abbrev tangent (r : Race d k) := r.pair 0 true
abbrev current (r : Race d k) := r.air 0 true

lemma deriv_init (r : Race d k) : r.tangent.m' d.s = r.q.δ := by
  funext x
  change deriv (fun u => r.pool.m u d.s x) 0 = _
  simp_rw [r.init]
  exact (hasDerivAt_add_smul _ (r.q.m x) (r.q.δ x)).deriv

variable [KernelTheory] [Chamber.RealTheory] [Fall.Tax d.p] [Keys d.p k]
variable (r : Race d k)

lemma flows : r.pool.Flows (euler d.p k) d.L d.plan.deep :=
  r.ledger.flows (arid_zoom (by unfold crudeOrder; tierfee) (by payfund []))

lemma push : r.current.Reg d.L d.plan.deep (tier k 159) (d.p.bond 118000) :=
  r.ledger.push arid_zero

lemma high_pair : r.tangent.High d.L d.plan.deep (tier k 159) (d.p.bond 118000) :=
  r.ledger.high arid_zero

lemma velocity : EqOn r.current.v' (induced d.L r.s.tan.w r.tangent.w') d.plan.deep :=
  r.ledger.current arid_zero (a := r.inc) (fun _ => rfl) (fun t _ x =>
    (hasDerivAt_add_smul _ (r.s.base.w t x) _).const_add (d.H t x))

/-- Zero-initial transports; for gauge and longitude correction. -/
lemma scalar (u : ℝ) (hu : |u| ≤ 1) {F : LP.Field ℝ}
    (hf : Band false d.L d.plan.deep (tier k 157) F (d.p.bond 120000)) :
    let f := passive d.L 0 (r.pool.v u) F d.s 0
    Band true d.L d.plan.deep (tier k 156) f (d.p.bond 120001) ∧
      Passive 0 (r.pool.v u) F f d.plan.deep :=
  (r.ready hu).solve scalar_high Chamber.solve_passive_real (Keys.s (k := k))
    ((Band.zero (r.clip _)).weaken (by pay [])) (hf.down _)

/-- Impulse potential, initially zero. -/
def gauge := r.tangent.gauge r.current d.L d.s 0

lemma gauge_ok : Band true d.L d.plan.deep (tier k 156) r.gauge (d.p.bond 120001) ∧
    Passive 0 (r.pool.v 0) (r.tangent.source r.current) r.gauge d.plan.deep :=
  r.scalar _ zero_ok ((r.high_pair.source r.push).trim (by payfund []))

lemma tangent_span : r.Span 0 d.f true r.gauge := by
  refine r.span zero_ok r.last true _ (r.ledger.pair arid_zero) r.gauge_ok.2
    (r.push.trim (by payfund []) (by tierfee)) (r.high_pair.trim (by payfund []) (by tierfee))
    (r.gauge_ok.1.trim (by payfund [])) Pair.gauge_init one_ok zero_ok ?_ ?_ r.velocity
  · change r.tangent.m' _ = _
    rw [r.deriv_init]
    simp [Plane.atParam]
  · have e : r.s.tan.w = (r.s.pt 1).w + (-1 : ℝ) • (r.s.pt 0).w := by simp [Scan.pt]
    rw [e]
    refine ((r.draft one_ok).add ((r.draft zero_ok).scale (-1))).weaken ?_
    rw [norm_neg]; payfund []

end Race
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
