module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.StowSeed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.High
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowEscape
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Patch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriodExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI
-- for the internal `past`, `clock` helpers
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowEscape

/-!
# Stow: preparing the interior

The first step toward launches is a ready interior cylinder: the seeded
model on the full interior cylinder is high-order, solves vacuum there
and its period map is stable at the launch order. See `Seed.in_ready`
at the end of this file. Also the definitions and framework to extend
readiness to both cylinders and some lemmas for actual launches.

1. Readiness conditions and optics.
2. Propagation for solves with settings globally frozen.
3. Time boxes, read sets and the interior system.
4. Proof of interior preparation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped EO Price

open Set ER Filter Topology E5

@[expose] public section

/-!
## Preparation for launch

We first get both cylinders ready, reset to an exact, smooth-setting,
high-order, linearly stable model.

* `InReady` is obtained by Course.4 and Stow.2.
* `ExtReady` by exterior smoothing and stabilization.
* `Ready`: combined input for the data-to-launch construction.
-/

section

/-- Terminal time on exterior (a little past that needed for tracking).
Block on [start, end]. -/
def finish : ℝ := 0.495

def start (L : ℝ) : ℝ := finish - L

lemma start_add (L : ℝ) : start L + L = finish := sub_add_cancel _ _

/-- Stable seam map. -/
abbrev StableAt (s : Settings) (g : TenF) (m : ℕ) (bc : Wave.Boundary) (a L : ℝ) :=
  (s.eBlock g).Stable m bc (ball 1) a (a + L)

def inRegion (L : ℝ) := {x : X 4 | rad x < 0.5 ∧ x 0 ∈ Ioo 0 L}

/-- Interior-ready hypotheses except constraint and stability. -/
structure InSystem (k : ℕ∞) (L : ℝ) (s : Settings) (g : TenF) (l : ScalF) : Prop where
  cap : s.cap = []
  f : s.f = 0
  reg : s.RegBase ⊤ (tube 1)
  channels : ∃ d > 0, s.Channels ⊤ (inRegion L) d
  time : ∀ c ∈ s.scale, TimeOnly c.act
  log : EqOn l (s.actual g) (E5.box 1 0 L)
  cycle : E5.Cycle k .out 1 0 L s g
  scale : COn ⊤ l (tube 1)
  drift : ∃ d : ℝ, ∀ x, ER.shift L l x = l x + d

def GaugeZero (L : ℝ) (s : Settings) (g : TenF) :=
  ∀ x ∈ tube 1, (s.repeated 0 L).C g x = 0

structure InReady (s : Settings) (g : TenF) (l : ScalF) (L : ℝ) (J : ℕ) : Prop
    extends InSystem (3 * J : ℕ) L s g l where
  stable : StableAt s g J .out 0 L
  decay : Decay 1 0 L s g J
  gauge : GaugeZero L s g

structure ExtReady (s : Settings) (g : TenF) (L : ℝ) (h : Horizon) (M J : ℕ) : Prop where
  cap : s.Cap (start L) L h
  reg : s.RegBase ⊤ (tube 1)
  cycle : E5.Cycle (2 * J : ℕ) .supp 1 (start L) L s g
  stable : StableAt s g (10 * M) .supp (start L) L
  decay : ∀ j : ℕ, 1 ≤ j → j ≤ J → Decay 1 (start L) L s g j

/-- Geometric and compatibility conditions invariant through preparation. -/
structure Base (p : Candidate) (h : Horizon) (q : Orbit) (M J : ℕ) (κ δ : ℝ) : Prop
    extends Size M J κ where
  long : 2 ≤ p.L
  geo : LocalGeo (p.model h) q M κ δ

  horizon : Periodic h p.L
  good : Good (4 * M) p.metric
  periodic : ∀ s, Periodic (p.g s) p.L
  scale : GoodScale ⊤ p.L p.c p.scl
  compatible : Compatible p.s p.e
  extLog : p.e.ell = p.scl .outer

structure Ready (p : Candidate) (h : Horizon) (q : Orbit) (M J : ℕ) (κ δ : ℝ) : Prop
    extends Base p h q M J κ δ where
  inner : InReady p.s (p.g .inner) (p.scl .inner) p.L J
  outer : ExtReady p.e (p.g .outer) p.L h M J

/-- Higher-order, launch-ready total extension of inner field. -/
structure Up (p : Candidate) (J : ℕ) (u : TenF) : Prop where
  agree : EqOn (p.g .inner) u (tube 1)
  ready : InReady p.s u (p.scl .inner) p.L J

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ} {W D : Set (X 4)}

lemma good_upgrade {k l : ℕ∞} (h : Good l p.metric)
    (reg : ∀ a, COn k (p.g a) (tube 1)) : Good k p.metric :=
  { h with good := fun a x hx => ⟨(reg a x hx).tensor, (h.good a x hx).2⟩ }

lemma Seed.base (b : Seed p h q M J κ δ W D) (s : Size M J κ) : Base p h q M J κ δ where
  toSize := s
  long := b.pass.long
  geo := b.geo
  horizon := b.horizon
  good := good_upgrade b.good fun a => (b.pass.reg a).lower (by norm_cast; omega)
  periodic := b.pass.periodic
  scale := b.pass.scale
  compatible := b.pass.compatible
  extLog := b.pass.extLog

namespace Base

variable (b : Base p h q M J κ δ)
include b

lemma pos : 0 < p.L := lt_of_lt_of_le (by norm_num) b.long

lemma clock : p.c ∈ Ioo 0.99 1.01 := b.geo.clock

lemma temporal (a : Side) (x : X 4) (hx : x ∈ tube 1) : Temporal (tensor (p.g a) x) :=
  (b.good.good a x hx).2.self_of_nhds

lemma metric_periodic (a : Side) : Periodic (p.metric a) p.L :=
  fun x => congrArg unpack (b.periodic a x)

end Base

end

/-!
## Optical decay

Numerical side of Course.4. In the interior one needs just order J,
in the exterior levels through 2J+10.
-/

section

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ} {W D : Set (X 4)}

lemma Size.threshold (h : Size M J κ) : 1.22 ≤ (J - 1/2) * κ ∧ (J : ℝ) * κ ≤ 1.27 := by
  constructor <;> price only [h.kappa, h.rate]

namespace Base

/-- Interior rate: `1 - (J - .5) * .95 κ < 0`. -/
lemma inner_rate (b : Base p h q M J κ δ) :
    (J - 1/2) * (-(max (κ - δ) (0.95 * κ)) * p.c) - (-p.c) ≤ 0 := by
  have hj : (1 : ℝ) ≤ J := by price only [b.Mbig, b.Jbig]
  have hl : 1 ≤ (J - 1/2) * max (κ - δ) (0.95 * κ) := by
    price only [hj, b.threshold.1]
  price only [hl, b.scale.rate]

lemma outer_rate (b : Base p h q M J κ δ)
    {j : ℝ} (hj : j ≤ 2 * J + 10) :
    (j - 1/2) * (0.02 * κ * p.c) - p.c ≤ 0 := by
  have hl : (j - 1/2) * (0.02 * κ) ≤ 1 := by
    price only [hj, b.kappa, b.threshold.2]
  price only [hl, b.scale.rate]

end Base

structure Echoes (k : ℕ∞) (L : ℝ) (s : Frozen) : Prop where
  a : COn k s.a (tube 1)
  lam : COn k s.lam (tube 1)
  f : COn k s.f (tube 1)
  pa : Periodic s.a L
  pl : Periodic s.lam L
  pf : Periodic s.f L

def WithLog (s : Frozen) (l : ScalF) (D : Set (X 4)) :=
  EqOn (Raw.z ∘ s.a) (grad4 l) D

namespace Base

variable (b : Base p h q M J κ δ) {s : Frozen}
include b

lemma upper {a : Side} {c lo hi : ℝ} {j : ℝ}
    (he : Echoes 4 p.L s)
    (hz : WithLog s (p.scl a) (tube 1)) (hd : HasDamping s (p.g a) p.L)
    (hj : 1 ≤ j) (hf : Freq (p.metric a) (tube 1) lo hi) (hl : -1 ≤ lo) (hh : hi ≤ 1)
    (hs : ∀ x, shift p.L (p.scl a) x = p.scl a x + c * p.L)
    (hw : (j - 1/2) * hi - c ≤ 0) :
    Wave.UpperRate (s.eWave (p.g a)) j 0 := by
  obtain ⟨n, hp, hn, hd⟩ := hd
  have hg := b.good.of_le (show 4 ≤ _ by have := b.Mbig; norm_cast; omega)
  have ho : s.Optic (p.g a) p.L c lo hi :=
    ⟨b.pos, hg.good _, b.periodic _, he.a, he.lam, he.f, he.pa, he.pl, he.pf,
      ⟨_, (b.scale.reg _).lower le_top, fun x _ => hs x, fun _ hx => hz hx⟩,
      ⟨n, hn, hp, hd⟩, hf, hl, hh⟩
  exact (ho.e_rate ho.e_like (by price only [hj])).mono hw

lemma inner_upper (he : Echoes 4 p.L s)
    (hz : WithLog s (p.scl .inner) (tube 1))
    (hd : HasDamping s (p.g .inner) p.L) :
    Wave.UpperRate (s.eWave (p.g .inner)) J 0 := by
  refine b.upper (lo := -(1.05 * κ) * p.c) (hi := -(max (κ - δ) (0.95 * κ)) * p.c)
    he hz hd (by price only [b.Mbig, b.Jbig]) b.geo.inner
    (by price only [b.kappa, b.clock]) (by price only [b.kappa, b.clock]) ?_ b.inner_rate
  intro x
  simpa only [shift, echo, neg_mul, ← sub_eq_add_neg] using b.scale.shift .inner x

lemma outer_upper (he : Echoes 4 p.L s)
    (hz : WithLog s (p.scl .outer) (tube 1))
    (hd : HasDamping s (p.g .outer) p.L)
    {j : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2 * J + 10) :
    Wave.UpperRate (s.eWave (p.g .outer)) j 0 := by
  refine b.upper (lo := 0.001 * κ * p.c) (hi := 0.02 * κ * p.c)
    he hz hd hj b.geo.outer (by price only [b.kappa, b.clock])
    (by price only [b.kappa, b.clock]) ?_ (b.outer_rate hj')
  intro x
  have h := b.scale.shift .outer (echo .outer (-p.L) x)
  rw [← echo_add, add_neg_cancel, echo_zero, echo, neg_neg] at h
  exact (eq_sub_iff_add_eq.mp h).symm

end Base

variable {s : Settings} {a L : ℝ} {k : ℕ∞}

lemma Echoes.lower {s : Frozen} (h : Echoes k L s) {l : ℕ∞} (hl : l ≤ k) :
    Echoes l L s :=
  {h with a := h.a.lower hl, lam := h.lam.lower hl, f := h.f.lower hl}

lemma echoes_base (hp : s.Periodic L) (hr : s.RegBase k (tube 1)) :
    Echoes k L s.base where
  a := hr.cOn_a
  lam := by rw [Settings.lam_zero hp.Lambda]; exact fun _ _ => contDiffAt_const
  f := hr.f
  pa x := congrFun hp.base_a x
  pl := by rw [Settings.lam_zero hp.Lambda]; exact fun _ => rfl
  pf x := congrFun hp.f x

lemma echoes_repeated (hp : s.Periodic L) (hr : s.RegBase k (tube 1))
    {d : ℝ} (hs : s.Seamed ⊤ W d a L)
    {g : TenF} (hg : Periodic g L) :
    Echoes k L ((s.repeated a L).freeze g) := by
  have hl := (hp.rep_link a hs.pos).freeze (.of_eq (funext hg))
  refine ⟨hs.a_reg hr g, ?_, hs.f_reg hr g, congrFun hl.a.shift_eq,
    congrFun hl.lam.shift_eq, congrFun hl.f.shift_eq⟩
  rw [hp.rep_lam]
  exact fun _ _ => contDiffAt_const

lemma echoes_piece {bc : Wave.Boundary} {b : ℝ} {g : TenF}
    (h : Piece k bc 1 a b L s g) : Echoes k L ((s.repeated a L).freeze g) := by
  obtain ⟨_, _, he⟩ := h.seamed
  exact echoes_repeated h.periodic h.base he h.periodic_g

lemma box_eq (a L : ℝ) : E5.box 1 a L = slab (Icc a (a + L)) :=
  Set.ext fun _ => and_comm

lemma box_interior {x : X 4} (ht : x 0 ∈ Ioo a (a + L)) (hr : rad x < 1) :
    x ∈ interior (E5.box 1 a L) := by
  rw [box_eq, mem_interior_iff_mem_nhds]
  exact inter_mem
    (continuous_rad.continuousAt (Iic_mem_nhds hr))
    ((continuous_apply 0).continuousAt (Icc_mem_nhds ht.1 ht.2))

lemma radius : (1 : ℝ) ∈ Ioo 0 Real.pi :=
  ⟨zero_lt_one, by linarith [Real.two_le_pi]⟩

lemma capOnly (hc : s.Cap a L h) : E5.CapOnly s :=
  ⟨hc.gauge, hc.constraint, hc.scale⟩

lemma damping_congr {s u : Frozen} (ha : u.a = s.a)
    {g : TenF} (h : HasDamping s g L) :
    HasDamping u g L := by
  simpa only [HasDamping, Frozen.Damped, Frozen.C, ha] using h

namespace Base

variable (b : Base p h q M J κ δ)
include b

lemma capRange (x : X 4) : h x < 0.5 :=
  (b.geo.null.range x trivial).2.trans (by norm_num)

lemma capRoom : tailRoom a p.L h ⊆ interior (E5.box 1 a p.L) := by
  intro x hx
  exact box_interior hx.1
    ((sub_neg.mp hx.2).trans ((b.capRange x).trans (by norm_num)))

lemma capPiece (hc : p.e.Cap a p.L h) (hr : p.e.RegBase k (tube 1))
    (hg : COn k (p.g .outer) (tube 1)) :
    Piece k .supp 1 a (a + p.L) p.L p.e (p.g .outer) where
  end_eq := rfl
  pos := b.pos
  periodic := hc.periodic
  ends := by rw [Settings.ScaleEnds, hc.scale]; exact fun _ => nofun
  base := hr
  channels := by
    obtain ⟨_, hd, hw⟩ := hc.channels
    exact ⟨_, hd, hw.enlarge b.capRoom⟩
  radius := radius
  rim := (b.good.side .outer).rim_clock
  exterior := fun _ => hc.scale
  field := hg
  temporal := b.temporal .outer
  periodic_g := b.periodic _

lemma ext_base_upper (hp : p.e.Periodic p.L) (hr : p.e.RegBase 4 (tube 1))
    (hd : HasDamping p.e.base (p.g .outer) p.L)
    {j : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2 * J + 10) :
    Wave.UpperRate (p.e.base.eWave (p.g .outer)) j 0 := by
  apply b.outer_upper (echoes_base hp hr) _ hd hj hj'
  rw [← b.extLog]
  exact fun _ _ => rfl

variable (hc : p.e.Cap a p.L h)
    (pc : Piece k .supp 1 a (a + p.L) p.L p.e (p.g .outer))
    (hd : HasDamping p.e.base (p.g .outer) p.L)
include hc pc hd

lemma cap_upper (hk : 4 ≤ k) {j : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2 * J + 10) :
    Wave.UpperRate (((p.e.repeated a p.L).freeze (p.g .outer)).eWave (p.g .outer)) j 0 := by
  apply b.outer_upper ((echoes_piece pc).lower hk) _
    (damping_congr (hc.freeze_a _) hd) hj hj'
  rw [← b.extLog, WithLog, hc.freeze_a]
  exact fun _ _ => rfl

lemma cap_decay (hk : 102 ≤ k) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2 * J + 10) :
    E5.Decay 1 a p.L p.e (p.g .outer) j := by
  have hk4 : 4 ≤ k := le_trans (by decide) hk
  exact (pc.e (l := 100) hk).decay le_rfl (b.cap_upper hc pc hd hk4 (by price only [hj])
    (by price only [hj']))

end Base

end

/-!
## Propagation for global frozen solves

* Climb, Passage: high regularity propagation to the boundary;
  periodic clearing outside a work patch, for regularity or supported waves.
* Solve: smooth settings, with physical parameters. Criteria for propagation
  of vanishing constraint and for vacuum, up to the boundary.
-/

/-!
### Climbing to high order
-/

section
open Wave

variable {L : ℝ} {s : Frozen} {x : X 4} {g : TenF} {B D W : Set (X 4)} {n : ℕ}

/-- Qualitative hypothesis for propagation of regularity. -/
structure Climb (n : ℕ) (s : Frozen) (g : TenF) (D : Set (X 4)) : Prop where
  order : 16 ≤ n
  data : COn n s.data D
  low : COn 10 g D
  temporal : ∀ x ∈ D, Temporal (tensor g x)
  solves : ∀ x ∈ D, s.F g x = 0

namespace Climb
variable (h : Climb n s g D)
include h

lemma level : (16 : ℕ∞) ≤ n := by exact_mod_cast h.order

lemma eq (hx : x ∈ D) : pds [0, 0] g x = s.qeq.acc g x :=
  sub_eq_zero.mp ((s.F_eq_acc (h.temporal x hx)
    ((h.low x hx).lower (by decide))).symm.trans (h.solves x hx))

lemma eq_near : ∀ᶠ y in 𝓝[D] x, pds [0, 0] g y = s.qeq.acc g y :=
  eventually_mem_nhdsWithin.mono fun _ => h.eq

lemma safe (hx : x ∈ D) : Energy.SafeAt n s.qeq x (jet g (pd 0 g) x) := by
  have ht := h.temporal x hx
  have reg := Frozen.qeq_reg (h.data x hx) ht
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by simp
  refine ⟨(reg.wp.eventually hn).and ?_, (reg.low _ rfl).eventually hn⟩
  filter_upwards [continuousAt_snd.eventually (temporal_eventually ht)] with _z hz
  exact wp_good hz

lemma descends (hx : x ∈ D) (hf : PastFace (tensor g x) D x)
    (hb : ¬ Energy.Gains n s.qeq g D x)
    (hg : ∀ y ∈ interior D, y ∉ B → HAt n g y) :
    Descends (tensor g x) B x := by
  have ht := h.temporal x hx
  have hd : Descends (wpOf (tensor g x)).metric B x := by
    have he : s.qeq.wp (x, g x) = wpOf (tensor g x) := rfl
    rw [← he]
    exact Energy.descends_high h.level hx (he.symm ▸ past ht hf) (h.low x hx)
      (h.safe hx) h.eq_near hb
      (eventually_mem_nhdsWithin.mono fun y hy hby => hlAt_coe.mpr (hg y hy hby))
  exact fun F hF => hd F (fun f hf => clock ht (hF f hf))

lemma gains (hx : x ∈ D) (hf : PastFace (tensor g x) D x)
    (hg : ∀ y ∈ interior D, HAt n g y) : Energy.Gains n s.qeq g D x := by
  by_contra hb
  have hz := h.descends (B := ∅) hx hf hb (fun y hy _ => hg y hy) ∅ (by simp)
  simp at hz

lemma gains_bottom (hx : x ∈ D)
    (hf : ∃ t : Set (X 4), PastFace (tensor g x) t x ∧
      ∀ᶠ y in 𝓝 x, y ∈ D ↔ y ∈ t ∧ x 0 ≤ y 0)
    {d : YData (Ten ℝ)}
    (h₁ : HAt n d.1 x.tail) (h₂ : HAt (n - 1) d.2 x.tail)
    (hm : ∀ᶠ y in 𝓝[D] x, y 0 = x 0 → jet g (pd 0 g) y = d.jet y.tail) :
    Energy.Gains n s.qeq g D x := by
  obtain ⟨t, ht, he⟩ := hf
  refine Energy.bottom_high h.level hx ⟨t, ?_, he⟩ ((h.low x hx).lower (by decide))
    (h.safe hx) h.eq_near (hlAt_coe.mpr h₁) ?_ hm
  · have em : s.qeq.wp (x, g x) = wpOf (tensor g x) := rfl
    rw [em]
    exact past (h.temporal x hx) ht
  · simpa using hlAt_coe.mpr h₂

end Climb

lemma hNear_of_gains (h : ∀ x ∈ D, Energy.Gains n s.qeq g D x) : HNear n g D := by
  refine hNear_iff.mpr fun x hx => ?_
  obtain ⟨_, hv, he⟩ := h x hx
  exact ⟨_, hlAt_coe.mp hv.high, he.mono fun _ e => congrFun e none⟩

/-- Geometric certificate used to clear failure sets. -/
structure Passage (L : ℝ) (g : TenF) (W : Set (X 4)) : Prop where
  pos : 0 < L
  height : ∃ f : X 4 → ℝ, Periodic f L ∧
    ∀ x ∈ tube 1, x ∉ interior W → ClockAt (tensor g x) f x
  past : ∀ x ∈ tube 1, PastFace (tensor g x) (tube 1) x

namespace Passage
variable (p : Passage L g W)
include p

lemma clear (hb : B ⊆ tube 1) (hw : ∀ x ∈ interior W, x ∉ B)
    (hp : Periodic (fun x => x ∈ B) L)
    (hd : ∀ x ∈ tube 1, PastFace (tensor g x) (tube 1) x → x ∈ closure B →
      Descends (tensor g x) (closure B) x) :
    ∀ x, x ∉ B := by
  obtain ⟨_, hf, hc⟩ := p.height
  have hsub := closure_minimal hb (tube_closed _)
  have he : closure B = ∅ := by
    have compact := (PeriodCompact.tube p.pos 1).subset hsub isClosed_closure hp.closure_mem
    have dis : closure B ⊆ (interior W)ᶜ :=
      closure_minimal (fun x hx hxw => hw x hxw hx) isOpen_interior.isClosed_compl
    exact empty_of_height p.pos compact.compact compact.periodic hf
      (fun _ hx => hc _ (hsub hx) (dis hx))
      (fun x hx => (hd x (hsub hx) (p.past _ (hsub hx)) hx).noTop)
  exact fun _ hx => notMem_empty _ (he ▸ subset_closure hx)

lemma vanishes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : X 4 → E} (hp : Periodic u L) (hz : ∀ x ∈ interior W, u x = 0)
    (h : HomOn g u (tube 1)) :
    ∀ x ∈ tube 1, u x = 0 := by
  intro x hx
  by_contra hn
  refine p.clear (B := tube 1 ∩ {x | u x ≠ 0}) inter_subset_left
    (fun y hy hb => hb.2 (hz y hy)) ?_ (fun _ hy hf hb => h.descends hy hb hf) x ⟨hx, hn⟩
  intro y
  change (rad _ ≤ 1 ∧ u _ ≠ 0) = (rad y ≤ 1 ∧ u y ≠ 0)
  rw [hp y, show rad (y + X.cons L 0) = rad y from rad_echo .inner L y]

end Passage

lemma periodic_HAt {t : X 4} (hp : Function.Periodic g t) :
    Function.Periodic (HAt n g) t := by
  have step {v y : X 4} (pv : Function.Periodic g v) (h : HAt n g (y + v)) : HAt n g y := by
    rw [← funext pv]
    exact h.comp_smooth (g := (· + v)) (contDiffAt_id.add contDiffAt_const)
      (by simp [Function.Injective])
  exact fun x => propext ⟨step hp, fun h => step hp.neg (by simpa using h)⟩

private lemma high_interior (hx : x ∈ interior D)
    (h : Energy.Gains n s.qeq g D x) : HAt n g x := by
  obtain ⟨_, hv, he⟩ := h
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at he
  exact (hlAt_coe.mp hv.high).congr (he.symm.mono fun _ e => congrFun e none)

/-- Course.4 regularity upgrade. -/
lemma Passage.high (p : Passage L g W) (hp : Periodic g L)
    (h : Climb n s g (tube 1)) (hw : ∀ x ∈ interior W, HAt n g x) :
    HNear n g (tube 1) := by
  suffices ∀ x ∈ interior (tube 1), HAt n g x from
    hNear_of_gains fun x hx => h.gains hx (p.past _ hx) this
  let B := interior (tube 1) ∩ {x | ¬ HAt n g x}
  have hd : ∀ x ∈ interior (tube 1), x ∉ closure B → HAt n g x :=
    fun _ hx hn => by_contra fun hb => hn (subset_closure ⟨hx, hb⟩)
  intro x hx
  by_contra hb
  refine p.clear (B := B) (fun _ hy => interior_subset hy.1)
    (fun _ hy hz => hz.2 (hw _ hy)) ?_ ?_ x ⟨hx, hb⟩
  · intro y
    simp only [B, tube_interior, mem_inter_iff, mem_ofPred_eq, periodic_HAt (n := n) hp y,
      show rad (y + X.cons L 0) = rad y from rad_echo .inner L y]
  · intro y hy hf hb
    refine h.descends hy hf ?_ hd
    intro hg
    obtain ⟨_, ⟨hz, hb⟩, hg'⟩ :=
      ((mem_closure_iff_frequently.mp hb).and_eventually hg.eventually).exists
    exact hb (high_interior hz hg')

end

/-!
### Global smooth settings for a launch (actual or model)

In the regularity, propagation and vacuum arguments we work with frozen
equations globally, not blockwise. We never need Ω-inverse bounds or
uniform hyperbolicity of the physical metric.

The propagation and vacuum criteria here work up to the boundary by
classical closure. In particular, identities involving actual scale need
only hold within the domain; the total extensions can be arbitrary
subject to regularity.
-/

section

structure Frame (s : Frozen) (l : ScalF) (Λ : ℝ) (D : Set (X 4)) : Prop where
  a : COn ⊤ s.a D
  lam : COn ⊤ s.lam D
  f : COn ⊤ s.f D
  scale : COn ⊤ l D
  z : EqOn (Raw.z ∘ s.a) (grad4 l) D
  match_lam : ∀ x ∈ D, s.lam x = Λ * Real.exp (2 * l x)

structure Solve (s : Frozen) (l : ScalF) (Λ : ℝ) (g : TenF) (D : Set (X 4)) : Prop
    extends Frame s l Λ D where
  low : COn 10 g D
  temporal : ∀ x ∈ D, Temporal (tensor g x)
  solves : ∀ x ∈ D, s.F g x = 0

variable {s : Frozen} {l : ScalF} {Λ : ℝ} {g : TenF} {D S : Set (X 4)} {x : X 4}

lemma Frame.data (h : Frame s l Λ D) : COn ⊤ s.data D :=
  fun _ hx => Frozen.data_cAt ((h.a _ hx).lower le_top) (h.lam _ hx) (h.f _ hx)

lemma Frame.mono (h : Frame s l Λ D) (hs : S ⊆ D) : Frame s l Λ S :=
  ⟨fun x hx => h.a x (hs hx), fun x hx => h.lam x (hs hx), fun x hx => h.f x (hs hx),
    fun x hx => h.scale x (hs hx), h.z.mono hs,
    fun x hx => h.match_lam x (hs hx)⟩

namespace Solve

variable (h : Solve s l Λ g D)
include h

lemma mono (hs : S ⊆ D) : Solve s l Λ g S :=
  ⟨h.toFrame.mono hs, fun x hx => h.low x (hs hx), fun x hx => h.temporal x (hs hx),
    fun x hx => h.solves x (hs hx)⟩

lemma climb {n : ℕ} (hn : 16 ≤ n) : Climb n s g D :=
  ⟨hn, h.data.lower le_top, h.low, h.temporal, h.solves⟩

lemma regOn : s.RegOn g D :=
  ⟨h.temporal, h.low.lower (by decide), h.a.lower le_top, h.lam.lower le_top, h.f.lower le_top⟩

lemma c_high : COn 2 (s.C g) D :=
  fun x hx => Frozen.C_cAt ((h.low x hx).lower (by decide)) (h.temporal x hx)
    ((h.a x hx).lower le_top)

lemma gauge_wave (hd : D ⊆ closure (interior D)) (hf : EqOn s.f 0 D) :
    HomOn g (s.C g) D := by
  apply h.regOn.c_hom h.c_high
  intro x hx
  rw [s.cF_eq_acc (h.temporal x hx) (h.c_high x hx), sub_eq_zero]
  have wp : CAt 0 (s.cWave g) x :=
    Frozen.cWave_cAt ((h.low x hx).lower (by decide)) (h.temporal x hx)
      ((h.a x hx).lower le_top)
  have dd : CAt 0 (pd 0 (pd 0 (s.C g))) x := (h.c_high x hx).pds [0, 0] (by decide)
  refine tendsto_nhds_unique_of_frequently_eq dd.continuousAt
    (wp.acc (h.c_high x hx)).continuousAt ?_
  refine (mem_closure_iff_frequently.mp (hd hx)).mono fun y hi => ?_
  have hy := interior_subset hi
  have hs : ∀ᶠ z in 𝓝 y, z ∈ D := mem_interior_iff_mem_nhds.mp hi
  have ht := h.temporal _ hy
  exact sub_eq_zero.mp ((s.cF_eq_acc ht (h.c_high _ hy)).symm.trans
    (Frozen.propagate ((h.low _ hy).lower (by decide)) (h.regOn.aux _ hy) ht
      ((h.scale _ hy).lower le_top) (hs.mono fun _ hz => h.z hz)
      (hs.mono h.match_lam) (hs.mono fun _ hz => hf hz) (hs.mono h.solves)))

lemma vacuum (hx : x ∈ D) (hd : x ∈ closure (interior S))
    (hs : S ⊆ D) (hf : EqOn s.f 0 S) (hc : EqOn (s.C g) 0 S) :
    ric (tensor (physical l g)) x = Λ • tensor (physical l g) x := by
  have hm : MetricAt (0 + 2) (tensor (physical l g)) x :=
    physical_metricAt (h.regOn.field x hx) (h.temporal x hx).lorentz.det
      ((h.scale x hx).lower le_top)
  refine tendsto_nhds_unique_of_frequently_eq (ric_reg hm.reg hm.det).continuousAt
    (hm.reg.continuousAt.const_smul Λ) ?_
  refine (mem_closure_iff_frequently.mp hd).mono fun y hi => ?_
  have hy := interior_subset hi
  have hu : ∀ᶠ z in 𝓝 y, z ∈ S := mem_interior_iff_mem_nhds.mp hi
  have yd := hs hy
  refine (Frozen.vacuum_iff (h.regOn.field _ yd) (h.temporal _ yd)
    ((h.a _ yd).lower le_top) ((h.scale _ yd).lower le_top)
    (hu.mono fun _ hz => h.z (hs hz)) (h.match_lam _ yd)
    (hf hy) (hc hy) ?_).mp (h.solves _ yd)
  have hz : s.C g =ᶠ[𝓝 y] 0 := hu.mono fun _ hz => hc hz
  funext i
  exact (pd_congr i hz).trans (pd_const _ _)

end Solve

end

/-! ## Single extension from local extensions -/

section

variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : X d → E} {s : Set (X d)}

open scoped Manifold

/-- Single extension with local regularity everywhere. -/
lemma extend_HNear (h : HNear n f s) (hs : IsClosed s) (hn : d < 2 * n) :
    ∃ g, (∀ x, HAt n g x) ∧ EqOn g f s := by
  have (x : s) : ∃ t ∈ 𝓝 (x : X d), ∃ g, HOn n g t ∧ EqOn f g (s ∩ t) := h x x.property
  choose t ht g hg he using this
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, X d) hs
    (fun x => interior (t x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (ht ⟨x, hx⟩)⟩)

  refine ⟨fun x => ∑ᶠ i, ρ i x • g i x, ?_, ?_⟩
  · intro x
    have hr (i) : CAt n (ρ i) x :=
      (contMDiff_iff_contDiff.mp (ρ i).contMDiff).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hy : HAt n (∑ i ∈ ρ.fintsupport x, fun y => ρ i y • g i y) x := by
      refine hAt_sum (fun i hi => (hr i).hAt.smul_field ((hg i).hAt ?_) hn)
      exact mem_interior_iff_mem_nhds.mp (hρ i ((ρ.mem_fintsupport_iff x i).mp hi))
    apply hy.congr
    filter_upwards [ρ.eventually_finsupport_subset x] with y h
    rw [Finset.sum_apply]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro i hi
    exact h ((ρ.mem_finsupport ..).mpr (left_ne_zero_of_smul hi))
  · intro x hx
    refine ρ.finsum_smul_mem_convex hx (fun i hi => ?_) (convex_singleton (f x))
    exact (he i ⟨hx, interior_subset (hρ i (subset_tsupport _ hi))⟩).symm

end

/-!
## Boxes, read sets and the interior system

Time boxes and spacetime cylinder high extension helper. Support-sensitive
comparison (Reads). The `InSystem` is a periodic interior solve with its
channel laws; build its global frozen parameters, transfer the system to
high extensions.
-/

/-!
### Time boxes
-/

section

variable {x : X 4} {a b t L : ℝ} {k : ℕ∞}

abbrev cell (a L : ℝ) := E5.box 1 a L

lemma tick_tube : x + X.cons t 0 ∈ tube 1 ↔ x ∈ tube 1 :=
  echo_tube (s := .inner)

lemma tube_periodic : Periodic (fun x => x ∈ tube 1) L :=
  fun _ => propext tick_tube

lemma box_thick (h : 0 < L) : cell a L ⊆ closure (interior (cell a L)) :=
  (unit_cylDomain.regular_cyl (lt_add_of_pos_right a h)).symm.subset

lemma box_compact : IsCompact (cell a L) := unit_cylDomain.compact_cyl _ _

lemma box_subset : cell a L ⊆ tube 1 := fun _ hx => hx.2

lemma cover_int (h : 0 < L) (a : ℝ) (hx : x ∈ tube 1) :
    ∃ i : ℤ, ∃ y ∈ cell a L, x = y + X.cons (i * L) 0 := by
  obtain ⟨i, y, hy, rfl⟩ := exists_base a h x
  exact ⟨i, y, ⟨⟨hy.1, hy.2.le⟩, tick_tube.mp hx⟩, rfl⟩

lemma block_index {r : ℝ} (h : 0 < L) (hr : 0 ≤ r) :
    ∃ j : ℕ, j * L ≤ r ∧ r < j * L + L := by
  refine ⟨⌊r / L⌋₊, (le_div_iff₀ h).mp (Nat.floor_le (by positivity)), ?_⟩
  simpa [add_mul] using (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (r / L))

lemma tick_back : x - X.cons t 0 ∈ tube 1 ↔ x ∈ tube 1 := by
  rw [sub_eq_add_neg, ← tick_neg, tick_tube]

lemma cover_right (h : 0 < L) (hx : x ∈ tube 1) (ht : 0 ≤ x 0) :
    ∃ i : ℕ, ∃ y ∈ cell 0 L, x = y + X.cons (i * L) 0 := by
  obtain ⟨i, ha, hb⟩ := block_index h ht
  refine ⟨i, _, ⟨?_, tick_back.mpr hx⟩, (sub_add_cancel ..).symm⟩
  rw [Pi.sub_apply, X.cons_zero, zero_add]
  exact ⟨sub_nonneg.mpr ha, sub_le_iff_le_add'.mpr hb.le⟩

section
variable {E : Type} {u v : X 4 → E}

lemma periodic_box (h : 0 < L) (hu : Periodic u L) (hv : Periodic v L)
    (e : EqOn u v (cell a L)) : EqOn u v (tube 1) := by
  intro x hx
  obtain ⟨i, y, hy, rfl⟩ := cover_int h a hx
  exact ((hu.int_mul i y).trans (e hy)).trans (hv.int_mul i y).symm

lemma tick_cons (a L : ℝ) (x : X 3) : X.cons a x + X.cons L 0 = X.cons (a + L) x := by
  rw [← X.cons_add, add_zero]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma shift_tube (hu : COn k u (tube 1)) (t : ℝ) : COn k (shift t u) (tube 1) :=
  fun _ hx => (shift_cAt_iff ..).mpr (hu _ (tick_tube.mpr hx))

lemma periodic_reg (h : 0 < L) (hp : Periodic u L)
    (hu : COn k u (cell a L)) : COn k u (tube 1) := by
  intro x hx
  obtain ⟨i, y, hy, rfl⟩ := cover_int h a hx
  rw [← shift_cAt_iff, show shift (i * L) u = u from funext (hp.int_mul i)]
  exact hu y hy

lemma jets_seam (hu : COn k u (tube 1)) (hs : EqOn (shift L u) u (tube 1)) :
    Wave.JetsSeam k (ball 1) a (a + L) u := by
  intro w hw x hx
  have ht : X.cons a x ∈ tube 1 := tube_mem_cons.mpr hx
  rw [← tick_cons]
  change _ = shift L (pds w u) _
  rw [← pds_shift]
  exact pds_eq_boundary (tube_thick zero_lt_one ht)
    (eventually_mem_nhdsWithin |>.mono fun _ hy => (hs hy).symm)
    _ ((hu _ ht).lower hw) ((shift_tube hu L _ ht).lower hw)

lemma periodic_high [FiniteDimensional ℝ E] (h : 0 < L) (hp : Periodic u L)
    {n m : ℕ} (hn : m + 3 ≤ n) (hu : HNear n u (tube 1)) :
    ∃ v, EqOn u v (tube 1) ∧ Periodic v L ∧ COn m v (tube 1) := by
  obtain ⟨w, hw, he⟩ := extend_HNear hu (tube_closed _) (by omega)
  have hr : COn m w (tube 1) := fun x _ => (hw x).cAt (by omega)
  have hc : Wave.CylReg m .out (ball 1) 0 (0 + L) w :=
    ⟨fun x hx => hr x hx.2, nofun⟩
  have hs : EqOn (shift L w) w (tube 1) :=
    fun x hx => ((he (tick_tube.mpr hx)).trans (hp x)).trans (he hx).symm
  obtain ⟨v, hv, ev, pv⟩ := hc.periodic unit_cylDomain (lt_add_of_pos_right 0 h) (jets_seam hr hs)
  rw [add_sub_cancel_left] at pv
  exact ⟨v, periodic_box h hp pv ((he.symm.mono box_subset).trans ev.symm),
    pv, periodic_reg h pv hv.smooth⟩

end

end

/-! ### Bottom jets -/

section
open Wave
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X 4 → E}

lemma ball_thick : ball 1 ⊆ closure (interior (ball 1)) := by
  rw [unit_cylDomain.lip.closure_interior]
  exact subset_closure

lemma jet_slice {a : ℝ} {y : X 3} {d : YData E} (hy : y ∈ ball 1)
    (hr : CAt 1 u (X.cons a y)) (hd : CAt 1 d.1 y)
    (hz : slice u a =ᶠ[𝓝[ball 1] y] d.1) (hv : pd 0 u (X.cons a y) = d.2 y) :
    jet u (pd 0 u) (X.cons a y) = d.jet y := by
  rw [← jet_ydata hr.diff1]
  funext i
  rcases i with _|i
  · exact hz.eq_of_nhdsWithin hy
  cases i using Fin.cases with
  | zero => exact hv
  | succ i => exact pd_eq_boundary (ball_thick hy) hz i (cAt_slice hr) hd

lemma jet_zero_slice {a : ℝ} {y : X 3} (hy : y ∈ ball 1)
    (hr : CAt 1 u (X.cons a y))
    (hz : slice u a =ᶠ[𝓝[ball 1] y] 0) (hv : pd 0 u (X.cons a y) = 0) :
    jet u (pd 0 u) (X.cons a y) = 0 := by
  rw [jet_slice (d := 0) hy hr contDiffAt_const hz hv]
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact pd_const _ _

end

/-!
### Read patches

Jet comparisons within arbitrary patches; outputs and their variations are
unchanged as fields if inputs have matching jets on the patch.
-/

section

variable {D S : Set (X 4)} {g v g' v' : TenF}

structure Same (D : Set (X 4)) (g g' : TenF) : Prop where
  eq : EqOn g g' D
  input : ∀ f : Frozen, EqOn (f.input g) (f.input g') D

lemma same (hd : D ⊆ closure (interior D))
    (hg : COn 2 g D) (hg' : COn 2 g' D) (e : EqOn g g' D) : Same D g g' := by
  refine ⟨e, fun f x hx => ?_⟩
  exact Frozen.input_eq_of_jets (fun w hw => pds_eq_boundary (hd hx)
    (eventually_mem_nhdsWithin |>.mono fun _ hy => e hy) w
    ((hg _ hx).lower hw) ((hg' _ hx).lower hw)) rfl

lemma Same.refl : Same D g g := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma Same.f (h : Same D g g') (s : Frozen) : EqOn (s.F g) (s.F g') D :=
  fun _ hx => Frozen.F_eq_of_input (h.input _ hx)

structure Readable {E Y : Type} [Zero E] [Zero Y]
    (D : Set (X 4)) (r : (X 4 → E) → Y) : Prop where
  congr : ∀ {u v}, EqOn u v D → r u = r v
  zero : r 0 = 0

lemma Readable.vanish {E Y : Type} [Zero E] [Zero Y] {r : (X 4 → E) → Y}
    (h : Readable D r) {u} (hz : EqOn u 0 D) : r u = 0 :=
  (h.congr hz).trans h.zero

structure Reads (D : Set (X 4)) (s : Law) : Prop where
  ia : Readable D s.ia
  ilog : Readable D s.ilog
  ic : Readable D s.ic
  cap : Readable D s.cap

namespace Reads
variable {s : Law} (h : Reads D s) (e : Same D g g')

section
include h e

lemma pre : s.pre g = s.pre g' := by
  simp only [Law.pre, h.ia.congr e.eq, h.ilog.congr e.eq, h.cap.congr e.eq]

lemma c : EqOn (s.C g) (s.C g') D := by
  rw [Law.C, Law.C, h.pre e]
  exact fun _ hx => congrArg (fun j => j.C j.u) (e.input (s.pre g') hx)

lemma freeze : s.freeze g = s.freeze g' := by
  simp only [Law.freeze, h.pre e, h.ic.congr (h.c e)]

lemma input : EqOn ((s.freeze g).input g) ((s.freeze g').input g') D := by
  rw [h.freeze e]
  exact e.input _

lemma f : EqOn (s.F g) (s.F g') D :=
  fun _ hx => Frozen.F_eq_of_input (h.input e hx)

variable (d : Same D v v')
include d

lemma varPre : s.varPre g v = s.varPre g' v' := by
  simp only [Law.varPre, h.pre e, h.ia.congr d.eq, h.ilog.congr d.eq, h.cap.congr d.eq]

lemma linC : EqOn (s.linC g v) (s.linC g' v') D := by
  intro x hx
  simp only [Law.linC, h.pre e, h.varPre e d, Frozen.varC, e.input _ hx, d.input _ hx]

lemma varFreeze : s.varFreeze g v = s.varFreeze g' v' := by
  simp only [Law.varFreeze, h.varPre e d, h.cap.congr d.eq, h.ic.congr (h.linC e d)]

lemma linF : EqOn (s.linF g v) (s.linF g' v') D := by
  intro x hx
  simp only [Law.linF, h.freeze e, h.varFreeze e d, Frozen.varF, e.input _ hx, d.input _ hx]

end

include h

lemma varPre_zero (g : TenF) : s.varPre g 0 = 0 := by
  simp only [Law.varPre, h.ia.zero, h.ilog.zero, h.cap.zero, Pi.zero_apply, mul_zero]
  rfl

lemma linC_zero (g : TenF) : s.linC g 0 = 0 := by
  funext x
  rw [Law.linC, h.varPre_zero, Frozen.varC, Frozen.input_zero]
  exact (Inp.linC_linear _ _).map_zero

lemma varFreeze_zero (g : TenF) : s.varFreeze g 0 = 0 := by
  simp only [Law.varFreeze, h.varPre_zero, h.cap.zero, h.linC_zero, h.ic.zero, sub_zero]
  rfl

end Reads

section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {cs : List (Channel ι E)} {k : ℕ∞} {d t L : ℝ}

private lemma readable_single (h : ChannelsOn k S d cs) (hs : S ⊆ D) :
    Readable D (response cs) :=
  ⟨fun e => h.congr (e.mono hs), response_zero _⟩

private lemma readable_repeat (h : ChannelsOn k S d cs) (hs : S ⊆ D)
    (hp : Periodic (fun x => x ∈ D) L) :
    Readable D (responseRep t L cs) := by
  constructor
  · intro u v e
    funext x
    let r := shiftBlock t L x
    have pr : Periodic (fun x => x ∈ D) r := hp.int_mul _
    have er : EqOn (shift r u) (shift r v) S :=
      fun y hy => e ((pr y).mpr (hs hy))
    exact congrFun (h.congr er) _
  · exact funext fun _ => congrFun (response_zero cs) _

variable {s : Settings}

lemma reads_single (h : s.Channels k S d) (hs : S ⊆ D) :
    Reads D s.law :=
  ⟨readable_single h.auxCh_on hs, readable_single h.scale_on hs,
   readable_single h.constraint_on hs, readable_single h.cap_on hs⟩

lemma reads_repeat (h : s.Channels k S d) (hs : S ⊆ D)
    (hp : Periodic (fun x => x ∈ D) L) :
    Reads D (s.repeated t L) :=
  ⟨readable_repeat h.auxCh_on hs hp, ⟨fun _ => rfl, rfl⟩,
   readable_repeat h.constraint_on hs hp, readable_repeat h.cap_on hs hp⟩

end

end

/-!
### The one-cylinder interior model
-/

section

lemma gradient_bias (l : ScalF) (d : ℝ) : grad4 (fun x => l x + d) = grad4 l := by
  funext x i
  simp [grad4, pd]

abbrev intFrozen (L : ℝ) (s : Settings) (g : TenF) := (s.repeated 0 L).freeze g

variable {L : ℝ} {s : Settings} {g : TenF} {l : ScalF} {k : ℕ∞}

lemma inRegion_cell : inRegion L ⊆ interior (cell 0 L) := by
  rintro x ⟨hx, ht⟩
  exact box_interior (by simpa only [zero_add]) (hx.trans (by norm_num))

lemma inRegion_tube : inRegion L ⊆ tube 1 :=
  inRegion_cell.trans (interior_subset.trans box_subset)

namespace InSystem

variable (h : InSystem k L s g l)
include h

lemma seamed : ∃ d > 0, s.Seamed ⊤ (inRegion L) d 0 L := by
  obtain ⟨_, hd, hc⟩ := h.channels
  exact ⟨_, hd, h.cycle.period, fun x hx => (zero_add L).symm ▸ hx.2, hc, h.cycle.ends⟩

lemma actual : COn ⊤ (s.actual g) (tube 1) := by
  obtain ⟨_, _, hc⟩ := h.channels
  exact fun x hx => (hc.actual_cAt g (h.reg.ell x hx)).lower le_top

lemma grad_actual : EqOn (grad4 (s.actual g)) (grad4 l) (cell 0 L) :=
  grad4_eqOn (box_thick h.cycle.period)
    (fun x hx => (h.actual x hx.2).lower le_top)
    (fun x hx => (h.scale x hx.2).lower le_top) h.log.symm

lemma echoes : Echoes ⊤ L (intFrozen L s g) := by
  obtain ⟨_, _, hc⟩ := h.seamed
  exact echoes_repeated h.cycle.periodic h.reg hc h.cycle.periodic_g

lemma grad_periodic : Periodic (grad4 l) L := by
  obtain ⟨d, hd⟩ := h.drift
  have : ER.shift L (grad4 l) = grad4 l := by
    rw [← grad4_shift, funext hd, gradient_bias]
  exact congrFun this

lemma a_cell {x : X 4} (hx : x ∈ cell 0 L) :
    (intFrozen L s g).a x =
      Raw.aux (grad4 l x) (s.conn x) (s.T x) (s.b x + response s.gauge g x) := by
  obtain ⟨_, _, hc⟩ := h.channels
  rw [← h.grad_actual hx, ← hc.a_formula _ ((h.reg.ell _ hx.2).lower le_top)]
  exact (h.cycle.piece.single.freeze (.refl g)).a.eqOn hx.1

lemma frame : Frame (intFrozen L s g) l 0 (tube 1) where
  a := h.echoes.a
  lam := h.echoes.lam
  f := h.echoes.f
  scale := h.scale
  z := by
    refine periodic_box (a := 0) h.cycle.period
      (fun x => congrArg Raw.z (h.echoes.pa x)) h.grad_periodic (fun x hx => ?_)
    exact congrArg Raw.z (h.a_cell hx)
  match_lam x _ := by
    rw [intFrozen, h.cycle.periodic.rep_lam, zero_mul]
    rfl

lemma solve (hk : 10 ≤ k) : Solve (intFrozen L s g) l 0 g (tube 1) :=
  ⟨h.frame, h.cycle.field.lower hk, h.cycle.temporal, h.cycle.solves⟩

lemma reads : Reads (tube 1) (s.repeated 0 L) := by
  obtain ⟨_, _, hc⟩ := h.channels
  exact reads_repeat hc inRegion_tube tube_periodic

lemma stress_eq : (intFrozen L s g).f =
    - (s.repeated 0 L).ic ((s.repeated 0 L).C g) := by
  have ec : responseRep 0 L s.cap g = 0 := by rw [h.cap]; rfl
  change s.f + responseRep 0 L s.cap g - _ = _
  rw [h.f, ec, add_zero, zero_sub]

lemma c_periodic : Periodic ((intFrozen L s g).C g) L := by
  have m := h.cycle.periodic.rep_link 0 h.cycle.period
  exact congrFun (m.C (.of_eq (funext h.cycle.periodic_g))).shift_eq

/-- The solved system survives changing the total extension (including
observation-free conditions of zero gauge and good transport). -/
lemma upgrade {m : ℕ} (hz : GaugeZero L s g) (d : Decay 1 0 L s g m)
    {j : ℕ∞} (hk : 2 ≤ k) (hj : 2 ≤ j)
    {u : TenF} (e : EqOn g u (tube 1)) (hp : Periodic u L) (hu : COn j u (tube 1)) :
    InSystem j L s u l ∧ GaugeZero L s u ∧ Decay 1 0 L s u m := by
  have eg := same (tube_thick zero_lt_one) (h.cycle.field.lower hk) (hu.lower hj) e
  have c := h.cycle
  obtain ⟨_, _, hc⟩ := h.channels
  have sys : InSystem j L s u l := {
    h with
    log := by rw [← hc.actual_congr (e.mono inRegion_tube)]; exact h.log
    cycle := {
      c with
      periodic_g := hp
      field := hu
      base := h.reg.lower le_top
      rim := fun x hx => by rw [← e (show x ∈ tube 1 from hx.le)]; exact c.rim x hx
      temporal := fun x hx => by rw [← e hx]; exact c.temporal x hx
      solves := fun x hx => (h.reads.f eg hx).symm.trans (c.solves x hx)
    }
  }
  refine ⟨sys, fun x hx => (h.reads.c eg hx).symm.trans (hz x hx), ?_⟩
  obtain ⟨_, r, p, g_eq, D⟩ := d
  refine ⟨_, r, p, EqOn.trans ?_ g_eq, D⟩
  refine (sys.cycle.piece.e (l := 0) hj).eqn.trans ?_
  refine EqOn.trans ?_ (h.cycle.piece.e (l := 0) hk).eqn.symm
  exact fun _ hx => congrArg Inp.eCoeff (h.reads.input eg hx.2).symm

end InSystem

lemma cycle_lower {bc : Wave.Boundary} {a : ℝ} {j : ℕ∞}
    (h : E5.Cycle k bc 1 a L s g) (hj : j ≤ k) : E5.Cycle j bc 1 a L s g :=
  { h with field := h.field.lower hj, base := h.base.lower hj }

end

end

/-!
## Stow, preparing the interior

Course.4 and Stow.2 up to full linear stability on the interior cylinder.
Here we have no need to split restriction for the period map; instead,
we already have high regularity (propagate it across the transient annulus
by Passage), so can use observed pointwise decay and the wave period
criterion at the launch order. Invisible modes are ruled out by another
Passage argument.
-/

/-!
### Clearing a mode

Passage-height argument for a mode over one cell. Support at the bottom
forces support at the terminal face by the seam relation and local Cauchy
uniqueness, also at rim corners.
-/

section
open Wave

variable {L : ℝ} {g : TenF} {W : Set (X 4)} {x : X 4}

private lemma past_cell (hf : PastFace (tensor g x) (tube 1) x)
    (ht : Temporal (tensor g x)) (hx : 0 < x 0) :
    PastFace (tensor g x) (cell 0 L) x := by
  obtain ⟨F, hF, e⟩ := past_upper hf ht (0 + L)
  refine ⟨F, hF, ?_⟩
  filter_upwards [e, (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)]
    with y he hy
  exact (show y ∈ cell 0 L ↔ (y ∈ tube 1 ∧ y 0 ≤ 0 + L) from
    ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hy.le, h.2⟩, h.1⟩⟩).trans he

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X 4 → E} {z : ℂ}

private lemma inject (hz : z ≠ 0) {a b : E}
    (h : z.re • a - z.im • b = 0)
    (h' : z.im • a + z.re • b = 0) : a = 0 ∧ b = 0 := by
  rw [sub_eq_zero] at h
  have ha : Complex.normSq z • a = 0 := by
    rw [Complex.normSq_apply, add_smul, mul_smul, h, smul_comm, mul_smul,
      ← smul_add, add_comm, h', smul_zero]
  have hb : Complex.normSq z • b = 0 := by
    rw [Complex.normSq_apply, add_smul, mul_smul, mul_smul, ← h, smul_comm z.im,
      ← smul_add, add_comm, h', smul_zero]
  have hn : Complex.normSq z ≠ 0 := by simpa using hz
  exact ⟨(smul_eq_zero.mp ha).resolve_left hn, (smul_eq_zero.mp hb).resolve_left hn⟩

private lemma reverse (hs : MultiplierSeam z (ball 1) 0 (0 + L) u v)
    (hz : z ≠ 0) (hx : x ∈ cell 0 L) (ht : x 0 = 0)
    (hu : u (x + X.cons L 0) = 0) (hv : v (x + X.cons L 0) = 0) :
    u x = 0 ∧ v x = 0 := by
  have hb : X.cons 0 x.tail = x := by rw [← ht, X.cons_tail]
  have e := hs _ hx.2
  rw [← tick_cons, hb] at e
  exact inject hz (e.1.symm.trans hu) (e.2.symm.trans hv)

private lemma jet_bottom (hx : x ∈ cell 0 L) (hr : CAt 1 u x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ cell 0 L → y 0 = x 0 → u y = 0)
    (hv : pd 0 u x = 0) :
    jet u (pd 0 u) x = 0 := by
  have ct : Tendsto (X.cons (x 0)) (𝓝 x.tail) (𝓝 x) := by
    simpa only [X.cons_tail] using
      (cAt_cons (k := 0) (x 0) x.tail).continuousAt.tendsto
  rw [← X.cons_tail x]
  refine jet_zero_slice hx.2 (by rwa [X.cons_tail]) ?_ (by rwa [X.cons_tail])
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [ct.eventually hz] with y hy
  exact fun hyb => hy ⟨by rw [X.cons_zero]; exact hx.1, by rwa [X.tail_cons]⟩ (X.cons_zero _ _)

variable [FiniteDimensional ℝ E]

private lemma start_clear (h : HomOn g u (cell 0 L)) (hx : x ∈ cell 0 L) (ht : x 0 = 0)
    (hf : PastFace (tensor g x) (tube 1) x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ cell 0 L → y 0 = 0 → u y = 0 ∧ pd 0 u y = 0) :
    x ∉ bad u (cell 0 L) := by
  refine h.bottom_local hx self_mem_nhdsWithin
    ⟨_, past_upper hf (h.temporal x hx) (0 + L), ?_⟩ ?_
  · rw [ht]
    exact Eventually.of_forall fun _ =>
      ⟨fun hy => ⟨⟨hy.2, hy.1.2⟩, hy.1.1⟩, fun hy => ⟨⟨hy.2, hy.1.2⟩, hy.1.1⟩⟩
  · rw [ht, eventually_nhdsWithin_iff]
    filter_upwards [hz.eventually_nhds] with y hy hym hyt
    exact jet_bottom hym ((h.quiet.disp y hym).lower (by decide))
      (hy.mono fun _ hy hm ht => (hy hm (ht.trans hyt)).1) (hy.self_of_nhds hym hyt).2

public lemma vanish_bottom (h : HomOn g u (cell 0 L))
    (hf : ∀ x ∈ cell 0 L, PastFace (tensor g x) (tube 1) x)
    (hz : ∀ x ∈ cell 0 L, x 0 = 0 → u x = 0 ∧ pd 0 u x = 0) :
    EqOn u 0 (cell 0 L) := by
  let B := bad u (cell 0 L)
  have sub : B ⊆ cell 0 L := bad_subset box_compact.isClosed
  have hc := box_compact.of_isClosed_subset bad_closed sub
  refine fun y hy => zero_not_bad hy (fun hb => ?_)
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn ⟨y, hb⟩ (continuous_apply 0).continuousOn
  rcases lt_or_eq_of_le (sub hx).1.1 with ht|ht
  · have hd := h.descends (sub hx) hx
      (past_cell (hf _ (sub hx)) (h.temporal _ (sub hx)) ht)
    apply hd ∅ (by simp)
    filter_upwards [self_mem_nhdsWithin] with z hz dz
    exact (hm hz).not_gt dz.1
  · exact start_clear h (sub hx) ht.symm (hf _ (sub hx)) (Eventually.of_forall hz) hx

omit [FiniteDimensional ℝ E] in
private lemma terminal_clear (hL : 0 < L) (h : HomOn g u (cell 0 L))
    (hx : x ∈ cell 0 L) (hn : x ∉ bad u (cell 0 L)) :
    u x = 0 ∧ pd 0 u x = 0 :=
  ⟨zero_not_bad hx hn, (pd_eq_boundary (box_thick hL hx) (not_bad.mp hn) 0
    ((h.quiet.disp x hx).lower (by decide)) contDiffAt_const).trans (pd_const _ _)⟩

private lemma noTop_union_left {B C : Set (X 4)} (h : NoTop (tensor g x) B x)
    (hs : B ⊆ C) : NoTop (tensor g x) C x :=
  fun f hf ht hm => h f hf ht (hm.filter_mono (nhdsWithin_mono x hs))

theorem Passage.kill_mode (p : Passage L g W)
    (hu : HomOn g u (cell 0 L)) (hv : HomOn g v (cell 0 L))
    (hz : z ≠ 0) (hs : MultiplierSeam z (ball 1) 0 (0 + L) u v)
    (hd : MultiplierSeam z (ball 1) 0 (0 + L) (pd 0 u) (pd 0 v))
    (hw : ∀ x ∈ W ∩ cell 0 L, u x = 0 ∧ v x = 0) :
    ∀ x ∈ cell 0 L, u x = 0 ∧ v x = 0 := by
  let D := cell 0 L
  let B := bad u D ∪ bad v D
  have hc : IsClosed B := bad_closed.union bad_closed
  have sub : B ⊆ D :=
    union_subset (bad_subset box_compact.isClosed) (bad_subset box_compact.isClosed)
  suffices B = ∅ by
    intro x hx
    have hn : x ∉ B := this ▸ notMem_empty _
    exact ⟨zero_not_bad hx (fun h => hn (.inl h)), zero_not_bad hx (fun h => hn (.inr h))⟩
  obtain ⟨_, hp, hf⟩ := p.height
  refine empty_of_seam (g := tensor g) p.pos (box_compact.of_isClosed_subset hc sub) hp ?_ ?_ ?_
  · intro x hb
    apply hf x (sub hb).2
    intro hx
    have q : ∀ᶠ y in 𝓝[D] x, u y = 0 ∧ v y = 0 :=
      eventually_nhdsWithin_iff.mpr
        (Eventually.mono (mem_interior_iff_mem_nhds.mp hx : ∀ᶠ y in 𝓝 x, y ∈ W)
          fun y hy hm => hw y ⟨hy, hm⟩)
    exact hb.elim (not_bad.mpr (q.mono fun _ => And.left)) (not_bad.mpr (q.mono fun _ => And.right))
  · intro x hb ht
    have hx := sub hb
    have hf := past_cell (L := L) (p.past x hx.2) (hu.temporal x hx)
      (lt_of_le_of_ne hx.1.1 (Ne.symm ht))
    rcases hb with hb|hb
    · exact noTop_union_left (hu.descends hx hb hf).noTop subset_union_left
    · exact noTop_union_left (hv.descends hx hb hf).noTop subset_union_right
  · intro x hb ht
    by_contra hn
    have hx := sub hb
    have hf := p.past x hx.2
    have q : ∀ᶠ y in 𝓝 x, y ∈ D → y 0 = 0 →
        (u y = 0 ∧ pd 0 u y = 0) ∧ (v y = 0 ∧ pd 0 v y = 0) := by
      have ct := continuousAt_id (x := x) |>.add_const (X.cons L 0)
      filter_upwards [ct (hc.isOpen_compl.mem_nhds hn)] with y hn hy hyt
      have hy' : y + X.cons L 0 ∈ D :=
        ⟨by rw [Pi.add_apply, X.cons_zero, hyt]; exact ⟨by linarith only [p.pos], le_rfl⟩,
         tick_tube.mpr hy.2⟩
      have zu := terminal_clear p.pos hu hy' (fun h => hn (.inl h))
      have zv := terminal_clear p.pos hv hy' (fun h => hn (.inr h))
      have hs := reverse hs hz hy hyt zu.1 zv.1
      have hd := reverse hd hz hy hyt zu.2 zv.2
      exact ⟨⟨hs.1, hd.1⟩, hs.2, hd.2⟩
    exact hb.elim (start_clear hu hx ht hf (q.mono fun _ q m t => (q m t).1))
      (start_clear hv hx ht hf (q.mono fun _ q m t => (q m t).2))

end

/-!
### Clearing constraints and detecting modes by a work patch

A patch is just a regular periodic set W in the interior cylinder. All
sensor supports lie strictly inside W. This permits using the homogeneous
local frozen system when testing modes invisible on W.
-/

section

/-- Possible location of sensors. -/
def sensorRegion (W : Set (X 4)) (L : ℝ) :=
  interior W ∩ {x : X 4 | x 0 ∈ Ioo 0 L}

structure Patch (W : Set (X 4)) (s : Settings) (L : ℝ) : Prop extends WorkSet W L where
  channels : ∃ d > 0, s.Channels ⊤ (sensorRegion W L) d

variable {W : Set (X 4)} {L : ℝ} {s : Settings} {g g₀ u : TenF} {l : ScalF} {k : ℕ∞}

namespace Patch

variable (p : Patch W s L)
include p

lemma sub : W ⊆ tube 1 :=
  fun x hx => (p.radius x hx).le.trans (by norm_num)

lemma sensor : sensorRegion W L ⊆ inRegion L :=
  fun _ hx => ⟨p.radius _ (interior_subset hx.1), hx.2⟩

lemma widen : ∃ d > 0, s.Channels ⊤ (inRegion L) d := by
  obtain ⟨_, hd, hc⟩ := p.channels
  exact ⟨_, hd, hc.enlarge p.sensor⟩

lemma reads : Reads W (s.repeated 0 L) := by
  obtain ⟨_, _, hc⟩ := p.channels
  exact reads_repeat hc (fun _ hx => interior_subset hx.1) p.periodic

lemma block_reads : Reads (cell 0 L) s.law := by
  obtain ⟨_, _, hc⟩ := p.channels
  exact reads_single hc (p.sensor.trans (inRegion_cell.trans interior_subset))

lemma obs (e : Same W g g₀) {n : ℕ} (d : ObsDecay s g₀ W L n) : ObsDecay s g W L n :=
  fun v hv hsol => d v hv fun x hx ht =>
    (p.reads.linF e Same.refl hx).symm.trans (hsol x hx ht)

lemma invisible (hu : COn 2 u (cell 0 L)) (hz : ∀ x ∈ W ∩ cell 0 L, u x = 0)
    (g : TenF) : s.law.varFreeze g u = 0 := by
  obtain ⟨_, _, hc⟩ := p.channels
  let V := interior (W ∩ cell 0 L)
  have r : Reads V s.law := by
    refine reads_single hc ?_
    rw [show V = _ from interior_inter]
    exact fun _ hx => ⟨hx.1, inRegion_cell (p.sensor hx)⟩
  have e : Same V u 0 :=
    same (by simp only [V, interior_interior]; exact subset_closure)
      (fun _ hx => hu _ (interior_subset hx).2)
      (fun _ _ => contDiffAt_const)
      (fun _ hx => hz _ (interior_subset hx))
  rw [r.varFreeze Same.refl e, r.varFreeze_zero]

end Patch

namespace InSystem
open Wave

section
variable (h : InSystem k L s g l) (hk : 10 ≤ k)
    (p : Patch W s L) (hh : Passage L g W)
include h hk p

include hh in
lemma gauge (hz : ∀ x ∈ W, (s.repeated 0 L).C g x = 0) : GaugeZero L s g := by
  have hf : (intFrozen L s g).f = 0 := by
    rw [h.stress_eq, p.reads.ic.vanish (fun _ hx => hz _ hx), neg_zero]
  exact hh.vanishes h.c_periodic (fun x hx => hz x (interior_subset hx))
    ((h.solve hk).gauge_wave (tube_thick zero_lt_one) (hf ▸ fun _ _ => rfl))

lemma invisible_hom (hu : ClassicalSol (s.eBlock g).resid 2 .out (ball 1) 0 (0 + L) u)
    (hz : ∀ x ∈ W ∩ cell 0 L, u x = 0) :
    HomOn g u (cell 0 L) := by
  refine ((h.solve hk).regOn.mono box_subset).lin_hom hu.reg (fun x hx => ?_)
  have a := h.cycle.piece.block.e_resid (le_trans (by decide) hk) hu.reg
  have b := (h.cycle.piece.single.freeze (.refl g)).varF
    (.refl g) (.refl 0) (.refl u)
  have eq : s.law.linF g u x = 0 := (a hx).symm.trans (hu.solves x hx)
  rw [Law.linF, p.invisible hu.reg hz] at eq
  exact (b.eqOn hx.1).trans eq

include hh in
lemma kill {z : ℂ} {v : TenF}
    (hm : ClassicalMode (s.eBlock g).resid 2 .out (ball 1) 0 (0 + L) z u v)
    (hz : 1 ≤ ‖z‖) (hw : ∀ x ∈ W ∩ cell 0 L, u x = 0 ∧ v x = 0) :
    ∀ x ∈ cell 0 L, u x = 0 ∧ v x = 0 :=
  hh.kill_mode
    (h.invisible_hom hk p hm.re (fun x hx => (hw x hx).1))
    (h.invisible_hom hk p hm.im (fun x hx => (hw x hx).2))
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)) hm.seam hm.vel hw

private lemma assembled (i : ℕ) {v : TenF}
    (hu : COn 2 (shift (i * L) u) (cell 0 L)) (hv : COn 2 v (cell 0 L))
    (he : EqOn (shift (i * L) u) v (cell 0 L)) :
    EqOn (shift (i * L) ((s.repeated 0 L).linF g u)) ((s.eBlock g).resid v) (cell 0 L) := by
  refine EqOn.trans ?_ (h.cycle.piece.block.e_resid (le_trans (by decide) hk) hv).symm
  refine EqOn.trans ?_
    (p.block_reads.linF Same.refl (same (box_thick h.cycle.period) hu hv he))
  obtain ⟨_, _, hs⟩ := h.seamed
  have m := hs.block h.cycle.periodic i
  rw [Int.cast_natCast] at m
  have r := m.linF (.of_eq (funext (h.cycle.periodic_g.nat_mul i))) (.shifted u)
  exact fun _ hx => (r _ hx.1).eq_of_nhds

end

private lemma observed {n : ℕ} (hn : 10 ≤ n) (hs : (n : ℕ∞) + 2 ≤ k)
    (h : InSystem k L s g l) (p : Patch W s L) (ho : ObsDecay s g W L n)
    {v : ℕ → TenF} (hv : ClassicalChain (s.eBlock g).resid n .out (ball 1) 0 (0 + L) v) :
    ∀ x ∈ W ∩ cell 0 L, Tendsto (v · x) atTop (𝓝 0) := by
  have hn2 : 2 ≤ (n : ℕ∞) := by enat_omega
  have hk : 10 ≤ k := by enat_omega
  have e := h.cycle.piece.e hs
  have reg (i) : CylReg n .out (ball 1) 0 (0 + L) (v i) :=
    ⟨(hv.sol i).reg, nofun⟩
  obtain ⟨u, hu, he, -⟩ := unit_cylDomain.glue_nat h.cycle.piece.lt reg
    (e.valid.chain_seam (by omega) le_rfl e.seam hv)
  rw [add_sub_cancel_left] at he
  have hr : COn n u (W ∩ {x | 0 ≤ x 0}) := fun x hx => hu x hx.2
  have sol x (hx : x ∈ W) (ht : 0 ≤ x 0) : (s.repeated 0 L).linF g u x = 0 := by
    obtain ⟨i, y, hy, rfl⟩ := cover_right h.cycle.period (p.sub hx) ht
    have hs : COn 2 (shift (i * L) u) (cell 0 L) := by
      intro z hz
      rw [shift_cAt_iff]
      exact hu.lower hn2 _ (add_nonneg hz.1.1 (mul_nonneg (Nat.cast_nonneg _) h.cycle.period.le))
    exact (assembled h hk p i hs ((reg i).smooth.lower hn2) (he i) hy).trans
      ((hv.sol i).solves y hy)
  intro x hx
  have hx0 : x 0 ≤ L := (zero_add L) ▸ hx.2.1.2
  have eu : (fun i : ℕ => shift (i * L) u x) = (v · x) := funext (fun i => he i x hx.2)
  exact eu ▸ ho u hr sol x hx.1 ⟨hx.2.1.1, hx0⟩

theorem stable {J n : ℕ} (h : InSystem (n + 100 : ℕ) L s g l)
    (p : Patch W s L) (hh : Passage L g W)
    (hj : 200 ≤ J) (hn : J ≤ n)
    (ho : ObsDecay s g W L n) (hd : Decay 1 0 L s g J) :
    StableAt s g J .out 0 L := by
  -- Allow a buffer above the observation order for the high-order period lemma.
  have b := (h.cycle.piece.e (l := (n + 50 : ℕ)) (by enat_omega)).valid
  exact b.stable_of_observed (by omega) (by price) (by price) hd (by price)
    inter_subset_right (by omega) (by omega)
    (fun _ => observed (by omega) (by enat_omega) h p ho)
    (fun _ _ _ => h.kill (by enat_omega) p hh)

end InSystem

end

/-!
### Interior annulus and stability
-/

section

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ} {W D : Set (X 4)}

private lemma passage_congr {L : ℝ} {g u : TenF}
    (ps : Passage L g W) (e : EqOn g u (tube 1)) : Passage L u W := by
  have em : EqOn (tensor u) (tensor g) (tube 1) :=
    fun _ hx => congrArg unpack (e.symm hx)
  obtain ⟨_, hp, hf⟩ := ps.height
  exact ⟨ps.pos, ⟨_, hp, fun x hx => em hx ▸ hf x hx⟩, fun x hx => em hx ▸ ps.past x hx⟩

namespace Seed

variable (s : Seed p h q M J κ δ W D) (sz : Size M J κ)

include s
private lemma patch : Patch W p.s p.L :=
  ⟨s.pass.inside.work, s.pass.inside.channels⟩

include sz

private lemma incline : Passage p.L (p.g .inner) W :=
  let b := s.base sz
  ⟨b.pos, s.passage, fun x hx => past_tube hx (b.temporal .inner x hx)
    (fun he => s.good.both x hx (he.symm ▸ by norm_num))⟩

private lemma low : InSystem 102 p.L p.s (p.g .inner) (p.scl .inner) := by
  have k : (102 : ℕ∞) ≤ (100 * M : ℕ) := by
    have := sz.Mbig; enat_omega
  have hg := (s.pass.reg .inner).lower k
  have b := s.base sz
  have c := s.pass.inside
  obtain ⟨_, hd, hc⟩ := s.patch.widen
  exact {
    cap := c.cap
    f := c.f
    reg := c.reg
    channels := s.patch.widen
    time := c.time
    log := by rw [box_eq, zero_add]; exact s.pass.innerLog
    cycle := {
      radius := radius
      period := b.pos
      rim := (b.good.side _).rim_clock
      periodic := c.periodic
      ends := by rw [zero_add]; exact c.ends
      cap := nofun
      channels := ⟨_, hd, hc.enlarge inRegion_cell⟩
      base := c.reg.lower le_top
      periodic_g := b.periodic _
      field := hg
      temporal := b.temporal _
      solves := c.solved
    }
    scale := b.scale.reg _
    drift := ⟨_, b.scale.shift .inner⟩
  }

/-- From interior control to readiness on the whole cylinder. -/
public theorem in_ready : ∃ u, Up p J u := by
  obtain ⟨g₀, ⟨n, hn, r0, z0, d0⟩, e0⟩ := s.pass.inside.inside
  have j : 200 ≤ J := by have := sz.Jbig; have := sz.Mbig; omega
  have k0 : (2 : ℕ∞) ≤ (2 * n : ℕ) := by enat_omega
  have k : (2 : ℕ∞) ≤ (n + 100 : ℕ) := by enat_omega

  have b := s.base sz
  have lo := s.low sz
  have pch := s.patch
  have ps := s.incline sz

  -- Propagate gauge, obtain damping and transport decay.
  have same0 : Same W (p.g .inner) g₀ :=
    same pch.regular (fun _ hx => (lo.cycle.field _ (pch.sub hx)).lower (by decide))
      (r0.lower k0) e0
  have z := lo.gauge (by decide) pch ps (fun x hx => (pch.reads.c same0 hx).trans (z0 x hx))
  have rate := b.inner_upper (lo.echoes.lower le_top)
    lo.frame.z (s.pass.inside.damp z)
  have d : Decay 1 0 p.L p.s (p.g .inner) J :=
    (lo.cycle.piece.e (l := 100) le_rfl).decay le_rfl rate

  -- Climb to high regularity and change the extension.
  have high : HNear (2 * n) (p.g .inner) (tube 1) :=
    ps.high (b.periodic _) ((lo.solve (by decide)).climb (by omega))
      (fun x hx => (r0 _ (interior_subset hx)).hAt.congr
        (e0.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)))
  obtain ⟨u, e, hp, hu⟩ := periodic_high (m := n + 100) b.pos (b.periodic _) (by omega) high
  obtain ⟨hi, z', d'⟩ := lo.upgrade z d (by decide) k e hp hu

  -- Period criterion at high regularity.
  have eu0 : Same W u g₀ :=
    same pch.regular (fun _ hx => (hu _ (pch.sub hx)).lower k)
      (r0.lower k0) ((e.symm.mono pch.sub).trans e0)
  have stable := hi.stable pch (passage_congr ps e) j (by omega) (pch.obs eu0 d0) d'
  have sys : InSystem (3 * J : ℕ) p.L p.s u (p.scl .inner) :=
    { hi with cycle := cycle_lower hi.cycle (by enat_omega) }
  exact ⟨u, e, sys, stable, d', z'⟩

end Seed

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
