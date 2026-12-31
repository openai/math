module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PathSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Estimate
import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers

/-!
# Path bridge (§CK.5): the first inverse

The lane data (`Lane`) can issue many requests.
The path answering these requests, in particular its analytic seam inverse,
must be consistent for all of them (on all the compact environments).
We define it directly by:

1. a fixed-point equation, in *normalized* offsets, solving through inner + steering;
2. forward propagation all the way to apocenter.

`Lane.path` is the construction. This file handles the first part of the route:

* First prepare some common estimates for composing the legs. Track base motion
  in two ways (`Carried`): soft accuracy up to a prescribed yaw, fine accuracy
  on data invariant under yaw. This distinction is important both for landing
  in the domains of later legs and for achieving final precision.
* For bounded virtual processor coordinates z (norm ≤ 4) the normalized seam
  (static-cut) offset U'/χ is z up to power-small error (`Trial.drift`).
  Composition goes through
    z → hatch offset U → U'/χ
  with U/χ also close to z; we work on general analytic probes to track derivatives.
* Thus to reach prescribed U'/χ, adjust z by fixed point (`Prescribes.fixed`).
  This too works after probing, giving inverse precision in all directions.
* These are estimates for the physical maps themselves, so after inversion one can
  prescribe thin widths at the seam and start delivery there, regardless of how small
  those widths are compared with the error estimate. See PathMain for that step.

We do not need to extend here into a tidal-parameter disk, or to perform this
inversion a second time on installed comparison legs: the input contracts give
estimates and predictions already at physical parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Path

open Two Final Filter Metric Asymptotics NC CK
open scoped Topology FastNormed FastBox FastBoxCLM

variable {D : Dim}

/-- Fixed terminal lane with the input contracts we use. -/
structure Lane (D : Dim) where
  k : Knobs
  S : Setup D
  abc : CB.Alphabet D.d
  engine : CB.Engine abc
  lab : Lab engine
  phys : Lab.Physical D lab
  site : TerminalSite D
  a : Access D.d
  micro : ℕ
  ch : ℕ → Setting D → D.Charts
  dock : D.Dock
  plug : Plug.Inner D
  arms : Arms D
  wing : Flight D
  strong : k.Strong
  lab_ok : lab.Good k
  placed : site.LabSpec S k phys
  access : a.Valid site.plant
  attached : Plug.InnerSpec S k lab.j dock ch plug
  passes : arms.Spec S k phys dock
  column : Flight.Spec site S.idx k phys.W a wing

attribute [local instance] Lane.strong

namespace Lane

variable (m : Lane D)

abbrev kit : Kit D := ⟨m.S, m.k, m.site, m.arms.rule, m.arms.mag, m.ch, m.micro⟩

theorem patch : m.site.PatchSpec m.a m.k :=
  m.placed.site.access m.a m.access

section
variable (n : ℕ) (s : Setting D)

/-! ## The route

We always go *from* the processor (so backwards time on an entrance lane).
The input `q` is processor data; `hatch` is another encoding at the hatch,
`seam` is after steering, `destination` is after delivery. Matching at junctions
is exact: each description denotes a physical state, shared between the adjacent
legs (respectively `Ready.pass` uses the exact attachment at the hatch).

For `p` with the processor base data and a prescribed normalized seam offset v,
`trial` tries z = v + e at the processor; `shoot` uses e defined implicitly.
Thus the virtual offsets we use are determined by inversion, while the states are
determined in the forward (away from processor) direction.
-/

def hatch (q : D.WArgs) : D.WArgs :=
  let b := m.plug n s m.a.out q
  (q.1, b.1, m.k.chi n • b.2)

def seam (q : D.WArgs) : D.WArgs :=
  (q.1, m.arms.go .steer n s m.a.out (m.hatch n s q))

def destination (q : D.WArgs) : D.WArgs :=
  (q.1, m.arms.go .deliver n s m.a.out (m.seam n s q))

def final (q : D.WArgs) : RayCut.Pt D :=
  m.wing n (m.destination n s q)

def prescribed (p : Port D) : D.Z := (pairsPC _).symm p.2.2

def trial (p : Port D) (e : D.Z) : D.WArgs :=
  (p.1, p.2.1, prescribed p + e)

/-- Update `e` so as to reach prescribed normalized seam offset. -/
def step (p : Port D) (e : D.Z) : D.Z :=
  let q := trial p e
  q.2.2 - (m.k.chi n)⁻¹ • (m.seam n s q).2.2

def correction (p : Port D) : D.Z :=
  rootNear (fun e => e - m.step n s p e) 0

def shoot (p : Port D) : D.WArgs :=
  trial p (m.correction n s p)

/-- Processor coordinates as function of (Q,X). -/
def start (p : Port D) : D.WArgs :=
  m.shoot n s (m.kit.seam n p)

end

def path : Path D where
  inv n s p := (m.shoot n s p).2.2
  read n s p := m.final n s (m.start n s p)

def output (n) (s) (p : Port D) :=
  (m.path.z m.kit n s p, m.path.read n s p)

/-! ## The padded ranges

In the comparison we use fixed reference masses and normalized spin, so vary the
processor data very little. We leave enough room around the desired domain to
still be able to evaluate if those data are provided to finite precision.
-/

def env (n : ℕ) (d : D.ActPt) :=
  (D.physical n d.1.1 d.1.2, d.2)

/-- Reduced parameters (normalized spin, triple mass data). -/
def prm (w : D.Inputs × D.Base) := w.1.α m.S.idx w.2

section
variable (K : D.Env) (n : ℕ) (s : Setting D)

structure HomeOK (d : D.ActPt) : Prop where
  setting : s.Good m.S m.k n
  mem : env n d ∈ K
  close : dist (m.prm (env n d)) m.site.plant.p ≤ scaleL n ^ (-6.4 * m.k.A)

-- Trying processor coordinates.
def TrialOK (q : D.WArgs) : Prop :=
  m.HomeOK K n s (Dim.baseData q) ∧ ‖q.2.2‖ ≤ 4

-- Prescribing normalized seam offset.
def SeamOK (p : Port D) : Prop :=
  m.HomeOK K n s (Dim.baseData p) ∧ ‖p.2.2‖ ≤ 2

-- PC = (Q,X) for full trip, including the narrow delivery segment.
def Request (p : Port D) : Prop :=
  m.HomeOK K n s (Dim.baseData p) ∧ ‖p.2.2.1‖ ≤ 2 ∧ dist p.2.2.2 m.a.X ≤ m.site.rad m.a

end

abbrev Bounded (K : D.Env) := D.Bounded m.S.idx K

theorem near_lab {K n} (d : D.ActPt) {r} (mem : env n d ∈ K)
    (close : dist (m.prm (env n d)) m.site.plant.p ≤ r) :
    m.S.Near m.lab.j K n r d.1.1 d.1.2 d.2 := by
  rw [Prod.dist_eq, max_le_iff, m.placed.site.mass, m.placed.ref] at close
  exact ⟨mem, close.2, close.1⟩

theorem prm_near {K n s d} (h : BaseValid m.kit K n s d) :
    dist (m.prm (env n d)) m.site.plant.p ≤ scaleL n ^ (-6.5 * m.k.A) := by
  rw [Prod.dist_eq, max_le_iff, m.placed.site.mass]
  exact ⟨h.near.spin, h.near.mass⟩

theorem le_weight {n} {a b : ℝ} (h : a ≤ b) : scaleL n ^ a ≤ scaleL n ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) h

theorem homeOK {K n s d} (h : BaseValid m.kit K n s d) : m.HomeOK K n s d :=
  ⟨h.setting.toGood, h.near.mem, (m.prm_near h).trans (le_weight (by cost))⟩

theorem request {K n s p} (h : Valid m.kit m.a K n s p) : m.Request K n s p :=
  ⟨m.homeOK h.base, h.bound.trans one_le_two, h.narrow.trans (by est [m.patch.pos])⟩

theorem prm_analytic {K} (h : m.Bounded K) (y) (hy : y ∈ K) : AnalyticAt ℝ m.prm y :=
  (h.good y hy).ncAt_α.1

def pad (K : D.Env) : D.Env :=
  Classical.epsilon fun K' => m.Bounded K' ∧
    ∃ δ > 0, cthickening δ (D.yawImage K) ⊆ K'

theorem padding {K} (hK : m.Bounded K) :
    m.Bounded (m.pad K) ∧ ∃ δ > 0, cthickening δ (D.yawImage K) ⊆ m.pad K := by
  obtain ⟨δ, hδ, h⟩ := hK.yawImage.cthickening
  exact Classical.epsilon_spec (p := fun K' => m.Bounded K' ∧ _) ⟨_, h, δ, hδ, Set.Subset.rfl⟩

/-! ## Probe conventions -/

/-- Probe setup. We always use probes centered at zero in a finite-dimensional
space, with radius scale 1. Estimates are on a small fixed fraction of that radius,
eventually in `l`. The setting is held constant under the probe. -/
structure Probe (ι : Type) where
  l : Filter ι
  n : ι → ℕ
  s : ι → Setting D
  K : D.Env
  top : Tendsto n l atTop
  bounded : m.Bounded K

/-- For eventual uniform pointwise conclusions, it suffices as well to work with
arbitrary probes (and only require a condition eventually). -/
theorem uniform {K} (hK : m.Bounded K) {X : Type} {H G : ℕ → Setting D → X → Prop}
    (h : ∀ {ι} (P : m.Probe ι) (x : ι → X), P.K = K →
      (∀ᶠ i in P.l, H (P.n i) (P.s i) (x i)) →
       ∀ᶠ i in P.l, G (P.n i) (P.s i) (x i)) :
    ∀ᶠ n in atTop, ∀ s x, H n s x → G n s x := by
  let A (n) := {y : Setting D × X | H n y.1 y.2}
  let P : m.Probe (ℕ × Setting D × X) :=
    ⟨wide atTop A, Prod.fst, fun i => i.2.1, K, wide_fst, hK⟩
  have he : ∀ᶠ i in wide atTop A, G i.1 i.2.1 i.2.2 :=
    h P (fun i => i.2.2) rfl (wide_mem (l := atTop) (s := A))
  exact (eventually_wide.mp he).mono fun _ hn s x => hn (s, x)

namespace Probe

variable {m} {ι E F G : Type} (P : m.Probe ι)
variable [FastBox E] [FastBox F] [FastBox G]

/-- O(v) analytically. -/
abbrev Est (a : ι → E → F) (v : ι → ℝ) := AEst P.l 0 1 a v
/-- Variation O(v) analytically, i.e., subtract the value at probe center. -/
abbrev Mov (a : ι → E → F) (v : ι → ℝ) := AMov P.l 0 1 a v
/-- Difference O(v) analytically. -/
abbrev Err (a b : ι → E → F) (v : ι → ℝ) := AErr P.l 0 1 v a b

def pow (e : ℝ) (i) := scaleL (P.n i) ^ e
def rate (c : ℝ) := P.pow (c * m.k.A)
def soft := P.rate (-0.989)
def fine := P.pow (-1 + 10 * m.k.A)

theorem pos : ∀ᶠ i in P.l, 0 < (1 : ι → ℝ) i := .of_forall fun _ => one_pos

theorem L : Tendsto (fun i => scaleL (P.n i)) P.l atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp P.top

theorem soft_small : P.soft =o[P.l] (1 : ι → ℝ) := by rates P.L

/-! ## A little error bookkeeping -/

theorem stationary (b : ι → F) {v} : P.Mov (fun (i : ι) (_ : E) => b i) v :=
  AMov.const P.pos b

theorem scalar (v : ι → ℝ) : P.Est (fun i (_ : E) => v i) v :=
  AEst.const P.pos (isBigO_refl ..)

namespace Err
variable {P} {a b : ι → E → F} {v w : ι → ℝ}

theorem dist_zero (h : P.Err a b v) (small : v =o[P.l] (1 : ι → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in P.l, dist (a i 0) (b i 0) ≤ δ := by
  simpa only [dist_eq_norm, Pi.zero_apply, Pi.one_apply, norm_one, mul_one]
    using (h.isBigO.trans_isLittleO small).bound hδ

theorem apply_left {A : ι → E → F →L[ℝ] G} (h : P.Err a b v) (hA : P.Est A 1) :
    P.Err (fun i x => A i x (a i x)) (fun i x => A i x (b i x)) v := by
  simpa only [map_sub, Pi.one_apply, one_mul] using hA.clm_apply h

theorem apply_right {A B : ι → E → F →L[ℝ] G} (h : P.Err A B v) (ha : P.Est a 1) :
    P.Err (fun i x => A i x (a i x)) (fun i x => B i x (a i x)) v := by
  simpa only [Pi.one_apply, mul_one] using! h.clm_apply ha

end Err

theorem est_of_bound {f : ι → E → F}
    (hf : P.Mov f 1) {C : ℝ} (hc : ∀ᶠ i in P.l, ‖f i 0‖ ≤ C) : P.Est f 1 :=
  hf.toEst ((isBigO_one_iff ℝ).mpr ⟨C, hc⟩)

theorem est_le {P : m.Probe ι} {a : ι → E → F} {v w}
    (h : P.Est a v) (hp : ∀ᶠ i in P.l, 0 < w i) (sm : v =o[P.l] w) :
    ∀ᶠ i in P.l, ‖a i 0‖ ≤ w i :=
  (lt_of_littleO (h.isBigO.trans_isLittleO sm) hp one_pos).mono fun _ hi =>
    hi.le.trans (one_mul _).le

section
variable {P} {a : ι → E → F} {v : ι → ℝ}

/-- Error after freezing at probe center. -/
theorem freeze (h : P.Mov a v) : P.Err a (fun i _ => a i 0) v := h

theorem Est.freeze (h : P.Est a v) : P.Est (fun i (_ : E) => a i 0) v :=
  AEst.const P.pos h.isBigO

theorem est_of_mem (h : P.Mov a 1) {K : Set F} (hK : IsCompact K)
    (mem : ∀ᶠ i in P.l, a i 0 ∈ K) : P.Est a 1 := by
  obtain ⟨C, hc⟩ := hK.isBounded.exists_norm_le
  exact P.est_of_bound h (mem.mono fun _ => hc _)

theorem Err.rotate {a b : ι → E → D.Base} {θ φ : ι → E → ℝ}
    (h : P.Err a b v) (hθ : P.Err θ φ v)
    (sm : v =o[P.l] (1 : ι → ℝ)) (hb : P.Est b 1) (hφ : P.Mov φ 1) :
    P.Err (fun i x => D.yaw (θ i x) (a i x)) (fun i x => D.yaw (φ i x) (b i x)) v := by
  have rot : P.Err (fun i x => D.yaw (θ i x)) (fun i x => D.yaw (φ i x)) v := by
    have mv : AMov P.l (fun i => φ i 0) 1 (fun _ => D.yaw) 1 :=
      ((AMov.id P.pos).yawBase D).mov
    simpa only [Pi.one_apply, one_mul, div_one] using! mv.comp_sub hφ hθ sm
  exact (h.apply_left ((hφ.sub_in (hθ.weaken sm.isBigO)).yawBase D)).trans
    (rot.apply_right hb)

end

/-! ## Transport of the base

`soft` (about L^(-0.989 A)) allows for drift at the hatch and a small missed yaw.
`fine` (L^(-1 + 10 A)) is on `slowData`, invariant under yaw. Since these and the
inputs recover the parameters, a carried base also gives installed
parameters to O(L^(-6.4 A)), including perturbations.
-/

/-- The environment at the beginning. -/
structure Home (d : ι → E → D.ActPt) : Prop where
  ok : ∀ᶠ i in P.l, m.HomeOK P.K (P.n i) (P.s i) (d i 0)
  move : P.Mov d (P.rate (-6.4))

section
variable (d : ι → E → D.ActPt) (b : ι → E → D.Base) (θ : ι → E → ℝ)

def here (i) (x) := env (P.n i) (d i x)

def there (i) (x) := ((P.here d i x).1, b i x)

/-- A snapshot satisfying the two accuracy specifications. -/
structure Carried : Prop extends P.Home d where
  turn : P.Mov θ (P.rate (-0.8))
  base : P.Err b (fun i x => D.yaw (θ i x) (d i x).2) P.soft
  slow : P.Err (fun i x => D.slowData (b i x)) (fun i x => D.slowData (d i x).2) P.fine

end

theorem pad_bounded : m.Bounded (m.pad P.K) :=
  (m.padding P.bounded).1

section
variable {P} {d : ι → E → D.ActPt}

theorem here_mov {v} (h : P.Mov d v) : P.Mov (P.here d) v :=
  ((P.stationary _).prodMk h.fst).prodMk h.snd

namespace Home
variable (h : P.Home d)
include h

theorem mem : ∀ᶠ i in P.l, P.here d i 0 ∈ P.K := h.ok.mono fun _ hi => hi.mem

theorem est : P.Est d 1 :=
  let he := est_of_mem ((here_mov h.move).mono (by rates P.L)) P.bounded.compact h.mem
  he.fst.snd.prodMk he.snd

theorem move' : P.Mov d (P.rate (-0.8)) := h.move.mono (by rates P.L)

end Home

namespace Carried
variable {b : ι → E → D.Base} {θ : ι → E → ℝ}
section
variable (h : P.Carried d b θ)
include h

theorem motion : P.Mov b (P.rate (-0.8)) :=
  have hh : P.Mov (fun i x => D.yaw (θ i x) (d i x).2) (P.rate (-0.8)) :=
    (freeze h.toHome.move'.snd).rotate (freeze h.turn) (by rates P.L)
      h.toHome.est.freeze.snd (P.stationary _)
  hh.sub_in (h.base.weaken (by rates P.L))

theorem env_mov : P.Mov (P.there d b) 1 :=
  ((here_mov h.toHome.move').fst.prodMk h.motion).mono (by rates P.L)

theorem env_mem : ∀ᶠ i in P.l, P.there d b i 0 ∈ m.pad P.K := by
  obtain ⟨δ, hδ, hp⟩ := (m.padding P.bounded).2
  filter_upwards [h.toHome.mem, h.base.dist_zero P.soft_small hδ] with i hi hi'
  exact hp (mem_cthickening_of_dist_le _ _ _ _ (D.mem_yawImage hi (θ i 0)) <|
    (Prod.dist_eq ..).trans_le (max_le ((dist_self _).trans_le hδ.le) hi'))

theorem prm : P.Err (fun i x => m.prm (P.there d b i x)) (fun _ _ => m.site.plant.p)
    (P.rate (-6.4)) := by
  -- Compare to the home environment at the probe center.
  let w i := P.here d i 0
  let send (y : D.Inputs × D.Base) := (y.1, D.slowData y.2)
  have ha y (_ : y ∈ P.K) : AnalyticAt ℝ send y :=
    analyticAt_fst.prod ((D.ncAt_slowData _).1.fun_comp analyticAt_snd)
  have hl : Lands w P.l P.K := Lands.of_mem P.bounded.compact h.toHome.mem
  have hs := hl.map (fun y hy => (ha y hy).continuousAt) (Set.mapsTo_image ..)
  have sm : P.rate (-6.4) =o[P.l] (1 : ι → ℝ) := by rates P.L
  have e : P.Err (fun i x => send (P.there d b i x)) (fun i _ => send (w i)) (P.rate (-6.4)) := by
    refine AErr.trans ?_
      ((freeze (here_mov h.move)).map (P.stationary w) hl sm send ha)
    exact (AErr.refl P.pos _).pair (h.slow.weaken (by rates P.L))
  have hr := e.map (P.stationary _) hs sm (D.recover m.S.idx)
    (by rintro _ ⟨y, hy, rfl⟩; exact (P.bounded.good y hy).ncAt_recover.1)
  simp only [send, D.recover_slow] at hr
  refine hr.trans (AEst.const P.pos (.of_bound' ?_))
  exact h.ok.mono fun _ hi =>
    (dist_eq_norm ..).symm.trans_le (hi.close.trans (le_abs_self _))

/-- A high-precision perturbation yields another carried base. -/
theorem perturb {b'} (err : P.Err b' b P.fine) : P.Carried d b' θ where
  toHome := h.toHome
  turn := h.turn
  base := (err.weaken (by rates P.L)).trans h.base
  slow :=
    have hl := (Lands.of_mem P.pad_bounded.compact h.env_mem).map
      (fun _ _ => continuousAt_snd) (Set.mapsTo_univ ..)
    (err.map h.env_mov.snd hl (by rates P.L) D.slowData
      (fun _ _ => (D.ncAt_slowData _).1)).trans h.slow

end

/-- Introducing yaw costs *soft* precision due to small residual,
but does not affect *fine* precision. -/
theorem rotate (h : P.Carried d b (fun _ _ => 0)) (hθ : P.Mov θ (P.rate (-0.8)))
    {ψ : ι → E → ℝ} (err : P.Err ψ θ P.soft) :
    P.Carried d (fun i x => D.yaw (ψ i x) (b i x)) θ where
  toHome := h.toHome
  turn := hθ
  base :=
    have e : P.Err b (fun i x => (d i x).2) P.soft := by
      simpa only [D.yaw_zero] using! h.base
    e.rotate err P.soft_small h.toHome.est.snd (hθ.mono (by rates P.L))
  slow := h.slow.congr <| .of_forall fun _ =>
    congrArg (· - _) (D.slowData_yaw _ _)

end Carried
end

def chi (i) := m.k.chi (P.n i)
def mag (i) := m.arms.mag (P.n i)

abbrev ArmTest (c : Arm) (q : ι → E → D.WArgs) :=
  m.arms.Test m.S m.lab m.k (m.pad P.K) c P.l P.n P.s 0 1 q

/-- Data to feed an arm, given a carried base and an offset.
Delivery has extra thin-side conditions. -/
theorem Carried.arm {P : m.Probe ι}
    {d : ι → E → D.ActPt} {b : ι → E → D.Base} {θ : ι → E → ℝ}
    (h : P.Carried d b θ)
    {c : Arm} {z : ι → E → D.Z} (hz : P.Est z P.chi)
    (tiny : ∀ᶠ i in P.l, c = .deliver →
      P.mag i * ‖(pairsPC _ (z i 0)).2‖ ≤ P.pow (-m.k.b / 2) i)
    (thin : c = .deliver → P.Mov (fun i x => (pairsPC _ (z i x)).2) (P.rate (-1.05))) :
    P.ArmTest c (fun i x => ((d i x).1, b i x, z i x)) where
  tendsto := P.top
  move := h.toHome.move'.fst.prodMk <| h.motion.prodMk (hz.mov.mono (by rates P.L))
  offset := hz.mov.mono (by rates P.L)
  thin := thin
  prm := ((P.stationary _).sub_in h.prm).mono (by rates P.L)
  point := by
    have near := est_le h.prm (w := P.rate (-1.039)) (by rates P.L) (by rates P.L)
    have offset := est_le hz (w := P.rate (-0.999)) (by rates P.L) (by rates P.L)
    filter_upwards [h.ok, h.env_mem, near, offset, tiny] with i h₀ hm hn ho ht
    exact ⟨h₀.setting, m.near_lab ((d i 0).1, b i 0) hm ((dist_eq_norm ..).trans_le hn),
      ho, ht⟩

end Probe

/-! ## To the seam -/

def budget (n : ℕ) := scaleL n ^ (-0.00017 * m.k.A)

namespace Probe

variable {m} {ι E : Type} [FastBox E] (P : m.Probe ι)

/-- Trial forward propagation: inputs have normalized processor offset. -/
structure Trial (q : ι → E → D.WArgs) : Prop where
  ok : ∀ᶠ i in P.l, m.TrialOK P.K (P.n i) (P.s i) (q i 0)
  move : P.Mov (fun i x => Dim.baseData (q i x)) (P.rate (-6.4))
  offset : P.Mov (fun i x => (q i x).2.2) 1

section
variable (q : ι → E → D.WArgs)

def plug (i) (x) := m.plug (P.n i) (P.s i) m.a.out (q i x)
def hatch (i) (x) := m.hatch (P.n i) (P.s i) (q i x)
def seam (i) (x) := m.seam (P.n i) (P.s i) (q i x)

-- Arms' turn term, including a small residual.
def turn (i) (x) :=
  m.arms.yaw m.k (P.n i) (P.s i) m.a.out (P.hatch q i x)

def residual (i) (x) := m.arms.φ (P.n i) (P.s i) m.a.out (P.hatch q i x)

end

theorem chi_pos (i) : 0 < P.chi i :=
  mul_pos (grain_pos _ _) (grain_pos _ _)

def gain := P.rate (-0.00018)

namespace Trial

variable {P} {q : ι → E → D.WArgs} (h : P.Trial q)
include h

theorem home : P.Home (fun i x => Dim.baseData (q i x)) :=
  ⟨h.ok.mono (fun _ hi => hi.1), h.move⟩

theorem plugged : ∀ᶠ i in P.l, Plug.Valid m.S m.k m.lab.j P.K 4 (P.n i) (P.s i) (q i 0) := by
  filter_upwards [h.ok] with i hi
  exact ⟨hi.1.setting, m.near_lab (Dim.baseData (q i 0)) hi.1.mem
    (hi.1.close.trans (le_weight (by cost))), hi.2⟩

theorem bounds : Plug.Bounds m.k P.l 0 1 P.n q (P.plug q) :=
  (m.attached _ P.bounded 4 m.a.out).estimates P.top h.plugged
    (h.move.mono (by rates P.L)) h.offset

theorem carried : P.Carried (fun i x => Dim.baseData (q i x))
    (fun i x => (P.hatch q i x).2.1) (fun _ _ => 0) where
  toHome := h.home
  turn := P.stationary _
  base := by
    simp only [D.yaw_zero]
    exact h.bounds.base
  slow := h.bounds.finer

theorem arm : P.ArmTest .steer (P.hatch q) := by
  have hv := P.est_of_bound h.offset (h.ok.mono fun _ hi => hi.2)
  have hu : P.Est (fun i x => (P.plug q i x).2) 1 :=
    hv.sub_in (h.bounds.offset.mono (by rates P.L))
  have hi : P.Est (fun i x => (P.hatch q i x).2.2) P.chi :=
    ((P.scalar P.chi).smul hu).mono (by rates P.L)
  exact h.carried.arm hi (.of_forall (by rintro _ ⟨⟩)) (by rintro ⟨⟩)

theorem steer :
    P.Err (fun i x => (P.seam q i x).2.2)
      (fun i x => (P.hatch q i x).2.2) (P.rate (-1.018)) ∧
    P.Err (fun i x => (P.seam q i x).2.1)
      (fun i x => D.yaw (P.turn q i x) (P.hatch q i x).2.1)
      (P.pow (-1 + m.k.A)) ∧
    P.Est (P.residual q) P.soft :=
  (m.passes.estimates P.pad_bounded m.a.out).steer h.arm

/-- Small analytic error of the normalized offset, driving the inversion. -/
theorem drift :
    P.Err (fun i x => (q i x).2.2)
      (fun i x => (P.chi i)⁻¹ • (P.seam q i x).2.2) P.gain := by
  have hd : P.Err (fun i x => (P.chi i)⁻¹ • (P.seam q i x).2.2)
      (fun i x => (P.plug q i x).2) P.gain := by
    refine (((P.scalar (fun i => (P.chi i)⁻¹)).smul h.steer.1).mono
      (by rates P.L)).congr (.of_forall fun z => ?_)
    rw [smul_sub]
    exact congrArg (Sub.sub _) (inv_smul_smul₀ (P.chi_pos _).ne' _).symm
  exact (hd.trans h.bounds.offset).symm

end Trial

/-! ## Inversion -/

/-- Target data for the first inverse: base data, normalized seam offset. -/
structure Prescribes (p : ι → E → Port D) : Prop where
  ok : ∀ᶠ i in P.l, m.SeamOK P.K (P.n i) (P.s i) (p i 0)
  move : P.Mov (fun i x => Dim.baseData (p i x)) (P.rate (-6.4))
  offset : P.Mov (fun i x => (p i x).2.2) 1

theorem norm_prescribed (p : Port D) : ‖prescribed p‖ = ‖p.2.2‖ :=
  (pairsPC _).symm.norm_map _

theorem trialOK {p : Port D} {K n s} (hp : m.SeamOK K n s p)
    {e : D.Z} (he : ‖e‖ ≤ 1) : m.TrialOK K n s (trial p e) := by
  refine ⟨hp.1, (norm_add_le (prescribed p) e).trans ?_⟩
  rw [norm_prescribed]
  exact (add_le_add hp.2 he).trans (by norm_num)

section
variable (p : ι → E → Port D)

def error (i) (x) := m.correction (P.n i) (P.s i) (p i x)

def shot (i) (x) := m.shoot (P.n i) (P.s i) (p i x)

end

abbrev tube := near P.l (0 : ι → E) 1

/-- Target contribution θ + κ U'_{q axis} in the yaw. -/
def slant (p : ι → E → Port D) (i) (x) :=
  (P.s i).turn m.k (P.n i) m.a.out +
    m.kit.tilt (P.n i) * (p i x).2.2.1 ((P.s i).head.axis m.a.out)

namespace Prescribes
variable {P} {p : ι → E → Port D} (h : P.Prescribes p)
include h

theorem prescribed_mov : P.Mov (fun i x => prescribed (p i x)) 1 :=
  h.offset.clm (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem trial {e : ι → E → D.Z} (he : P.Mov e 1) (he' : ∀ᶠ i in P.l, ‖e i 0‖ ≤ 1) :
    P.Trial (fun i x => trial (p i x) (e i x)) where
  ok := (h.ok.and he').mono (fun _ hi => trialOK hi.1 hi.2)
  move := h.move
  offset := h.prescribed_mov.add he

/-- One-step estimate. Enlarge probe by a correction variable; this is crucial
to obtain the analytic fixed-point bound. -/
theorem gain :
    P.Est (fun i (y : E × D.Z) => m.step (P.n i) (P.s i) (p i y.1) y.2) P.gain :=
  have idm : P.Mov (fun _ (y : E × D.Z) => y) 1 := AMov.id P.pos
  have lift : P.Prescribes (fun i (y : E × D.Z) => p i y.1) :=
    ⟨h.ok,
      h.move.comp (x := 0) (f := fun _ (y : E × D.Z) => y.1) idm.fst,
      h.offset.comp (x := 0) (f := fun _ (y : E × D.Z) => y.1) idm.fst⟩
  (lift.trial idm.snd (.of_forall fun _ => (norm_zero.trans_le zero_le_one))).drift

/-- The one-step gain thus controls the correction itself, given by
a fixed point throughout the probe tube. Use local uniqueness at center. -/
theorem fixed :
    P.Est (P.error p) P.gain ∧
    (∀ᶠ y in P.tube, P.error p y.1 y.2 =
      m.step (P.n y.1) (P.s y.1) (p y.1 y.2) (P.error p y.1 y.2)) ∧
    (∀ᶠ i in P.l, ∀ e, ‖e‖ ≤ m.budget (P.n i) →
      e = m.step (P.n i) (P.s i) (p i 0) e → e = P.error p i 0) := by
  obtain ⟨h₁, h₂, δ, hδ, h₃⟩ := h.gain.fix_small (x := 0) (by rates P.L)
  have hb : ∀ᶠ i in P.l, m.budget (P.n i) < δ * 1 := by rates P.L [hδ]
  exact ⟨h₁, h₂, (((tendsto_center_near P.pos).eventually h₃).and hb).mono fun _ hi e he =>
    hi.1 e (he.trans_lt hi.2)⟩

theorem small : ∀ᶠ i in P.l, ‖P.error p i 0‖ ≤ m.budget (P.n i) :=
  est_le h.fixed.1 (by rates P.L) (by rates P.L)

theorem shot_trial : P.Trial (P.shot p) :=
  h.trial (e := P.error p) (h.fixed.1.mov.mono (by rates P.L))
    (est_le h.fixed.1 (by rates P.L) (by rates P.L))

/-- Exact offset identity through the probe tube. Thus substitutions into
later legs are legitimate for analytic estimates (not just at the centers). -/
theorem eq : ∀ᶠ y in P.tube, (P.seam (P.shot p) y.1 y.2).2.2 =
    P.chi y.1 • prescribed (p y.1 y.2) := by
  filter_upwards [h.fixed.2.1] with y hy
  change _ = prescribed _ + _ - _ at hy
  have e : prescribed (p y.1 y.2) = (P.chi y.1)⁻¹ • (P.seam (P.shot p) y.1 y.2).2.2 :=
    add_right_cancel <| (sub_eq_iff_eq_add.mp hy.symm).trans (add_comm ..)
  rw [e, smul_inv_smul₀ (P.chi_pos _).ne']

theorem offset_est : P.Est (fun i x => (p i x).2.2) 1 :=
  P.est_of_bound h.offset (h.ok.mono fun _ hi => hi.2)

theorem angle : P.Mov (P.slant p) (P.rate (-0.8)) := by
  let pr (j : Fin D.d) : (Fin D.d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hp : P.Est (fun i (_ : E) => pr ((P.s i).head.axis m.a.out)) 1 :=
    est_of_mem (P.stationary _) (Set.finite_range pr).isCompact
      (.of_forall fun _ => ⟨_, rfl⟩)
  let slope := (P.scalar (fun i => m.kit.tilt (P.n i))).mul (hp.clm_apply h.offset_est.fst)
  exact (P.stationary _).add (slope.mov.mono (by rates P.L))

theorem residual : P.Err (P.turn (P.shot p)) (P.slant p) P.soft := by
  refine h.shot_trial.steer.2.2.congr ?_
  filter_upwards [h.eq] with y hy
  let j := (P.s y.1).head.axis m.a.out
  have e : (P.seam (P.shot p) y.1 y.2).2.2 (.inl j) =
      P.chi y.1 * (p y.1 y.2).2.2.1 j := by
    rw [hy]; rfl
  unfold turn Arms.yaw
  change _ + _ * (P.seam _ _ _).2.2 _ + _ - _ = _
  rw [e, ← mul_assoc]
  exact add_sub_cancel_left ..

theorem carried : P.Carried (fun i x => Dim.baseData (p i x))
    (fun i x => (P.seam (P.shot p) i x).2.1) (P.slant p) :=
  (h.shot_trial.carried.rotate h.angle h.residual).perturb
    (h.shot_trial.steer.2.1.weaken (by rates P.L))

end Prescribes

/-! ## Eventual pointwise statements -/

theorem prescribing (p : ι → Port D)
    (hp : ∀ᶠ i in P.l, m.SeamOK P.K (P.n i) (P.s i) (p i)) :
    P.Prescribes (fun i (_ : E) => p i) :=
  ⟨hp, P.stationary _, P.stationary _⟩

end Probe

section
variable (K : D.Env) (n : ℕ) (s : Setting D)

abbrev HatchOK (q : D.WArgs) :=
  Plug.Valid m.S m.k m.lab.j K 4 n s q ∧
  m.arms.Point m.S m.lab m.k (m.pad K) .steer n s (m.hatch n s q)

def disc (n : ℕ) := scaleL n ^ (-0.00001 * m.k.A)

structure Fixed (p : Port D) : Prop where
  small : ‖m.correction n s p‖ ≤ m.budget n
  trial : m.TrialOK K n s (m.shoot n s p)
  equation : m.correction n s p = m.step n s p (m.correction n s p)
  bound : ABound (m.disc n) (m.step n s p) 0 (m.budget n)
  unique (e : D.Z) (he : ‖e‖ ≤ m.budget n) (he' : e = m.step n s p e) :
    e = m.correction n s p

structure Ready (C : ℝ) : Prop where
  hatch {q} (hq : m.TrialOK K n s q) : m.HatchOK K n s q
  fixed {p} (hp : m.SeamOK K n s p) : m.Fixed K n s p
  plug {q} (hq : m.TrialOK K n s q) :
    Plug.At m.S m.k m.lab.j m.dock m.ch m.plug K 4 C n s m.a.out q
  steer : m.arms.Correct m.S m.k (m.pad K) .steer n s m.a.out m.phys m.dock

end

theorem hatch_ok {K} (hK : m.Bounded K) :
    ∀ᶠ n in atTop, ∀ s q, m.TrialOK K n s q → m.HatchOK K n s q := by
  apply m.uniform hK
  rintro ι P q rfl hq
  have ht : P.Trial (fun i (_ : ℝ) => q i) := ⟨hq, P.stationary _, P.stationary _⟩
  exact ht.plugged.and ht.arm.point

theorem fixed {K} (hK : m.Bounded K) :
    ∀ᶠ n in atTop, ∀ s p, m.SeamOK K n s p → m.Fixed K n s p := by
  apply m.uniform hK
  rintro ι P p rfl hp
  have h := P.prescribing (E := D.Z) p hp
  have step : P.Est (fun i => m.step (P.n i) (P.s i) (p i)) P.gain :=
    (h.trial (AMov.id P.pos) (.of_forall fun _ => norm_zero.trans_le zero_le_one)).drift
  obtain ⟨d, hd, C, hC, hb⟩ := step.bound
  have he : ∀ᶠ i in P.l, m.disc (P.n i) ≤ d * 1 := by rates P.L [hd]
  have he' : ∀ᶠ i in P.l, C * |P.gain i| ≤ m.budget (P.n i) := by rates P.L [hC]
  filter_upwards [h.small, h.shot_trial.ok, (tendsto_center_near P.pos).eventually h.fixed.2.1,
    h.fixed.2.2, hb, he, he'] with i h₁ h₂ h₃ h₄ hb he he'
  exact ⟨h₁, h₂, h₃, (hb.shrink he).mono he', h₄⟩

theorem ready {K} (hK : m.Bounded K) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ s, m.Ready K n s C := by
  obtain ⟨C, hC, hp⟩ := (m.attached _ hK 4 m.a.out).point
  refine ⟨C, hC, ?_⟩
  filter_upwards [m.hatch_ok hK, m.fixed hK, hp,
    m.passes.correct (m.padding hK).1 .steer m.a.out] with n hh hf hp hs
  exact fun s => ⟨hh s _, hf s _, fun hq => hp s _ (hh s _ hq).1, hs s⟩

namespace Ready

variable {m} {K : D.Env} {n s C} (h : m.Ready K n s C)
include h

theorem pass {q} (hq : m.TrialOK K n s q) :
    D.Pass m.S.idx (q.1.1.mass m.S.idx) (scaleL n)⁻¹ (scaleL n ^ m.k.A) m.a.out
      ((m.ch n s).emb m.a.out q.1.1 q.1.2 q.2) (m.arms.seam n s m.a.out (m.seam n s q)) := by
  rw [(h.plug hq).attached]
  exact h.steer.pass (h.hatch hq).2

variable {g : D.Symmetry}

theorem seam_diag {q} (hq : m.TrialOK K n s q)
    (hg : g.Diag) (hq' : m.TrialOK K n s (g.coords q)) :
    m.seam n s (g.coords q) = g.coords (m.seam n s q) := by
  have hh : m.hatch n s (g.coords q) = g.coords (m.hatch n s q) := by
    have hp := (h.plug hq).symmetry g hg (h.hatch hq').1
    unfold Lane.hatch
    rw [hp]
    rfl
  have hx := (h.hatch hq').2
  unfold Lane.seam
  rw [hh] at hx ⊢
  rw [h.steer.symm g hg (h.hatch hq).2 hx]
  rfl

/-- At transformed input, starting with exactly the same virtual coordinates
works; by local uniqueness this is the chosen solution there too. -/
theorem shoot_diag {p} (hp : m.SeamOK K n s p)
    (hg : g.Diag) (hp' : m.SeamOK K n s (g.coords p)) :
    m.shoot n s (g.coords p) = g.coords (m.shoot n s p) := by
  have hf := h.fixed hp
  have eq : m.correction n s p = m.correction n s (g.coords p) := by
    refine (h.fixed hp').unique _ hf.small (hf.equation.trans ?_)
    simp only [step]
    rw [show trial (g.coords p) _ = g.coords (m.shoot n s p) from rfl]
    rw [h.seam_diag hf.trial hg ⟨hp'.1, hf.trial.2⟩]
    rfl
  unfold shoot
  rw [← eq]; rfl

end Ready

end Lane
end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Path
