module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.ActorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Actor.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The physical dictionary: actor solution

Proof of `ActorTheory`.
Part I: plane comparison (prices for actual versus plane operators).
Part II: accuracy budgeting and abstract Picard iteration.
Part III: writing each column and conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Actor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
# Plane comparison

For the proof of `ActorTheory`. Compare the actual density,
divergence and response with those in the algebraic plane limit.

`Linked` is a price/Lipschitz estimate on two values; `Peer` an
estimate on a field in a hop and a ruling waveform. The latter is
stable through differentiation: in parallel directions we have tiny
derivative (width), along the ruling we have an exact comparison of
derivatives (axis compatibility). These estimates suffice to compare
the jets. We apply the general polynomial calculus of `EE.Rel`;
we also use the Bianchi identity directly in the actual metric.
-/

section
namespace Stage
open scoped RealArith

open Filter Set ZoomCalc
open scoped Matrix

/-- Arithmetic of the separated rates. -/
local macro "stage_arith" a:term:max " [" es:term,* "]" : tactic =>
  `(tactic| rarith [(good $a).pos, (good $a).gain_le, (good $a).b_le,
      (good $a).N_le, $es,*])

local macro "stage_arith" a:term:max : tactic =>
  `(tactic| stage_arith $a [])

section

variable [Zoom] {ι : Type} {a : Stage ι}

section
variable [a.Ready]

lemma level_mono : Monotone a.level := by
  intro i j hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hij) (by stage_arith a)) _

lemma level_start (i : ℕ) : a.p₀ ≤ a.level i := by
  simpa [level] using level_mono (a := a) (Nat.zero_le i)

lemma hard_level {i : ℕ} (h : i ≤ a.n) :
    a.level i + 4*a.N ≤ a.hard :=
  add_le_add_left (level_mono h) _

lemma hop_self (x : a.D) :
    a.hop x (axis x.val.2) = x :=
  (a.good.base x x.property).hop_axis _ mem_disc_self

end

lemma level_succ (i : ℕ) :
    a.level (i+1) = a.level i + a.gain := by
  unfold level
  rw [Nat.cast_succ]; rarith

/-! ## Price relation at a point -/

structure Linked (x : a.D) (p : ℝ) (z : KC) (g : a.R) : Prop where
  price : Price p z
  diff : Price (p + 1000*a.N) (z - ev x g)

variable {x : a.D} {p q : ℝ}

section Linked
variable {z : KC} {g : a.R}

lemma Linked.refl (h : Price p z) (e : ev x g = z) : Linked x p z g :=
  ⟨h, by rw [e, sub_self]; exact Price.zero⟩

lemma Linked.mono (h : Linked x p z g) (l : q ≤ p) :
    Linked x q z g :=
  ⟨h.price.mono l, h.diff.mono (add_le_add_left l _)⟩

variable [a.Ready]

lemma Linked.other (h : Linked x p z g) : Price p (ev x g) := by
  rw [← sub_add_cancel (ev x g) z]
  exact (h.diff.sub_symm.mono (by stage_arith a)).add h.price

lemma Linked.mul {z' : KC} {g' : a.R}
    (h : Linked x p z g) (k : Linked x q z' g') :
    Linked x (p+q) (z*z') (g*g') := by
  refine ⟨h.price.mul k.price, ?_⟩
  rw [map_mul]
  apply Price.sub_trans (b := z * ev x g')
  · rw [← mul_sub, add_assoc]; exact h.price.mul k.diff
  · rw [← sub_mul, add_right_comm p]; exact h.diff.mul k.other

def rel (x : a.D) : EE.Rel KC a.R where
  r n := Linked x (-(n*a.w))
  mono h l := h.mono (neg_le_neg
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) a.good.pos.le))
  add h k := ⟨h.price.add k.price, by
    rw [map_add, add_sub_add_comm]; exact h.diff.add k.diff⟩
  neg h := ⟨h.price.neg, by rw [map_neg, neg_sub_neg]; exact h.diff.sub_symm⟩
  mul h k := by rw [Nat.cast_add, add_mul, neg_add]; exact h.mul k
  zero := Linked.refl Price.zero (map_zero _)
  one := by rw [Nat.cast_zero, zero_mul, neg_zero]; exact Linked.refl Price.one (map_one _)
  half := by
    rw [Nat.cast_zero, zero_mul, neg_zero]
    exact Linked.refl half_price (AlgHom.commutes ..)

end Linked

/-! ## Fields along the ruling -/

abbrev Quad := Fin 4 → K

def pt (x : a.D) : Quad := axis x.val.2

variable [a.Ready]

def along (x : a.D) {s} (hs : s ∈ disc a.w x.val.2) : a.D :=
  ⟨(x.val.1, s), a.good.stable.axis x.property x.property hs⟩

structure Peer (x : a.D) (p : ℝ) (f : Quad → KC) (g : a.R) : Prop where
  hol : Hol f (a.rect x)
  price : ∀ z ∈ a.rect x, Price p (f z)
  diff : ∀ s (hs : s ∈ disc a.w x.val.2),
    Price (p+1000*a.N) (f (axis s) - ev (along x hs) g)

section Peer

variable {f : Quad → KC} {g : a.R}

lemma Peer.link (h : Peer x p f g) :
    Linked x p (f (pt x)) g :=
  ⟨h.price _ mem_box_self, h.diff _ mem_disc_self⟩

lemma Peer.mono (h : Peer x p f g) (l : q ≤ p) :
    Peer x q f g :=
  ⟨h.hol, fun z hz => (h.price z hz).mono l,
    fun s hs => (h.diff s hs).mono (add_le_add_left l _)⟩

def constant (a : Stage ι) (c : KC) : a.R :=
  Line.wave (f := fun _ => c) (fun _ _ => .const _)

lemma Peer.mul (h : Peer x p f g) {c : KC} (k : Price q c) :
    Peer x (q+p) (fun z => c * f z) (a.constant c * g) := by
  refine ⟨(Hol.const c).mul h.hol, fun z hz => k.mul (h.price z hz), fun s hs => ?_⟩
  rw [map_mul, show ev (along x hs) (a.constant c) = c from rfl,
    ← mul_sub, add_assoc]
  exact k.mul (h.diff s hs)

variable [ArcTheory]

lemma isConst (c : KC) : a.sky.D.IsConst (a.constant c) := by
  have z : a.sky.δ (a.constant c) = 0 := by
    refine extR fun y => ?_
    rw [map_zero]
    exact ((a.constant c).dt_eq (fun _ => c) (fun _ => rfl) y).trans (difZ_const ..)
  intro i
  rw [Plane.Sky.D_apply, z, ite_self]

lemma axis_dif (s : K) : difZ axis s 1 = Pi.single 3 1 := by
  have h : HolAt axis s := ⟨0, hol_axis.mono (subset_univ _)⟩
  funext i
  rw [← h.difZ_apply]
  fin_cases i <;> simp [axis, difZ_const, difZ_id]

lemma Peer.der (h : Peer x p f g) (i) :
    Peer x (p-a.w) (Cal.D i f) (a.sky.D i g) := by
  have pr {z} (hz : z ∈ a.rect x) :
      Price (p + -a.width i) (Cal.D i f z) := by
    refine h.hol.price_difZ_box h.price hz (fun j => ?_)
    rw [Pi.single_apply]
    split
    · next e => rw [e, add_neg_cancel]; exact Price.one
    · exact Price.zero
  refine ⟨h.hol.hol_difZ_const (.box ..) _, fun z hz =>
    (pr hz).mono (by unfold width; split <;> stage_arith a), fun s hs => ?_⟩
  rw [Plane.Sky.D_apply]
  by_cases hi : i = 3
  swap
  · rw [ite_eq_right hi, map_zero, sub_zero]
    refine (pr (a.axis_rect x hs)).mono ?_
    rw [width, ite_eq_right hi]
    stage_arith a
  subst i
  have A := hol_axis.mono (subset_univ (disc a.w x.val.2))
  have F := h.hol.comp A (a.axis_rect x)
  have G := g.line x x.property
  have k (t) (ht : t ∈ disc a.w x.val.2) :
      Price (p+1000*a.N) (f (axis t) - g.rep (x.val.1, t)) := by
    change Price _ (_ - g.rep (along x ht).val)
    rw [g.rep_val (along x ht)]
    exact h.diff t ht
  have u := (F.sub G).price_difZ_disc k hs Price.one
  rw [(F.at_disc hs).difZ_sub (G.at_disc hs),
    (h.hol.at_box (a.axis_rect x hs)).difZ_comp (A.at_disc hs), axis_dif] at u
  rw [ite_eq_left rfl]
  exact u.mono (by rarith)

end Peer

/-! ## Matrix fields -/

def Peers (x : a.D) (p : ℝ) (f : Quad → Mat 4) (g : a.M 4) : Prop :=
  ∀ i j, Peer x p (fun z => f z i j) (g i j)

variable {f : Quad → Mat 4} {g : a.M 4}

lemma Peers.nice (h : Peers x p f g) : Cal.niceM f (pt x) :=
  fun i j => (h i j).hol.at_box mem_box_self

lemma Peers.norm (h : Peers x p f g) {c : KC} (hc : ExactPrice (-p) c) :
    Peers x (-a.w) (fun z => c • f z) (a.constant c • g) :=
  fun i j => ((h i j).mul hc.price).mono (by stage_arith a)

lemma peers_whole {V : Set (Site ι)} (wide : a.Wide (whole g))
    (paid : PaidM V p g) (v : a.Stable V) (hx : x.val ∈ V) :
    Peers x p (whole g ∘ a.hop x) g := by
  intro i j
  refine ⟨wide_mat.mp wide i j x x.property, fun z hz => ?_, fun s hs => ?_⟩
  · have hd := a.good.stable x x.property hz
    rw [Function.comp_apply, whole_val g ⟨_, hd⟩]
    exact paid i j _ (v x hx hz)
  · rw [Function.comp_apply, (a.good.base x x.property).hop_axis s hs]
    change Price _ ((g i j).rep (along x hs).val - _)
    rw [R.rep_val, sub_self]
    exact Price.zero

lemma Peers.val (h : Peers x (-a.w) f g) :
    (rel x).mat 3 (f (pt x)) g :=
  fun i j => (h i j).link.mono (by push_cast; stage_arith a)

variable [ArcTheory]

lemma Peers.dm (h : Peers x (-a.w) f g) (i) :
    (rel x).mat 3 (EE.Spot.dm f (pt x) i) (a.sky.D.dm g i) :=
  fun j k => ((h j k).der i).link.mono (by push_cast; stage_arith a)

lemma Peers.ddm (h : Peers x (-a.w) f g) (i j) :
    (rel x).mat 3 (EE.Spot.ddm f (pt x) i j) (a.sky.D.ddm g i j) :=
  fun k l => (((h k l).der j).der i).link.mono (by push_cast; stage_arith a)

/-! ## Background -/

lemma g_price (y : a.D) : Price (-a.w) (a.g y) := by
  rw [← sub_add_cancel (a.g y) (a.m y)]
  have hm := paid_m.val y y.property
  rw [atM_m] at hm
  exact ((a.good.base y y.property).g_err.mono (by stage_arith a)).add hm

lemma peers_g : Peers x (-a.w) (a.g ∘ a.hop x) a.sky.m := by
  intro i j
  refine ⟨wide_mat.mp a.good.g_wide i j x x.property, fun z hz => ?_, fun s hs => ?_⟩
  · exact (g_price ⟨_, a.good.stable x x.property hz⟩).entry i j
  · rw [Function.comp_apply, (a.good.base x x.property).hop_axis s hs, ← atM_apply, atM_m]
    exact ((a.good.base _ (along x hs).property).g_err.entry i j).mono (by stage_arith a)

lemma rel_inv :
    (rel x).mat 3 ((a.g ∘ a.hop x) (pt x))⁻¹ a.sky.m⁻¹ := by
  let t := ((a.g ∘ a.hop x) (pt x))⁻¹
  let u := atM x a.sky.u
  have tx : t * a.g x = 1 := by
    have e := Matrix.nonsing_inv_mul _ (a.good.base x x.property).metric.det_ne.isUnit
    unfold t pt
    rw [Function.comp_apply, hop_self] at *
    exact e
  have ux : a.m x * u = 1 := by
    rw [← atM_m x, ← map_mul]
    have e : a.sky.m * a.sky.u = 1 := Plane.metric_mul a.sky.inverse
    rw [e, map_one]
  have pu : Price (-a.w) u := paid_u.val x x.property
  have diff {p} (h : Price p t) : Price (p+1000*a.N+-a.w) (t-u) := by
    have eq : t-u = t * (a.m x - a.g x) * u := by
      rw [mul_sub, sub_mul, tx, one_mul, mul_assoc, ux, mul_one]
    rw [eq]
    exact (h.mul (a.good.base x x.property).g_err.sub_symm).mul pu
  have pt : Price (-a.w) t := by
    by_cases hz : t = 0
    · rw [hz]; exact Price.zero
    obtain ⟨p, hp⟩ := exists_exact hz
    refine hp.price_iff.mpr ?_
    by_contra! l
    have hi : High p t :=
      sub_add_cancel t u ▸ ((diff hp.price).high (by stage_arith a)).add (pu.high l)
    exact hp.low hi
  rw [a.sky.inv]
  exact fun i j =>
    ⟨(pt.entry i j).mono (by push_cast; stage_arith a),
     ((diff pt).entry i j).mono (by push_cast; stage_arith a)⟩

lemma rel_vol :
    (rel x).r 3 ((a.μ ∘ a.hop x) (pt x)) a.sky.ν := by
  rw [Function.comp_apply, pt, hop_self]
  have m := a.good.base x x.property
  refine ⟨?_, m.μ_err.mono (by push_cast; stage_arith a)⟩
  rw [← sub_add_cancel (a.μ x) (a.ν x)]
  exact (m.μ_err.mono (by push_cast; stage_arith a)).add
    (m.ν_price.mono (by push_cast; stage_arith a))

omit [ArcTheory] in
lemma rel_Λ : (rel x).r 3 a.Λ 0 := by
  have p := (a.good.base x x.property).Λ_err
  exact ⟨p.mono (by push_cast; stage_arith a), by
    rw [map_zero, sub_zero]
    exact p.mono (by push_cast; stage_arith a)⟩

lemma rel_density :
    (rel x).mat 27 (a.density x) a.sky.E :=
  (rel x).density rel_Λ rel_vol peers_g.val rel_inv peers_g.dm peers_g.ddm

lemma paid_E : PaidM (a.U 0) (12*a.N) a.sky.E := by
  intro i j x hx
  rw [← sub_add_cancel (ev x _) (a.density x i j)]
  have l := Linked.diff (rel_density (x := x) i j)
  exact (l.sub_symm.mono (by push_cast; stage_arith a)).add
    (((a.good.defect x hx).entry i j).mono (by
      unfold hard; stage_arith a [a.level_start a.n]))

/-! ## Estimates for operators on variations -/

lemma Peers.rel_lin (h : Peers x (-a.w) f g) :
    (rel x).mat 33
      (EE.Spot.linDensity a.Λ (a.μ ∘ a.hop x) (a.g ∘ a.hop x) f (pt x))
      (a.sky.D.linDensity 0 a.sky.ν a.sky.m g) :=
  (rel x).linDensity rel_Λ rel_vol peers_g.val rel_inv peers_g.dm peers_g.ddm
    h.val h.dm h.ddm

lemma Peers.rel_conn (h : Peers x (-a.w) f g) (i j k) :
    (rel x).r 12
      (EE.Spot.linChrist (a.g ∘ a.hop x) f (pt x) i j k)
      (a.sky.D.linChrist a.sky.m g i j k) :=
  (rel x).linChrist rel_inv peers_g.dm h.val h.dm i j k

lemma Peers.rel_div (h : Peers x (-a.w) f g) (i) :
    (rel x).r 9
      (EE.Spot.divDen (a.g ∘ a.hop x) f (pt x) i)
      (a.sky.D.divDen a.sky.m g i) :=
  (rel x).divDen ((rel x).christ rel_inv peers_g.dm) h.val h.dm i

omit [ArcTheory] in
lemma release {c z : KC} (hc : ExactPrice (-p) c) {n : ℕ} {r : a.R}
    (h : (rel x).r n (c * z) (a.constant c * r)) :
    Linked x (p-n*a.w) z r := by
  let d := a.constant c⁻¹
  have ld : Linked x p c⁻¹ d :=
    Linked.refl ((neg_neg p) ▸ hc.low.inv) rfl
  have one : d * a.constant c = 1 := extR fun y => by
    rw [map_mul, map_one]
    exact inv_mul_cancel₀ hc.ne_zero
  have k := ld.mul h
  rwa [inv_mul_cancel_left₀ hc.ne_zero, ← mul_assoc, one, one_mul] at k

variable [Cal.ZoomTheory]

lemma Peers.lin (h : Peers x p f g) (i j) :
    Linked x (p-33*a.w)
      (EE.Spot.linDensity a.Λ (a.μ ∘ a.hop x) (a.g ∘ a.hop x) f (pt x) i j)
      (a.sky.response g i j) := by
  have hc := (ExactPrice.mon (-p)).ofK
  have k := (h.norm hc).rel_lin i j
  rw [(EE.Spot.linDensity_linear ..).smul _ h.nice,
    (a.sky.D.linDensity_linear ..).smul (isConst _)] at k
  exact release hc k

lemma Peers.conn (h : Peers x p f g) (i j k) :
    Linked x (p-12*a.w)
      (EE.Spot.linChrist (a.g ∘ a.hop x) f (pt x) i j k)
      (a.sky.D.linChrist a.sky.m g i j k) := by
  have hc := (ExactPrice.mon (-p)).ofK
  have m := (h.norm hc).rel_conn i j k
  rw [(EE.Spot.linChrist_linear ..).smul _ h.nice,
    (a.sky.D.linChrist_linear ..).smul (isConst _)] at m
  exact release hc m

lemma Peers.div (h : Peers x p f g) (i) :
    Linked x (p-9*a.w)
      (EE.Spot.divDen (a.g ∘ a.hop x) f (pt x) i)
      (a.sky.D.divDen a.sky.m g i) := by
  have hc := (ExactPrice.mon (-p)).ofK
  have k := (h.norm hc).rel_div i
  rw [(EE.Spot.divDen_linear ..).smul _ h.nice,
    (a.sky.D.divDen_linear ..).smul (isConst _)] at k
  exact release hc k

/-! ## The debt estimate -/

def Clean (T : a.M 4) (x : a.D) : Prop :=
  Price a.hard (a.divergence (whole T) x)

variable {V : Set (Site ι)} {T : a.M 4}

omit [Cal.ZoomTheory] in
lemma PaidM.stress (h : PaidM V p T) :
    PaidM V (p-2*a.w) (a.sky.stress T) :=
  ((paid_m.mul h).mul paid_m).mono (by rarith)

omit [Cal.ZoomTheory] in
lemma PaidM.invert (h : PaidM V p (a.sky.stress T)) :
    PaidM V (p-2*a.w) T := by
  rw [← a.sky.un_stress T]
  exact ((paid_u.mul h).mul paid_u).mono (by rarith)

/-- A clean point has little debt, provided we can afford the raw stress. -/
lemma debt_estimate [EE.Theory]
    (wide : a.Wide (whole T)) (s : T.IsSymm)
    (p : ℝ) (limit : p+4*a.N ≤ a.hard)
    (v : a.Stable V) (h : PaidM V (p-10*a.N) (a.sky.stress T))
    (hx : x.val ∈ V) (good : Clean T x) (i) :
    Price (p+2*a.N) (ev x (a.sky.debt (a.sky.stress T) i)) := by
  rw [a.sky.debt_stress s]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Price.sum fun j _ => ?_
  have k := (peers_whole wide h.invert v hx).div j
  have q : Price (p+3*a.N) (ev x (a.sky.D.divDen a.sky.m T j)) := by
    rw [← sub_add_cancel (ev x _) (a.divergence (whole T) x j)]
    exact (k.diff.sub_symm.mono (by stage_arith a)).add
      ((good j).mono (by stage_arith a [limit]))
  exact ((paid_m i j x hx).mul q).mono (by stage_arith a)

section Clean

omit [ArcTheory]

omit [Cal.ZoomTheory] in
lemma hop_mem (x : a.D) :
    ∀ᶠ z in Cal.hood (pt x), a.hop x z ∈ a.D :=
  have h : ∀ᶠ z in Cal.hood (pt x), z ∈ a.rect x :=
    (WideZ.box ..).near mem_box_self
  h.mono fun _ hz => a.good.stable x x.property hz

omit [a.Ready] [Cal.ZoomTheory] in
lemma Wide.nicely {F : AccentMat ι} (h : a.Wide F) (x : a.D) :
    Cal.niceM (F ∘ a.hop x) (pt x) :=
  Cal.niceM_zoom.mpr ((h x x.property).at_box mem_box_self)

lemma Wide.congr_divergence {F G : AccentMat ι} (h : a.Wide F)
    (e : EqOn F G a.D) (x : a.D) :
    a.divergence F x = a.divergence G x :=
  (EE.Spot.divDen_linear _).congr (h.nicely x)
    ((hop_mem x).mono fun _ hz => e hz)

lemma clean_zero : Clean (0 : a.M 4) x := by
  have w : a.Wide (0 : AccentMat ι) := fun _ _ => Hol.const _
  have e : EqOn (0 : AccentMat ι) (whole (0 : a.M 4)) a.D := by
    intro y hy
    rw [whole_val _ ⟨_, hy⟩, map_zero]; rfl
  rw [Clean, ← w.congr_divergence e]
  rw [show a.divergence 0 x = 0 from (EE.Spot.divDen_linear _).zero _]
  exact Price.zero

lemma Clean.add {F G : a.M 4}
    (hx : Clean F x) (gx : Clean G x)
    (h : a.Wide (whole F)) (g : a.Wide (whole G)) :
    Clean (F+G) x := by
  have w : a.Wide (whole F + whole G) :=
    fun y hy => (h y hy).add (g y hy)
  have e : EqOn (whole F + whole G) (whole (F+G)) a.D := by
    intro y hy
    simp only [Pi.add_apply, whole_val _ ⟨_, hy⟩, map_add]
  rw [Clean, ← w.congr_divergence e]
  have d : a.divergence (whole F + whole G) x = _ :=
    (EE.Spot.divDen_linear _).add (h.nicely x) (g.nicely x)
  rw [d]
  exact Price.add hx gx

lemma Clean.sub {F G : a.M 4}
    (hx : Clean F x) (gx : Clean G x)
    (h : a.Wide (whole F)) (g : a.Wide (whole G)) :
    Clean (F-G) x := by
  have w : a.Wide (whole F - whole G) :=
    fun y hy => (h y hy).sub (g y hy)
  have e : EqOn (whole F - whole G) (whole (F-G)) a.D := by
    intro y hy
    simp only [Pi.sub_apply, whole_val _ ⟨_, hy⟩, map_sub]
  rw [Clean, ← w.congr_divergence e]
  have d : a.divergence (whole F - whole G) x = _ :=
    (EE.Spot.divDen_linear _).sub (h.nicely x) (g.nicely x)
  rw [d]
  exact Price.sub hx gx

end Clean

/-! ## Neutral responses are clean and close to plane responses -/

def Answers (H T : a.M 4) : Prop :=
  ∀ x : a.D, x.val ∈ a.U 0 → a.Lin (whole H) (whole T) x

lemma Answers.compare {H : a.M 4} (h : Answers H T)
    (hw : a.Wide (whole H)) (hp : PaidM a.D p H)
    (x : a.D) (hx : x.val ∈ a.U 0) (i j) :
    Linked x (p-33*a.w) (ev x (T i j)) (a.sky.response H i j) := by
  have e := Cal.hood_self (x := pt x) (h x hx)
  rw [Function.comp_apply, pt, hop_self, whole_val] at e
  rw [← atM_apply, e]
  exact (peers_whole hw hp a.good.stable x.property).lin i j

lemma Answers.paid {H : a.M 4} (h : Answers H T)
    (hw : a.Wide (whole H)) (hp : PaidM a.D p H) :
    PaidM (a.U 0) (p-33*a.w) T :=
  fun i j x hx => (h.compare hw hp x hx i j).price

lemma Answers.error {H : a.M 4} (h : Answers H T)
    (hw : a.Wide (whole H)) (hp : PaidM a.D p H) :
    PaidM (a.U 0) (p+999*a.N) (T - a.sky.response H) := by
  intro i j x hx
  rw [Matrix.sub_apply, map_sub]
  exact (h.compare hw hp x hx i j).diff.mono (by stage_arith a)

variable [EE.Theory]

lemma Answers.clean {H : a.M 4} (h : Answers H T)
    (hw : a.Wide (whole H)) (hp : PaidM a.D a.floor H)
    (hs : H.IsSymm) (tw : a.Wide (whole T)) (hx : x.val ∈ a.U 0) :
    Clean T x := by
  have k := a.good.base x x.property
  have s : EE.Spot.IsSymmAt (whole H ∘ a.hop x) (pt x) :=
    ⟨hw.nicely x, (hop_mem x).mono (fun _ hz => whole_symm hs _ hz)⟩
  have peers := peers_whole hw hp a.good.stable x.property
  have v := k.metric.divDen_linDensity a.Λ k.volume s
  have e := ((EE.Spot.divDen_linear _).congr (tw.nicely x) (h x hx)).trans v
  unfold Clean
  rw [show a.divergence (whole T) x = _ from e]
  refine Price.neg (fun i => ?_)
  unfold EE.Spot.varDivDen EE.divDen
  simp only [Pi.zero_apply, Matrix.zero_apply, Finset.sum_const_zero, zero_add]
  exact Price.sum fun j _ => Price.sum fun l _ =>
    ((peers.conn i j l).price.mul ((a.good.defect x hx).entry j l)).mono
      (by unfold floor; stage_arith a)

end

/-!
# Accuracy budgeting

For the proof of `ActorTheory`. Our Picard iteration has an anisotropic
price scale: six tiers (trace, screen derivative modulo Q, parallel stress,
two grades of lateral stress, debt). In one round each is funded separately.

* `Packet` and `score`: readouts.
* `Fits`: invariant; see `Budget` for the price table. In particular
  we never give up control of the parallel stresses while operating on
  their derivatives.
* `Round`: the task for a Picard step, with clean compatibility hypothesis
  expressed as a better price on the debt there.
* `Round.Funded`: what it means to achieve a desired packet with the
  required accuracy, keeping clean compatibility. This is additive;
  thus the work can be split, for instance among columns.
-/

section

variable [Zoom] {ι : Type} {a : Stage ι}

variable {V V' : Set (Site ι)} {p : ℝ} {n k : ℕ}

lemma PaidM.zero : PaidM V p (0 : a.M n) :=
  fun _ _ => Paid.zero

lemma PaidM.add {F G : a.M n} (h : PaidM V p F) (k : PaidM V p G) :
    PaidM V p (F+G) :=
  fun i j => (h i j).add (k i j)

lemma PaidM.on {F : a.M n} (h : PaidM V p F) (v : V' ⊆ V) :
    PaidM V' p F :=
  fun i j => (h i j).on v

/-! ## Screen projection -/

def ModPaid (V : Set (Site ι)) (p : ℝ) (F : a.M 2) : Prop :=
  ∀ x, x.val ∈ V → ∃ z : KC, Price p (atM x F - z • a.Q x)

lemma ev_pair (x) (F G : a.M n) :
    ev x (EE.pair F G) = EE.pair (atM x F) (atM x G) := by
  simp [EE.pair, atM_apply]

section ModPaid

variable {F F' : a.M 2}

lemma PaidM.modPaid (h : PaidM V p F) : ModPaid V p F :=
  fun x hx => ⟨0, by rw [zero_smul, sub_zero]; exact h.val x hx⟩

lemma ModPaid.sub (h : ModPaid V p F) (k : ModPaid V p F') :
    ModPaid V p (F-F') := by
  intro x hx
  obtain ⟨z, hz⟩ := h x hx
  obtain ⟨w, hw⟩ := k x hx
  exact ⟨z-w, by rw [map_sub, sub_smul, sub_sub_sub_comm]; exact hz.sub hw⟩

lemma ModPaid.paid [a.Ready] [ArcTheory]
    (h : ModPaid V p F)
    (tr : Paid V p (EE.pair a.sky.G F)) :
    PaidM V (p-3*a.w) F := by
  refine paidM_iff.mpr fun x hx => ?_
  obtain ⟨z, hz⟩ := h x hx
  have b := a.good.base x x.property
  have d : Price (-a.w+p) (EE.pair (a.G x) (atM x F - z • a.Q x)) :=
    Price.sum fun i _ => Price.sum fun j _ => (b.G_price.entry i j).mul (hz.entry i j)
  rw [EE.pair_sub, EE.pair_smul] at d
  have tr' := tr x hx
  rw [ev_pair, atM_G] at tr'
  have m : Price (-a.w+p) (z * EE.pair (a.G x) (a.Q x)) := by
    rw [← sub_sub_self (EE.pair (a.G x) (atM x F)) (z * _)]
    exact (tr'.mono (by stage_arith a)).sub d
  have n := m.div b.Q_low
  rw [mul_div_cancel_right₀ _ b.Q_low.ne_zero] at n
  rw [← sub_add_cancel (atM x F) (z • a.Q x)]
  exact (hz.mono (by stage_arith a)).add ((n.smul b.Q_price).mono (by rarith))

end ModPaid

/-! ## The price tiers -/

abbrev Vec (a : Stage ι) (n : ℕ) := Fin n → a.R

structure Budget (V : Set (Site ι)) (p : ℝ)
    (τ : a.R) (t : a.M 2) (P : a.M 4) (e : a.Vec 2) (f : a.R) (d : a.Vec 4) : Prop where
  trace : Paid V p τ
  turn : ModPaid V (p-8*a.gain) t
  par (i j) (hi : i ≠ 3) (hj : j ≠ 3) :
    Paid V (p-a.N+20*a.b) (P i j)
  side (i) : Paid V (p-2*a.N) (e i)
  tail : Paid V (p-3*a.N) f
  debt (i) : Paid V (p+8*a.gain) (d i)

def Packet (a : Stage ι) :=
  a.R × a.M 2 × a.M 4 × a.Vec 2 × a.R × a.Vec 4
deriving AddCommGroup

def pack (trace : a.R := 0) (turn : a.M 2 := 0) (par : a.M 4 := 0)
    (side : a.Vec 2 := 0) (tail : a.R := 0) (debt : a.Vec 4 := 0) : Packet a :=
  (trace, turn, par, side, tail, debt)

lemma pack_add (τ τ' : a.R) (t t' P P' e e' f f' d d') :
    pack τ t P e f d + pack τ' t' P' e' f' d' =
      pack (τ+τ') (t+t') (P+P') (e+e') (f+f') (d+d') := rfl

lemma pack_sub (τ τ' : a.R) (t t' P P' e e' f f' d d') :
    pack τ t P e f d - pack τ' t' P' e' f' d' =
      pack (τ-τ') (t-t') (P-P') (e-e') (f-f') (d-d') := rfl

abbrev Fits (V : Set (Site ι)) (p : ℝ) (m : Packet a) : Prop :=
  Budget V p m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2

lemma fits_pack (τ : a.R) (t P e f d) :
    Fits V p (pack τ t P e f d) ↔ Budget V p τ t P e f d := Iff.rfl

lemma Fits.zero : Fits V p (0 : Packet a) :=
  ⟨Paid.zero, PaidM.zero.modPaid, fun _ _ _ _ => Paid.zero,
    fun _ => Paid.zero, Paid.zero, fun _ => Paid.zero⟩

variable {m m' : Packet a}

lemma Fits.sub (h : Fits V p m) (k : Fits V p m') :
    Fits V p (m-m') :=
  ⟨h.trace.sub k.trace, h.turn.sub k.turn,
    fun i j hi hj => (h.par i j hi hj).sub (k.par i j hi hj),
    fun i => (h.side i).sub (k.side i),
    h.tail.sub k.tail, fun i => (h.debt i).sub (k.debt i)⟩

lemma Fits.neg (h : Fits V p m) : Fits V p (-m) := by
  rw [← zero_sub]
  exact Fits.zero.sub h

lemma Fits.add (h : Fits V p m) (k : Fits V p m') : Fits V p (m+m') := by
  rw [← sub_neg_eq_add]
  exact h.sub k.neg

/-! ## Scoring -/

def side (S : a.M 4) : a.Vec 2 := fun i => S 3 (Plane.Y i)

section Score

variable [a.Ready] [ArcTheory]

def score (S : a.M 4) : Packet a :=
  pack (a.sky.τ S) (a.sky.turn S) S (side S) (S 3 3) (a.sky.debt S)

lemma trace_sub (S S' : a.M 4) :
    a.sky.τ (S-S') = a.sky.τ S - a.sky.τ S' := EE.pair_sub ..

lemma turn_sub (S S' : a.M 4) :
    a.sky.turn (S-S') = a.sky.turn S - a.sky.turn S' :=
  Matrix.ext fun _ _ => map_sub a.sky.δ _ _

lemma debt_sub (S S' : a.M 4) :
    a.sky.debt (S-S') = a.sky.debt S - a.sky.debt S' := by
  funext i
  rw [Pi.sub_apply]
  unfold Plane.Sky.debt
  split
  · rw [trace_sub, turn_sub, EE.pair_sub, map_sub, ← mul_sub, sub_sub_sub_comm]
  · rw [Matrix.sub_apply, map_sub, neg_sub, neg_sub_neg]

lemma score_sub (S S' : a.M 4) :
    score (S-S') = score S - score S' := by
  unfold score
  rw [trace_sub, turn_sub, debt_sub]
  rfl

lemma score_zero : score (0 : a.M 4) = 0 := by
  simpa only [sub_self] using score_sub (0 : a.M 4) 0

lemma score_add (S S' : a.M 4) :
    score (S+S') = score S + score S' := by
  apply sub_eq_iff_eq_add.mp
  rw [← score_sub, add_sub_cancel_right]

lemma stress_sub (S S' : a.M 4) :
    a.sky.stress (S-S') = a.sky.stress S - a.sky.stress S' := by
  simp only [Plane.Sky.stress, mul_sub, sub_mul]

lemma stress_add (S S' : a.M 4) :
    a.sky.stress (S+S') = a.sky.stress S + a.sky.stress S' := by
  simp only [Plane.Sky.stress, mul_add, add_mul]

variable {S : a.M 4}

lemma PaidM.turn (h : PaidM V p S) (v : a.Stable V) :
    PaidM V (p-a.w) (a.sky.turn S) :=
  fun i j => (h (Plane.Y i) (Plane.Y j)).der v

lemma turn_symm (h : S.IsSymm) : (a.sky.turn S).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => congrArg a.sky.δ (h.apply _ _)

lemma PaidM.trace (h : PaidM V p S) :
    Paid V (p-a.w) (a.sky.τ S) :=
  (paid_u.pair h).mono (by rarith)

lemma PaidM.debt (h : PaidM V p S) (v : a.Stable V) (i) :
    Paid V (p-2*a.w) (a.sky.debt S i) := by
  rw [Plane.Sky.debt]
  split
  · exact Paid.half.times (((h.trace.der v).mono (by rarith)).sub
      ((paid_G.pair (h.turn v)).mono (by rarith)))
  · exact ((h 0 i).der v).neg.mono (by stage_arith a)

lemma PaidM.fits (h : PaidM V (p+10*a.gain) S) (v : a.Stable V) :
    Fits V p (score S) :=
  ⟨h.trace.mono (by stage_arith a), ((h.turn v).mono (by stage_arith a)).modPaid,
   fun i j _ _ => (h i j).mono (by stage_arith a),
   fun i => (h 3 (Plane.Y i)).mono (by stage_arith a),
   (h 3 3).mono (by stage_arith a), fun i => (h.debt v i).mono (by stage_arith a)⟩

abbrev Balanced (V : Set (Site ι)) (p : ℝ) (S : a.M 4) :=
  Budget V p (a.sky.τ S) (a.sky.turn S) S (side S) (S 3 3) (a.sky.debt S)

/-- Recover the full stress, using symmetry and the trace. -/
lemma Balanced.coarse (h : Balanced V p S) (s : S.IsSymm) :
    PaidM V (p-3*a.N) S := by
  have pair : Paid V (p-3*a.N) (EE.pair a.sky.G (Plane.scr S)) :=
    (paid_G.pair (F := a.sky.G) (G := Plane.scr S)
      (fun i j => h.par _ _ (Plane.Y_ne i) (Plane.Y_ne j))).mono (by stage_arith a)
  have last (j) : Paid V (p-3*a.N) (S 3 j) := by
    rcases Plane.blocks j with rfl | ⟨i, rfl⟩ | rfl
    · have e : EE.pair a.sky.G (Plane.scr S) - a.sky.τ S = 2 * S 3 0 := by
        rw [Plane.Sky.τ, Plane.Sky.u, Plane.pair_metric, s.apply 3 0,
          ← sub_add_eq_sub_sub, sub_sub_cancel, two_mul]
      have k := Paid.half.times (pair.sub (h.trace.mono (by stage_arith a)))
      rwa [e, ← mul_assoc, EE.half_mul_two, one_mul] at k
    · exact (h.side i).mono (by stage_arith a)
    · exact h.tail
  intro i j
  by_cases hi : i = 3
  · rw [hi]; exact last j
  by_cases hj : j = 3
  · rw [hj, s.apply]; exact last i
  exact (h.par i j hi hj).mono (by stage_arith a)

/-- Recover the screen derivative even in the Q direction. -/
lemma Balanced.full_turn (h : Balanced V p S) (v : a.Stable V) :
    PaidM V (p-9*a.gain) (a.sky.turn S) := by
  have tr : Paid V (p-8*a.gain) (EE.pair a.sky.G (a.sky.turn S)) := by
    have e :
        a.sky.δ (a.sky.τ S) - EE.pair a.sky.G (a.sky.turn S) = 2 * a.sky.debt S 3 := by
      rw [Plane.Sky.debt, ite_eq_left rfl, ← mul_assoc, EE.two_mul_half, one_mul]
    rw [← sub_sub_self (a.sky.δ _) (EE.pair ..), e]
    exact ((h.trace.der v).mono (by stage_arith a)).sub
      ((Paid.two.times (h.debt 3)).mono (by stage_arith a))
  exact (h.turn.paid tr).mono (by stage_arith a)

lemma Balanced.par_der (h : Balanced V p S) (s : S.IsSymm) (v : a.Stable V)
    (i j) (hi : i ≠ 3) (hj : j ≠ 3) :
    Paid V (p-9*a.gain) (a.sky.δ (S i j)) := by
  have row (i) (hi : i ≠ 3) :
      Paid V (p-9*a.gain) (a.sky.δ (S 0 i)) := by
    have k := (h.debt i).neg
    rw [Plane.Sky.debt, ite_eq_right hi, neg_neg] at k
    exact k.mono (by stage_arith a)
  rcases Plane.blocks i with rfl | ⟨i, rfl⟩ | rfl
  · exact row j hj
  · rcases Plane.blocks j with rfl | ⟨j, rfl⟩ | rfl
    · rw [s.apply]; exact row _ hi
    · exact h.full_turn v i j
    · contradiction
  · contradiction

end Score

/-! ## Membership and replies -/

def Noted (k : ℕ) (S : a.M n) : Prop :=
  ∀ i j, Note k (S i j)

def Issued (k : ℕ) (T : a.M 4) : Prop :=
  a.Can (min k a.steps) (whole T)

structure Costs (k : ℕ) (p : ℝ) (S : a.M n) : Prop where
  spends : ∀ i j, Spends k p (S i j)
  symm : S.IsSymm

variable {S T : a.M 4}

variable {F : a.M n}

lemma Costs.noted (h : Costs k p F) : Noted k F :=
  fun i j => (h.spends i j).note

lemma Costs.paid (h : Costs k p F) : PaidM a.D p F :=
  fun i j => (h.spends i j).paid

lemma Noted.mem (h : Noted k F) (hk : k ≤ a.steps) :
    a.PMat k (whole F) :=
  fun i j => (h i j).mem hk

lemma PaidM.whole (h : PaidM a.D p F) (x) (hx : x ∈ a.D) :
    Price p (whole F x) := by
  rw [whole_val F ⟨_, hx⟩]
  exact h.val _ hx

lemma Issued.mem (h : Issued k T) (hk : k ≤ a.steps) :
    a.Can k (whole T) := by
  simpa [Issued, min_eq_left hk] using h

variable [a.Ready]

lemma Noted.wide (h : Noted k F) : a.Wide (whole F) :=
  wide_mat.mpr fun i j => (h i j).wide

lemma Noted.mono (h : Noted k F) {l} (le : k ≤ l) : Noted l F :=
  fun i j => (h i j).mono le

lemma Noted.sub (h : Noted k S) (h' : Noted k T) : Noted k (S-T) :=
  fun i j => (h i j).sub (h' i j)

lemma Issued.mono (h : Issued k T) {l} (le : k ≤ l) : Issued l T :=
  a.good.can_mono (min_le_min_right _ le) (min_le_right ..) h

lemma Issued.noted (h : Issued k T) : Noted k T :=
  fun i j => (a.good.bank (min_le_right ..)).narrow h i j

lemma Issued.wide (h : Issued k T) : a.Wide (whole T) :=
  h.noted.wide

lemma Issued.symm (h : Issued k T) : T.IsSymm :=
  (symm_iff _).mpr fun x => by
    rw [← whole_val]
    exact (a.good.bank (min_le_right ..)).symm h _ x.property

lemma Issued.zero : Issued k (0 : a.M 4) := by
  have b := a.good.bank (min_le_right k _)
  refine b.congr ?_ b.zero
  intro x hx
  rw [whole_val _ ⟨_, hx⟩, map_zero]
  rfl

lemma Issued.add (h : Issued k S) (h' : Issued k T) :
    Issued k (S+T) := by
  have b := a.good.bank (min_le_right k _)
  refine b.congr ?_ (b.add h h')
  intro x hx
  simp only [Pi.add_apply, whole_val _ ⟨_, hx⟩, map_add]

lemma lift_noted {t : AccentMat ι} (hk : k ≤ a.steps) (m : a.PMat k t)
    (s : SymmOn t a.D) :
    ∃ T : a.M 4, Noted k T ∧ T.IsSymm ∧ EqOn (whole T) t a.D := by
  have w : a.Wide t := wide_mat.mpr fun i j => (a.good.narrow hk).wide (m i j)
  refine ⟨w.onWave, ?_, (symm_iff _).mpr ?_, ?_⟩
  · intro i j
    exact note_of (by rw [min_eq_left hk]; exact m i j) (fun _ => rfl)
  · intro x
    rw [Wide.onWave_val]
    exact s _ x.property
  · intro x hx
    rw [whole_val _ ⟨_, hx⟩, Wide.onWave_val]

lemma lift_issued {t : AccentMat ι} (hk : k ≤ a.steps) (b : a.Can k t) :
    ∃ T : a.M 4, Issued k T ∧ EqOn (whole T) t a.D := by
  have m := a.good.bank hk
  obtain ⟨T, _, _, e⟩ := lift_noted hk (m.narrow b) (m.symm b)
  exact ⟨T, by rw [Issued, min_eq_left hk]; exact m.congr e.symm b, e⟩

variable [ArcTheory]

lemma Noted.trace (h : Noted k S) : Note k (a.sky.τ S) :=
  Note.sum fun i => Note.sum fun j => (tool_u i j).note (h i j)

lemma Noted.turn (h : Noted k S) : Noted k (a.sky.turn S) :=
  fun _ _ => (h _ _).der

lemma Noted.debt (h : Noted k S) (i) : Note k (a.sky.debt S i) := by
  rw [Plane.Sky.debt]
  split
  · exact Tool.half.note (h.trace.der.sub (Note.sum fun i => Note.sum fun j =>
      (tool_G i j).note (h.turn i j)))
  · exact (h 0 i).der.neg

lemma Noted.stress (h : Noted k T) : Noted k (a.sky.stress T) := by
  intro i j
  refine Note.sum fun l => ?_
  rw [mul_comm]
  exact (tool_m _ _).note (Note.sum fun k => (tool_m _ _).note (h k l))

/-! ## Round of the iteration -/

/-- The smaller aperture is open for business. We have to achieve
one gain for the packet, also keeping compatibility on the next
clean region. We get compatibility input only in the form of a
better debt price there (even on the current clean region). -/
structure Round (a : Stage ι) [a.Ready] where
  j : ℕ
  lt : j < a.n
  S : a.M 4
  symm : S.IsSymm
  noted : Noted (3*j) S
  budget : Balanced (a.U j) (a.level j) S
  bonus (i) : Paid (a.U j ∩ a.W j) (a.level j+2*a.N) (a.sky.debt S i)

namespace Round

variable (r : Round a)

abbrev face := a.U r.j
abbrev inner := a.U (r.j+1)
abbrev back := a.W (r.j+1)
abbrev rate := a.level r.j
abbrev coins := 3*r.j

lemma first : r.coins < a.steps := by
  have := r.lt
  unfold coins steps
  omega

lemma second : r.coins+1 < a.steps := by
  have := r.lt
  unfold coins steps
  omega

lemma third : r.coins+2 < a.steps := by
  have := r.lt
  unfold coins steps
  omega

lemma inner_sub : r.inner ⊆ a.D := a.good.shrinkU.sub r.lt

lemma sub_face : r.inner ⊆ r.face :=
  a.good.shrinkU.anti (Nat.le_succ _) r.lt

lemma sub_start : r.inner ⊆ a.U 0 :=
  a.good.shrinkU.anti (Nat.zero_le _) r.lt

lemma face_stable : a.Stable r.face := a.good.shrinkU.stable r.lt.le

lemma stable : a.Stable r.inner := a.good.shrinkU.stable r.lt

lemma floor : a.floor ≤ r.rate-8*a.N := sub_le_sub_right (a.level_start _) _

lemma limit : r.rate + 4*a.N ≤ a.hard := hard_level r.lt.le

/-- A response keeping compatibility. -/
structure Award (T : a.M 4) : Prop where
  issued : Issued (r.coins+3) T
  clean {x : a.D} : x.val ∈ r.inner → x.val ∈ r.back → Clean T x

def Funded (m : Packet a) : Prop :=
  ∃ T, r.Award T ∧
    Fits r.inner (r.rate+a.gain) (score (a.sky.stress T) - m)

/-- A response that won't hurt the debt: decent price and full compatibility. -/
structure Flat (T : a.M 4) : Prop where
  issued : Issued (r.coins+3) T
  paid : PaidM r.inner (r.rate-10*a.N) (a.sky.stress T)
  clean {x : a.D} : x.val ∈ r.inner → Clean T x

variable {r}

lemma Flat.award (h : r.Flat T) : r.Award T :=
  ⟨h.issued, fun hx _ => h.clean hx⟩

lemma Funded.congr (h : r.Funded m)
    (k : Fits r.inner (r.rate+a.gain) (m-m')) : r.Funded m' := by
  obtain ⟨T, u, v⟩ := h
  exact ⟨T, u, by rw [← sub_add_sub_cancel _ m]; exact v.add k⟩

variable [Cal.ZoomTheory]

lemma Award.zero : r.Award 0 :=
  ⟨Issued.zero, fun _ _ => clean_zero⟩

lemma Award.add (h : r.Award T) (k : r.Award S) : r.Award (T+S) :=
  ⟨h.issued.add k.issued, fun hx hw =>
    (h.clean hx hw).add (k.clean hx hw) h.issued.wide k.issued.wide⟩

lemma Funded.zero : r.Funded 0 :=
  ⟨0, Award.zero, by
    rw [Plane.Sky.stress, mul_zero, zero_mul, score_zero, sub_self]
    exact Fits.zero⟩

lemma Funded.add (h : r.Funded m) (k : r.Funded m') :
    r.Funded (m + m') := by
  obtain ⟨T, h, v⟩ := h
  obtain ⟨T', h', v'⟩ := k
  exact ⟨T+T', h.add h', by
    rw [stress_add, score_add, add_sub_add_comm]; exact v.add v'⟩

lemma Funded.parts {τ t P e f d}
    (h₁ : r.Funded (pack (trace := τ)))
    (h₂ : r.Funded (pack (turn := t)))
    (h₃ : r.Funded (pack (par := P)))
    (h₄ : r.Funded (pack (side := e)))
    (h₅ : r.Funded (pack (tail := f)))
    (h₆ : r.Funded (pack (debt := d))) :
    r.Funded (pack τ t P e f d) := by
  simpa only [pack_add, add_zero, zero_add] using
    ((h₁.add h₂).add (h₃.add h₄)).add (h₅.add h₆)

lemma Funded.par_sum {I : Type} [Fintype I] {f : I → a.M 4}
    (h : ∀ i, r.Funded (pack (par := f i))) :
    r.Funded (pack (par := ∑ i, f i)) := by
  refine Finset.sum_induction f (fun P => r.Funded (pack (par := P))) ?_
    Funded.zero (fun i _ => h i)
  intro _ _ h k
  simpa only [pack_add, add_zero] using h.add k

lemma Funded.debt_sum {I : Type} [Fintype I] {f : I → a.Vec 4}
    (h : ∀ i, r.Funded (pack (debt := f i))) :
    r.Funded (pack (debt := ∑ i, f i)) := by
  refine Finset.sum_induction f (fun d => r.Funded (pack (debt := d))) ?_
    Funded.zero (fun i _ => h i)
  intro _ _ h k
  simpa only [pack_add, add_zero] using h.add k

lemma Flat.debt [EE.Theory] (h : r.Flat T) (i) :
    Paid r.inner (r.rate+a.gain+8*a.gain) (a.sky.debt (a.sky.stress T) i) :=
  fun _ hx =>
    (debt_estimate h.issued.wide h.issued.symm r.rate r.limit
      r.stable h.paid hx (h.clean hx) i).mono (by stage_arith a)

end Round

/-! ## If each round can be funded, we're done -/

def Solvent (a : Stage ι) [a.Ready] : Prop :=
  ∀ r : Round a, r.Funded (score r.S)

structure Balance (j : ℕ) (T : a.M 4) : Prop where
  noted : Noted (3*j) T
  symm : T.IsSymm
  fits : Balanced (a.U j) (a.level j) (a.sky.stress T)
  clean {x : a.D} : x.val ∈ a.U j → x.val ∈ a.W j → Clean T x

variable {j : ℕ} [Cal.ZoomTheory] [EE.Theory]

lemma Balance.step (h : Balance j T) (hj : j < a.n) (v : a.Solvent) :
    ∃ B : a.M 4, Issued (3*(j+1)) B ∧ Balance (j+1) (T-B) := by
  let r : Round a :=
    { j := j
      lt := hj
      S := a.sky.stress T
      symm := a.sky.stress_symm h.symm
      noted := h.noted.stress
      budget := h.fits
      bonus := fun i x hx =>
        debt_estimate h.noted.wide h.symm _ (hard_level hj.le)
          (a.good.shrinkU.stable hj.le)
          ((h.fits.coarse (a.sky.stress_symm h.symm)).mono (by stage_arith a))
          hx.1 (h.clean hx.1 hx.2) i }
  obtain ⟨B, u, w⟩ := v r
  have b : Issued (3*(j+1)) B := by rw [mul_add, mul_one]; exact u.issued
  refine ⟨B, b, (h.noted.mono (by omega)).sub b.noted, h.symm.sub b.symm, ?_, ?_⟩
  · change Fits _ _ (score (a.sky.stress _))
    rw [level_succ, stress_sub, score_sub, ← neg_sub]
    exact w.neg
  · intro x hx hw
    exact (h.clean (r.sub_face hx) (a.good.shrinkW.anti (Nat.le_succ _) hj hw)).sub
      (u.clean hx hw) h.noted.wide b.wide

lemma Balance.go (h : Balance 0 T) (v : a.Solvent) (hj : j ≤ a.n) :
    ∃ B : a.M 4, Issued (3*j) B ∧ Balance j (T-B) := by
  induction j with
  | zero => exact ⟨0, Issued.zero, by rwa [sub_zero]⟩
  | succ i ih =>
    obtain ⟨B, b, k⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨C, c, k⟩ := k.step hj v
    exact ⟨B+C, (b.mono (by omega)).add c, by rwa [← sub_sub]⟩

lemma solve (v : a.Solvent)
    {T₀ : AccentMat ι}
    (mem : a.PMat 0 T₀) (symm : SymmOn T₀ a.D)
    (price : ∀ x ∈ a.U 0, Price (a.p₀ + a.N) (T₀ x))
    (div : ∀ x ∈ a.U 0, x ∈ a.W 0 → Price a.hard (a.divergence T₀ x)) :
    ∃ T, a.Can a.steps T ∧ ∀ x ∈ a.U a.n,
      Price (a.level a.n - 4*a.N) (T₀ x - T x) := by
  obtain ⟨T, m, s, e⟩ := lift_noted (Nat.zero_le _) mem symm
  have p : PaidM (a.U 0) (a.p₀ + a.N) T := paidM_iff.mpr fun x hx => by
    rw [← whole_val, e x.property]; exact price _ hx
  have h : Balance 0 T := by
    refine ⟨m, s, PaidM.fits (p.stress.mono ?_) (a.good.shrinkU.stable (Nat.zero_le _)), ?_⟩
    · simp only [level, Nat.cast_zero]; stage_arith a
    · intro x hx hw
      rw [Clean, m.wide.congr_divergence e x]
      exact div _ hx hw
  obtain ⟨B, b, k⟩ := h.go v le_rfl
  have endprice := (k.fits.coarse (a.sky.stress_symm k.symm)).invert
  refine ⟨whole B, b.mem le_rfl, fun x hx => ?_⟩
  have hd := a.good.shrinkU.sub le_rfl hx
  rw [← e hd, whole_val _ ⟨_, hd⟩, whole_val _ ⟨_, hd⟩, ← map_sub]
  exact (endprice.val _ hx).mono (by stage_arith a)

end

/-!
# Writing the columns

Finish the Picard solve for the physical dictionary, `ActorTheory`.
We have six packets to write independently at each round. Our choices:

* Trace, side (s, Y) and tail (s, s): neutral metric variations,
  made by explicit quadratures from the plane-limit formulas.
* Screen derivative modulo Q: the transaction column.
* Parallel block (both indices among U, Y): request iso columns.
  We command constant charges (in the ruling variable), having
  used primitives to strip out differentiation, since the parallel
  block *derivative* is already small.
* Debt: again iso columns, forcing away from the clean region,
  with charges made by integrating.

For the compatibility and debt estimates we use clean-region
hypotheses. For all the columns except the last the reply is
also clean in the full aperture; this handles their debt automatically.
-/

section

variable [Zoom] {ι : Type} {a : Stage ι}

variable {p : ℝ}

lemma Paid.restore {f g : a.R} {V}
    (h : Paid V p f) (m : Paid V p (f-g)) : Paid V p g := by
  rw [← sub_sub_self f g]; exact h.sub m

lemma PaidM.restore {n} {f g : a.M n} {V}
    (h : PaidM V p f) (m : PaidM V p (f-g)) : PaidM V p g :=
  fun i j => (h i j).restore (m i j)

variable [a.Ready]

lemma Tool.two : Tool 0 (2 : a.R) := by
  rw [← one_add_one_eq_two, ← sub_neg_eq_add]
  exact Tool.one.sub Tool.one.neg

variable [ArcTheory]

namespace Round

variable (r : Round a)

lemma double {f : a.R} (h : Spends r.coins p f) :
    ∃ g, Spends (r.coins+2) (p-a.w-a.w) g ∧ a.sky.δ (a.sky.δ g) = f := by
  have k := h.area_mem r.first
  exact ⟨_, k.area_mem r.second, by rw [k.note.area_der r.second, h.note.area_der r.first]⟩

lemma cut_eq (f : a.R) :
    Paid r.inner p (a.gate r.lt * f - f) := by
  intro x hx
  rw [map_sub, gate_mul r.lt hx, sub_self]
  exact Price.zero

/-! ## Neutral metric columns -/

structure Model (p : ℝ) (S : a.M 4) : Prop where
  funded : r.Funded (score S)
  paid : PaidM r.inner (p-100*a.w) S
  debt (i) : Paid r.inner (r.rate+a.gain+8*a.gain) (a.sky.debt S i)

variable [Cal.ZoomTheory] [EE.Theory]

/-- Use the metric command, but keep the plane response. -/
lemma model {H : a.M 4} (h : Costs (r.coins+2) p H) (price : r.rate-4*a.N ≤ p) :
    r.Model p (a.sky.stress (a.sky.response H)) := by
  have paid := h.paid.mono (show a.floor ≤ p by stage_arith a [r.floor, price])
  obtain ⟨t, k, b⟩ := a.writes.neutral r.third (whole H)
    (h.noted.mem r.third.le) (whole_symm h.symm) paid.whole
  obtain ⟨T, u, e⟩ := lift_issued r.third k
  have w := h.noted.wide
  have ans : Answers H T := fun x hx =>
    Filter.EventuallyEq.trans ((hop_mem x).mono fun _ hz => e hz) (b x hx)
  have pr := ((ans.paid w h.paid).on r.sub_start).stress
  have error := ((ans.error w h.paid).on r.sub_start).stress
  rw [stress_sub] at error
  have flat : r.Flat T :=
    ⟨u, pr.mono (by stage_arith a [price]),
      fun hx => ans.clean w paid h.symm u.wide (r.sub_start hx)⟩
  have fit : Fits r.inner (r.rate+a.gain)
      (score (a.sky.stress T - a.sky.stress (a.sky.response H))) :=
    (error.mono (by stage_arith a [price])).fits r.stable
  refine ⟨⟨T, flat.award, by rwa [← score_sub]⟩,
    (pr.mono (by stage_arith a)).restore (error.mono (by stage_arith a)), fun i => ?_⟩
  rw [score_sub] at fit
  exact (flat.debt i).restore (fit.debt i)

lemma fund_trace :
    r.Funded (pack (trace := a.sky.τ r.S)) := by
  obtain ⟨z, hz, dz⟩ := r.double (r.noted.trace.cut r.lt r.budget.trace)
  let h := a.recip * ((-EE.half) * z)
  let H : a.M 4 := Matrix.of fun i j => if i = 0 ∧ j = 0 then h else 0
  have fee : Costs (r.coins+2) (r.rate-3*a.w) H := by
    constructor
    · intro i j
      simp only [H, Matrix.of_apply]
      split
      · exact (tool_recip.mul (Tool.half.neg.times hz)).mono (by rarith)
      · exact Spends.zero
    · exact Matrix.IsSymm.ext fun i j => by simp [H, and_comm]
  have e : -2 * a.sky.ν * H 0 0 = z := by
    change -2 * _ * (a.recip * (-EE.half * z)) = _
    rw [← mul_assoc, mul_assoc (-2 : a.R), ν_recip, mul_one,
      ← mul_assoc, neg_mul_neg, EE.two_mul_half, one_mul]
  have q := r.model fee (by stage_arith a)
  refine q.funded.congr ?_
  rw [score, pack_sub, fits_pack, sub_zero, sub_zero, sub_zero, sub_zero, sub_zero,
    a.sky.trace_response fee.symm, e, dz]
  exact ⟨r.cut_eq _,
   ((q.paid.turn r.stable).mono (by stage_arith a)).modPaid,
   fun i j _ _ => (q.paid i j).mono (by stage_arith a),
   fun i => (q.paid 3 (Plane.Y i)).mono (by stage_arith a),
   (q.paid 3 3).mono (by stage_arith a), q.debt⟩

lemma fund_tail :
    r.Funded (pack (tail := r.S 3 3)) := by
  let f := a.gate r.lt * r.S 3 3
  have hf : Spends r.coins (r.rate-3*a.N) f :=
    (r.noted 3 3).cut r.lt r.budget.tail
  obtain ⟨c, k, dc⟩ := r.double (tool_recip.mul
    (Tool.half.neg.times (Tool.half.times hf)))
  have fee : Costs (r.coins+2) (r.rate-3*a.N-4*a.w) ((2*c) • a.sky.m) :=
    ⟨fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm (2*c)]
      refine ((tool_m i j).mul (Tool.two.times k)).mono ?_
      rarith,
     a.sky.symm_m.smul _⟩
  have e : -(4*a.sky.ν) * a.sky.δ (a.sky.δ c) = f := by
    rw [dc, neg_mul, ← mul_assoc, mul_assoc (4 : a.R), ν_recip, mul_one,
      show (4 : a.R) = 2*2 from by ring,
      neg_mul, mul_neg, neg_neg, mul_assoc, ← mul_assoc 2 EE.half,
      EE.two_mul_half, one_mul, ← mul_assoc, EE.two_mul_half, one_mul]
  have q := r.model fee (by stage_arith a)
  have tz : a.sky.τ (Plane.tail f) = 0 := by
    rw [← e, ← Plane.Sky.full_response, a.sky.trace_response fee.symm]
    simp [Plane.Sky.m]
  have u : a.sky.turn (Plane.tail f) = 0 := by
    ext; simp [Plane.Sky.turn, Plane.scr, Plane.tail]
  rw [Plane.Sky.full_response, e] at q
  refine q.funded.congr ?_
  simp only [score, pack_sub, fits_pack, sub_zero, tz, u]
  exact ⟨Paid.zero, PaidM.zero.modPaid,
    fun _ _ hi _ => by simpa [Plane.tail, hi] using (Paid.zero (a := a)),
    fun i => by simpa [side, Plane.tail] using (Paid.zero (a := a)),
    r.cut_eq _, q.debt⟩

/-! ### Side

An off-diagonal metric column can prescribe the side, with small
leak error. We factor its two-derivative block as
`∂ ⋅ (ν γ) ⋅ ∂ ⋅ G`, so again only quadratures are needed.
-/

omit [Cal.ZoomTheory] [EE.Theory] in
lemma side_metric :
    ∃ H : a.M 4, Costs (r.coins+2) (r.rate-2*a.N-6*a.w) H ∧ H 0 0 = 0 ∧
      ∀ i, -a.sky.δ (a.sky.momentum H (Plane.Y i)) =
        a.gate r.lt * side r.S i := by
  -- Integrate for desired momentum.
  let f : a.Vec 2 := fun i => -(a.gate r.lt * side r.S i)
  let t : a.Vec 2 := fun i => area (f i)
  have F (i) : Spends r.coins (r.rate-2*a.N) (f i) :=
    ((r.noted 3 (Plane.Y i)).cut r.lt (r.budget.side i)).neg
  have T (i) : Spends (r.coins+1) (r.rate-2*a.N-a.w) (t i) :=
    (F i).area_mem r.first
  let b := a.recip • (a.sky.G *ᵥ t)
  have B (i) : Spends (r.coins+1) (r.rate-2*a.N-3*a.w) (b i) :=
    (tool_recip.mul (Spends.sum (fun j => (tool_G i j).mul (T j)))).mono (by rarith)
  let v : a.Vec 2 := fun i => area (b i)
  let cross := a.sky.γ *ᵥ v
  have C (i) : Spends (r.coins+2) (r.rate-2*a.N-6*a.w) (cross i) :=
    (Spends.sum (fun j => (tool_γ i j).mul ((B j).area_mem r.second))).mono
      (by stage_arith a)
  let row := SW.Rosen.vec 0 cross 0
  have R (i) : Spends (r.coins+2) (r.rate-2*a.N-6*a.w) (row i) := by
    rcases Plane.blocks i with rfl | ⟨i, rfl⟩ | rfl
    · exact Spends.zero
    · rw [show row _ = _ from Plane.vec_Y _ _ _ i]
      exact C i
    · exact Spends.zero
  let H : a.M 4 := Matrix.of fun i j =>
    if i = 0 then row j else if j = 0 then row i else 0
  have s : H.IsSymm := Matrix.IsSymm.ext fun i j => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [H, hi, hj]
  refine ⟨H, ⟨fun i j => ?_, s⟩, rfl, fun i => ?_⟩
  · simp only [H, Matrix.of_apply]
    split_ifs
    · exact R _
    · exact R _
    · exact Spends.zero
  have dv : (fun j => a.sky.δ (v j)) = b :=
    funext fun j => (B j).note.area_der r.second
  rw [a.sky.momentum_screen H s v (by simp [H, row, cross]), dv]
  unfold b
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, a.sky.inverse,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ν_recip, one_mul]
  exact neg_eq_iff_eq_neg.mpr ((F i).note.area_der r.first)

omit [Cal.ZoomTheory] [EE.Theory] in
lemma leak {H : a.M 4} (fee : PaidM a.D (r.rate-2*a.N-6*a.w) H) (i j) :
    Paid r.inner (r.rate+a.N) (a.sky.leak H i j) := by
  have h := fee.on r.inner_sub
  have e := paid_E.on r.sub_start
  exact (((e.pair h).mul (Paid.half.times (paid_m i j))).mono (by stage_arith a)).sub
    ((paid_m.mul (e.mul h) i j).mono (by stage_arith a))

lemma fund_side :
    r.Funded (pack (side := side r.S)) := by
  obtain ⟨H, h, z, d⟩ := r.side_metric
  have q := r.model h (by stage_arith a)
  let M := a.sky.stress (a.sky.response H)
  have par (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
      Paid r.inner (r.rate+a.N) (M i j) := by
    unfold M
    rw [a.sky.parallel_response h.symm z i j hj, ite_eq_right hi, sub_zero]
    exact r.leak h.paid i j
  have turn : PaidM r.inner (r.rate+a.N-a.w) (a.sky.turn M) :=
    fun _ _ => (par _ _ (Plane.Y_ne _) (Plane.Y_ne _)).der r.stable
  refine q.funded.congr ?_
  simp only [score, pack_sub, fits_pack, sub_zero, a.sky.trace_response h.symm, z,
    mul_zero, map_zero]
  refine ⟨Paid.zero, (turn.mono (by stage_arith a)).modPaid,
    fun i j hi hj => (par i j hi hj).mono (by stage_arith a), fun i => ?_,
    (q.paid 3 3).mono (by stage_arith a), q.debt⟩
  rw [Pi.sub_apply, side, a.sky.parallel_response h.symm z _ _ (Plane.Y_ne _),
    ite_eq_left rfl, sub_eq_add_neg _ (a.sky.δ _), d, add_sub_assoc (a.sky.leak ..)]
  exact ((r.leak h.paid 3 (Plane.Y i)).add (r.cut_eq (side r.S i))).mono (by stage_arith a)

end Round

/-! ## Collecting readouts from a reply -/

variable {T : a.M 4} {t : AccentMat ι}

lemma val_stress (e : EqOn (whole T) t a.D) (x : a.D) :
    atM x (a.sky.stress T) = a.stress t x := by
  rw [Plane.Sky.stress, map_mul, map_mul, atM_m, ← whole_val, e x.property]
  rfl

lemma val_trace (e : EqOn (whole T) t a.D) (x : a.D) :
    ev x (a.sky.τ (a.sky.stress T)) = a.trace t x := by
  rw [a.sky.τ_stress, ev_pair, atM_m, ← whole_val, e x.property]
  rfl

lemma val_turn (e : EqOn (whole T) t a.D) (x : a.D) :
    atM x (a.sky.turn (a.sky.stress T)) = a.turn t x := by
  ext i j : 1
  exact (a.sky.stress T (y i) (y j)).dt_eq
    (fun z => a.stress t z (y i) (y j))
    (fun z => by rw [← val_stress e z]; rfl) x

/-! ## Transaction column -/

section Transaction

variable [Cal.ZoomTheory] [EE.Theory]

lemma Round.fund_turn (r : Round a) :
    r.Funded (pack (turn := a.sky.turn r.S)) := by
  let fee := r.rate-9*a.gain
  let c := a.gate r.lt • a.sky.turn r.S
  have k : Costs r.coins fee c :=
    ⟨fun i j => (r.noted.turn i j).cut r.lt (r.budget.full_turn r.face_stable i j),
     (turn_symm r.symm).smul _⟩
  obtain ⟨t, b, tx⟩ := a.writes.transaction r.first fee
    (by unfold fee; stage_arith a [r.floor]) (whole c)
    (k.noted.mem r.first.le) (whole_symm k.symm) k.paid.whole
  obtain ⟨T, u, e⟩ := lift_issued r.first b
  have paid : PaidM r.inner (r.rate-a.N+50*a.b) (a.sky.stress T) :=
    paidM_iff.mpr fun x hx => by
      rw [val_stress e]
      exact (tx x (r.sub_start hx)).stress.mono (by unfold fee; stage_arith a)
  have f : r.Flat T :=
    ⟨u.mono (by omega), paid.mono (by stage_arith a),
      fun {x} hx => by
        rw [Clean, u.wide.congr_divergence e x]
        exact (tx x (r.sub_start hx)).divergence⟩
  refine ⟨T, f.award, ?_⟩
  simp only [score, pack_sub, fits_pack, sub_zero]
  refine ⟨?_, ?_, fun i j _ _ => (paid i j).mono (by stage_arith a),
    fun i => (paid 3 (Plane.Y i)).mono (by stage_arith a),
    (paid 3 3).mono (by stage_arith a), f.debt⟩
  · intro x hx
    rw [val_trace e]
    exact (tx x (r.sub_start hx)).trace.mono (by unfold fee; stage_arith a)
  · intro x hx
    have cx : whole c x = atM x (a.sky.turn r.S) := by
      rw [whole_val]
      exact Matrix.ext fun i j => gate_mul r.lt hx (a.sky.turn r.S i j)
    obtain ⟨z, hz⟩ := (tx x (r.sub_start hx)).turn
    rw [map_sub, val_turn e, ← cx]
    exact ⟨z, hz.mono (by unfold fee; stage_arith a)⟩

end Transaction

/-! ## Iso replies -/

omit [a.Ready] [ArcTheory] in
lemma val_speed (l i) (x : a.D) :
    ev x (Plane.speed l i) = Pen.Print.iso l i := by
  fin_cases l <;> fin_cases i <;> simp [Plane.speed, Pen.Print.iso, map_ofNat]

lemma val_p (l i) (x : a.D) :
    ev x (a.sky.p l i) = a.mom (Pen.Print.iso l) x i := by
  rw [Plane.Sky.p, mom, SW.Rosen.mom, one_smul]
  rcases Plane.blocks i with rfl | ⟨i, rfl⟩ | rfl
  · exact map_one _
  · rw [Plane.vec_Y, Plane.vec_Y, val_speed]
  · rw [Plane.vec_three, Plane.vec_three, ← atM_G x]
    simp only [SW.Rosen.omega, Matrix.mulVec, dotProduct, map_mul,
      EE.half, AlgHom.commutes, map_sum, val_speed, atM_apply]

variable {V : Set (Site ι)}

omit [a.Ready] [ArcTheory] in
lemma paid_speed (l i) : Paid V 0 (Plane.speed l i : a.R) := by
  rcases Plane.speed_cases (R := a.R) l i with h|h|h <;> rw [h]
  · exact Paid.zero
  · exact Paid.one
  · exact Paid.two

lemma paid_p (l i) : Paid V (-a.w) (a.sky.p l i) := by
  rcases Plane.blocks i with rfl | ⟨i, rfl⟩ | rfl
  · exact Paid.one.mono (by stage_arith a)
  · rw [Plane.Sky.p_Y]; exact (paid_speed l i).mono (by stage_arith a)
  · rw [Plane.Sky.p_three, SW.Rosen.omega]
    exact Paid.half.times (Paid.sum fun i => (paid_speed l i).times
      (Paid.sum fun j => ((paid_G (a := a) i j).mul (paid_speed l j)).mono (by rarith)))

lemma Paid.bead {f : a.R} (h : Paid V p f) (l) :
    PaidM V (p-2*a.w) (a.sky.bead l f) :=
  fun i j => (h.mul ((paid_p l i).mul (paid_p l j))).mono (by rarith)

omit [ArcTheory] in
/-- Ask always (in the no-iso case all requests are zero on D). -/
lemma request [Cal.ZoomTheory] {k j} (hk : k < a.steps) (hj : j ≤ a.n)
    (cost : a.floor ≤ p)
    {g : Accent ι} (m : a.P k g) (still : StillOn g (a.W j))
    (fee : ∀ x ∈ a.D, Price p (g x)) (l : Fin 6) :
    ∃ t, a.Can (k+1) t ∧ ∀ x ∈ a.U 0, a.Iso (Pen.Print.iso l) p j g t x := by
  rcases a.writes.span with n|b
  swap
  · exact b hk p cost hj l g m still fee
  rw [n.all hj] at still
  have pr := a.good.primitive hk ((a.good.narrow hk.le).dot_mem m)
  refine ⟨0, (a.good.bank hk).zero, fun x hx => ?_⟩
  have hd := a.good.shrinkU.sub (Nat.zero_le _) hx
  have z : g x = 0 := by
    rw [← n.start hk m _ hd]
    refine zero_of_price (fun q => ?_)
    rw [← add_sub_cancel_right q a.w]
    exact pr.price (fun y hy => by rw [still y hy]; exact Price.zero) _ hd
  have d : Price a.hard (a.divergence 0 x) := by
    rw [show a.divergence 0 x = 0 from (EE.Spot.divDen_linear _).zero _]
    exact Price.zero
  have s : a.stress 0 x = 0 := by simp [stress]
  refine ⟨fun _ => d, by rw [s, z, zero_smul, sub_zero]; exact Price.zero, fun _ => d, ?_, ?_⟩
  · intro _; rw [trace, Pi.zero_apply, EE.pair_zero]; exact Price.zero
  · intro _ i j; simp [tilt, s]

namespace Round

variable (r : Round a)

open Plane (Y)

structure Reply (p : ℝ) (l : Fin 6) (f : a.R) (T : a.M 4) : Prop where
  award : r.Award T
  paid : PaidM r.inner (p-2*a.w) (a.sky.stress T)
  error : PaidM r.inner (p+100*a.gain) (a.sky.stress T - a.sky.bead l f)
  clean : a.sky.δ f = 0 → ∀ x : a.D, x.val ∈ r.inner → Clean T x
  trace : a.sky.δ f = 0 → Paid r.inner (p+a.N-a.b) (a.sky.τ (a.sky.stress T))
  tilt : a.sky.δ f = 0 → ∀ i j,
    Paid r.inner (p+a.N-a.b)
      (a.sky.stress T (Y i) (Y j) - a.sky.p l (Y j) * a.sky.stress T (Y i) 0)

lemma reply [Cal.ZoomTheory] {f : a.R} (l)
    (fee : Spends (r.coins+1) p f) (cost : a.floor ≤ p)
    (still : ∀ x : a.D, x.val ∈ r.back → ev x (a.sky.δ f) = 0) :
    ∃ T, r.Reply p l f T := by
  have hw := a.good.shrinkW.sub r.lt
  obtain ⟨t, b, iso⟩ := request r.second r.lt cost
    (fee.note.mem r.second.le)
    (fun x hx => still ⟨_, hw hx⟩ hx)
    (fun x hx => by rw [f.rep_val ⟨_, hx⟩]; exact fee.paid _ hx)
    l
  obtain ⟨T, u, e⟩ := lift_issued r.second b
  have claim (x : a.D) (hx : x.val ∈ r.inner) := iso x (r.sub_start hx)
  have glob (z : a.sky.δ f = 0) : StillOn f.rep a.D := by
    intro x hx
    change ev ⟨_, hx⟩ (a.sky.δ f) = 0
    rw [z, map_zero]
  have error : PaidM r.inner (p+100*a.gain) (a.sky.stress T - a.sky.bead l f) :=
    paidM_iff.mpr fun x hx => by
      have q : atM x (a.sky.bead l f) =
          ev x f • Matrix.vecMulVec
            (a.mom (Pen.Print.iso l) x) (a.mom (Pen.Print.iso l) x) := by
        ext i j : 1
        simp [atM_apply, Plane.Sky.bead, val_p, Matrix.vecMulVec]
      rw [map_sub, val_stress e, q, ← f.rep_val]
      exact (claim x hx).stress
  refine ⟨T, ⟨u.mono (by omega), ?_⟩, ?_, error, ?_, ?_, ?_⟩
  · intro x hx hd
    rw [Clean, u.wide.congr_divergence e x]
    exact (claim x hx).divergence hd
  · rw [← sub_add_cancel (a.sky.stress T) (a.sky.bead l f)]
    exact (error.mono (by stage_arith a)).add ((fee.paid.on r.inner_sub).bead l)
  · intro z x hx
    rw [Clean, u.wide.congr_divergence e x]
    exact (claim x hx).static_divergence (glob z)
  · intro z x hx
    rw [val_trace e]
    exact (claim x hx).static_trace (glob z)
  · intro z i j x hx
    rw [a.sky.p_Y, map_sub, map_mul, val_speed, ← atM_apply, ← atM_apply, val_stress e]
    exact ((claim x hx).static_tilt (glob z)).entry i j

/-! ## Holding parallel stress -/

def parallel_rate := r.rate-a.N+20*a.b

/-- Affordable held coefficient; two widths are enough for the
differentiate-integrate trick, but we can afford to lose a gain. -/
def Hold (f : a.R) : Prop :=
  Spends (r.coins+1) (r.parallel_rate-a.gain) f ∧ a.sky.δ f = 0

lemma static [Cal.ZoomTheory] [EE.Theory] {f : a.R} (h : r.Hold f) (l) :
    r.Funded (pack (par := a.sky.bead l f)) := by
  have k : Spends (r.coins+1) (r.rate-a.N+20*a.b-a.gain) f := h.1
  obtain ⟨T, q⟩ := r.reply l k (by stage_arith a [r.floor])
    (fun x _ => by rw [h.2, map_zero])
  have flat : r.Flat T :=
    ⟨q.award.issued, q.paid.mono (by stage_arith a), fun hx => q.clean h.2 _ hx⟩
  -- The tilt is very accurate; hence so is the turn.
  have turn : PaidM r.inner r.rate (a.sky.turn (a.sky.stress T)) := by
    intro i j
    have u := flat.debt (Y i)
    have s := a.sky.stress_symm q.award.issued.symm
    rw [Plane.Sky.debt, ite_eq_right (Plane.Y_ne _), s.apply] at u
    have d := (q.tilt h.2 i j).der r.stable
    rw [map_sub, Derivation.leibniz, a.sky.p_deriv l _ (Plane.Y_ne _),
      smul_zero, add_zero, smul_eq_mul] at d
    change Paid _ _ (a.sky.δ _)
    rw [← sub_add_cancel (a.sky.δ _) (a.sky.p l (Y j) * a.sky.δ (a.sky.stress T (Y i) 0))]
    have u' := u.neg
    rw [neg_neg] at u'
    exact (d.mono (by stage_arith a)).add
      (((paid_p l _).mul u').mono (by stage_arith a))
  refine ⟨T, q.award, ?_⟩
  simp only [score, pack_sub, fits_pack, sub_zero]
  exact ⟨(q.trace h.2).mono (by stage_arith a), (turn.mono (by stage_arith a)).modPaid,
    fun i j _ _ => (q.error i j).mono (by stage_arith a),
    fun i => (q.paid 3 (Y i)).mono (by stage_arith a),
    (q.paid 3 3).mono (by stage_arith a), flat.debt⟩

lemma fits_par {M M' : a.M 4}
    (h : ∀ i j, i ≠ 3 → j ≠ 3 →
      Paid r.inner (r.rate+a.gain-a.N+20*a.b) (M i j - M' i j)) :
    Fits r.inner (r.rate+a.gain) (pack (par := M) - pack (par := M')) := by
  simp only [pack_sub, fits_pack, sub_zero]
  exact ⟨Paid.zero, PaidM.zero.modPaid, h, fun _ => Paid.zero, Paid.zero, fun _ => Paid.zero⟩

lemma funded_hold [Cal.ZoomTheory] [EE.Theory] {M : a.M 4}
    (s : M.IsSymm)
    (h : ∀ i j, i ≠ 3 → j ≠ 3 → r.Hold (M i j)) :
    r.Funded (pack (par := M)) := by
  obtain ⟨f, k, v⟩ := a.sky.span r.Hold
    (fun _ _ h k => ⟨h.1.sub k.1, by rw [map_sub, h.2, k.2, sub_self]⟩)
    (fun _ h => ⟨Tool.half.times h.1, by simp [h.2, EE.half]⟩) M s h
  refine (Funded.par_sum (fun l => r.static (k l) l)).congr ?_
  exact r.fits_par fun i j hi hj => by
    rw [Matrix.sum_apply, v i j hi hj, sub_self]
    exact Paid.zero

/-- Differentiate-integrate to isolate a constant. -/
def stop (g : a.R) : a.R :=
  let c := a.gate r.lt * g
  c - area (a.sky.δ c)

lemma stop_ok (i j) (hi : i ≠ 3) (hj : j ≠ 3) :
    r.Hold (r.stop (r.S i j)) ∧
      Paid r.inner (r.rate+a.gain-a.N+20*a.b) (r.stop (r.S i j) - r.S i j) := by
  have k := (r.noted i j).cut r.lt (r.budget.par i j hi hj)
  have h := k.der.area_mem r.first
  unfold stop Hold parallel_rate
  dsimp only
  refine ⟨⟨⟨(k.note.mono (Nat.le_succ _)).sub h.note,
    (k.paid.mono (by stage_arith a)).sub (h.paid.mono (by stage_arith a))⟩,
    by rw [map_sub, k.der.note.area_der r.first, sub_self]⟩, ?_⟩
  have u := (r.budget.par_der r.symm r.face_stable i j hi hj).on r.sub_face
  have c := (r.cut_eq (p := r.rate) (r.S i j)).neg.der r.stable
  rw [neg_sub, map_sub] at c
  have d := u.restore (c.mono (by stage_arith a))
  rw [sub_right_comm]
  exact (r.cut_eq _).sub
    ((k.der.note.area_paid r.first r.lt d).mono (by stage_arith a))

lemma fund_par [Cal.ZoomTheory] [EE.Theory] :
    r.Funded (pack (par := r.S)) :=
  (r.funded_hold (M := r.S.map r.stop)
    (Matrix.IsSymm.ext fun _ _ => congrArg r.stop (r.symm.apply _ _))
    (fun i j hi hj => (r.stop_ok i j hi hj).1)).congr
      (r.fits_par (fun i j hi hj => (r.stop_ok i j hi hj).2))

/-! ## Driving the debt -/

lemma drive [Cal.ZoomTheory] (l) {g : a.R}
    (fee : Spends r.coins (r.rate + 7*a.gain) g)
    (still : ∀ x : a.D, x.val ∈ r.back → ev x g = 0) :
    r.Funded (pack (debt := fun i => g * a.sky.p l i)) := by
  -- Force with the derivative equal to -g.
  have h := fee.neg.area_mem r.first
  have z := fee.neg.note.area_der r.first
  obtain ⟨T, q⟩ := r.reply l h (by stage_arith a [r.floor])
    (fun x hx => by rw [z, map_neg, still x hx, neg_zero])
  refine ⟨T, q.award, ?_⟩
  simp only [score, pack_sub, fits_pack, sub_zero]
  refine ⟨q.paid.trace.mono (by stage_arith a),
    ((q.paid.turn r.stable).mono (by stage_arith a)).modPaid,
    fun i j _ _ => (q.paid i j).mono (by stage_arith a),
    fun i => (q.paid 3 (Y i)).mono (by stage_arith a),
    (q.paid 3 3).mono (by stage_arith a), fun i => ?_⟩
  have d := q.error.debt r.stable i
  rw [debt_sub, Pi.sub_apply, a.sky.debt_bead, z, neg_mul, neg_neg] at d
  exact d.mono (by stage_arith a)

lemma fund_debt [Cal.ZoomTheory] :
    r.Funded (pack (debt := a.sky.debt r.S)) := by
  let d := a.sky.debt r.S
  let v : a.Vec 4 := fun i => a.gate r.lt * d i
  have fee (i) : Spends r.coins (r.rate + 8*a.gain) (v i) :=
    (r.noted.debt i).cut r.lt (r.budget.debt i)
  obtain ⟨s, h, e⟩ := (fee 3).divide
  obtain ⟨f, k, m⟩ := a.sky.span_vector
    (Spends r.coins (r.rate + 7*a.gain)) Spends.zero
    (fun _ _ h k => h.sub k) (fun _ h => Tool.half.times h)
    v s e (fun i => (fee i).mono (by stage_arith a))
    (Tool.two.times (h.mono (by stage_arith a)))
  let w := 1 - a.veil r.lt
  have cost : Tool 0 w := Tool.one.sub (tool_veil r.lt)
  have each (l) := r.drive l (cost.times (k l)) (fun x hx => by
    simp [w, veil_open r.lt hx])
  refine (Funded.debt_sum each).congr ?_
  simp only [pack_sub, fits_pack, sub_zero]
  refine ⟨Paid.zero, PaidM.zero.modPaid, fun _ _ _ _ => Paid.zero,
    fun _ => Paid.zero, Paid.zero, fun i => ?_⟩
  simp only [Pi.sub_apply, Finset.sum_apply, mul_assoc, ← Finset.mul_sum, m]
  intro x hx
  rw [map_sub, map_mul]
  unfold w v
  rw [map_sub, map_one, gate_mul r.lt hx, sub_mul, one_mul]
  change Price _ (ev x (d i) - _ - ev x (d i))
  rw [sub_right_comm, sub_self, zero_sub]
  by_cases hw : x.val ∈ a.W r.j
  · exact (((tool_veil r.lt).paid x x.property).mul
      (r.bonus i x ⟨r.sub_face hx, hw⟩)).neg.mono (by stage_arith a)
  · rw [veil_closed r.lt hw, zero_mul, neg_zero]
    exact Price.zero

end Round

lemma solvent [Cal.ZoomTheory] [EE.Theory] : a.Solvent :=
  fun r => Round.Funded.parts r.fund_trace r.fund_turn r.fund_par r.fund_side
    r.fund_tail r.fund_debt

end

end Stage
end

section

open ZoomCalc

public theorem provide [ArcTheory] [Cal.ZoomTheory] [EE.Theory] :
    ActorTheory where
  solve := by
    intro _ ι a g w T m s p d
    let : a.Ready := ⟨g, w⟩
    exact Stage.solve Stage.solvent m s p d

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Dict.Actor.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Actor
