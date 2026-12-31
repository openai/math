module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Exterior.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.MetreDivLine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionRescale

/-!
# Bianchi through cubic variations

A little product-rule bookkeeping. Ultimately we need the
compact Bianchi identity on a cubic coefficient, given that
the proper coefficients are small; we *do not* need an exact
vacuum at the base.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

namespace Bianchi

/-! ## A product rule -/

/-- Functions and their first three directional derivatives. Only
directions in some fixed set and states in another fixed set are relevant. -/
structure Jet (X A : Type) where
  f : X → A
  d : X → X → A
  dd : X → X → X → A
  ddd : X → X → X → X → A

section
variable {X A B C : Type}

namespace Jet

variable [AddCommGroup A]

/-- Mixed coefficients on a cube with a quadratic input. -/
def pair (F : Jet X A) (g h k a : X) :=
  F.dd g h k + F.d g a

def cube (F : Jet X A) (g h k l a b c : X) :=
  F.ddd g h k l + F.dd g h a + F.dd g k b + F.dd g l c

section
variable [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (F : Jet X A) (G : Jet X B) (L : A →ₗ[K] B →ₗ[K] C)

def via : Jet X C where
  f g := L (F.f g) (G.f g)
  d g h := L (F.d g h) (G.f g) + L (F.f g) (G.d g h)
  dd g h k :=
    L (F.dd g h k) (G.f g) + L (F.d g k) (G.d g h) +
      (L (F.d g h) (G.d g k) + L (F.f g) (G.dd g h k))
  ddd g h k l :=
    L (F.ddd g h k l) (G.f g) + L (F.dd g k l) (G.d g h) +
      (L (F.dd g h l) (G.d g k) + L (F.d g l) (G.dd g h k)) +
    (L (F.dd g h k) (G.d g l) + L (F.d g k) (G.dd g h l) +
      (L (F.d g h) (G.dd g k l) + L (F.f g) (G.ddd g h k l)))

theorem pair_via (g h k a : X) :
    (F.via G L).pair g h k a =
      L (F.pair g h k a) (G.f g) +
      L (F.d g h) (G.d g k) +
      L (F.d g k) (G.d g h) +
      L (F.f g) (G.pair g h k a) := by
  simp only [via, pair, map_add, LinearMap.add_apply]
  abel

theorem cube_via (g h k l a b c : X) :
    (F.via G L).cube g h k l a b c =
      L (F.cube g h k l a b c) (G.f g) +
      L (F.pair g k l a) (G.d g h) +
      L (F.pair g h l b) (G.d g k) +
      L (F.pair g h k c) (G.d g l) +
      L (F.d g h) (G.pair g k l a) +
      L (F.d g k) (G.pair g h l b) +
      L (F.d g l) (G.pair g h k c) +
      L (F.f g) (G.cube g h k l a b c) := by
  simp only [via, cube, pair, map_add, LinearMap.add_apply]
  abel

end

variable [AddCommGroup X] [Module K X] [Module K A] [Prices A]

structure Valid (F : Jet X A) (base dir : X → Prop) : Prop where
  d {g h} : base g → dir h → HasDifZ F.f g h (F.d g h)
  dd {g h k} : base g → dir h → dir k → HasDifZ (fun g => F.d g k) g h (F.dd g h k)
  ddd {g h k l} : base g → dir h → dir k → dir l →
    HasDifZ (fun g => F.dd g k l) g h (F.ddd g h k l)

variable [Arcs A] [Cart A] {F : Jet X A} {base dir : X → Prop}

theorem Valid.via [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C] {G : Jet X B}
    (p : F.Valid base dir) (q : G.Valid base dir) (L : A →ₗ[K] B →ₗ[K] C) :
    (F.via G L).Valid base dir where
  d g h := (p.d g h).bilinear (q.d g h) L
  dd g h k := ((p.dd g h k).bilinear (q.d g h) L).add ((p.d g h).bilinear (q.dd g h k) L)
  ddd g h k l :=
    (((p.ddd g h k l).bilinear (q.d g h) L).add
      ((p.dd g h l).bilinear (q.dd g h k) L)).add
      (((p.dd g h k).bilinear (q.dd g h l) L).add
        ((p.d g h).bilinear (q.ddd g h k l) L))

structure Vanishes (F : Jet X A) (base dir : X → Prop) : Prop extends F.Valid base dir where
  move {g h} : base g → dir h → ∀ᶠ t in nhdsZ (0 : K), base (g + t • h)
  van {g} : base g → F.f g = 0

namespace Vanishes

variable (p : F.Vanishes base dir) {g h k l a b c : X}
include p

theorem first (G : base g) (H : dir h) : F.d g h = 0 :=
  (p.d G H).uniq ((HasDifZ.const (0 : A) (x := g) (v := h)).congr_line
    ((p.move G H).mono fun _ t => (p.van t).symm))

theorem second (G : base g) (H : dir h) (K' : dir k) : F.dd g h k = 0 :=
  (p.dd G H K').uniq ((HasDifZ.const (0 : A) (x := g) (v := h)).congr_line
    ((p.move G H).mono fun _ t => (p.first t K').symm))

theorem two (G : base g) (H : dir h) (K' : dir k) (P : dir a) : F.pair g h k a = 0 := by
  rw [pair, p.second G H K', p.first G P, zero_add]

theorem three (G : base g) (H : dir h) (K' : dir k) (L : dir l)
    (P : dir a) (Q : dir b) (R : dir c) : F.cube g h k l a b c = 0 := by
  rw [cube, p.second G H P, p.second G K' Q, p.second G L R, add_zero, add_zero, add_zero]
  exact (p.ddd G H K' L).uniq ((HasDifZ.const (0 : A) (x := g) (v := h)).congr_line
    ((p.move G H).mono fun _ t => (p.second t K' L).symm))

end Vanishes
end Jet
end

/-! ## Einstein jet -/

open WAction Cal Filter Letter Einstein

abbrev M := Sq 4 KC
abbrev FieldM := KV 4 → M

variable {g h k l : FieldM} {x : KV 4} [ZoomTheory] [ArcTheory]

private theorem diff_jet {p : K → FieldM} (hp : niceJointM p 0 x) :
    HasDifZ (fun t => jet (p t) x) 0 1 (jet (WAction.vel p 0) x) := by
  have rule {u : K → KC} (hu : niceAt u 0) : HasDifZ u 0 1 (dot u 0) :=
    (niceAt_zoom.mp hu).hasDifZ 1
  have mat {f : K → M} {a : M} (h : ∀ i j, HasDifZ (fun t => f t i j) 0 1 (a i j)) :
      HasDifZ f 0 1 a :=
    hasDifZ_pi_iff.mpr (fun i => hasDifZ_pi_iff.mpr (h i))
  unfold jet
  refine .pair (mat (fun i j => rule (hp.time i j))) (.pair ?_ ?_)
  · exact hasDifZ_pi_iff.mpr fun i => mat fun a b =>
      (rule ((hp a b).diff i).time).congr_value (dot_D (hp a b) i)
  · exact hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => mat fun a b =>
      (rule (((hp a b).diff j).diff i).time).congr_value (dot_DD (hp a b) i j)

private theorem diff_bundle {F : FieldM → FieldM} {w : FieldM}
    (c : ∀ᶠ y in nhdsZ x, Change y (fun t => F (g + t • h)) w) :
    HasDifZ (fun g => bundle x (F g)) g h (bundle x w) := by
  let p : K → FieldM := fun t => F (g + t • h)
  have hp : niceJointM p 0 x := (of_eventually_nhdsZ c).joint
  have e : WAction.vel p 0 =ᶠ[nhdsZ x] w := c.mono fun _ c => c.step
  rw [← bundle_congr e, bundle_eq_jet (g := WAction.vel p 0) (niceM_zoom.mp hp.diffTime.space)]
  apply hasDifZ_line_iff.mp
  apply (diff_jet hp).congr
  rw [← hoodAt_zoom]
  exact (hoodJoint_time.eventually hp.eventually).mono fun _ h =>
    (bundle_eq_jet (niceM_zoom.mp h.space)).symm

def curvature (x : KV 4) : Jet FieldM (Bundle M) where
  f g := bundle x (B omega g)
  d g h := bundle x (dB omega g h)
  dd g h k := bundle x (d2B omega g h k)
  ddd g h k l := bundle x (d3B omega g h k l)

/-! ## Divergence coefficient jet -/

variable {A : Type} [Arcs A]
  {c : Bundle M → A}

structure Dir (x : KV 4) (h : FieldM) : Prop where
  hol : HolAt h x
  sym : ∀ᶠ y in nhdsZ x, (h y).IsSymm

structure Regular (x : KV 4) (g : FieldM) : Prop extends Dir x g where
  holOmega : HolAt G.omega x
  det : (g x).det ≠ 0

omit [ZoomTheory] [ArcTheory] in
theorem Regular.metric (p : Regular x g) : EE.Spot.IsMetricAt g x :=
  ⟨niceM_zoom.mpr p.hol, p.sym, p.det⟩

structure Center (x : KV 4) (c : Bundle M → A) (g : FieldM) : Prop extends Regular x g where
  coeff : HolAt c (bundle x g)

omit [ZoomTheory] in
private theorem bundle_line (hg : HolAt g x) (hh : HolAt h x) (t : K) :
    bundle x (g + t • h) = bundle x g + t • bundle x h := by
  have ht : HolAt (t • h) x := hh.linear (t • LinearMap.id)
  rw [bundle_add hg ht, bundle_smul hh]

theorem Center.move (hg : Center x c g) (hh : Dir x h) :
    ∀ᶠ t in nhdsZ (0 : K), Center x c (g + t • h) := by
  filter_upwards [eventually_line hg.hol hg.det hh.hol,
    (limZ_line _ (bundle x h)).tendsto.eventually hg.coeff.eventually] with t ht hc
  refine ⟨⟨⟨ht.1, ?_⟩, hg.holOmega, ht.2⟩, ?_⟩
  · filter_upwards [hg.sym, hh.sym] with y a b using a.add (b.smul t)
  · rwa [bundle_line hg.hol hh.hol]

omit [ArcTheory] in
theorem Regular.eventually (p : Regular x g) : ∀ᶠ y in nhdsZ x, Regular y g := by
  have h : ∀ᶠ y in nhdsZ x, EE.Spot.IsMetricAt g y := p.metric.eventually
  filter_upwards [h, p.holOmega.eventually] with y a b
  exact ⟨⟨niceM_zoom.mp a.nice, a.eventually_isSymm⟩, b, a.det_ne⟩

theorem curvature_valid :
    (curvature x).Valid (Center x c) (Dir x) where
  d G H := by
    apply diff_bundle (F := B omega)
    filter_upwards [G.toRegular.eventually, H.hol.eventually] with y a b
    exact change_B a.hol a.det b a.holOmega
  dd {g h k} G H I := by
    apply diff_bundle (F := fun g => dB omega g k)
    filter_upwards [G.toRegular.eventually, H.hol.eventually, I.hol.eventually] with y a b c
    exact change_dB a.hol a.det b c a.holOmega
  ddd {g h k l} G H I J := by
    apply diff_bundle (F := fun g => d2B omega g k l)
    filter_upwards [G.toRegular.eventually, H.hol.eventually, I.hol.eventually,
      J.hol.eventually] with y a b c d
    exact change_d2B a.hol a.det b c d a.holOmega

omit [ZoomTheory] in
private theorem bundle_diff (hg : HolAt g x) (hh : HolAt h x) :
    HasDifZ (bundle x) g h (bundle x h) :=
  (HasDifZ.id (x := bundle x g)).congr_line (.of_forall fun t => (bundle_line hg hh t).symm)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

def coeff (x : KV 4) (c : Bundle M → A) : Jet FieldM A where
  f g := c (bundle x g)
  d g h := difZ c (bundle x g) (bundle x h)
  dd g h k := iterZ 2 c (bundle x g) ![bundle x h, bundle x k]
  ddd g h k l := iterZ 3 c (bundle x g) ![bundle x h, bundle x k, bundle x l]

omit [ZoomTheory] in
theorem coeff_valid : (coeff x c).Valid (Center x c) (Dir x) where
  d G H := (bundle_diff G.hol H.hol).comp G.coeff
  dd {_ _ k} G H _ := (bundle_diff G.hol H.hol).comp (G.coeff.holAt_difZ_const (bundle x k))
  ddd {_ _ k l} G H _ _ := (bundle_diff G.hol H.hol).comp
    ((G.coeff.holAt_difZ_const (bundle x l)).holAt_difZ_const (bundle x k))

/-! ## Third order rule -/

/-- A direction with a bundle bound. -/
structure Test (x : KV 4) (w : ℝ) (h : FieldM) : Prop extends Dir x h where
  price : Price (-w) (bundle x h)

/-- Perturbative Bianchi rule. -/
structure Rule (x : KV 4) (w : ℝ) (g : FieldM) : Prop where
  first {p h} : Test x w h →
    Price p (bundle x (B omega g)) →
    Price (p - 10*w) (resDiv omega g (dB omega g h) x)
  pair {p h k a} : Test x w h → Test x w k → Test x w a →
    Price p (bundle x (B omega g)) →
    Price p (bundle x (dB omega g h)) →
    Price p (bundle x (dB omega g k)) →
    Price (p - 10*w) (resDiv omega g (p2B omega g h k a) x)
  cube {p h k l a b c} : Test x w h → Test x w k → Test x w l →
    Test x w a → Test x w b → Test x w c →
    Price p (bundle x (B omega g)) →
    Price p (bundle x (dB omega g h)) →
    Price p (bundle x (dB omega g k)) →
    Price p (bundle x (dB omega g l)) →
    Price p (bundle x (p2B omega g k l a)) →
    Price p (bundle x (p2B omega g h l b)) →
    Price p (bundle x (p2B omega g h k c)) →
    Price (p - 10*w) (resDiv omega g (p3B omega g h k l a b c) x)

omit [ZoomTheory] [ArcTheory] in
theorem Dir.nice (p : Dir x h) : niceM h x :=
  niceM_zoom.mpr p.hol

namespace Regular
variable (q : Regular x g) {a b e : FieldM}
include q

omit [ZoomTheory] [ArcTheory] in
theorem niceOmega : nice omega x := nice_zoom.mpr q.holOmega

section
omit [ArcTheory]

theorem hol_B : HolAt (B omega g) x :=
  niceM_zoom.mp (nice_B q.niceOmega q.nice q.det)

theorem hol_dB (H : Dir x h) : HolAt (dB omega g h) x :=
  niceM_zoom.mp (nice_dB q.niceOmega q.nice q.det H.nice)

theorem hol_d2B (H : Dir x h) (I : Dir x k) : HolAt (d2B omega g h k) x :=
  niceM_zoom.mp (nice_d2B q.niceOmega q.nice q.det H.nice I.nice)

theorem hol_d3B (H : Dir x h) (I : Dir x k) (J : Dir x l) : HolAt (d3B omega g h k l) x :=
  niceM_zoom.mp (nice_d3B q.niceOmega q.nice q.det H.nice I.nice J.nice)

theorem hol_p2B (H : Dir x h) (I : Dir x k) (M : Dir x a) :
    HolAt (p2B omega g h k a) x :=
  (q.hol_d2B H I).add (q.hol_dB M)

theorem hol_p3B (H : Dir x h) (I : Dir x k) (J : Dir x l)
    (M : Dir x a) (N : Dir x b) (O : Dir x e) :
    HolAt (p3B omega g h k l a b e) x :=
  (((q.hol_d3B H I J).add (q.hol_d2B H M)).add (q.hol_d2B I N)).add (q.hol_d2B J O)

end

theorem bundle_pair (H : Dir x h) (I : Dir x k) (M : Dir x a) :
    bundle x (p2B omega g h k a) = (curvature x).pair g h k a :=
  bundle_add (q.hol_d2B H I) (q.hol_dB M)

theorem bundle_cube (H : Dir x h) (I : Dir x k) (J : Dir x l)
    (M : Dir x a) (N : Dir x b) (O : Dir x e) :
    bundle x (p3B omega g h k l a b e) = (curvature x).cube g h k l a b e := by
  have p := q.hol_d3B H I J
  have pa := q.hol_d2B H M
  have pb := q.hol_d2B I N
  have pc := q.hol_d2B J O
  refine (bundle_add ((p.add pa).add pb) pc).trans ?_
  exact congrArg (· + _) ((bundle_add (p.add pa) pb).trans (congrArg (· + _) (bundle_add p pa)))

end Regular

theorem rule [WAction.Theory] (q : Regular x g) {w : ℝ} (hw : 10000 ≤ w)
    (L : A →ₗ[K] Bundle M →ₗ[K] (Fin 4 → KC))
    (via : ∀ {f h : FieldM}, HolAt f x → HolAt h x →
      resDiv omega f h x = L (c (bundle x f)) (bundle x h))
    (price : ∀ {p q a b}, Price p a → Price q b → Price (p+q) (L a b))
    (sl : Sleeve (bundle x g) c) :
    Rule x w g := by
  have center : Center x c g := ⟨q, sl.holAt⟩
  have van : ((coeff x c).via (curvature x) L).Vanishes (Center x c) (Dir x) := {
    toValid := coeff_valid.via curvature_valid L
    move := Center.move
    van := fun r => (via r.hol r.hol_B).symm.trans
      (resDiv_B (Fintype.card_fin _) r.niceOmega r.metric)
  }
  have d {h} (H : Test x w h) : Price (-10*w) ((coeff x c).d g h) :=
    (sl.price_dif H.price).mono (by rarith [hw])
  have dd {h k} (H : Test x w h) (I : Test x w k) : Price (-10*w) ((coeff x c).dd g h k) :=
    (sl.price_twice H.price I.price).mono (by rarith [hw])
  have ddd {h k l} (H : Test x w h) (I : Test x w k) (J : Test x w l) :
      Price (-10*w) ((coeff x c).ddd g h k l) :=
    (sl.hol.price_iterZ_disc sl.price mem_disc_self 3 (q := fun _ => -w)
      (by rintro i; fin_cases i; exact H.price; exact I.price; exact J.price)).mono
      (by rw [Fin.sum_univ_three]; rarith [hw])
  have pair {h k a} (H : Test x w h) (I : Test x w k) (M : Test x w a) :
      Price (-10*w) ((coeff x c).pair g h k a) :=
    (dd H I).add (d M)
  have inferPrice {p a b} (e : a+b = (0 : Fin 4 → KC)) (ha : Price (-10*w + p) a) :
      Price (p - 10*w) b := by
    rw [eq_neg_of_add_eq_zero_right e]
    exact ha.neg.mono (by rarith)
  constructor
  · intro p h H base
    rw [via q.hol (q.hol_dB H.toDir)]
    exact inferPrice (van.first center H.toDir) (price (d H) base)
  · intro p h k a H I M base pH pI
    rw [via q.hol (q.hol_p2B H.toDir I.toDir M.toDir), q.bundle_pair H.toDir I.toDir M.toDir]
    apply inferPrice (Jet.pair_via .. |>.symm.trans (van.two center H.toDir I.toDir M.toDir))
    exact ((price (pair H I M) base).add (price (d H) pI)).add (price (d I) pH)
  · intro p h k l a b e H I J M N O base pH pI pJ pM pN pO
    have cprice : Price (-10*w) ((coeff x c).cube g h k l a b e) :=
      (((ddd H I J).add (dd H M)).add (dd I N)).add (dd J O)
    rw [via q.hol (q.hol_p3B H.toDir I.toDir J.toDir M.toDir N.toDir O.toDir),
      q.bundle_cube H.toDir I.toDir J.toDir M.toDir N.toDir O.toDir]
    rw [q.bundle_pair I.toDir J.toDir M.toDir] at pM
    rw [q.bundle_pair H.toDir J.toDir N.toDir] at pN
    rw [q.bundle_pair H.toDir I.toDir O.toDir] at pO
    apply inferPrice (Jet.cube_via .. |>.symm.trans
      (van.three center H.toDir I.toDir J.toDir M.toDir N.toDir O.toDir))
    exact ((((((price cprice base).add (price (pair I J M) pH)).add
      (price (pair H J N) pI)).add (price (pair H I O) pJ)).add
      (price (d H) pM)).add (price (d I) pN)).add (price (d J) pO)

end Bianchi

/-! ## Physical charge -/

open EE.Spot WAction Waves Cal Filter Probe Tint

theorem phys_jump (g : X → M) (T v : X → Waves.V) (x : X) :
    jump (phys omega g) T v x = (omega x ^ 2)⁻¹ • jump g T v x := by
  unfold jump phys
  rw [Matrix.smul_mulVec]
  ext i j : 1
  simp only [EE.sym, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_add,
    smul_mul_assoc, mul_smul_comm]

theorem price_jump {p q r : ℝ} {g : X → M} {T v : X → Waves.V} {x : X}
    (hg : Price p (g x)) (hT : Price q (T x)) (hv : Price r (v x)) :
    Price (p+q+r) (jump g T v x) := by
  have h := hg.mulVec hT
  intro i j
  refine ((h i).mul (hv j)).add ?_
  exact ((hv i).mul (h j)).mono (le_of_eq (add_comm _ _))

theorem rack_of_jump [ZoomTheory] {g h : X → M} {T v : X → Waves.V} {x : X}
    (ho : nice omega x) (hn : omega x ≠ 0) (hh : niceM h x)
    (e : ∀ᶠ y in hood x, h y + jump g T v y = 0) :
    Rack (phys omega g) T v x = -divCov (phys omega g) (phys omega h) x := by
  have n := nice_phys ho hn hh
  have L := divCov_linear (phys omega g)
  rw [← L.neg n]
  refine (L.congr n.neg ?_).symm
  filter_upwards [e] with y hy
  rw [phys_jump, phys, eq_neg_of_add_eq_zero_left hy, smul_neg, neg_neg]

/-! ## Applying Bianchi to a probe triad

Locally (on a disc), for a proper hard reply, a one-mode estimate
for Rack recovers price of E from price of its divergence. Thus
we transfer through three levels of the Bianchi rule.
-/

namespace Bianchi

open Letter Einstein
variable (d : Day)

abbrev wage : ℝ := d.k / 10000
abbrev patch := disc (A := KV 4) wallFee

/-- Base regularity and rule through a patch; price of residual curvature. -/
structure Fund (x : KV 4) (p : ℝ) : Prop where
  large : 10000 ≤ wage d
  cover : patch x ⊆ d.booth.Ice d.ret
  ground : ∀ y ∈ patch x, HolAt d.g y ∧ (d.g y).det ≠ 0
  regular : ∀ y ∈ patch x, Regular y (wash d.g)
  rule : ∀ y ∈ patch x, Rule y (wage d) (wash d.g)
  paid : ∀ y ∈ patch x, Price p (bundle y (B omega (wash d.g)))

/-- Price recovery. -/
structure Receipt (x : KV 4) (u : Reply KC) : Prop where
  test : ∀ y ∈ patch x, Test y (wage d) u.g
  cash {p : ℝ} : (∀ y ∈ patch x, Price p (resDiv omega (wash d.g) u.E y)) →
    ∀ y ∈ patch x, Price (p - wage d) (bundle y u.E)

variable {d} {x y : KV 4} {p : ℝ}

theorem near (hy : y ∈ patch x) {A : Type} {f g : KV 4 → A} (e : ∀ z ∈ patch x, f z = g z) :
    f =ᶠ[nhdsZ y] g :=
  (eventually_mem_set.mpr (disc_mem_nhdsZ wallFee)).mono fun _ hz =>
    e _ ((disc_eq hy).subset hz)

section
variable [ZoomTheory]

theorem Receipt.cash_for {u : Reply KC} (h : Receipt d x u) {f : FieldM}
    (e : ∀ y ∈ patch x, f y = u.E y) (n : ∀ y ∈ patch x, HolAt f y)
    (c : ∀ y ∈ patch x, Price p (resDiv omega (wash d.g) f y))
    (y) (hy : y ∈ patch x) :
    Price (p - wage d) (bundle y f) := by
  rw [bundle_congr (near hy e)]
  refine h.cash ?_ y hy
  intro z hz
  rw [← (resDiv_linear ..).congr (niceM_zoom.mpr (n z hz)) (near hz e)]
  exact c z hz

/-- Receipts on a leg's three single and three pure pair replies,
with their defining rows. -/
structure Account (d : Day) (x : KV 4) (p : ℝ) (u v : Fin 3 → Reply KC) : Prop
    extends Fund d x p where
  uc (i) : Receipt d x (u i)
  vc (i) : Receipt d x (v i)
  rows (i) : Rows d (nominal d) (u i) .none
  stores (i) : Rows d (nominal d) (v i) (.bil (u (i+1)) (u (i+2)))

/-- Cubic curvature given the proper replies. -/
def current (d : Day) (u v : Fin 3 → Reply KC) (y : KV 4) :=
  Feed.triple (fun g => B omega g y) d.g (Reply.g ∘ u) (Reply.g ∘ v)

namespace Account

variable {u v : Fin 3 → Reply KC} (a : Account d x p u v)
include a

theorem u_eq (i y) (hy : y ∈ patch x) :
    dB omega (wash d.g) (u i).g y = (u i).E y :=
  (var1_eq_dB (a.ground y hy).1 (a.ground y hy).2 ((a.uc i).test y hy).hol
    (a.regular y hy).holOmega).symm.trans ((a.rows i).ein y (a.cover hy))

theorem u_bound (i y) (hy : y ∈ patch x) :
    Price (p - 10*wage d - wage d) (bundle y (dB omega (wash d.g) (u i).g)) :=
  (a.uc i).cash_for (a.u_eq i)
    (fun y hy => (a.regular y hy).hol_dB ((a.uc i).test y hy).toDir)
    (fun y hy => (a.rule y hy).first ((a.uc i).test y hy) (a.paid y hy)) y hy

theorem v_eq (i y) (hy : y ∈ patch x) :
    p2B omega (wash d.g) (u (i+1)).g (u (i+2)).g (v i).g y = (v i).E y := by
  have r := (a.regular y hy).holOmega
  obtain ⟨b,c⟩ := a.ground y hy
  have h i := ((a.uc i).test y hy).hol
  change d2B omega _ _ _ _ + dB omega _ _ _ = _
  rw [add_comm, ← var1_eq_dB b c ((a.vc i).test y hy).hol r,
    ← var2_eq_d2B b c (h _) (h _) r]
  exact (a.stores i).ein y (a.cover hy)

theorem v_bound (i y) (hy : y ∈ patch x) :
    Price (p - 22*wage d) (bundle y (p2B omega (wash d.g)
      (u (i+1)).g (u (i+2)).g (v i).g)) := by
  rw [show p - 22*wage d = p - 10*wage d - wage d - 10*wage d - wage d by ring]
  refine (a.vc i).cash_for (a.v_eq i)
    (fun y hy => (a.regular y hy).hol_p2B ((a.uc _).test y hy).toDir
      ((a.uc _).test y hy).toDir ((a.vc _).test y hy).toDir)
    ?_ y hy
  intro z hz
  exact (a.rule z hz).pair ((a.uc _).test z hz) ((a.uc _).test z hz)
    ((a.vc _).test z hz) ((a.paid z hz).mono (by rarith [a.large]))
    (a.u_bound _ z hz) (a.u_bound _ z hz)

theorem cubic_eq (y) (hy : y ∈ patch x) :
    p3B omega (wash d.g) (u 0).g (u 1).g (u 2).g (v 0).g (v 1).g (v 2).g y =
      current d u v y := by
  have r := (a.regular y hy).holOmega
  obtain ⟨b,c⟩ := a.ground y hy
  have h i := ((a.uc i).test y hy).hol
  have h2 i := var2_eq_d2B b c (h i) ((a.vc i).test y hy).hol r
  rw [current, Feed.triple, Fin.sum_univ_three]
  simp only [Function.comp_apply]
  rw [var3_eq_d3B b c (h _) (h _) (h _) r, h2, h2, h2, ← add_assoc, ← add_assoc]
  rfl

theorem single (i) : Price (p - 32*wage d) ((u i).E x) := by
  rw [← a.u_eq i x mem_disc_self]
  exact (a.u_bound i x mem_disc_self).1.mono (by rarith [a.large])

theorem pair (i) : Price (p - 32*wage d) ((v i).E x) := by
  rw [← a.v_eq i x mem_disc_self]
  exact (a.v_bound i x mem_disc_self).1.mono (by rarith [a.large])

theorem cubic : Price (p - 32*wage d) (resDiv omega (wash d.g) (current d u v) x) := by
  have hx : x ∈ patch x := mem_disc_self
  have t i := (a.uc i).test x hx
  have r i := (a.vc i).test x hx
  have n := (a.regular x hx).hol_p3B (t 0).toDir (t 1).toDir (t 2).toDir
    (r 0).toDir (r 1).toDir (r 2).toDir
  rw [← (resDiv_linear ..).congr (niceM_zoom.mpr n) (near hx a.cubic_eq),
    show p - 32*wage d = p - 22*wage d - 10*wage d by ring]
  have low i := (a.u_bound i x hx).mono
    (show p - 22*wage d ≤ _ by rarith [a.large])
  refine (a.rule x hx).cube (t _) (t _) (t _) (r _) (r _) (r _)
    ((a.paid x hx).mono (by rarith [a.large])) (low _) (low _) (low _)
    (a.v_bound 0 x hx) ?_ (a.v_bound 2 x hx)
  have comm (g h k c : FieldM) : p2B omega g h k c = p2B omega g k h c := by
    unfold p2B p2T; rw [d2T_comm]
  rw [comm]
  exact a.v_bound 1 x hx

end Account
end

/-! ## Funds on daily geometry -/

abbrev ice (d : Day) := Mesh.wall σG (d.booth.Ice d.ret)
abbrev raw (d : Day) := Band.raw.space (d.booth.Ice d.ret)
abbrev sea (d : Day) := d.booth.Sea d.ret

structure Large (d : Day) : Prop where
  sound : d.Sound
  big : (10:ℝ)^200 ≤ d.k

namespace Large
variable (l : Large d)
include l

theorem high : (10:ℝ)^100 ≤ d.k := le_trans (by norm_num) l.big

theorem rich : 10000 ≤ wage d := by
  rw [wage]
  rarith [l.high]

theorem span : d.ret ∈ Set.Icc (-1) 1 :=
  ⟨le_trans (by norm_num) l.sound.ground.mem.1, l.sound.ground.mem.2⟩

variable [SpoolTheory]

theorem belt : Belt σG wallFee (ice d).s :=
  belt_ice l.sound.ground.ticks l.sound.ground.frugal
    ⟨by norm_num, by norm_num [wallFee]⟩ l.span

theorem cover (hx : x ∈ (ice d).s) : patch x ⊆ (ice d).s :=
  (l.belt.cozy.disc hx).trans (l.belt.cozy.sub hx)

theorem seaBelt : Belt σG wallFee (sea d) :=
  belt_sea l.sound.ground.ticks l.sound.ground.frugal
    ⟨by norm_num, by norm_num [wallFee]⟩ l.span

theorem spill (hx : x ∈ sea d) : patch x ⊆ sea d :=
  (l.seaBelt.cozy.disc hx).trans (l.seaBelt.cozy.sub hx)

variable [PorchTheory]

omit [SpoolTheory] in
theorem soft : Porch.Soft d.booth d.g (ice d) :=
  (l.sound.ground.report.ice (by norm_num) ⟨le_rfl,l.span.2⟩).toSoft

theorem hol (hx : x ∈ (ice d).s) : HolAt d.g x :=
  l.soft.metric.holAt l.belt.cozy hx

theorem det (hx : x ∈ (ice d).s) : (d.g x).det ≠ 0 :=
  (l.sound.ground.report.metric (ice_disc_dom l.sound.ground.ticks l.sound.ground.frugal
    l.span hx l.span.2 mem_disc_self)).det.low.ne_zero

variable [ArcTheory] [ElemTheory]

omit [PorchTheory] in
theorem omega_hol (hx : x ∈ (ice d).s) : HolAt omega x :=
  l.belt.fringe_omega.holAt l.belt.cozy hx

theorem regular (hx : x ∈ (ice d).s) : Regular x (wash d.g) where
  hol := hol_wash (l.hol hx)
  sym := by
    rw [wash_tensor]
    exact .of_forall fun _ => (l.sound.ground.symm _).map _
  holOmega := l.omega_hol hx
  det := by
    rw [wash_tensor]
    change ((algebraMap K KC).mapMatrix (d.g x)).det ≠ 0
    rw [← RingHom.map_det, Ne, map_eq_zero]
    exact l.det hx

end Large

theorem hall (hx : x ∈ Yard) : x ∈ Day.hall := by
  have h := ((price_z_yard hx).high (show σG/200 < _ by norm_num [wallFee])).abs_lt
    (ExactPrice.mon _).low
  rw [abs_of_pos (mon_pos _)] at h
  exact h.le

theorem yard_cover [SpoolTheory] (hx : x ∈ Yard) : patch x ⊆ Yard := by
  have b := belt_yard wallFee_pos ⟨wallFee_pos.le,le_rfl⟩
  exact (b.cozy.disc hx).trans (b.cozy.sub hx)

omit [Zoom] in
private theorem price_wash {A Z : Type} [AddCommGroup A] [Prices A] [PriceGroup A] [Prices Z]
    [Hue A Z] [Tint Z A] [Tint.Priced Z A] {a : A} (ha : Price p a) :
    Price p (wash a) := by
  rw [Tint.price_iff (A := A), re_wash, im_wash]
  exact ⟨ha, .zero⟩

namespace Large
variable [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory] [ZoomTheory]
    (l : Large d)
include l

omit [ElemTheory] [ZoomTheory] in
private theorem price_B [Letter.Theory] (hx : x ∈ (ice d).s) :
    Price (0.999*d.k) (bundle x (B omega d.g)) := by
  have t := (stamp l.sound l.high).ein
  have f : Fringe (ice d).pad (-1000) (B omega d.g) :=
    (t.eval t.center (fun _ _ => mem_disc_self)).congr
      fun _ hy => (ein_eq (l.hol hy)).symm
  exact (bundle_price wallFee_pos.le ((f.hol l.belt.cozy hx).mono (l.belt.cozy.disc hx))
    (fun _ hy => l.sound.ein _ (l.cover hx hy))).mono (by
      unfold wallFee; linarith only [l.high])

private theorem cast_B (hx : x ∈ (ice d).s) :
    bundle x (B omega (wash d.g)) = wash (bundle x (B omega d.g)) := by
  rw [← bundle_wash (niceM_zoom.mp (nice_B (nice_zoom.mpr (l.omega_hol hx))
    (niceM_zoom.mpr (l.hol hx)) (l.det hx)))]
  exact bundle_congr (near (x := x) mem_disc_self fun y hy =>
    (wash_B (l.hol (l.cover hx hy)) (l.omega_hol (l.cover hx hy))).symm)

theorem paid [Letter.Theory] (hx : x ∈ (ice d).s) :
    Price (0.999*d.k) (bundle x (B omega (wash d.g))) := by
  rw [l.cast_B hx]
  exact price_wash (l.price_B hx)

theorem paid_yard (hx : x ∈ Yard) : Price p (bundle x (B omega (wash d.g))) := by
  rw [l.cast_B (yard_subset_ice hx)]
  apply price_wash
  have e : B omega d.g =ᶠ[nhdsZ x] 0 :=
    near (x := x) mem_disc_self fun y hy => l.sound.vac _ (hall (yard_cover hx hy))
  rw [bundle_congr e, bundle_zero]
  exact .zero

end Large

namespace Large
variable [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory] [ZoomTheory] [WAction.Theory]
  (l : Large d)
include l

theorem bianchi (hx : x ∈ (ice d).s) : Rule x (wage d) (wash d.g) := by
  refine rule (c := drope x) (l.regular hx) l.rich applyDiv resDiv_eq price_applyDiv ?_
  rw [bundle_wash (l.hol hx)]
  exact (drope_tube_KC l.sound).sleeve hx

private theorem fund_of (hx : x ∈ (ice d).s)
    (h : ∀ y ∈ patch x, Price p (bundle y (B omega (wash d.g)))) : Fund d x p where
  large := l.rich
  cover := l.cover hx
  ground _ hy := ⟨l.hol (l.cover hx hy), l.det (l.cover hx hy)⟩
  regular _ hy := l.regular (l.cover hx hy)
  rule _ hy := l.bianchi (l.cover hx hy)
  paid := h

theorem fund [Letter.Theory] (hx : x ∈ (ice d).s) : Fund d x (0.999*d.k) :=
  l.fund_of hx fun _ hy => l.paid (l.cover hx hy)

theorem fund_yard (hx : x ∈ Yard) : Fund d x p :=
  l.fund_of (yard_subset_ice hx) fun _ hy => l.paid_yard (yard_cover hx hy)
end Large

/-! ## Recovering the charge on patches -/

theorem washV (u : X → KV 4) : Mono.colorV u = wash u :=
  funext fun _ => funext fun _ => (wash_scalar _).symm

theorem sea_or_foam (hx : x ∈ (ice d).s) :
    x ∈ sea d ∨ x ∈ Foam (1/4) := by
  rcases le_total (1/8 * wallUnit) (z x) with h|h
  · exact .inl (mem_sea hx h)
  · exact .inr (foam_mono (by norm_num) (mem_foam h))

/-- Price recovery for Rack in physical variables. -/
def Liquid (d : Day) (v : X → Waves.V) : Prop :=
  ∀ ⦃x⦄, x ∈ sea d → ∀ {p : ℝ},
    (∀ y ∈ patch x, Price p (Rack (phys omega (wash d.g)) (wash d.booth.T) v y)) →
    Price (p - 10) (v x)

open Mono

def abroad (d : Day) (r : ℝ) : Exterior :=
  ⟨d.booth, d.g, d.fleet, d.ret, d.ret, r⟩

theorem Large.abroad_ready (l : Large d) {r} (hr : r ∈ Set.Icc σG (3*σG)) :
    (abroad d r).Ready :=
  ⟨l.sound.ground, ⟨le_rfl, l.span.2⟩, hr⟩

theorem abroad_phys (d : Day) (r) :
    (abroad d r).physical = phys omega (wash d.g) := by
  rw [← wash_phys, wash_tensor]
  rfl

/-- One use of the Rack equation on the patch suffices if a mode test holds. -/
theorem liquid [SpoolTheory] [Mono.Theory] {r : ℝ} {v : X → Waves.V}
    (g : (abroad d r).Ready) {D : Desk K (KV 4)}
    (m : D.M = (abroad d r).sea) (lin : D.Lined) {φ μ θ}
    (mode : Mode D φ μ θ) (slice : Slice D θ (fun _ => d.booth.T))
    {i} (hi : i ∈ D.Reg)
    (run : D.Run i p (fun x => KC.wave (-φ i x) • v x)) :
    Liquid d v := by
  intro x hx t h
  let D' : Desk K (KV 4) := { D with M := Mesh.disc wallFee (patch x) }
  have hp : Patch D' (abroad d r) := {
    cozy := Mesh.cozy_disc fun _ hy => (disc_eq hy).subset
    sub := ⟨(g.cozy.disc hx).trans (g.cozy.sub hx),
      fun _ hy => g.cozy.disc (g.cozy.sub hx (g.cozy.disc hx hy))⟩
    nonneg := wallFee_pos.le
    cost := le_rfl
  }
  have le : D'.M ≤ D.M := m.symm ▸ hp.sub
  have pull : D'.Pull D id := ⟨.id, le, fun _ _ _ _ => id, fun _ => id⟩
  have lin' : D'.Lined := lin.mono le le_rfl
  have k := (Mono.Theory.exterior g lin').rack hp (mode.pull pull) (slice.pull pull)
  rw [abroad_phys, washV] at k
  have cancel (z : Waves.V) (a : K) : KC.wave a • KC.wave (-a) • z = z := by
    rw [← mul_smul, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul]
  let debt := Rack (phys omega (wash d.g)) (wash d.booth.T) v
  let f (y) := KC.wave (-φ i y) • debt y
  have hf : ∀ y ∈ D'.M.s, Price t (f y) :=
    fun _ hy => ((Price.wave _).smul (h _ hy)).mono (zero_add _).ge
  rw [← cancel (v x) (φ i x)]
  refine ((Price.wave _).smul (k.price hi hf (run.restrict (Mesh.pad_mono le))
    ?_ x mem_disc_self)).mono (zero_add _).ge
  intro y _
  simp only [id, f, cancel]
  rfl

private theorem div_phys [ZoomTheory] {g h : X → Waves.M}
    (q : Regular x g) (n : omega x ≠ 0) (a : niceM h x) (b : (h x).IsSymm) :
    resDiv omega g h x = omega x • divCov (phys omega g) (phys omega h) x :=
  divC_phys (Fintype.card_fin _) q.niceOmega n q.metric a b

theorem raw_patch : disc Band.raw.rate x ⊆ patch x :=
  fun _ h => (mem_disc.mp h).mono (by norm_num [Band.rate, wallFee])

namespace Large
variable [SpoolTheory] (l : Large d)
include l

theorem raw_cozy : (raw d).Cozy :=
  Mesh.cozy_disc fun _ hx => raw_patch.trans (l.cover hx)

variable [ArcTheory] {u : Reply KC} (hu : Decent d p u)
include hu

theorem test (hp : -wage d / 2 ≤ p) (hx : x ∈ (ice d).s) : Test x (wage d) u.g := by
  have t := hu.raw.ice.fst
  have m : ∀ᶠ y in nhdsZ x, y ∈ patch x := disc_mem_nhdsZ _
  refine ⟨⟨t.holAt l.raw_cozy hx, m.mono fun _ hy => (hu.symm _ (l.cover hx hy)).1⟩,
    (bundle_price (r := Band.raw.rate) (by norm_num [Band.rate]) (t.hol l.raw_cozy hx)
      (fun _ hy => t.price (l.raw_cozy.sub hx hy))).mono ?_⟩
  unfold Band.rate
  dsimp only [wage] at *
  linarith only [hp, l.high]

variable [ElemTheory] [ZoomTheory] [PorchTheory] {χ q}
    (s : Single d χ u)
include s

theorem rack_price (hx : x ∈ sea d) (h : Price q (resDiv omega (wash d.g) u.E x)) :
    Price (-wallFee + q)
      (Rack (phys omega (wash d.g)) (wash d.booth.T) u.ξ x) := by
  have n := (omega_pos_sea hx).ne'
  have a := niceM_zoom.mpr (hu.raw.ice.snd.fst.holAt l.raw_cozy hx.1)
  rw [div_phys (l.regular hx.1) n a (hu.symm x hx.1).2] at h
  rw [rack_of_jump (l.regular hx.1).niceOmega n a]
  · have v := (l.seaBelt.fringe_omega_inv_sea.price hx).smul h
    rw [inv_smul_smul₀ n] at v
    exact v.neg
  · exact (eventually_mem_set.mpr (disc_mem_nhdsZ wallFee)).mono
      fun _ hy => s.jump _ (l.cover hx.1 hy)

theorem receipt (hp : -wage d / 2 ≤ p) (liquid : Liquid d u.ξ)
    (hx : x ∈ (ice d).s) :
    Receipt d x u where
  test _ hy := l.test hu hp (l.cover hx hy)
  cash {q} h y hy := by
    have r z (hz : z ∈ patch x) : Price (-wallFee + q - 10) (u.E z) := by
      have t := l.cover hx hz
      rcases sea_or_foam t with a|a
      · have v := liquid a (fun _ hw =>
          l.rack_price hu s (l.spill a hw) (h _ ((disc_eq hz).subset hw)))
        rw [eq_neg_of_add_eq_zero_left (s.jump z t)]
        have j := price_jump (g := wash d.g) (T := wash d.booth.T) (x := z)
          (price_wash (Z := Waves.M) (l.soft.metric.price t))
          (price_wash (Z := Waves.V) (l.soft.T.price t)) v
        rw [zero_add, zero_add] at j
        exact j.neg
      · rw [(hu.foam z t a).2.1]
        exact .zero
    refine (bundle_price (r := Band.raw.rate) (by norm_num [Band.rate])
      (hu.raw.ice.snd.fst.hol l.raw_cozy (l.cover hx hy))
      (fun _ hz => r _ ((disc_eq hy).subset (raw_patch hz)))).mono ?_
    dsimp only [wage, wallFee, Band.rate]
    linarith only [l.high]

end Large
end Bianchi

/-! ## Complement: accessing the augmented solve

For the proper replies treated here we can also access
the *augmented* system: subtract a symmetric stencil
before deriving the right hand side.
-/

namespace Drift

open Bianchi Einstein

def stencil (χ : X → K) (u : Reply KC) (x : X) := χ x • u.m x

def fixup (χ : X → K) (u : Reply KC) (x : X) := sym (stencil χ u x)

/-- The bulk variable away from the collar. -/
def out (χ : X → K) (u : Reply KC) (x : X) :=
  (phys omega (u.g - fixup χ u) x, u.ξ x)

def debt (d : Day) (χ : X → K) (u : Reply KC) (f : X → Waves.M) (x : X) :=
  let charge := -(f x + var1 (fun g => B omega g x) d.g (fixup χ u))
  let gauge := (stencil χ u x - fixup χ u x) *ᵥ wash (d.booth.T x)
  (omega x ^ 2)⁻¹ • (charge, gauge)

theorem sym_eq {a : Waves.M} (h : a.IsSymm) : sym a = a := by
  have half : (EE.half : KC) + EE.half = 1 := by
    unfold EE.half
    rw [← map_add]; norm_num
  rw [sym, h, smul_add, ← add_smul, half, one_smul]

theorem sym_isSymm (a : Waves.M) : (sym a).IsSymm := by
  rw [sym, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

variable [ZoomTheory] [WAction.Theory]

private theorem aug_charge {g h : X → Waves.M} (T v : X → Waves.V) {x : X}
    (q : Bianchi.Regular x g) (n : omega x ≠ 0) (a : Dir x h) :
    Aug (phys omega g) T (fun y => (phys omega h y, v y)) x =
      (omega x ^ 2)⁻¹ • (dB omega g h x + jump g T v x, h x *ᵥ T x) := by
  have i := WAction.Theory.interior (Fintype.card_fin _) q.niceOmega q.metric n
  have t := nice_phys q.niceOmega n a.nice
  have e : phys omega h =ᶠ[hood x] (fun y => sym (phys omega h y)) :=
    a.sym.mono fun _ hy => (sym_eq (hy.smul _)).symm
  have e0 : phys omega h x = sym (phys omega h x) := eq_of_eventuallyEq_nhdsZ e
  rw [Aug]
  dsimp only
  rw [← (linEinstein_linear ..).congr t e, ← e0, sub_self, add_zero, phys_jump,
    i.phys_dB a.nice, Prod.smul_mk, smul_add, inv_smul_smul₀ (pow_ne_zero _ n)]
  congr 1
  rw [slice, phys, Matrix.vecMul_smul, ← Matrix.vecMul_transpose, of_eventually_nhdsZ a.sym]

theorem aug [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory] {d : Day} (l : Large d)
    {x} (hx : x ∈ sea d) {χ u p} (hu : Decent d p u) (s : Single d χ u)
    {f : X → Waves.M}
    (e : var1 (fun g => B omega g x) d.g u.g + f x = u.E x)
    (n : HolAt (fixup χ u) x) :
    Aug (phys omega (wash d.g)) (wash d.booth.T) (out χ u) x =
      debt d χ u f x := by
  have hx' := hx.1
  have a := hu.raw.ice.fst.holAt l.raw_cozy hx'
  have h : Dir x (u.g - fixup χ u) :=
    ⟨a.sub n, (eventually_mem_set.mpr (disc_mem_nhdsZ wallFee)).mono fun _ hy =>
      (hu.symm _ (l.cover hx' hy)).1.sub (sym_isSymm _)⟩
  rw [var1_eq_dB (l.hol hx') (l.det hx') a (l.omega_hol hx')] at e
  unfold out
  rw [aug_charge _ _ (l.regular hx') (omega_pos_sea hx).ne' h,
    (dB_slot ..).sub (niceM_zoom.mpr a) (niceM_zoom.mpr n), debt,
    var1_eq_dB (l.hol hx') (l.det hx') n (l.omega_hol hx')]
  congr 2
  · rw [eq_neg_of_add_eq_zero_left (s.jump x hx')] at e
    rw [eq_sub_of_add_eq e]
    abel
  · have g := s.gauge x hx'
    rw [Matrix.sub_mulVec] at g
    rw [Pi.sub_apply, Matrix.sub_mulVec, Matrix.sub_mulVec]
    exact congrArg (· - _) (sub_eq_zero.mp g)

end Drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
