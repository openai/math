module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Current
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorRotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRHarborPaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Width of the transplanted normalizer, before locking

Analytic-width estimates needed for the transplant in ADS `roptic`
(`Current` for formulas; `Legacy` for the interface).

* `ZoomCalc.Anchored`: residual estimates for the lock and an arc criterion.
* `Port.Mist`, `Spray`: motions preserving the analytic widths on a
  phase domain. In time we use the width in the slow coordinate.
  Includes the effect of rotation.
* `Port.Deck` and `Board`: phase region (slightly larger than needed) and
  domain with trial seats.
* `Helm.Kit`: in particular holomorphy after inserting low-inclination
  cutoffs (`hol_A`, `hol_f`, `arc_rate`).
* `Port.Run`: holomorphic dependence including dependence via both
  transport angles. Piecewise (`mixed`, `pull`, etc.), then for the lock
  kernel and the candidate compact-chamber map (`kick`, `cast`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith
section
namespace ZoomCalc
open Ultra Set Filter Cart
open scoped FastInstances

namespace Anchored

variable [Zoom] {A B R S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

variable [IntegrationTheory] [GenericTheory] [TransferTheory]
  {f : A × B → B} {g : Hy (R × S → S)} {r : K} {a : A}

theorem half {x y : B} (h : Anchored f g r a) (hx : size x ≤ r) (hy : size y ≤ r) :
    size (f (a, x) - f (a, y)) ≤ size (x-y) / 2 := by
  by_cases e : x=y
  · rw [e, sub_self, size_zero, sub_self, size_zero, zero_div]
  let s := size (x-y)
  have hs : 0 < s := (size_nonneg _).lt_of_ne' fun q => e (sub_eq_zero.mp (size_eq_zero.mp q))
  let v := s⁻¹ • (x-y)
  have one : size v = 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  let q (t : K) := (a, y+t • v)
  have lip (t) (ht : t ∈ Set.uIcc 0 s) : size (q t).2 ≤ r := by
    let b := t / s
    rw [uIcc_of_le hs.le] at ht
    have blo : 0 ≤ b := div_nonneg ht.1 hs.le
    have bhi : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_one hs).mpr ht.2)
    have eq : (q t).2 = b • x + (1-b) • y := by
      unfold q v b
      dsimp only
      rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul, add_sub_left_comm]
    rw [eq]
    refine (size_add_le _ _).trans ?_
    rw [size_smul, size_smul, abs_of_nonneg blo, abs_of_nonneg bhi]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx blo)
      (mul_le_mul_of_nonneg_left hy bhi)).trans_eq (by karith)
  let G (t) := difZ f (q t) (0, v)

  let Q : Hy (ℝ → R × S) := fun t => (rep a, rep y + t • rep v)
  have m (t) (ht : t ∈ Set.uIcc 0 s) : DrawsAt f g (q t) := h.draws _ (lip t ht)
  have mq : ModelsOn q Q univ := fun _ _ _ rt => (.pair (.rep _) (.add (.rep _) (rt.smul (.rep _))))
  have L : LiftsOn G (Set.uIcc 0 s) :=
    ⟨fun t => fderiv ℝ g (Q t) (rep ((0:A), v)),
      fun t ht _ rt => (m t ht).reads_difZ (mq trivial rt) (.rep _)⟩
  have i : (∫ᶻ t in 0..s, G t) = f (q s) - f (q 0) := by
    refine integralZ_eq_sub (f:=fun t => f (q t))
      ⟨fun t => g (Q t), fun t ht _ rt => (m t ht).reads (mq trivial rt)⟩ L ?_
    intro t ht
    obtain ⟨_, ht, m, d⟩ := m t (uIoo_subset_uIcc_self ht)
    apply (m.hasDifZ_of_tame d ht (0, v)).congr_line
    exact .of_forall fun t => by
      rw [smul_eq_mul, mul_one]
      unfold q
      rw [add_smul, ← add_assoc]
      simp
  have k : size (∫ᶻ t in 0..s, G t) ≤ s * (1/2) := by
    have eq : |(boxZ 0 s).mass| = s := by rw [boxZ_mass_k, sub_zero, abs_of_pos hs]
    exact (size_integralZ_le (by rwa [boxZ_set_k]) (by
      rw [boxZ_set_k]
      intro t ht
      exact (h.slope _ (lip t ht) _ one.le).le)).trans_eq (congrArg (· * _) eq)
  rwa [i, show q 0 = (a, y) by unfold q; rw [zero_smul, add_zero],
    show q s = (a, x) by unfold q v; rw [smul_inv_smul₀ hs.ne', add_sub_cancel], mul_one_div] at k

variable [HasSupNorm B S]

theorem error {p : ℝ} (h : Anchored f g r a) {y} (hy : size y ≤ r)
    (e : Price p (f (a, y) - y)) :
    Price p (lockZ f r a - y) := by
  have l := h.half h.strict.le hy
  rw [h.fixed] at l
  have t := size_add_le (lockZ f r a - f (a, y)) (f (a, y)-y)
  rw [sub_add_sub_cancel] at t
  have e := price_size.mpr e
  exact price_size.mp ((e.add e).of_le (size_nonneg _) (by karith [t, l]))

variable [ArcTheory]

theorem arcLock {a : K → A} {p : ℝ} (rlo : ExactPrice p r)
    (h : ∀ t ∈ delta, Anchored f g r (a t))
    (margin : ∀ y, size y ≤ r → size (f (a 0, y)) ≤ r/2)
    (harc : ∀ y, Arc y → (∀ t ∈ delta, size (y t) ≤ r) →
      Arc (fun t => f (a t, y t))) :
    Arc (fun t => lockZ f r (a t)) := by
  let c := lockZ f r (a 0)
  have h0 := h 0 zero_mem_delta
  have hc : size c ≤ r/2 := by simpa only [h0.fixed] using margin _ h0.strict.le
  have ball {y} (hy : y ∈ disc p c) : size y ≤ r := by
    have v : size (y-c)+size (y-c) < r := by
      have g := high_size.mpr hy
      exact (le_abs_self _).trans_lt (((g.add g).abs_lt rlo.low).trans_eq (abs_of_pos h0.pos))
    have t := size_add_le (y-c) c
    rw [sub_add_cancel] at t
    karith [t, v, hc]
  have size {y : B} (hy : size y ≤ r) : Price p y :=
    price_size.mp (rlo.price.of_le (size_nonneg _) hy)
  exact arc_implicit p p (fun t y => f (a t, y) - y) (Arc.const c)
    mem_disc_self (fun t ht => sub_eq_zero.mpr (h t ht).fixed)
    (fun y ya hy => (harc y ya (fun t ht => ball (hy t ht))).sub ya)
    (fun t ht y hy => (size ((h t ht).into y (ball hy)).le).sub (size (ball hy)))
    (fun t ht _ hy _ _ => (h t ht).error (ball hy))

end Anchored
end ZoomCalc
end
namespace Ext.Harbor
open scoped ZoomCalc.KGrow
open Ultra ZoomCalc G

open Helm Filter Set
open scoped FastInstances

section
variable [Zoom] {z : TS K}

theorem quiet_crown (h : z.Crown) : (quiet z).Crown := ⟨h.lat, h.west, h.unit, h.c_low⟩
theorem quiet_well (h : z.Well) : (quiet z).Well := ⟨quiet_crown h.crown, h.r, h.pr⟩

def wake (z : TS K) := TS.slide z.1 (z.2.1 0)
theorem wake_drift (z) : (wake z).Drift := TS.slide_drift ..
theorem split_wake (z : TS K) : quiet z + wake z = z :=
  TS.same (zero_add _) (zero_add _) (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)

theorem arc_quiet {z : K → TS K} (a : Arc z) : Arc (fun t => quiet (z t)) :=
  (Arc.const 0).pair (Arc.pair (TS.three (Arc.const _) (a.snd.fst.apply 1)
    (a.snd.fst.apply 2)) a.snd.snd)

theorem arc_slide {z v : K → K} (a : Arc z) (b : Arc v) :
    Arc (fun t => TS.slide (z t) (v t)) :=
  a.pair (Arc.pair (TS.three b (Arc.const _) (Arc.const _)) (Arc.const _))

/-- Radial-vector special case kept separate for kernel performance. -/
private theorem radial_move {w : ℝ} {a b : K} (h : High w (a-b)) :
    High w (vec3 0 a 0 - vec3 0 b 0) :=
  high_pi_iff.mpr (TS.three mem_disc_self h mem_disc_self)

theorem arc_wake {z : K → TS K} (a : Arc z) : Arc (fun t => wake (z t)) :=
  arc_slide a.fst (a.snd.fst.apply 0)

end

variable [Request] [Design] [Block] [Zoom] {p : Port}

namespace Port

/-- Moves of the widths needed in the calculation. -/
abbrev Mist (p : Port) (z y : TS K) := Tor.Narrow p.wait p.azimuth p.w (z-y)

namespace Scale
variable (h : p.Scale)
include h
theorem az_nn : 0 ≤ p.azimuth := by
  unfold azimuth
  rcases h.dw with q|q <;> rw [q] <;> eprice []

theorem az_w : p.azimuth ≤ p.w := by
  unfold azimuth w width
  rcases h.dw with q|q <;> rw [q] <;> eprice []

theorem s_az : p.azimuth ≤ p.dw*T.sVal := by
  unfold azimuth
  rcases h.dw with q|q <;> rw [q] <;> eprice []

theorem s_w : p.dw*T.sVal ≤ p.w := by
  unfold w width
  rcases h.dw with q|q <;> rw [q] <;> eprice []

theorem wait_w : p.wait ≤ p.w := by
  unfold wait delay w width
  rcases h.dw with q|q <;> rw [q] <;> eprice []

theorem wait_b : p.azimuth ≤ p.dw*ADS.s 800 + p.wait := by
  unfold wait delay azimuth
  rcases h.dw with q|q <;> rw [q] <;> eprice []

theorem w_nn : 0 ≤ p.w := h.az_nn.trans h.az_w
theorem w_fee {c} : p.w ≤ p.fee c := by
  rw [fee]
  split
  · exact le_rfl
  karith [h.w_nn]
end Scale

namespace Mist
variable {x y v z : TS K}

theorem self : p.Mist z z := by
  rw [Mist, sub_self]
  exact ⟨.zero, .zero, .zero, .zero, .zero⟩
theorem disc (hp : p.Scale) (h : High p.w (y-z)) : p.Mist y z :=
  ⟨h.fst.mono hp.wait_w, (h.snd.fst.apply 0).mono hp.az_w,
    h.snd.fst.apply 1, h.snd.fst.apply 2, h.snd.snd⟩

theorem symm (h : p.Mist y z) : p.Mist z y := by
  rw [Mist, ← neg_sub]
  exact ⟨h.t.neg, h.lon.neg, h.r.neg, h.lat.neg, h.p.neg⟩
theorem add (h : p.Mist x y) (g : p.Mist v z) : p.Mist (x+v) (y+z) := by
  rw [Mist, add_sub_add_comm]
  exact ⟨h.t.add g.t, h.lon.add g.lon, h.r.add g.r, h.lat.add g.lat, h.p.add g.p⟩

theorem trans (h : p.Mist x y) (g : p.Mist y z) : p.Mist x z := by
  rw [Mist, ← sub_add_sub_cancel x y]
  exact ⟨h.t.add g.t, h.lon.add g.lon, h.r.add g.r, h.lat.add g.lat, h.p.add g.p⟩

theorem slide {a b c d} (h : High p.wait (a-b)) (g : High p.azimuth (c-d)) :
    p.Mist (TS.slide a c) (TS.slide b d) :=
  ⟨h, g, mem_disc_self, mem_disc_self, mem_disc_self⟩

theorem trail (h : p.Mist y z) : p.Mist (wake y) (wake z) :=
  slide h.t h.lon

theorem hushed (h : p.Mist y z) : High p.w (quiet y - quiet z) :=
  (show High p.w ((0:K)-0) from mem_disc_self).pair
    ((show High p.w ((quiet y - quiet z).2.1) from high_pi_iff.mpr (TS.three mem_disc_self h.r h.lat)).pair h.p)

theorem crown (h : p.Mist y z) (hp : p.Scale) (hz : z.Crown) : y.Crown :=
  hz.nudge (h.lat.mono hp.w_nn) ((h.p.apply 0).mono hp.w_nn) ((h.p.apply 2).mono hp.w_nn)

variable [ArcTheory] [ElemTheory]

theorem c (h : p.Mist y z) (hp : p.Scale) (hz : z.Crown) : High p.w (y.c-z.c) :=
  (quiet_crown hz).high_c (y:=quiet y) hp.w_nn h.hushed

theorem I (h : p.Mist y z) (hp : p.Scale) (hz : z.Crown) : High p.w (y.I-z.I) :=
  (quiet_crown hz).high_I (y:=quiet y) hp.w_nn h.hushed

end Mist

structure Spray (p : Port) (z : K → TS K) : Prop where
  arc : Arc z
  mist {t} : t ∈ delta → p.Mist (z t) (z 0)

namespace Spray
variable {z : K → TS K}

theorem swell (a : Arc z) {y} (m : MapsTo z delta (p.swell y)) : p.Spray z :=
  ⟨a, fun h => Mist.trans (m h) (Mist.symm (m zero_mem_delta))⟩

theorem quieted (h : p.Spray z) (hp : p.Scale) : p.Spray (fun t => quiet (z t)) :=
  ⟨arc_quiet h.arc, fun d => Mist.disc hp (h.mist d).hushed⟩

theorem clock (h : p.Spray z) {v} (a : Arc v)
    (m : ∀ t ∈ delta, High p.wait (v t - v 0)) : p.Spray (fun t => (v t, (z t).2)) :=
  ⟨a.pair h.arc.snd, fun d => ⟨m _ d, (h.mist d).lon, (h.mist d).r, (h.mist d).lat, (h.mist d).p⟩⟩

theorem foot (h : p.Spray z) : p.Spray (fun t => (z t).foot) where
  arc := h.arc.fst.pair (Arc.pair
    (TS.three (h.arc.snd.fst.apply 0) (Arc.const 3) (h.arc.snd.fst.apply 2))
    (TS.three (h.arc.snd.snd.apply 0) (Arc.const 0) (h.arc.snd.snd.apply 2)))
  mist d := ⟨(h.mist d).t, (h.mist d).lon, mem_disc_self, (h.mist d).lat,
    high_pi_iff.mpr (TS.three ((h.mist d).p.apply 0) mem_disc_self ((h.mist d).p.apply 2))⟩

variable [ArcTheory]

theorem west (h : p.Spray z) (hp : p.Scale) (hz : (z 0).Well) :
    p.Spray (fun t => (z t).west) := by
  let M := Mesh.disc p.w {x | TS.Well x}
  have l : Tor.Light M.pad p.w TS.west := Tor.Light.id.west hp.w_nn fun _ => id
  have path : M.pad.Path (fun t => quiet (z t)) :=
    ⟨⟨arc_quiet h.arc, fun _ d => (h.mist d).hushed⟩,
      fun _ d => (quiet_well hz).near ((h.mist d).hushed.mono hp.w_nn)⟩
  have e (y) : TS.west y = (quiet y).west + wake y := by
    rw [← (wake_drift y).west_add, split_wake]
  simp_rw [show (fun t => (z t).west) = _ from funext fun t => e (z t)]
  exact ⟨(l.arc path).add (arc_wake h.arc), fun d =>
    (Mist.disc hp (l.change path d)).add (h.mist d).trail⟩

variable [ElemTheory]

omit [ArcTheory] [ElemTheory] in
theorem path (h : p.Spray z) (hp : p.Scale) (hz : (z 0).Crown) :
    TS.daylight.pad.Path (fun t => quiet (z t)) :=
  ⟨⟨arc_quiet h.arc, fun _ d => (h.mist d).hushed.mono hp.w_nn⟩,
   fun _ d => quiet_crown ((h.mist d).crown hp hz)⟩

theorem c (h : p.Spray z) (hp : p.Scale) (hz : (z 0).Crown) :
    Arc (fun t => (z t).c) :=
  TS.fringe_c.arc (g:=fun t => quiet (z t)) (h.path hp hz)

theorem I (h : p.Spray z) (hp : p.Scale) (hz : (z 0).Crown) :
    Arc (fun t => (z t).I) :=
  TS.fringe_I.arc (g:=fun t => quiet (z t)) (h.path hp hz)

theorem rotor (h : p.Spray z) (hp : p.Scale) (hz : (z 0).Crown)
    {j k : K → K} (aj : Arc j) (ak : Arc k)
    (mj : ∀ t ∈ delta, High p.w (j t - j 0))
    (mk : ∀ t ∈ delta, High p.azimuth (k t - k 0)) :
    p.Spray (fun t => (z t).rotor (j t) (k t)) := by
  let M := Mesh.disc p.w {x : TS K × K | x.1.Crown}
  have i : Tor.Light M.pad p.w (fun x => x) := .id
  have l := i.fst.rotor (i.fst.sky hp.w_nn fun _ => id) i.snd (.const 0)
  have d : M.pad.Path (fun t => (quiet (z t), j t)) :=
    ⟨⟨(arc_quiet h.arc).pair aj, fun _ ht => (h.mist ht).hushed.pair (mj _ ht)⟩,
      fun _ ht => (h.path hp hz).maps ht⟩
  have e : (fun t => (z t).rotor (j t) (k t)) =
      fun t => (quiet (z t)).rotor (j t) 0 + wake (z t) + TS.slide 0 (k t) :=
    funext fun t => by
      rw [← (wake_drift _).rotor_add, split_wake, ← TS.rotor_lon, zero_add]
  rw [e]
  exact ⟨((l.arc d).add (arc_wake h.arc)).add (arc_slide (.const _) ak),
    fun ht => ((Mist.disc hp (l.change d ht)).add (h.mist ht).trail).add
      (Mist.slide mem_disc_self (mk _ ht))⟩

end Spray

/-! ## Phase region and trial seats -/

/-- Slightly wider than the required phase tube. -/
structure Deck (p : Port) (z : TS K) : Prop where
  mass : z.I ∈ Icc 0.0009 1100
  angle : 0.079 ≤ z.c
  lat : |z.2.1 2| ≤ 1.531
  rad : |z.2.1 1-3| ≤ 0.0002*p.s
  pr : |z.2.2 1| ≤ 0.0002*p.s*z.I

/-- Stable part of the wider tube. -/
def Deep (p : Port) (z : TS K) : Prop := ∀ ⦃y⦄, p.Mist y z → p.Deck y

/-- Trial seat. We solve the implicit equation with offset of size
at most the analytic width gap, and estimate on a larger ball. -/
structure Board (p : Port) (q : Seat K) : Prop where
  deck : p.Deck q.1
  size : Cart.size q.2 ≤ 2*p.gap

variable {z y : TS K}
namespace Deep

theorem deck (h : p.Deep z) : p.Deck z := h .self
theorem mist (h : p.Deep z) (g : p.Mist y z) : p.Deep y :=
  fun _ k => h (k.trans g)
theorem eventually (h : p.Deep z) (hp : p.Scale) : ∀ᶠ y in nhdsZ z, p.Deep y :=
  mem_nhdsZ.mpr ⟨_, fun _ k => h.mist (Mist.disc hp k)⟩
end Deep

namespace Deck
variable (h : p.Deck z)
include h
theorem crown : z.Crown := by
  have lat : |z.2.1 2| < K.pi / 2 := by karith [h.lat, TS.pi_bounds.1]
  have cos := TS.lat_cos_pos lat
  have pos : 0 < z.I := by karith [h.mass.1]
  have w := (le_div_iff₀ pos).mp h.angle
  have neg : z.2.2 0 < 0 := by karith [w, pos]
  have w' : -(z.2.2 0) ≤ 1100 := by
    have g : -z.2.2 0 / K.cos (z.2.1 2) ≤ z.I := by
      apply le_of_sq_le_sq _ pos.le
      rw [neg_div, neg_sq, z.I_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (((div_le_iff₀ cos).mp g).trans (mul_le_of_le_one_right pos.le
      (K.cos_le_one _))).trans h.mass.2
  refine ⟨lat, neg, ?_, by kgrow [h.angle]⟩
  have l : 0.00005 ≤ -z.2.2 0 := by karith [w, h.mass.1]
  kgrow [l, w']

theorem west : z.west.2.2 0 = -1 := TS.west_eq h.crown.west.ne
theorem Cpos : 0 < C z := neg_pos.mpr h.crown.west
theorem west_c : z.west.c = z.c := TS.c_rise _ (inv_pos.mpr h.Cpos)

theorem band : z.c ∈ Icc 0.07 1 := ⟨by karith [h.angle], h.crown.c_le⟩
theorem belt : z.west.Belt :=
  ⟨h.crown.lat, by rw [h.west]; karith, by rw [h.west]; karith,
    by rw [h.west_c]; karith [h.angle]⟩

theorem west_I : z.west.I = (C z)⁻¹*z.I := TS.I_rise _ (inv_pos.mpr h.Cpos).le
theorem west_pr : |z.west.2.2 1| ≤ 0.0002*p.s*z.west.I := by
  change |(C z)⁻¹*z.2.2 1| ≤ _
  rw [abs_mul, abs_inv, abs_of_pos h.Cpos, h.west_I, mul_left_comm (0.0002*p.s)]
  exact mul_le_mul_of_nonneg_left h.pr (inv_pos.mpr h.Cpos).le

variable [Morn] [Bell] [AlmanacTables] (hp : p.Sound)
include hp
theorem pr_small : |z.2.2 1| ≤ 0.001 :=
  h.pr.trans ((mul_le_mul (show 0.0002*p.s ≤ 1e-7 by karith [hp.small]) h.mass.2
    z.I_nonneg (by karith)).trans (by karith))

theorem west_small : |z.west.2.2 1| ≤ 0.001 :=
  h.west_pr.trans ((mul_le_mul (show 0.0002*p.s ≤ 1e-7 by karith [hp.small]) h.belt.I_hi
    z.west.I_nonneg (by karith)).trans (by karith))

theorem r : z.2.1 1 ∈ Icc 2 4 :=
  ⟨by karith [(abs_le.mp h.rad).1, hp.small], by karith [(abs_le.mp h.rad).2, hp.small]⟩
theorem well : z.Well :=
  ⟨h.crown, by kgrow [(h.r hp).1, (h.r hp).2], by kgrow [h.pr_small hp]⟩
theorem box : z.west.Box :=
  ⟨h.belt, h.r hp, (h.west_small hp).trans (by karith)⟩

end Deck

theorem Scale.deck (hp : p.Scale) (h : z ∈ p.tube) : p.Deck z :=
  let ⟨⟨a, b⟩, c, d, r, t⟩ := h
  ⟨⟨by karith [a], by karith [b]⟩, by karith [c], by karith [d],
   by karith [r, hp.s_pos],
   t.trans (mul_le_mul_of_nonneg_right (by karith [hp.s_pos]) z.I_nonneg)⟩

theorem Scale.tiny (hp : p.Scale) {x} (h : High p.w x) : |x| ≤ 1e-8*p.s :=
  let g : Low p.w (1e-8*p.s) := by kgrow [hp.s_cost, hp.s_w]
  (h.abs_lt g).le.trans_eq (abs_of_pos (by karith [hp.s_pos]))

open Harbor.Future in
theorem Scale.deep [ArcTheory] [ElemTheory] (hp : p.Scale) (h : z ∈ p.tube) : p.Deep z := by
  have hz := (hp.deck h).crown
  obtain ⟨⟨a, b⟩, c, d, r, t⟩ := h
  intro y m
  have g := nudge ((m.I hp hz).mono hp.w_nn)
  refine ⟨⟨by karith [g.1, a], by karith [g.2, b]⟩,
    by karith [(nudge ((m.c hp hz).mono hp.w_nn)).1, c],
    (nudge_abs (m.lat.mono hp.w_nn) d).trans (by karith), ?_, ?_⟩
  · exact (abs_sub_le _ (z.2.1 1) _).trans ((add_le_add (hp.tiny m.r) r).trans
      (by karith [hp.s_pos]))
  rw [← sub_add_cancel (y.2.2 1) (z.2.2 1)]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hp.tiny (m.p.apply 1)) t).trans
  have k : 1e-8 + 0.0001*z.I ≤ 0.0002*y.I := by karith [g.1, a]
  karith [mul_le_mul_of_nonneg_right k hp.s_pos.le]

end Port

variable [Morn] [Bell] [AlmanacTables] [Gear]
open scoped Gear

namespace Helm.Kit
variable {k : Helm K} {r : Hy (Helm ℝ)} {z : TS K}
  (H : Kit p k r)
include H

theorem η_size (y) :
    0.05*p.s < k.η y ∧ k.η y < (0.24-1.9*p.pow (s 270))*p.s := by
  rw [H.bump]
  exact H.size _ (AxK.dot_unit _ _)

theorem η_abs (y) : |k.η y| ≤ p.s := by
  obtain ⟨a, b⟩ := H.η_size y
  exact abs_le.mpr ⟨by karith [H.s_pos, a], b.le.trans
    (mul_le_of_le_one_left H.s_pos.le (by karith [H.pos_pow (s 270)]))⟩

theorem η_cost (y) : Price (p.dw*T.sVal) (k.η y) :=
  H.s_cost.price.of_abs_le ((H.η_abs y).trans (le_abs_self _))

theorem holη (y) : Hol k.η (disc p.azimuth y) := by
  have i : Hol (AxK.unit 0) (disc p.azimuth y) :=
    let m : MapsTo (fun x => ((0:K), x)) (disc p.azimuth y) (disc 0 (0, y)) :=
      fun _ h => high_prod_iff.mpr ⟨mem_disc_self, disc_anti H.az_nn h⟩
    let g := (AxK.hol_unit 0 y).comp ((Hol.const 0).pair .id) m
    g
  rw [H.bump]
  exact (H.hol _ (Shoal.unit_mem 0 y)).comp i (fun _ => Shoal.highY H.az_nn)

theorem η_near {x y} (g : High p.w (x-y)) : High p.w (k.η x-k.η y) :=
  ((H.holη y).high_sub_disc (fun _ _ => H.η_cost _) (g.mono H.az_w)
    mem_disc_self g).mono (by karith [H.s_az])

theorem drawη (y) : DrawsAt k.η r.η y := by
  have i : DrawsAt (AxK.unit 0) (Ax.unit 0) y := by
    have a := DrawsAt.id (a:=y)
    have b := DrawsAt.const (a:=y) (show Reads (0:K) 0 from .zero)
    exact DrawsAt.pi (TS.three (a.cos.mul b.cos) (a.cos.mul b.sin) a.sin)
  have h : DrawsAt p.height (p.atWorld Morn.heightR) (AxK.unit 0 y) :=
    ⟨_, ⟨_, height_disc H.az_nn (Shoal.unit_mem ..)⟩, H.model, H.tame⟩
  have e : (fun [UIdx] => r.η) = fun [UIdx] => p.atWorld Tack.boost := funext fun _ => H.rawBump
  rw [H.bump, e]
  let d := h.comp (f:=AxK.unit 0) i
  exact d

end Helm.Kit

omit [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables] [Gear] in
theorem abs_le_size {n : ℕ} (x : KV n) (i : Fin n) : |x i| ≤ Cart.size x :=
  let r := Reads.rep x
  (r i).abs.le r.size (.of_forall fun [_] => norm_le_pi_norm (rep x) i)

set_option linter.unusedSectionVars false

namespace Port.Board

variable {q : Seat K} {k : Helm K} {r : Hy (Helm ℝ)} (h : p.Board q) (H : Kit p k r)
include h

section
omit [Gear]
variable (hp : p.Sound)
include hp

theorem cost [GenericTheory] : Price p.w q.2 :=
  Cart.price_size.mp (((hp.gap_cost.price.add hp.gap_cost.price).of_le
    (Cart.size_nonneg _) (by simpa only [← two_mul] using h.size)))

theorem small (i) : |q.2 i| ≤ 2e-6*p.s :=
  ((abs_le_size q.2 i).trans h.size).trans (by karith [hp.gap_small])

theorem lat : |k.x q 2| ≤ 1.532 := by
  change |q.1.2.1 2+0+q.2 2| ≤ _
  rw [add_zero]
  exact (abs_add_le _ _).trans ((add_le_add h.deck.lat (h.small hp 2)).trans
    (by karith [hp.small]))
end

include H

theorem rad : |k.x q 1 - 3 - p.s*q.1.c| ≤ 0.00021*p.s := by
  change |q.1.2.1 1+k.scale*q.1.c+q.2 1 -3 - _| ≤ _
  rw [H.scale, show _ - 3 - p.s*q.1.c = q.1.2.1 1-3 + q.2 1 from by karith]
  exact (abs_add_le _ _).trans ((add_le_add h.deck.rad (h.small H.toSound 1)).trans
    (by karith [H.s_pos]))

theorem window :
    3 + 0.06*p.s ≤ k.x q 1 ∧ k.x q 1 ≤ 3 + 1.01*p.s :=
  let g := abs_le.mp (h.rad H)
  ⟨by karith [mul_le_mul_of_nonneg_left h.deck.angle H.s_pos.le, H.s_pos, g.1],
   by karith [mul_le_mul_of_nonneg_left h.deck.band.2 H.s_pos.le, H.s_pos, g.2]⟩

theorem shallow : ry (k.entry q) ∈ p.shallow :=
  ⟨(h.lat H.toSound).trans (by karith),
   (le_div_iff₀ H.s_pos).mpr (by change _ ≤ k.x q 1 -3; karith [(h.window H).1, H.s_pos]),
   (div_le_iff₀ H.s_pos).mpr (by change k.x q 1-3 ≤ _; karith [(h.window H).2, H.s_pos])⟩

theorem mixed_r :
    (k.mixed q).2.1 1 ∈ Icc 2 4 := by
  change k.x q 1 - k.η (k.x q 2) ∈ _
  obtain ⟨l, r⟩ := h.window H
  have e := abs_le.mp (H.η_abs (k.x q 2))
  exact ⟨by karith [l, H.small, e.2], by karith [r, H.small, e.1]⟩

end Port.Board

namespace Helm

/-- Interior of a Chest. -/
structure Cabin (z : TS K) : Prop where
  west : z.2.2 0 = -1
  pr : |z.2.2 1| ≤ 0.001
  py : |z.2.2 2| ≤ 60
  lat : |z.2.1 2| ≤ 1.532
  r : z.2.1 1 ∈ Icc 2 4

section
omit [Request] [Design] [Block] [Bell] [Morn] [AlmanacTables] [Gear]
variable {z : TS K}

theorem Chest.crown (h : Chest z) : z.Crown := by
  have l : |z.2.1 2| < K.pi/2 := by karith [h.lat, TS.pi_bounds.1]
  have c : 0.01 ≤ K.cos (z.2.1 2) := by karith [(TS.lat_cos l).2, h.lat, TS.pi_bounds.1]
  exact TS.crown_of_cos l (by karith [h.west.1]) (by kgrow [h.west.1, h.west.2]) (by kgrow [c])
    (by kgrow [h.py])

theorem Chest.well (h : Chest z) : z.Well :=
  ⟨h.crown, by kgrow [h.rad], by kgrow [h.pr]⟩

theorem Chest.hush (h : Chest z) : Chest (quiet z) :=
  ⟨h.west, h.py, h.pr, h.lat, h.rad⟩

theorem Cabin.hush (h : Cabin z) : Cabin (quiet z) :=
  ⟨h.west, h.pr, h.py, h.lat, h.r⟩

open Future in
theorem Cabin.near (h : Cabin z) {y} (g : y ∈ disc 0 z) : Chest y :=
  have k := (mem_disc.mp g).snd
  have l : |z.2.1 1| ≤ 4 := abs_le.mpr ⟨by karith [h.r.1], h.r.2⟩
  have w := nudge (k.snd.apply 0)
  ⟨⟨by karith [w.2, h.west], by karith [w.1, h.west]⟩,
    (nudge_abs (k.snd.apply 2) h.py).trans (by karith),
    (nudge_abs (k.snd.apply 1) h.pr).trans (by karith),
    (nudge_abs (k.fst.apply 2) h.lat).trans (by karith),
    (nudge_abs (k.fst.apply 1) l).trans (by karith)⟩

theorem Cabin.chest (h : Cabin z) : Chest z := h.near mem_disc_self
end
end Helm

namespace Port

section
omit [Morn] [Bell] [Gear] [AlmanacTables]
variable {q : Seat K} {k : Helm K} (h : p.Board q)
include h

theorem Board.out_crown : (k.out q).Crown :=
  let l := h.deck.belt.crown.crown_rotor (k.beta q.1 (k.time q))
    (k.gamma q.1 (k.time q) - k.b*q.1.1)
  ⟨l.lat, l.west, l.unit, l.c_low⟩

theorem Board.out_c : (k.out q).c = q.1.c :=
  (h.deck.belt.crown.c_rotor (k.beta q.1 (k.time q))
    (k.gamma q.1 (k.time q)-k.b*q.1.1)).trans h.deck.west_c

theorem Board.out_I : (k.out q).I = q.1.west.I :=
  h.deck.belt.crown.I_rotor (k.beta q.1 (k.time q)) (k.gamma q.1 (k.time q)-k.b*q.1.1)

theorem Board.out_belt : (k.out q).Belt :=
  ⟨h.out_crown.lat, h.deck.belt.west_lo, h.deck.belt.west_hi,
    by rw [h.out_c]; karith [h.deck.angle]⟩
end

namespace Board
variable {q : Seat K} {k : Helm K} {r : Hy (Helm ℝ)}
  (h : p.Board q)
include h

theorem outside (hp : p.Sound) : Cabin (k.out q) :=
  ⟨h.deck.west, h.deck.west_small hp, h.out_belt.py, h.out_belt.y.trans (by karith), h.deck.r hp⟩

theorem mixed (H : Kit p k r) : Cabin (k.mixed q) :=
  ⟨h.deck.west, h.deck.west_small H.toSound, (h.out_belt (k:=k)).py,
   h.lat H.toSound, h.mixed_r H⟩

theorem time_cost (H : Kit p k r) : Price p.w (k.time q - q.1.1/k.a) := by
  change Price _ (q.1.1/k.a + (k.shift _).1 - _)
  rw [add_sub_cancel_left]
  exact (H.costShift _ (h.shallow H)).fst

end Board
end Port

/-! ## Width of blended primitives and the transplant -/

namespace Helm
open Port

section
omit [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables]
variable {c : K}

theorem hol_mask (c) : Hol mask (disc 0 c) := by
  intro g a m
  apply hol_smoothTransition (7 - 50*c) ((Arc.const 7).sub ((Arc.const 50).mul a))
  intro t h
  have d := mem_disc.mp (m h)
  change High 0 (7-50*g t - (7-50*c))
  rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub (g t)]
  kgrow [d]

omit [Gear] in
theorem draw_mask (c) : DrawsAt mask maskR c :=
  ((DrawsAt.const (.ofNat 7)).sub ((DrawsAt.const (.ofNat 50)).mul .id)).ramp

omit [Gear]
theorem price_mask (c) : Price 0 (mask c) := Price.smoothTransition _
theorem mask_low (h : c ≤ 0.12) : mask c = 1 :=
  K.smoothTransition.one_of_one_le (by karith [h])
theorem mask_high (h : 0.14 ≤ c) : mask c = 0 :=
  K.smoothTransition.zero_of_nonpos (by karith [h])

variable (k : Helm K) {q : K × K} {z : TS K}
theorem f_low (h : q.2 ≤ 0.12) : k.f q = k.f₀ (0, q.2) := by
  rw [f, mask_low h, one_mul, add_sub_cancel]
theorem f_high (h : 0.14 ≤ q.2) : k.f q = k.f₀ q := by
  rw [f, mask_high h, zero_mul, add_zero]
theorem A_low (h : z.c ≤ 0.12) : k.A z = k.A₀ (quiet z) := by
  rw [A, mask_low h, one_mul, add_sub_cancel]
theorem A_high (h : 0.14 ≤ z.c) : k.A z = k.A₀ z := by
  rw [A, mask_high h, zero_mul, add_zero]

theorem yaw_high (h : 0.15 ≤ q.2) : k.yaw q = Wind.turn k.f₀ q :=
  congrArg Neg.neg (difZ_congr (mem_nhdsZ.mpr ⟨0, fun _ g => k.f_high
    (by karith [h, (Harbor.Future.nudge (mem_disc.mp g).snd).1])⟩) _)
end

namespace Kit

variable {k : Helm K} {r : Hy (Helm ℝ)} (H : Kit p k r)
variable {q : K × K} {z : TS K} {c : K}
include H

theorem wide_swell : WideZ (p.swell z) :=
  ⟨p.w, fun _ m _ g => (Mist.disc H.toScale g).trans m⟩

theorem hol_A (hz : Chest z) : Hol k.A (p.swell z) := by
  intro y a m
  have g := Mist.crown (m zero_mem_delta) H.toScale hz.crown
  have i := Spray.swell a m
  have ja := H.holA z hz a m
  have jb := H.holA _ hz.hush (arc_quiet a) (fun _ ht =>
    Mist.disc H.toScale (Mist.hushed (m ht)))
  exact ja.add ((hol_mask z.c (i.c H.toScale g) (fun _ ht =>
    (Mist.c (m ht) H.toScale hz.crown).mono H.w_nn)).mul (jb.sub ja))

theorem hol_grad (hz : Chest z) : Hol (gradTS k.A) (p.swell z) := by
  intro y a m
  have d (v) := ((H.hol_A hz).hol_difZ_const H.wide_swell v) a m
  exact Arc.pair (d _) (Arc.pair (fun _ => d _) (fun _ => d _))

theorem hol_f (hc : c ∈ Icc 0.07 2) (t) :
    Hol k.f (disc p.wait t ×ˢ disc (p.fee c) c) := by
  intro y a m
  have j := H.holF _ _ hc a m
  have i := H.holF 0 _ hc ((Arc.const 0).pair a.snd)
    (fun _ ht => ⟨mem_disc_self, (m ht).2⟩)
  exact j.add ((hol_mask c a.snd (fun _ ht =>
    disc_anti (H.w_nn.trans H.w_fee) (m ht).2)).mul (i.sub j))

theorem hol_yaw (hc : c ∈ Icc 0.07 2) (t) :
    Hol k.yaw (disc p.wait t ×ˢ disc (p.fee c) c) :=
  ((H.hol_f hc t).hol_difZ_const (.prod (.disc ..) (.disc ..)) _).neg

theorem draw_f (hq : |q.2| ≤ 2) : DrawsAt k.f r.fR q := by
  have g := DrawsAt.id (a:=q)
  have d := H.drawF q hq
  have e := DrawsAt.comp (a:=q) (f:=fun y => (0, y.2)) (H.drawF _ hq)
    ((DrawsAt.const .zero).pair g.snd)
  have m := (draw_mask q.2).comp g.snd
  exact d.add (m.mul (e.sub d))

theorem draw_yaw (hq : |q.2| ≤ 2) : DrawsAt k.yaw r.yawR q :=
  ((H.draw_f hq).difZ (.pair .zero .one)).neg

omit H [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables] [Gear] in
theorem elbow (hc : c ∈ Icc 0.07 1) : c ∈ Icc 0.07 2 :=
  ⟨hc.1, hc.2.trans (by karith)⟩

theorem routes (hc : c ∈ Icc 0.07 1) :
    Wind.Route (p.fee c) k.f c ∧ Wind.Route (p.fee c) k.yaw c := by
  have near {x} (g : x ∈ disc (p.fee c) c) : |x| ≤ 2 :=
    let t := Harbor.Future.nudge (disc_anti (H.w_nn.trans H.w_fee) g)
    abs_le.mpr ⟨by karith [t.1, hc.1], by karith [t.2, hc.2]⟩
  have d (t : K) : disc (p.fee c) (t, c) ⊆ disc p.wait t ×ˢ disc (p.fee c) c :=
    fun _ h => ⟨(mem_disc.mp h).fst.mono (H.wait_w.trans H.w_fee), (mem_disc.mp h).snd⟩
  exact ⟨⟨⟨_, fun _ h _ => (H.draw_f (near h.2)).reads⟩,
    fun t => (H.hol_f (elbow hc) t).mono (d t)⟩,
    ⟨⟨_, fun _ h _ => (H.draw_yaw (near h.2)).reads⟩,
     fun t => (H.hol_yaw (elbow hc) t).mono (d t)⟩⟩

/-- Through the cap a scalar frequency as a bare function of inclination
can require double width. Along the actual phase variables no extra loss. -/
theorem arc_rate {z : K → TS K}
    (hz : p.Spray z) (d : ∀ t ∈ delta, p.Deck (z t)) :
    Arc (fun t => k.f ((z t).1, (z t).c)) ∧ Arc (fun t => k.yaw ((z t).1, (z t).c)) := by
  have a := d _ zero_mem_delta
  by_cases cut : p.dw = 1 ∧ 0.2 ≤ (z 0).c
  · let y (t) := (z t).west.foot
    have e {t} (h : t ∈ delta) : (y t).c = (z t).c := (d _ h).west_c
    have i : p.Spray y := (hz.west H.toScale (a.well H.toSound)).foot
    obtain ⟨f, g⟩ := H.cap (y 0) cut.1 (a.box H.toSound).foot rfl a.west
      (by rw [e zero_mem_delta]; exact cut.2)
    have l (t) (h : t ∈ delta) : 0.15 ≤ (z t).c := by
      karith [(Harbor.Future.nudge (((hz.mist h).c H.toScale a.crown).mono H.w_nn)).1, cut.2]
    constructor
    · exact (f i.arc (fun _ => i.mist)).congr (fun t h => by
        dsimp only
        rw [e h, k.f_high (le_trans (by karith) (l t h))]; rfl)
    · exact (g i.arc (fun _ => i.mist)).congr (fun t h => by
        dsimp only
        rw [e h, k.yaw_high (l t h)]; rfl)
  have l : p.fee (z 0).c = p.w := by
    rcases H.dw with e|e
    · rw [Port.fee, ite_eq_left (le_trans (le_of_not_ge fun g => cut ⟨e, g⟩) (by karith))]
    rw [Port.fee, w, e, zero_mul, mul_zero, ite_self]
  have m : MapsTo (fun t => ((z t).1, (z t).c)) delta
      (disc p.wait (z 0).1 ×ˢ disc (p.fee (z 0).c) (z 0).c) := by
    rw [l]
    exact fun _ h => ⟨(hz.mist h).t, (hz.mist h).c H.toScale a.crown⟩
  have i := hz.arc.fst.pair (hz.c H.toScale a.crown)
  exact ⟨H.hol_f (elbow a.band) _ i m, H.hol_yaw (elbow a.band) _ i m⟩

theorem arc_rate_clock {z : K → TS K}
    (hz : p.Spray z) (d : ∀ t ∈ delta, p.Deck (z t)) {v} (a : Arc v)
    (m : ∀ t ∈ delta, High p.wait (v t - v 0)) :
    Arc (fun t => k.f (v t, (z t).c)) ∧ Arc (fun t => k.yaw (v t, (z t).c)) :=
  let y (t) := (v t, (z t).2)
  H.arc_rate (z:=y) (hz.clock a m) (fun t ht =>
    let h := d t ht
    ⟨h.mass, h.angle, h.lat, h.rad, h.pr⟩)

theorem arc_div {v : K → K} (a : Arc v) : Arc (fun t => v t/k.a) :=
  a.div (.const _) (fun _ _ => H.feeA.price) H.feeA.low

theorem high_div {x y : K} {w : ℝ} (g : High w (x-y)) : High w (x/k.a-y/k.a) := by
  rw [← sub_div]
  exact (g.div H.feeA.low).mono (by karith)
theorem high_drift {x y : K} (g : High p.wait (x-y)) :
    High p.azimuth (k.b*x-k.b*y) := by
  rw [← mul_sub]
  exact (H.feeB.mul_high g).mono H.wait_b

theorem feed {z : K → TS K}
    (hz : p.Spray z) (d : ∀ t ∈ delta, p.Deck (z t)) :
    Arc (fun t => k.freq ((z t).1, (z t).c)) :=
  (H.arc_div (H.arc_rate_clock hz d (H.arc_div hz.arc.fst)
    (fun _ ht => H.high_div (hz.mist ht).t)).1).sub
    ((Arc.const _).mul (hz.c H.toScale (d _ zero_mem_delta).crown))

theorem hol_pass (g : q ∈ p.shallow) :
    Hol k.pass {x | ry x ∈ disc p.w q} := by
  intro y a m
  have s := H.holShift _ g ((a.apply 2).pair (a.apply 3)) m
  have l := H.holη q.2 (a.apply 3) (fun _ ht =>
    (mem_disc.mp (m ht)).snd.mono H.az_w)
  intro i
  fin_cases i
  · exact (H.arc_div (a.apply 0)).add s.fst
  · exact ((a.apply 1).sub ((Arc.const _).mul (a.apply 0))).add s.snd
  · exact (a.apply 2).sub l
  · exact a.apply 3

theorem hol_Jac (g : q ∈ p.shallow) :
    Hol (Cal.Jac k.pass) {x | ry x ∈ disc p.w q} := by
  have w : WideZ {x | ry x ∈ disc p.w q} :=
    ⟨p.w, fun x h y k =>
      let k := mem_disc.mp k
      show High _ (ry y - q) by
        rw [← sub_add_sub_cancel _ (ry x)]
        exact ((k.apply 2).pair (k.apply 3)).add h⟩
  intro y a m i j
  exact ((H.hol_pass g).apply i).hol_difZ_const w (Pi.single j 1) a m

end Kit

namespace Stock
variable [GenericTheory] [IntegrationTheory]
  {k : Helm K} {r : Hy (Helm ℝ)} (H : Stock p k r)
  {q : Seat K}
include H

theorem gamma_cost (g : p.Board q) : Price p.w (k.gamma q.1 (k.time q)) :=
  Wind.span_price ((H.routes g.deck.band).2.track mem_disc_self) (g.time_cost H.toKit)
    (fun t => H.costYaw t _ g.deck.band)

theorem beta_cost (g : p.Board q) : Price p.w (k.beta q.1 (k.time q)) :=
  (Wind.span_price ((H.routes g.deck.band).1.track mem_disc_self) (g.time_cost H.toKit)
    (fun t => H.costF t _ g.deck.band)).add
    ((g.deck.crown.c_exact.price.mul (H.gamma_cost g)).mono (by karith))

end Stock
end Helm

namespace Port
variable [GenericTheory]

/-- A test path of trial seats. -/
structure Run (p : Port) (q : K → Seat K) : Prop where
  board (t) : t ∈ delta → p.Board (q t)
  spray : p.Spray (fun t => (q t).1)
  offset : Arc (fun t => (q t).2)

namespace Run
variable {k : Helm K} {r : Hy (Helm ℝ)} {q : K → Seat K} (h : p.Run q)
include h

theorem head : p.Board (q 0) := h.board 0 zero_mem_delta
theorem deck (t) (g : t ∈ delta) : p.Deck (q t).1 := (h.board _ g).deck

section
variable (H : Kit p k r)
include H

theorem incl : Arc (fun t => (q t).1.c) := h.spray.c H.toScale h.head.deck.crown
theorem x : Arc (fun t => k.x (q t)) :=
  (h.spray.arc.snd.fst.add (TS.three (.const _) ((Arc.const _).mul (h.incl H)) (.const _))).add h.offset

theorem entry : Arc (fun t => k.entry (q t)) := by
  intro i
  fin_cases i
  · exact h.spray.arc.fst
  · exact (h.x H).apply 0
  · exact (h.x H).apply 1
  · exact (h.x H).apply 2

theorem x_mist {t} (g : t ∈ delta) : p.Mist
    ((q t).1.1, k.x (q t), (0 : KV 3)) ((q 0).1.1, k.x (q 0), 0) := by
  have m := h.spray.mist g
  have c := Mist.c m H.toScale h.head.deck.crown
  have l : High p.w (k.scale*(q t).1.c-k.scale*(q 0).1.c) := by
    rw [← mul_sub, H.scale]
    exact (H.s_cost.price.mul_high c).mono (by karith [H.az_nn, H.s_az])
  have d := h.offset.high_sub (fun i hi => (h.board i hi).cost H.toSound) g zero_mem_delta
  have b : High p.w (k.offset (q t).1 - k.offset (q 0).1) :=
    radial_move l
  unfold Mist Helm.x
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, add_sub_add_comm, add_sub_add_comm, add_assoc]
  exact ⟨m.t, m.lon.add ((b.add d).apply 0 |>.mono H.az_w), m.r.add ((b.add d).apply 1),
    m.lat.add ((b.add d).apply 2), mem_disc_self⟩

theorem range {t} (g : t ∈ delta) :
    ry (k.entry (q t)) ∈ disc p.w (ry (k.entry (q 0))) :=
  let m := h.x_mist H g
  m.r.pair m.lat

theorem dest : Arc (fun t => k.dest (q t)) :=
  H.hol_pass (h.head.shallow H) (h.entry H) (fun _ => h.range H)

theorem time : Arc (fun t => k.time (q t)) := (h.dest H).apply 0

theorem J : Arc (fun t => k.J (q t)) :=
  H.hol_Jac (h.head.shallow H) (h.entry H) (fun _ => h.range H)

theorem shift_near {t} (g : t ∈ delta) :
    High p.w (k.shift (ry (k.entry (q t)))-k.shift (ry (k.entry (q 0)))) :=
  let a := h.entry H
  have s := H.holShift _ (h.head.shallow H) ((a.apply 2).pair (a.apply 3)) (fun _ => h.range H)
  s.high_sub (fun t ht => H.costShift _ ((h.board t ht).shallow H)) g zero_mem_delta

theorem time_near (t) (g : t ∈ delta) :
    High p.wait (k.time (q t) - k.time (q 0)) := by
  change High _ ((q t).1.1/k.a + _ - ((q 0).1.1/k.a + _))
  rw [add_sub_add_comm]
  exact (H.high_div (h.spray.mist g).t).add ((h.shift_near H g).fst.mono H.wait_w)

variable [IntegrationTheory]

theorem sample {x} (hx : x ∈ Icc (0:K) 1) :
    Arc (fun t => k.f (Wind.sample (k.clocks (q t).1 (k.time (q t)), x))) ∧
    Arc (fun t => k.yaw (Wind.sample (k.clocks (q t).1 (k.time (q t)), x))) := by
  let y t := (q t).1.1 / k.a
  have a := H.arc_div h.spray.arc.fst
  let v t := y t + (k.time (q t)-y t)*x
  have m t (g : t ∈ delta) : High p.wait (v t - v 0) := by
    have b : High p.wait (y t - y 0) := H.high_div (h.spray.mist g).t
    unfold v
    rw [add_sub_add_comm, ← sub_mul, sub_sub_sub_comm]
    exact b.add ((((h.time_near H _ g).sub b).mul_price
      (Price.one.of_le hx.1 hx.2)).mono (by karith))
  exact H.arc_rate_clock h.spray h.deck (v:=v) (a.add (((h.time H).sub a).mul (.const x))) m

theorem angles :
    Arc (fun t => k.beta (q t).1 (k.time (q t))) ∧ Arc (fun t => k.gamma (q t).1 (k.time (q t))) :=
  have i : Arc (fun t => k.clocks (q t).1 (k.time (q t))) := (H.arc_div h.spray.arc.fst).pair ((h.time H).pair (h.incl H))
  have g := Wind.arc_span (f:=k.yaw) i (fun t ht =>
    (H.routes (h.deck t ht).band).2.track mem_disc_self) (fun _ hx => (h.sample H hx).2)
  have f := Wind.arc_span (f:=k.f) i (fun t ht =>
    (H.routes (h.deck t ht).band).1.track mem_disc_self) (fun _ hx => (h.sample H hx).1)
  ⟨f.add ((h.incl H).mul g), g⟩

end

variable [IntegrationTheory]
variable (S : Stock p k r)
include S

theorem out : p.Spray (fun t => k.out (q t)) := by
  obtain ⟨b, c⟩ := h.angles S.toKit
  let l t := k.gamma (q t).1 (k.time (q t)) - k.b*(q t).1.1
  have a : Arc l := c.sub ((Arc.const _).mul h.spray.arc.fst)
  have m t (g : t ∈ delta) : High p.azimuth (l t-l 0) := by
    unfold l
    rw [sub_sub_sub_comm]
    exact ((c.high_sub (fun _ d => S.gamma_cost (h.board _ d)) g zero_mem_delta).mono
      S.az_w).sub (S.high_drift (h.spray.mist g).t)
  let j := h.spray.west S.toScale (h.head.deck.well S.toSound)
  have i := j.rotor S.toScale h.head.deck.belt.crown b a
    (fun _ g => b.high_sub (fun _ d => S.beta_cost (h.board _ d)) g zero_mem_delta) m
  exact i.clock (h.time S.toKit) (h.time_near S.toKit)

theorem mixed : p.Spray (fun t => k.mixed (q t)) where
  arc := (h.time S.toKit).pair (Arc.pair (fun _ => (h.dest S.toKit).apply _)
    (h.out S).arc.snd.snd)
  mist {t} g := by
    have x := h.x_mist S.toKit g
    have b := S.high_drift (h.spray.mist g).t
    have l := S.η_near x.lat
    refine ⟨h.time_near S.toKit _ g, ?_, ?_, x.lat, ((h.out S).mist g).p⟩
    · change High _ (k.x (q t) 0 - _ + _ - (k.x (q 0) 0 - _ + _))
      rw [add_sub_add_comm, sub_sub_sub_comm]
      exact (x.lon.sub b).add ((h.shift_near S.toKit g).snd.mono S.az_w)
    · change High _ (k.x (q t) 1 - _ - (k.x (q 0) 1 - _))
      rw [sub_sub_sub_comm]
      exact x.r.sub l

theorem grad : Arc (fun t => k.g (q t)) :=
  S.hol_grad (h.head.mixed S.toKit).chest (h.mixed S).arc (fun _ => (h.mixed S).mist)

theorem kick : Arc (fun t => k.kick (q t)) :=
  ((((h.out S).arc.snd.fst).sub (h.mixed S).arc.snd.fst).sub (h.grad S).snd.snd).add h.offset

theorem cov : Arc (fun t => k.cov (q t)) := by
  have i := (h.out S).I S.toScale h.head.out_crown
  have a := (S.arc_rate_clock h.spray h.deck (h.time S.toKit) (h.time_near S.toKit)).1
  have f : Arc (fun t => k.f (k.time (q t), (k.out (q t)).c)) :=
    a.congr fun t g => by dsimp only; rw [(h.board t g).out_c]
  have b := (h.mixed S).arc.snd.snd.add (h.grad S).snd.fst
  intro j
  fin_cases j
  · exact (h.grad S).fst.sub (i.mul f)
  · exact b.apply 0
  · exact b.apply 1
  · exact b.apply 2

theorem pull : Arc (fun t => k.pull (q t)) := by
  intro i
  change Arc (fun t => ∑ j, k.J (q t) j i*k.cov (q t) j)
  exact Arc.sum (fun j _ => (h.J S.toKit j i).mul ((h.cov S).apply j))

theorem cast : Arc (fun t => k.cast (q t)) :=
  have i := h.spray.I S.toScale h.head.deck.crown
  have c := (h.spray.arc.snd.snd.apply 0).neg
  (((c.mul ((h.pull S).apply 0)).neg).sub (i.mul (S.feed h.spray h.deck))).pair
    ((h.x S.toKit).pair (c.smul (fun _ => (h.pull S).apply _)))

end Run
end Port
end Ext.Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
