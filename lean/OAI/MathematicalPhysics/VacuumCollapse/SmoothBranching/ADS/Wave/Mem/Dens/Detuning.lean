module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapTrap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Probe detuning

Reflecting proof, ADS hcell. It remains to check a possible tail in
the leading response: the response of the opposite species to the tap
could feed into the detuning. We estimate its transverse energy by the
diagonal gap. Cancellation makes the effect at both main species negligible;
extra width-ratio gains in the narrow/broad estimates take care of all
other species, including the satellite.

At the end, provide `Dens.Theory` by also invoking the sharp
marginal bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
namespace Hessian
open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

theorem cap_lifts {u : Orbital} (l : Lifts u) (t D) : Lifts (Piper.cap t D u) := by
  unfold Piper.cap
  have d : Lifts (fun x : Y => x 0/D) :=
    by simp only [div_eq_mul_inv]; exact (LiftsOn.id.apply 0).mul (.const _)
  refine ((((LiftsOn.const (1:K)).add (((LiftsOn.const t).mul d).pow 2)).inv ?_).smul l)
  intro x _
  positivity

theorem cap_test [IntegrationTheory] [KIPTheory] {u z : Orbital}
    (l : SoftZ u) (k : SoftZ z) (t D) :
    (kip2 z (Piper.cap t D u)).re ≲ₖ knorm2 z * knorm2 u := by
  have h : IntegrableZ (Piper.cap t D u) volumeZ := by
    obtain ⟨s, a, b, f⟩ := l.integrableZ.support
    exact ⟨(cap_lifts l.lifts t D).restrict _, s, a, b,
      fun x i n => f x i (fun e => n (by rw [Piper.cap, e, smul_zero]))⟩
  have m : knorm2 (Piper.cap t D u) ≤ knorm2 u := by
    refine h.knorm2_mono l.integrableZ fun x => ?_
    rw [Piper.cap, knorm_smulK]
    refine mul_le_of_le_one_left (knorm_nonneg _) ?_
    change |(1+_)⁻¹| ≤ _
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  refine (small_re _).trans ?_
  kgrow [KIPTheory.kip2_abs_le k.integrableZ h, m, knorm2_nonneg (Piper.cap t D u),
      KC.abs_nonneg (kip2 z (Piper.cap t D u))]

variable [Selection] [Limit] [Hart.Theory]

structure Test (p : Reel) (t : K) : Prop where
  stock : Stock p
  ok : p.TapOK t

def ply (p : Reel) t i := p.tapped t i 0
def size (p : Reel) t i := knorm2 (ply p t i)

def bill (p : Reel) t i :=
  (kip2 (ply p t i) (p.tapForce t i 0)).re

namespace Test
variable {p : Reel} {t : K} (s : Test p t)
  {i j : Species} {a b : Node}
include s

theorem tug : Tug p (p.tapped t) :=
  ⟨s.ok.wave, fun _ k => s.ok.solves.tangent _ k _, fun _ k => s.ok.centered _ k _⟩

theorem rms_eq (I : i ∈ active false) :
    rms (p.tapped t) i = size p t i := by
  rw [rms, show length (p.tapped t) i = fun _ => size p t i from
    funext fun φ => by rw [length, s.ok.const i I]; rfl, span_const, size,
    abs_of_nonneg (knorm2_nonneg _)]

theorem soft (I : i ∈ active false) : SoftZ (ply p t i) :=
  s.tug.soft ⟨i, 0⟩ I

theorem tangent (I : i ∈ active false) :
    kip2 (state p ⟨i, 0⟩) (ply p t i) = 0 :=
  s.tug.tangent _ I

variable [Loom] [Stages]

theorem test_eq (I : a.OK) :
    test p (p.tapped t) a (atN (p.tapped t) a) = bill p t a.i := by
  have o : kip2 (p.tapped t a.i a.φ) (p.U 0 a.i a.φ) = 0 :=
    ortho (s.tug.tangent a I)
  simp only [test, toll, tax, atN, s.ok.solves.station _ I, perp,
    Pairing.pinOp, Pi.zero_apply, zero_smul, sum_const_zero, ite_self, sub_zero,
    kip2_sub_right, kip2_smul_right, o]
  simp [bill, ply, s.ok.const _ I, Reel.tapForce, s.stock.state_flat]

theorem cost_eq :
    costForm p (p.tapped t) (p.tapped t) =
      ∑ i ∈ active false, mass p i * bill p t i := by
  rw [costForm, rink]
  exact sum_congr rfl fun i I => by simp only [fun φ => s.test_eq (a := ⟨i, φ⟩) I, circleZ_const]

omit [Loom] [Stages] in
theorem share (i) : p.share i ≐ₖ 1 := by
  rw [Reel.share, mul_div_assoc]
  change p.σ * p.part i ≐ₖ _
  kgrow [s.stock.sig_ok, s.stock.part_ok i]

variable [GenericTheory] [IntegrationTheory] [KIPTheory] [SobTheory]

theorem bill_small (I : i ∈ active false) : bill p t i ≲ₖ size p t i := by
  rw [bill, tapForce, kip2_real_right, KC.smul_re, size]
  let a : Node := ⟨i, 0⟩
  change _ * (kip2 _ (Piper.cap t _ (state p a))).re ≲ₖ _
  kgrow [cap_test (s.stock.soft a) (s.soft I) t (K.sqrt (p.freq i)), s.stock.kn a,
    s.share (.main (!i.side))]

variable [QuadTheory]

omit [SobTheory] in
theorem raw_size (I : i ∈ active false) :
    K.sqrt (mass p i) * depth i * size p t i ≲ₖ costRoot p (p.tapped t) := by
  rw [← s.rms_eq I]; exact s.stock.rms_bound s.tug I

theorem bound : costRoot p (p.tapped t) ≲ₖ slip⁻¹ := by
  have m : costRoot p (p.tapped t)^2 ≲ₖ costRoot p (p.tapped t) * slip⁻¹ := by
    rw [s.stock.cost_sq s.tug, s.cost_eq]
    refine KBound.sum fun i I => ?_
    kgrow [s.bill_small I, s.raw_size I, depth_save i, s.stock.mass_pos I, s.stock.mass_small I,
      slip_pos]
  kgrow [m]

theorem broad_size : size p t .broad ≲ₖ slip⁻¹ := by
  have m := s.raw_size (broad_active false)
  rw [show depth .broad = 1 by rfl] at m
  kgrow [m, s.stock.mass_b, s.bound, s.stock.mass_pos (broad_active false)]

theorem weighted (I : i ∈ active false) :
    mass p i * size p t i ≲ₖ (slip⁻¹)^2 := by
  kgrow [s.raw_size I, s.bound, depth_save i, slip_pos, s.stock.mass_pos I, s.stock.mass_small I]

theorem outer_size (o) :
    mass p (.outer o) * size p t (.outer o) ≲ₖ slipRoot := by
  kgrow [s.raw_size (outer_active o), s.bound, depth_save (.outer o),
      s.stock.mass_outer o, s.stock.mass_pos (outer_active o), rates]

end Test

/-- Interaction effect at j of changing i. Parameter `x`
points from i to j. -/
def tile (p : Reel) t i j x :=
  D p [] ⟨i, 0⟩ ⟨j, x⟩ (ply p t i)

def catchment (p : Reel) t i j :=
  mass p i * warm (tile p t i j)

/-- The condition for the effect to contribute. -/
abbrev PlaysOn (i j : Species) := i ∈ acrossFrom j

namespace Test
open scoped KArith

variable {p : Reel} {t : K} (s : Test p t)
  {i j : Species}
  [Loom] [Stages] [GenericTheory] [QuadTheory]

include s

theorem fee_eq (e : PlaysOn i j) (x) :
    E p [] ⟨j, x⟩ ⟨i, 0⟩ (ply p t i) (state p ⟨j, x⟩) =
    2 * tile p t i j x :=
  s.stock.charge (a := ⟨j, x⟩) (b := ⟨i, 0⟩) e [] (s.soft (mem_filter.mp e).1)

theorem fee_zero (e : PlaysOn i j) (x) :
    E p [] ⟨j, 0⟩ ⟨i, 0-x⟩ (p.tapped t i (0-x)) (state p ⟨j, 0⟩) =
    2 * tile p t i j x := by
  rw [← s.fee_eq e]
  simp only [E, T, θ, sub_sub_cancel, sub_zero, state, s.stock.state_flat, ply,
    s.ok.const i (mem_filter.mp e).1]

variable [KIPTheory]

theorem tile_lifts (e : PlaysOn i j) : Lifts (tile p t i j) := by
  have eq : tile p t i j = fun x => (1/2)*E p [] ⟨j, x⟩ ⟨i, 0⟩ (ply p t i) (state p ⟨j, x⟩) :=
    funext fun x => by rw [s.fee_eq e]; karith
  rw [eq]
  have I := (mem_filter.mp e).1
  have m := clear_wave s.tug.wave I (LiftsOn.const (A := K) 0)
  have a := s.stock.clear_state j LiftsOn.id
  have b := s.stock.clear_state i (LiftsOn.const (A := K) 0)
  exact (LiftsOn.const _).mul
    ((s.stock.T_lifts I .id (.const _) m b a a []).add
     (s.stock.T_lifts I .id (.const _) b m a a []))

variable [IntegrationTheory]

theorem tail_sum (j) :
    p.tail t j =
      -p.share (.main (!j.side)) *
        (2 * ∑ i ∈ acrossFrom j, catchment p t i j) := by
  let a : Node := ⟨j, 0⟩
  refine congrArg (_ * ·) (show (kip2 (state p a) (tax p (p.tapped t) a)).re = _ from ?_)
  rw [s.stock.tax_eq s.tug (s.stock.soft _), pull, mul_sum]
  refine sum_congr rfl fun i e => ?_
  rw [catchment, warm, mul_left_comm 2, ← integralZ_const_mul _ 2]
  refine congrArg (_ * ·) (integralZ_congr fun x _ => ?_)
  rw [mul_left_comm 2, ← s.fee_zero e]
  rfl

theorem warm_back (I : i ∈ active false) (e : PlaysOn j i) :
    warm (fun x => tile p t i j (0-x)) = warm (tile p t i j) := by
  obtain ⟨J, n⟩ := mem_filter.mp e
  have pe : PeriodicAngle (tile p t i j) :=
    (s.stock.D_rotor s.tug.wave []).right (a := ⟨i, 0⟩) I J
  have ph : PeriodicAngle heat := (PeriodicAngle.const _).sub PeriodicAngle.cos
  have l := s.tile_lifts (show PlaysOn i j from mem_filter.mpr ⟨I, n.symm⟩)
  rw [warm, warm, ← circleZ_neg (ph.mul pe) (heat_lifts.mul l)]
  simp only [heat_neg, zero_sub]

/-- Exact stationarity cancellation in the weighted mean over j. -/
theorem cancel (I : i ∈ active false) :
    ∑ j ∈ acrossFrom i, mass p j * catchment p t i j = 0 := by
  have m := s.stock.pull_zero (s.soft I) (s.tangent I)
  rw [pull] at m
  rw [← mul_zero (mass p i), ← m, mul_sum]
  refine sum_congr rfl fun j e => ?_
  rw [catchment, mul_left_comm, ← s.warm_back I e]; rfl

variable [SobTheory] [ForceTheory]

theorem coarse (e : PlaysOn i j) :
    catchment p t i j ≲ₖ mass p i * size p t i :=
  let I := (mem_filter.mp e).1
  KBound.mul .rfl (warm_bound (s.tile_lifts e)
    (fun x => s.stock.d_bound _ (by simp) (s.soft I) (s.tangent I)))

theorem gain (e : PlaysOn i j) :
    catchment p t i j ≲ₖ
      mass p i * ((width p i / width p j)^2 * size p t i) :=
  let I := (mem_filter.mp e).1
  KBound.mul .rfl (warm_bound (s.tile_lifts e)
    (fun x => s.stock.d_gain _ (by simp) (s.soft I) (s.tangent I)))

theorem outer_left {o} (e : PlaysOn (.outer o) j) :
    catchment p t (.outer o) j ≲ₖ slipRoot :=
  (s.coarse e).trans (s.outer_size _)

theorem outer_right {o} (e : PlaysOn i (.outer o)) :
    catchment p t i (.outer o) ≲ₖ slipRoot := by
  have I := (mem_filter.mp e).1
  have alt : (∃ u, i = .outer u) ∨ ∃ b, i = .main b := by
    rcases active_cases I with rfl|rfl|⟨_, u, rfl⟩
    · exact .inr ⟨false, rfl⟩
    · exact .inr ⟨true, rfl⟩
    · exact .inl ⟨_, rfl⟩
  rcases alt with ⟨u, rfl⟩|⟨b, rfl⟩
  · exact s.outer_left e
  · kgrow [s.gain e, s.weighted I, s.stock.wm b, s.stock.wo o, rates]

theorem main_right {b} (e : PlaysOn i (.main b)) :
    catchment p t i (.main b) ≲ₖ slipRoot := by
  obtain ⟨I, ne⟩ := mem_filter.mp e
  have m : Species.main b ∈ acrossFrom i := mem_filter.mpr ⟨main_active _ _, ne.symm⟩
  let f j := mass p j * catchment p t i j
  have g : f (.main b) + ∑ j ∈ (acrossFrom i).erase (.main b), f j = 0 :=
    (add_sum_erase _ f m).trans (s.cancel I)
  have r : f (.main b) ≲ₖ slipRoot := by
    rw [eq_neg_of_add_eq_zero_left g]
    refine KBound.neg (KBound.sum fun j hj => ?_)
    obtain ⟨n, e'⟩ := mem_erase.mp hj
    obtain ⟨J, ni⟩ := mem_filter.mp e'
    have ej : PlaysOn i j := mem_filter.mpr ⟨I, ni.symm⟩
    have eq : j.side = (Species.main b).side := by
      revert ni ne
      cases j.side <;> cases i.side <;> cases (Species.main b).side <;> simp
    have : ∃ o, j = .outer o := by
      rcases active_cases J with rfl|rfl|⟨_, o, rfl⟩
      · cases b <;> contradiction
      · cases b <;> contradiction
      · exact ⟨_, rfl⟩
    obtain ⟨o, rfl⟩ := this
    unfold f
    kgrow [s.outer_right ej, s.stock.mass_small J]
  unfold f at r
  kgrow [r, s.stock.mass_main b, mu_tiny]

omit [QuadTheory] [KIPTheory] [IntegrationTheory] in
theorem dip (j) (w : width p j ≲ₖ slip) (x) :
    let a := br 0
    tile p t .broad j x - (Point.rotB (x/2) (ply p t .broad) (state p a)).re
      ≲ₖ (slip*slipRoot) * qSize (x/2) (ply p t .broad) := by
  intro a
  have y : width p j ≤ width p .broad := by
    kgrow [w, slip_tiny, s.stock.wb, s.stock.w_pos .broad]
  let b := Node.mk j x
  have g := s.stock.dip_bound (a := a) (b := b) y (d := []) (by simp)
    (s.soft (broad_active false))
  have n : θ a b = x/2 := by
    change (-1)*(0-x)/2 = _
    karith
  rw [red_tangent (s.tangent (broad_active false)), widePoint, ite_eq_left rfl, Q, n] at g
  refine g.trans (KBound.mul ?_ KBound.rfl)
  change qDipFee (width p j / width p .broad) ≲ₖ _
  unfold qDipFee
  kgrow [w, slipRoot_pow, s.stock.wb]

omit [QuadTheory] [KIPTheory] [IntegrationTheory] in
theorem dip_pair (x) :
    tile p t .broad .sat x - tile p t .broad .narrow x ≲ₖ
      (slip*slipRoot) * qSize (x/2) (ply p t .broad) := by
  simpa only [sub_sub_sub_cancel_right] using
    (s.dip _ (by kgrow [s.stock.sat]) x).sub (s.dip _ s.stock.narrow.1 x)

variable [TrapTheory]

theorem satellite :
    catchment p t .broad .sat ≲ₖ slipRoot := by
  let w x := qSize (x/2) (ply p t .broad)
  have B := broad_active false
  have l : Lifts w :=
    (LiftsOn.id.div (.const 2) (by intros; norm_num)).post (lifts_qSize (s.soft B))
  have a : (∫ᶻ x, w x ^ 4 ∂circleZ) ≲ₖ size p t .broad ^ 4 := by
    simpa only [w, size, one_mul] using
      integralZ_qSize_four_half (σ := 1) (s.soft B) (by norm_num)
  have r : span w ≲ₖ slip⁻¹ := by
    kgrow [a, s.broad_size, span_four l, show 0 ≤ span w ^ 4 from pow_nonneg (span_nonneg _) _]
  have n : PlaysOn .broad .narrow := mem_filter.mpr ⟨B, by decide⟩
  have y : PlaysOn .broad .sat := mem_filter.mpr ⟨B, by decide⟩
  rw [← sub_add_cancel (catchment p t .broad .sat) (catchment p t .broad .narrow)]
  refine KBound.add ?_ (s.main_right (b := false) n)
  rw [catchment, catchment, ← mul_sub, ← warm_sub]
  refine (KBound.mul KBound.rfl (warm_span ((s.tile_lifts y).sub (s.tile_lifts n)) l s.dip_pair)).trans ?_
  kgrow [r, s.stock.mass_b]

theorem saving (e : PlaysOn i j) : catchment p t i j ≲ₖ slipRoot := by
  cases j with
  | narrow => exact s.main_right (b := false) e
  | broad => exact s.main_right (b := true) e
  | outer => exact s.outer_right e
  | sat =>
    obtain ⟨I, n⟩ := mem_filter.mp e
    rcases active_cases I with rfl|rfl|⟨_, o, rfl⟩
    · contradiction
    · exact s.satellite
    · exact s.outer_left e

theorem tail (j) : p.tail t j ≺ₖ 1 := by
  rw [s.tail_sum]
  have : ∑ i ∈ acrossFrom j, catchment p t i j ≲ₖ slipRoot :=
    KBound.sum (fun _ e => s.saving e)
  kgrow [this, s.share (.main (!j.side)), slipRoot_tiny]

end Test
end Hessian
end

section
namespace Good
open ZoomCalc Ultra Hart Reel Pack Tone WGeo Angle

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory] [Loom] [Book]
  [Through] [Prime] [Deck] [Stages]
  [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [QuadTheory] [ForceTheory] [TrapTheory]
  {p : Reel} {α : K}

theorem notes (h : Good p) {r} (g : Fits (p.front α) r) :
    p.reed.notes (p.front α) r ((p.front α).hammer r) := by
  have m := h.probe g
  by_cases e : ∃ c t, r = .tap c t
  swap
  · exact m.notes fun _ _ f => e ⟨_, _, f⟩
  obtain ⟨c, t, rfl⟩ := e
  obtain ⟨a, b⟩ := m.tap rfl
  constructor
  · intro d k
    obtain ⟨i, n, rfl⟩ := ((h.here α).active d).mp k
    dsimp
    have z : Hessian.Test p t := ⟨h, Stages.tap h (Tap.value g.1)⟩
    kgrow [b i n, h.k_large, z.tail i]
  · intro d _ k
    simp [a]

end Good
end

/-! ## Collecting the density results -/

open ZoomCalc Ultra Hart Reel Pack Tone WGeo Angle

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory] [Loom] [Book]
  [Through] [Prime] [Deck] [Stages]
  [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [QuadTheory] [ForceTheory] [TrapTheory]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [FourierTheory]
  [RibbonTheory] [KCartDiff] [KmanTheory]
  [Point.Spectral] [Point.Kernel] [CLogTheory] [Cusp] [Cyl]

@[instance_reducible]
def provide : Theory where
  broad ell ts := place ell (mount ell ts)
  seed ell ts := place (ts*ell) (baseSeed ell ts)
  broad_good h := Good.broad_ground h
  seed_good h := Good.seed_ground h
  paint h α := Good.paint_ok h α
  spill h a α j := ⟨Good.spillSource h a α j, Good.spillWidth h a α j⟩
  notes h _ _ a b := Good.notes h ⟨a, b⟩
  readings h f := Good.readings h f (Marginal.sharp h (Marginal.stable_anchor h) f)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Dens.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
