module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.HeatAndShearStrokes
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Sort
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wheel
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Moving.EstimatesRequired


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set

namespace VorticityPreparation.LocalizedVorticity.SlotMove
open Terminal
open scoped FastVector FastNormed StrokePay PocketPay CutPay

/-! ## Compile the layout

We want rigid motions even in balls of radius `reach` cells,
larger than the output port. At unit pitch the `Sort` lemma
produces the program; scaling back, rotations apply to offsets
from the centers, not the absolute positions.
-/
section Geometry

variable {p : Cell} [PocketCash p] {ι : Type} {H : ℝ}

abbrev reach (p : Cell) := p.N ^ (0.6 : ℝ)
abbrev radius (p : Cell) (H : ℝ) := 2 ^ 12 * reach p / H
abbrev margin (p : Cell) := p.N ^ (0.03 : ℝ)

/-- Perturb offsets (for lane-specific displacements), then normalize. -/
theorem perturbed (hH : 100 * p.N ≤ H)
    {u : ι → R3} (hu : LaneBox p H u)
    {z : ι → R3} (hz : ∀ i, ‖z i‖ ≤ 1) :
    Layout (radius p H) (margin p) (fun i => H⁻¹ • (u i + z i)) := by
  have n : 1 ≤ p.N := by pay
  have hp : 0 < H := by pay [n, hH]
  constructor
  · intro i j
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp]
    rw [PiLp.add_apply]
    exact (abs_add_le ..).trans ((add_le_add (hu.edge i j)
      ((PiLp.norm_apply_le _ _).trans (hz i))).trans (by lintrop [n, hH]))
  · intro i j ne
    have h := dist_triangle4 (u i) (u i + z i) (u j + z j) (u j)
    rw [dist_self_add_left, dist_comm (u i) (u i + _), dist_self_add_left] at h
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
    pay [hp, h, hu.apart i j ne, hz i, hz j]

theorem normalized [Fintype ι]
    (few : (Fintype.card ι : ℝ) ≤ p.N ^ (0.01 : ℝ))
    (width : H ∈ Icc (100 * p.N) (p.N ^ 3))
    {u v : ι → R3} (hu : LaneBox p H u) (hv : LaneBox p H v)
    {s : ι → Look} (small : ∀ i, ‖(s i).offset‖ ≤ 1) :
    ∃ f, Program (p.N ^ 4) 26 f ∧
    ∀ i ξ, ‖ξ‖ ≤ reach p →
      f (H⁻¹ • (u i + ξ)) = H⁻¹ • (v i + ((s i).offset + cycle (s i).turn ξ)) := by
  have U := perturbed width.1 hu (z := fun _ => 0) (by simp)
  simp only [add_zero] at U
  have V := perturbed width.1 hv small
  have hp : 0 < H := by pay [width.1]
  refine Exists.imp ?_ (route_turn (Q := p.N ^ 4) ?_ ?_ U V (fun i => (s i).turn))
  · rintro f ⟨pg, move⟩
    refine ⟨pg, fun i ξ hx => ?_⟩
    rw [smul_add, move, map_smul, ← smul_add, add_assoc]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    pay [hp, hx]
  · constructor
    case rad => rw [← sub_mul]; norm_num; pay [width.1, width.2]
    all_goals pay [width.1]
  · pay [few, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

structure Sends (p : Cell) (d d' : ι → R3) (z : ι → Look) (f : R3 → R3) : Prop where
  small (i) : ‖(z i).offset‖ ≤ 1
  move (i ξ) : ‖ξ‖ ≤ reach p →
    f (d i + p.h • ξ) = d' i + p.h • ((z i).offset + cycle (z i).turn ξ)

structure Desk (p : Cell) (R G : ℝ) : Prop where
  facts : 1 ≤ R ∧ p.N ^ 10 ≤ G ∧ G ≤ p.E ^ (1e-8 : ℝ)
  pivot : Tiny.Pivot (16 * R) G G

abbrev stride (p : Cell) (G : ℝ) := p.h * G ^ 3

variable {R G : ℝ}

/-- Compile a unit-pitch program, at pitch H cells. Exact on every grid
translate, subject to having room to execute inside the workspace. -/
theorem compile (l : Desk p R G) (width : 1 ≤ H ∧ H ≤ p.N ^ 3)
    {n g} (pg : Program (p.N ^ 4) n g) :
    ∃ f, Tiny p.h (H * p.h) (128 * R) G (6 * n) f 0 ∧
      (∀ x, ‖f x - x‖ ≤ n * stride p G) ∧
      ∀ c : R3, (∀ i, ∃ k : ℤ, c i = H * p.h * k) →
      ∀ x, ‖c + (H * p.h) • x‖ + n * stride p G ≤ 16 * R / 2 →
        f (c + (H * p.h) • x) = c + (H * p.h) • g x := by
  have pos : 0 ≤ stride p G := by pay [l.facts]
  induction pg with
  | @atom j i ne a ha =>
    -- Half amplitude, in cell units.
    let b := fun x => H / 2 * a x
    have hb : TinyProfile G b := by
      refine ⟨fun x => congrArg (H / 2 * ·) (ha.per x), fun k x =>
        (((ha.jet k x).shrink ?_).const_smul (H / 2)).weaken ?_⟩
      all_goals pay [l.facts, width]
    obtain ⟨O, det, u, v⟩ := Moving.align ne
    obtain ⟨f, tiny, act⟩ := l.pivot.double (h := p.h) (p := H * p.h) (R := 128 * R) hb
      (fun t => by pay [l.facts, hb.norm_le t]) (by pay [l.facts]) O det
    simp only [u, v] at act
    simp only [Nat.cast_one, one_mul]
    refine ⟨f, tiny, fun x => (act x).2.1.trans ?_, fun c grid x hx => ?_⟩
    · pay [l.facts, hb.norm_le (x i / (H * p.h))]
    rw [(act _).2.2 ((le_add_of_nonneg_right pos).trans hx)]
    obtain ⟨k, hk⟩ := grid i
    unfold b
    rw [PiLp.add_apply, PiLp.smul_apply, hk, smul_eq_mul, add_comm (_ * (k : ℝ)), ← mul_add,
      mul_div_cancel_left₀ _ (ne_of_gt (by pay [width]))]
    have eq : a (x i + k) = a (x i) := by simpa using ha.per.int_mul k (x i)
    rw [eq, shear, smul_add, smul_smul, ← add_assoc]
    exact congrArg (fun t : ℝ => _ + t • unitVec j) (by ring)
  | @comp m n g h _ _ ih jh =>
    obtain ⟨u, ut, ud, ue⟩ := ih
    obtain ⟨v, vt, vd, ve⟩ := jh
    rw [mul_add, Nat.cast_add, add_mul]
    have t := ut.comp vt
    rw [add_zero] at t
    refine ⟨_, t, ?_, ?_⟩
    · intro x
      exact (norm_sub_le_norm_sub_add_norm_sub _ (v x) _).trans (add_le_add (ud _) (vd x))
    · intro c grid x hx
      have ev := ve c grid x
        ((add_le_add le_rfl (le_add_of_nonneg_left (by positivity))).trans hx)
      rw [Function.comp_apply, ev]
      apply ue c grid
      rw [← ev]
      lintrop [hx, vd (c + (H * p.h) • x),
        norm_sub_norm_le (v (c + (H * p.h) • x)) (c + (H * p.h) • x)]

/-- Compile a posed transfer from its periodic lane chart. -/
theorem to_word (l : Desk p R G)
    {d d' : ι → R3} {z : ι → Look} (routed : PoseChart p d d' z)
    (inside : ∀ i, ‖d i‖ ≤ 2 * R) :
    ∃ pitch ∈ Icc (p.h / G) (p.h * G), ∃ f, Tiny p.h pitch (128 * R) G 156 f 0 ∧
      Sends p d d' z f ∧ ∀ x, dist (f x) x ≤ p.h * p.E ^ (0.000001 : ℝ) := by
  obtain ⟨H, u, v, s, pick, c, few, width, hu, hv, small, grid, start, stop, value⟩ := routed
  obtain ⟨g, pg, move⟩ := normalized few width hu hv small
  have one : 1 ≤ H := by pay [width.1]
  obtain ⟨f, tiny, disp, act⟩ := compile l ⟨one, width.2⟩ pg
  refine ⟨_, ⟨by pay [l.facts, one], by pay [l.facts, one, width.2]⟩, f, tiny,
    ⟨fun i => by rw [value]; exact small _, fun i ξ hx => ?_⟩, ?_⟩
  · have coord (t : R3) : (H * p.h) • (H⁻¹ • t) = p.h • t := by
      rw [smul_smul, mul_comm H, mul_inv_cancel_right₀ (by positivity)]
    have grid_eq : c i + (H * p.h) • (H⁻¹ • (u (pick i) + ξ)) = d i + p.h • ξ := by
      rw [coord, start, smul_add, add_assoc]
    rw [← grid_eq, act _ (grid i), move _ _ hx, value, coord, stop, add_assoc, ← smul_add]
    rw [grid_eq]
    push_cast
    pay [l.facts, hx, inside i]
  · intro x; rw [dist_eq_norm_sub]
    refine (disp x).trans ?_
    push_cast
    pay [l.facts]

end Geometry

/-! ## Transfer and cut

Now realize as one shear stroke and lift to a cable. Here comes
the PDE guarantee. At a point in output coordinates we can read
the actual output of an input packet:

* far away, it's controlled by the exponential tail of that packet
  in *labels*. Indeed by rigidity we're far even in labels.
  Push-forward by the endpoint costs a polynomial factor.
* up close, we compare with a smooth template approximating the
  input; in labels use a near-identity estimate from passive theory.
  Rigidity tells us the Jacobian for interpreting the result.

See `One.tail` and `One.output`, then `machine` to fit this into
the block/cable theory with spatial cuts.
-/
section Send
open Metric Lens
open scoped Topology

abbrev active (R : ℝ) := closedBall (0 : R3) (16 * R)

variable {p : Cell} {R : ℝ}

open scoped Moving.Coin
attribute [local trop_rule] Cell.regRad.eq_def

/-- Data about a single packet and its output before cutting. -/
structure One (p : Cell) (R : ℝ) (S : Stroke) (c d : R3) (z : Look) (w W : VF) : Prop where
  room : 1 ≤ R ∧ 32 * R ≤ p.L
  fits : p.Fits c (reach p)
  ca : ‖c‖ ≤ 2 * R
  da : ‖d‖ ≤ 2 * R
  za : ‖z.offset‖ ≤ 1
  packet : IsPacket p.regRad w
  bound : SupLe w (cost p)
  smooth : Sol W
  shift_eq (ξ) : ‖ξ‖ ≤ reach p →
    S.F S.b (c + p.h • ξ) = d + p.h • (z.offset + cycle z.turn ξ)
  per : S.F.Per p.L
  stretch (x) : ‖fderiv ℝ (S.F S.b) x‖ ≤ cost p
  shear : ShearBounds p (active R) (p.pack c w) (pullVec (S.F S.b) W)

namespace One

variable [cash : PocketCash p] {S : Stroke} {c d : R3} {z : Look} {w W : VF}
    (h : One p R S c d z w W)
include h

theorem packed : SupLe (p.pack c w) (cost p) :=
  h.fits.sup_pack (h.packet.supp.mono (by pay)) h.bound

/-- Pull an exterior query back to the labels. -/
private theorem far {x : R3} (hy : S.F S.b x ∈ perBox p.L)
    (hd : p.h * (window p / 2) ≤ dist (S.F S.b x) d) :
    p.h * (p.N ^ (0.12 : ℝ)) ≤ perDist p.L c x := by
  refine h.per.perDist_transfer cash.L_pos S.b ?_
    (le_perDist_of_box hy (by pay [h.room, h.da]) hd)
  intro y hy
  let ξ := p.h⁻¹ • (y - c)
  rw [mem_ball, dist_eq_norm] at hy
  have hξ : ‖ξ‖ ≤ reach p := by pay [hy]
  have e := h.shift_eq ξ hξ
  rw [Cell.point_coord cash.h_pos] at e
  rw [e, Cell.dist_point cash.h_pos]
  pay [h.za, hy, (cycle z.turn).norm_map ξ]

theorem tail (y : R3) (hy : y ∈ perBox p.L)
    (hd : p.h * (window p / 2) ≤ dist y d) :
    ‖W y‖ ≤ p.expTail 0.0091 := by
  obtain ⟨x, rfl⟩ := (S.F.bijective S.b).surjective y
  refine (S.F.norm_of_pullVec S.b W x).trans ((mul_le_mul (h.stretch x)
    (h.shear.outside (x := c) (s := p.h * (p.N ^ (0.11 : ℝ))) ?_ ?_ ?_
      h.packed (le_refl 0) ?_ x ?_)
    (norm_nonneg _) ?_).trans ?_)
  · pay
  · pay
  · apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    pay [h.room, h.ca]
  · intro z hz
    have fit := h.fits.mono (A := p.regRad) (by pay)
    rw [fit.pack_eq_zero h.packet.supp (by pay [hz]), norm_zero]
  · exact le_trans (by pay) (h.far hy hd)
  · pay
  · pay

/-- The Jacobian needed to interpret the pose in physical coordinates. -/
theorem jac (ξ : R3) (hx : ‖ξ‖ < reach p) :
    S.F.D S.b (c + p.h • ξ) = (cycle z.turn : R3 →L[ℝ] R3) := by
  let C := (cycle z.turn : R3 →L[ℝ] R3)
  have eq : S.F S.b =ᶠ[𝓝 (c + p.h • ξ)] fun x => (d + p.h • z.offset) + (C x - C c) := by
    have query : ∀ᶠ x in 𝓝 (c + p.h • ξ), ‖p.h⁻¹ • (x - c)‖ < reach p :=
      (show Continuous (fun x => ‖p.h⁻¹ • (x - c)‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by beta_reduce; rw [Cell.coord_point cash.h_pos]; exact hx))
    filter_upwards [query] with x hb
    have mv := h.shift_eq _ hb.le
    rwa [Cell.point_coord cash.h_pos, smul_add, map_smul, smul_inv_smul₀ cash.h_pos.ne',
      ← add_assoc, map_sub] at mv
  exact eq.fderiv_eq.trans ((C.hasFDerivAt.sub_const _).const_add _).fderiv

/-- The extracted profile shadows any sufficiently smooth input target. -/
theorem output {Z : VF}
    (hz : IsPacket p.regRad Z)
    (jet : ∀ x, JetBoundAt 2 1 1 Z x (p.E ^ (0.01 : ℝ)))
    {δ : ℝ} (low : p.E ^ (-2.925 : ℝ) ≤ δ) (close : SupLe (w - Z) δ) :
    SupLe ((p.port d).extract (window p) W - z.map Z) (p.E ^ (0.003 : ℝ) * δ) := by
  refine (Port.sup_extract_sub (p.port d) (by pay) h.smooth.cont ?_ ?_
      (A := p.E ^ (0.001 : ℝ) * δ)).mono ?_
  · intro x hx
    let ξ := (cycle z.turn).symm (x - z.offset)
    have hξ : ‖ξ‖ ≤ p.N ^ (0.2 : ℝ) := by
      rw [LinearIsometryEquiv.norm_map]
      pay [hx, h.za]
    have hb : ‖ξ‖ < reach p := by pay [hξ]
    have q := h.shift_eq ξ hb.le
    rw [show z.offset + cycle z.turn ξ = x by simp [ξ]] at q
    change ‖W (d + p.h • x) - ofRealMat ℂ (cycle z.turn : R3 →L[ℝ] R3) (Z ξ)‖ ≤ _
    rw [← q, ← S.F.map_pullVec S.b W, h.jac ξ hb, ← map_sub]
    refine (ContinuousLinearMap.le_opNorm ..).trans ?_
    have norm : ‖(cycle z.turn : R3 →L[ℝ] R3)‖ = 1 :=
      LinearIsometryEquiv.norm_toContinuousLinearMap _
    rw [norm_ofRealMat, norm, one_mul]
    refine (h.shear.stationary ?_ h.packed hz.smooth
      (δ := δ) (L := p.E ^ (0.01 : ℝ)) ?_).trans ?_
    · apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      pay [h.room, hξ, h.ca]
    · intro y hy
      have yr : ‖y‖ ≤ reach p := by
        rw [mem_closedBall, dist_eq_norm_sub] at hy
        rw [← sub_add_cancel y ξ]
        pay [hξ, hy]
      rw [h.fits.pack_point (h.packet.supp.mono (by pay)) yr]
      exact ⟨jet y, close y⟩
    · pay [low]
  · intro x hx
    dsimp only [Look.map]
    rw [hz.supp, map_zero, norm_zero]
    · pay [low]
    · rw [LinearIsometryEquiv.norm_map]
      pay [hx, h.za, sub_le_iff_le_add.mp (norm_sub_norm_le x z.offset)]
  · pay [cash.bog, low]

end One

variable {r : Rig} {ι : Type} [Fintype ι] {d d' : ι → R3} {z : ι → Look}
variable {f : R3 → R3} {S : Stroke} {s t : ℝ}

theorem machine
    (h : DoesShear p r (active R) f (cost p) s t S)
    (law : Block.Law p) (cut : PocketCut p R)
    (route : Sends p d d' z f)
    (seat : Seated p R d) (seat' : Seated p R d')
    {reg : Register} (good : reg.Good p.N) :
    Prints p r s t d d' (spec p reg (window p) z) := by
  have := cut.cash
  have activate {e : Env} {w : Wire ι} (he : Env.Allowed p S.score.I e) (hw : Valid p w) :
      Block.Success p r.work (S.block p .shear (active R)) e (p.packWire d w) ∧
      ∀ i, One p R S (d i) (d' i) (z i) (w.f i) (p.received S.score e d w i) := by
    have ready := cut.ready seat hw (by pay) (by pay) (A := active R)
      (closedBall_subset_closedBall (by pay [cut.facts]))
    have success := law.activate h.reliable (by pay) h.ok.duration he ready
    refine ⟨success, fun i => ?_⟩
    have fit := seat.fits_cut cut.toCutSpace le_rfl i
    have reach := success.reach (ready.well i)
    refine ⟨cut.facts, fit, seat.inside i, seat'.inside i, route.small i, hw.packet i, hw.sup i,
      reach.1.toSol, fun ξ hx => ?_, h.ok.per, h.stretch, ?_⟩
    · exact (h.endpoint _ (fit.point_mem hx)).eq_of_nhds.trans (route.move i ξ hx)
    · apply h.bounds
      rw [← Cell.packWire_f]
      exact reach
  refine ⟨p.cut S.score d d' id (window p), h.left, h.right, ?_, fun e w he hw => ?_⟩
  · refine cut.works (S.block p .shear (active R)) seat
      (cut.destination seat' ⟨by pay, by pay⟩)
      h.performs ?_ ?_ (fun _ hw => hw) ?_
    · pay
    · pay
    intro e w he hw
    obtain ⟨success, one⟩ := activate he hw
    exact ⟨success, fun i x hx hd => (one i).tail x hx (hd i rfl)⟩
  · have one := (activate he hw).2
    refine ⟨funext fun b => funext fun i => p.cut_ink ..,
      fun i => ?_, fun {i u _} hu low close => ?_⟩
    · rw [Cell.cut_f]
      exact Port.extract_isPacket _ (by pay) (one i).smooth
    · rw [Cell.cut_f, id_eq]
      refine (one i).output (Z := u • reg.profile) (IsPacket.smul ?_ _) (fun x => ?_) low close
      · exact good.toIsPacket.mono (by pay)
      · exact ((good.jets x trivial).const_smul u).weaken (by pay [hu])

end Send

/-! ## Use at pocket scales -/
open Metric Lens Analysis.AsymptoticField

public theorem api
    [Block.Theory] [PocketCutAPI] [Passive.Theory] [Stroke.Theory] : API where
  build := by
    refine ⟨2000, by norm_num, ?_⟩
    intro _ p r R a g s b h gap
    obtain ⟨C, hc, pivot⟩ := Tiny.pivots
    obtain ⟨z₀, hz, scope⟩ := h.margin
    filter_upwards [tinyStrokes h.toRigScale, pocketCut h, Block.Theory.eventual _ h.toStrokeScale,
      h.base, h.speed, h.numbers, h.radius, h.within, scope, holds_le_scalePower hz 128,
      holds_le_scalePower h.width C]
      with i shear cut law base speed num rad within low wide hi
    have := cut.cash
    have grow := scalePower_mono gap i
    rw [Asymptotic.Npow_mul_left_apply] at grow
    have seat : 128 * R i ≤ (r i).scope := by pay [within, rad.1, wide.trans low]
    have bounds := And.intro (mem_Icc.mp rad) (And.intro base grow)
    have l : Desk (p i) (R i) (scalePower g i) :=
      ⟨⟨rad.1, by pay [bounds], by pay [num.facts]⟩,
       pivot (by pay [rad.1]) (by pay [bounds, hi, hc]) (by pay [bounds, hi, hc])⟩
    intro reg good ι _ d d' z routed left right u v len
    obtain ⟨pitch, hp, f, word, route, disp⟩ := to_word l routed left.inside
    obtain ⟨S, hS⟩ := shear hp seat (scalePower_pos _ _) le_rfl (by decide) word (by pay)
      (.inl le_rfl) (active (R i)) (closedBall_subset_closedBall (by pay [seat, rad.1]))
      (fun x _ => disp x) u v ⟨by pay [len.1, bounds, speed.1, speed.2], len.2⟩
    exact machine hS law cut route left right good

end VorticityPreparation.LocalizedVorticity.SlotMove

end

end OAI.MathematicalPhysics.NavierStokes
