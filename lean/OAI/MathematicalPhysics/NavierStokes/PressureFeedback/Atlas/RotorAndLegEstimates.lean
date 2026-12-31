module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Ride
public import OAI.Analysis.AsymptoticField.Pushforward
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Slant

/-!
# Rotor and leg prices

The rear comparison is unnecessary outside J. Here for any slice in
a ride we may read a spur: motion by one of the short-range
or parked rows. This file covers the main *passive* chore — even
after the rotor (the passive reel) the row's paid-by-location
estimates supply whole-room movement pricing.
We also read the terminal rotor in its own right, for use on J.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField MovingDomain PressureFeedback PortEnvironment Set Ports
open VorticityClearance SupplementaryPaths
open Geo
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV (relabel)
open scoped Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

set_option autoImplicit false
variable [Scale]

section

/-!
## Static relabeling and column calculations
-/

variable {Y : Pose} {Q : Chart} {t : 𝓡} {x : AsymptoticVector3}
variable {a b c d : ℝ}

lemma retag_frame (h : RegularAt Y (t, Q x)) (q : RegularAt Q x) :
    MovingDomain.frame (VV.relabel Q Y) (t, x) = MovingDomain.frame Y (t, Q x) * jac Q x :=
  jacobianWithin_comp (g := MovingDomain.freeze Y t) h.freeze.diff q.diff

lemma retag_rate (h : RegularAt Y (t, Q x)) (q : RegularAt Q x) :
    MovingDomain.dot (VV.relabel Q Y) =ᶠ[𝓝 (t, x)] VV.relabel Q (MovingDomain.dot Y) := by
  have l : RegularAt (fun p : Point => (p.1, Q p.2)) (t, x) :=
    RegularAt.id.fst.prod (q.comp RegularAt.id.snd)
  have hy : RegularAt (VV.relabel Q Y) (t, x) :=
    h.comp (f := fun p : Point => (p.1, Q p.2)) l
  filter_upwards [hy.eventually, l.diff.continuousAt.eventually h.eventually] with p a b
  exact a.hasDerivAt_dot.unique b.hasDerivAt_dot

lemma side_test (pos : 0 < a) (v : 0 ≤ b) {i : Fin 3} (hi : i ≠ 2) :
    rod a • asymptoticUnitVec i ∈ WindingPlacement.window a b := by
  constructor
  · exact (norm_hor_le _).trans (by rw [norm_smul, norm_asymptoticUnitVec, mul_one, norm_rod pos])
  · simpa [asymptoticUnitVec, Ne.symm hi] using v

/-- A Jacobian between frames, in depth units (same formula as `coat`
on the graph side of the clearance solver). -/
def mid (d : ℝ) (A : AsymptoticMatrix3) := (scale d)⁻¹ * A * scale d

lemma bar_mul (d : ℝ) (A B : AsymptoticMatrix3) :
    bar d (A * B) = bar d A * mid d B := by
  rw [mid, ← mul_assoc, ← mul_assoc, bar_unscale]; rfl

lemma det_mid (d : ℝ) (A : AsymptoticMatrix3) : (mid d A).det = A.det := by
  simp [mid, Matrix.det_nonsing_inv]

/-- Pricing a transition by columns relative to its depth. -/
lemma norm_mid (hd : 1 ≤ d) {A : AsymptoticMatrix3}
    (hor : ∀ i, i ≠ 2 → ‖A *ᵥ asymptoticUnitVec i‖ ≤ 1 ∧ ‖(A *ᵥ asymptoticUnitVec i) 2‖ ≤ (d ^ 3)⁻¹)
    (vert : ‖A *ᵥ asymptoticUnitVec 2‖ ≤ d ^ 3 ∧ ‖(A *ᵥ asymptoticUnitVec 2) 2‖ ≤ 1) :
    ‖mid d A‖ ≤ 1 := by
  have p := zero_lt_one.trans_le hd
  let B : AsymptoticMatrix3 := (scale d)⁻¹
  have hi : ‖B * H‖ ≤ d⁻¹ ∧ ‖B * V‖ ≤ d ^ 2 := by
    unfold B; rw [scale_inv_diag, diag_H, diag_V]
    constructor <;> trop [norm_rod p, p]
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => ?_
  rw [mid, ← Matrix.mulVec_mulVec, show (scale d)⁻¹ = B from rfl, scale_diag]
  by_cases h : i = 2
  · rw [h, diag_v, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    trop [norm_vec_split B (A *ᵥ asymptoticUnitVec 2), hi, norm_rod p, hd, vert]
  · rw [diag_h _ _ h, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    trop [norm_vec_split B (A *ᵥ asymptoticUnitVec i), hi, norm_rod p, hd, hor i h]

variable [Params]

/-- Spacetime rates compose with static changes of labels paying
the given window transfer. -/
lemma Written.relabel (w : Written Y (t, Q x) c d)
    (q : PositiveOrderJetBound (WindingPlacement.window a b) Q x (WindingPlacement.window c d)) :
    Written (VV.relabel Q Y) (t, x) a b := by
  have g : PositiveOrderJetBound (grid t a b) (fun p => (p.1, Q p.2)) (t, x) (grid t c d) :=
    .prod (positiveOrderJetBound_fst (norm_zero.trans_le (breadth_pos t).le) (fun _ h => h.1))
      (q.comp_snd (p := (t, x)) (fun _ h => h.2))
  exact ⟨w.position.comp (f := fun p : Point => (p.1, Q p.2)) g,
    (w.velocity.comp (f := fun p : Point => (p.1, Q p.2)) g).congr
      (Atlas.retag_rate w.position.reg q.reg)⟩

end

variable [p : Params]

section

open Sloop

variable {d l n w : ℝ} {t : 𝓡} {x : AsymptoticVector3} {Y : Pose}

/-- Splitting a normalized fee. -/
lemma chassis (hd : 1 ≤ d) {F : AsymptoticMatrix3} (f : ‖bar d F‖ ≤ l) (g : ‖(bar d F)⁻¹‖ ≤ n)
    (fl : 1 ≤ l) (fn : 1 ≤ n) (pair : l * n ≤ chits) (dip : l * n ≤ big 799 * d ^ 3) :
    SplitFee F d := by
  have pd := zero_lt_one.trans_le hd
  rw [norm_bar pd] at f
  rw [norm_inv_bar pd] at g
  have cost : ‖F⁻¹‖ ≤ n * d := by
    rw [← one_mul F⁻¹, ← H_add_V, add_mul]
    trop [g, hd, fn]
  obtain ⟨a, b⟩ := max_le_iff.mp f
  have c := (max_le_iff.mp g).2
  constructor
  · trop [a, hd, fl, fn, pair]
  · trop [b, hd, fl, fn, pair]
  · trop [cost, hd, fl, fn, pair]
  · trop [a, cost, hd, fl, fn, pair]
  · trop [b, c, hd, fl, fn, pair]
  · trop [a, c, hd, fl, fn, dip]

wvariable HarmonicTransfer.FarApart

lemma paid_write (ht : t ∈ hours) {a b u : ℝ}
    (pays : Paid Y t x d a b l n) (h : 0 ≤ u) (k : 0 ≤ w)
    (hu : u ≤ a⁻¹) (hw : w ≤ b⁻¹) : Written Y (t, x) u w :=
  write ht h k (pays.jet.mono_set (prod_mono
    (fun _ hv => le_trans hv
      (show (big 356)⁻¹ ≤ timePrice⁻¹ by tfast)) (WindingPlacement.window_mono hu hw)))

end

section

/-!
## The passive reel

Our rough ride via passive residual after joining. This is
the only place we actually open the Bearing; downstream use
only these consequences. At the last gate we also exploit
absence of the horizontal bias.
-/

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (AddressOK)

section
wvariable GridOK

/-- Ticket to charge ride `r` its rotor costs on leg `k`.
Each ride has this ticket at all markers of its launch. -/
structure Swivel (r : Ride) (k : ℕ) : Prop where
  front : nodeV ≤ k
  back : k ≤ t2.m

lemma terminal (r : Ride) : Swivel r t2.m := ⟨nodeV_le, le_rfl⟩

end

wvariable HarmonicTransfer.FarApart YardLaws in
lemma room_thick {a b} (h : a ≤ fineX) (k : b < boost (-1)) :
    JetThick room (WindingPlacement.window a b) :=
  fun _ hx _ hv _ ht =>
    (remit_window (WindingPlacement.window_unit hv ht.le) (h.trans (by tfast)) k).room hx

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall Encore Act

namespace Swivel
variable {r : Ride} {k : ℕ} (g : Swivel r k) {x : AsymptoticVector3}
include g

wvariable Depth₂ in
lemma levels : boost 0.55 ≤ R₂ k ∧ R₂ k ≤ vega :=
  ⟨Depth₂.endR.symm.trans_le (Depth₂.gear.anti g.back),
   Depth₂.gear.anti g.front⟩

wvariable Across

wvariable YardLaws in
lemma place : MovingDomain.Place room (r.q k) ∧ MapsTo (r.q k) room room := by
  by_cases e : r = .rough
  · subst r
    have h := Across.bearing g.front g.back
    exact ⟨h.place.mono room_open Across.range.sub, (h.stays Across.range).mapsTo⟩
  · rw [r.bare e]
    exact ⟨.id room_open, mapsTo_id _⟩

wvariable WindingPlacement.ArcOK in
lemma held (Y : Pose) (t : 𝓡) (hx : x ∈ VorticityClearance.front) :
    VV.relabel (r.q k) Y =ᶠ[𝓝 (t, x)] Y := by
  have idEq : r.q k =ᶠ[𝓝 x] id := by
    by_cases e : r = .rough
    · subst r
      exact (Across.bearing g.front g.back).local_id (Across.range.sub hx.1) hx.2
    · rw [r.bare e]
  filter_upwards [continuous_snd.continuousAt.eventually idEq] with z hz
  rw [VV.relabel, hz]; rfl

abbrev tally := big 499.2
abbrev rise (k) := tally / (R₂ k) ^ 4

wvariable HarmonicTransfer.FarApart Depth₂ LaunchLabels.AddressOK

wvariable GridOK in
/-- Rotor movements: horizontal scanning width stays
unchanged; vertical movements can now cost `rise k`. -/
lemma maps (hx : x ∈ room) {a u v : ℝ}
    (l : scan ≤ a) (h : a ≤ fineX) (w : 0 ≤ u) (p : u ≤ paperZ)
    (b : u ≤ v) (c : rise k ≤ v) :
    PositiveOrderJetBound (WindingPlacement.window a u) (r.q k) x (WindingPlacement.window a v) := by
  have a0 : 0 ≤ a := by trop [l]
  by_cases e : r = .rough
  · subst r
    refine (Across.bearing g.front g.back).maps (Across.range.sub hx) a0 w ?_ b ?_ ?_ ?_ ?_ ?_ c
    · trop [vega_lo, p]
    · trop [h]
    · change _ ≤ (tally * vega ^ 2)⁻¹
      trop [vega_lo, p]
    · change _ ≤ (tally * _)⁻¹
      trop [vega_lo, p, g.levels]
    · change u * (tally * _) ≤ _
      trop [w, p, l, vega_lo, g.levels]
    · change tally / _ ≤ _
      trop [g.levels, l]
  · rw [r.bare e]
    exact .id (WindingPlacement.window_zero a0 (w.trans b)) (WindingPlacement.window_mono le_rfl b)

/-- Vertical derivative of the relabeling shift at this marker.
Can charge the last marker at unit depth: there the bias vanishes. -/
lemma vertical (hx : x ∈ room) {m : ℝ} (pos : 1 ≤ m) (gm : R₂ k ≤ m ∨ k = t2.m) :
    let z := jac (r.q k) x *ᵥ asymptoticUnitVec 2 - asymptoticUnitVec 2
    ‖z‖ ≤ tally * m ∧ ‖z 2‖ ≤ tally / (R₂ k) ^ 2 := by
  dsimp only
  by_cases e : r = .rough
  · subst r
    have h := Across.bearing g.front g.back
    have y := Across.range.sub hx
    rw [Ride.q, jac, jacobianWithin_mulVec, h.dirDerivWithin_send y, add_sub_cancel_left, mk3_two,
      show asymptoticUnitVec (2 : Fin 3) 2 = 1 from Pi.single_eq_same ..]
    have err : ‖dirDerivWithin univ (asymptoticUnitVec 2) (Rough.rotor k).err x‖ ≤ tally := h.err_z y
    refine ⟨?_, h.hop_z y⟩
    rw [norm_asymptoticVector3, hor_mk3, mk3_two]
    refine max_le ?_ ((h.hop_z y).trans ?_)
    · rcases gm with gm | rfl
      · have i : ‖dirDerivWithin univ 1 (Rough.rotor k).bias (x 2)‖ ≤ tally * R₂ k :=
          h.bias.slopes (AddressOK.axis y)
        trop [i, gm, pos, err, g.levels]
      · rw [Across.terminal, Pi.zero_def, dirDerivWithin_const]
        trop [err, pos]
    · change tally / _ ≤ _
      trop [g.levels, pos]
  · rw [r.bare e, jac, jacobianWithin_id, Matrix.one_mulVec, sub_self]
    rw [Pi.zero_apply]; constructor <;> trop [pos, g.levels]

wvariable GridOK

/-- The rotor Jacobian fits between depth normalizations
for `d` in an appropriate range (covers early times on its leg). -/
lemma knee_cost {d : ℝ}
    (one : 1 ≤ d) (le : d ≤ R₂ k) (back : tally * R₂ k ≤ d ^ 3)
    (hx : x ∈ room) : ‖mid d (jac (r.q k) x)‖ ≤ 1 := by
  apply norm_mid one
  · intro i hi
    have ns := Geo.norm_rod (show 0 < fineX by tfast)
    have width : Geo.rod fineX • asymptoticUnitVec i ∈ WindingPlacement.window fineX 0 :=
      side_test (by tfast) le_rfl hi
    have rise0 : 0 ≤ rise k := by trop [g.levels]
    have a : jac (r.q k) x *ᵥ (Geo.rod fineX • asymptoticUnitVec i) ∈
      WindingPlacement.window fineX (rise k) := by
      rw [jac, jacobianWithin_mulVec]
      exact (g.maps hx (by tfast) le_rfl le_rfl (by trop [vega_lo]) rise0 le_rfl).maps
        [_] (by simpa using width) (by simp)
    rw [Matrix.mulVec_smul] at a
    obtain ⟨a, b⟩ := a
    rw [map_smul, norm_smul, ns] at a
    rw [Pi.smul_apply, norm_smul, ns] at b
    rw [norm_asymptoticVector3]
    constructor <;> trop [a, b, one, le, g.levels]
  · have z := g.vertical hx (one.trans le) (.inl le_rfl)
    rw [← sub_add_cancel (jac (r.q k) x *ᵥ asymptoticUnitVec 2) (asymptoticUnitVec 2), Pi.add_apply,
      show asymptoticUnitVec (2 : Fin 3) 2 = 1 from Pi.single_eq_same ..]
    constructor <;> trop [z, g.levels, back, one]

end Swivel

wvariable HarmonicTransfer.FarApart GridOK Depth₂ Across

/-- At the last marker even absolute displacement hardly
costs anything. -/
lemma reel_move (r : Ride) {x} (hx : x ∈ room) :
    r.q t2.m x - x ∈ WindingPlacement.window (boost (-1.099)) (boost (-2.199)) := by
  by_cases e : r = .rough
  · subst r
    have h := Across.bearing nodeV_le le_rfl
    have y := Across.range.sub hx
    have a := (h.err y).norm
    rw [VV.Rotor.err, Across.terminal, Pi.zero_apply, sub_zero] at a
    refine ⟨a.trans ?_, (h.hop y).norm.trans ?_⟩ <;>
      change Swivel.tally / _ ≤ _ <;> trop [Depth₂.endR]
  · rw [r.bare e, id_eq, sub_self]
    exact WindingPlacement.window_zero (by tfast) (by tfast)

end

/-!
## Along one spur
-/

wvariable HarmonicTransfer.BufferedCylinder.Day
  HarmonicTransfer.BufferedCylinder.Hall Encore Act WindingPlacement.Interlude

/-- A spur paying for a given ride and time. -/
structure RideSpur (r : Ride) (t : 𝓡) (k : ℕ) : Prop where
  clock : t ∈ r.clock
  spur : Spur r.i k t

wvariable GridOK Manifest in
lemma leg {r : Ride} {t} (ht : t ∈ r.clock) (early : t ∉ J) :
    ∃ k, RideSpur r t k := by
  obtain ⟨k, g⟩ := Manifest.seek r.bounded ht early
  exact ⟨k, ht, g⟩

namespace RideSpur
open Sloop

variable {r : Ride} {t : 𝓡} {k : ℕ} (f : RideSpur r t k) {x : AsymptoticVector3}
include f

section
wvariable GridOK

lemma swivel : Swivel r k := ⟨r.launched.trans f.spur.seek, f.spur.leg⟩

wvariable Calendar Routes Depth₁ Depth₂

lemma base : boost 0.29 ≤ depth r.i t ∧ depth r.i t ≤ R₂ k :=
  ⟨early_depth r.bounded f.clock.1 f.spur.before,
    (f.spur.depth true).symm.trans_le (depth_max f.spur.leg t)⟩

wvariable HarmonicTransfer.FarApart

lemma deep_here : deep r.i t := le_trans (by tfast) f.base.1

omit [Calendar] [Depth₁] in
/-- Current depth also has a lower bound involving the marker
on each non-final leg. -/
lemma pair (h : k < t2.m) :
    R₂ k ≤ big 301 * depth r.i t := by
  have lo := (Depth₂.line true).pair Routes.routes₂ h (f.spur.band h)
  have le := lo.1.trans_eq (f.spur.depth true)
  rw [Depth₂.gear.step h]
  trop [le, Depth₂.gear.one_le (k + 1), GridOK.timed₂.mesh, GridOK.timed₂.mesh_min]

lemma rotor_depth : Swivel.tally * R₂ k ≤ (depth r.i t) ^ 3 := by
  rcases f.spur.leg.lt_or_eq with h | rfl
  · trop [f.pair h, f.base]
  · trop [Depth₂.endR, f.base]

lemma widths :
    1 ≤ secZ k ∧ r.height t ≤ (secZ k)⁻¹ ∧ Swivel.rise k ≤ (secZ k)⁻¹ := by
  rw [secZ, Ride.height]
  split
  next l => refine ⟨?_, ?_, ?_⟩ <;> trop [f.pair l, f.base, f.swivel.levels]
  · exact ⟨by tfast, by trop [one_depth r.bounded t], by trop [f.swivel.levels]⟩

end

section
wvariable Bonded

lemma wear (σ τ) : Wear room k (row σ k) (row τ k) t :=
  Bonded.wear _ _ f.spur.leg _ f.spur.piece

lemma active (σ) {b} (hx : x ∈ room ∩ WindingPlacement.lanes b) :
    Low (row σ k) t x (d₂ b r.i t) (secZ k) := by
  rw [← f.spur.depth]
  exact (f.wear σ σ).active hx

lemma place : MovingDomain.Place room (MovingDomain.freeze (row r.σ k) t) := by
  simpa [row, MovingDomain.fibre_prod_of_mem f.spur.piece, workspace, room] using
    ((Bonded.valid r.σ).row f.spur.leg).run.euler.move.place t

end

wvariable GridOK Manifest Across WindingPlacement.ArcOK in
lemma reads (hx : x ∈ front) :
    r.y =ᶠ[𝓝 (t, x)] row r.σ k :=
  (Manifest.read f.spur _ (r.admit f.clock hx)).trans (f.swivel.held _ _ hx)

/-!
## Spur panels
-/

wvariable HarmonicTransfer.FarApart GridOK Depth₂ Bonded

lemma fee (hx : x ∈ room) :
    let D := depth r.i t
    let Z := row r.σ k
    ∃ l n, 1 ≤ l ∧ 1 ≤ n ∧ l * n ≤ chits ∧ l * n ≤ big 799 * D ^ 3 ∧
      ‖bar D (MovingDomain.frame Z (t, x))‖ ≤ l ∧ ‖(bar D (MovingDomain.frame Z (t, x)))⁻¹‖ ≤ n := by
  intro D Z
  have eq : d₂ true k t = D := f.spur.depth true
  by_cases h : t ∈ Ioo dipStart dipEnd
  · obtain ⟨l, lfee, n, nfee, ln, u⟩ := (f.wear r.σ r.σ).warp hx
    rw [eq] at u
    have e : D = WindingPlacement.splitDepth := Depth₂.dock r.bounded _ ⟨h.1.le, h.2.le⟩
    exact ⟨_, _, lfee.1, nfee.1, ln.trans (by tfast), ln.trans (by rw [e]; tfast),
      u.frame.norm, u.inv⟩
  · have u := (f.wear r.σ r.σ).flat h _ hx
    rw [eq] at u
    exact ⟨low, low, by tfast, by tfast, by tfast, by trop [one_depth r.bounded t],
      u.frame.norm, u.inv⟩

wvariable Calendar Routes Depth₁ Manifest Across

wvariable YardLaws LaunchLabels.AddressOK in
/-- Whole-room panel for testing movement, via `chassis`
and paired frame prices. Even for rough through passive gaps. -/
lemma panel : Panel r t (VV.relabel (r.q k) (row r.σ k)) where
  reads := Manifest.read f.spur
  place := f.place.comp f.swivel.place.1 f.swivel.place.2
  pays x hx := by
    obtain ⟨q, m⟩ := f.swivel.place
    obtain ⟨l, n, a, b, c, h, side, inv⟩ := f.fee (m hx)
    let Q := r.q k
    let Z := row r.σ k
    let D := depth r.i t
    have eq : MovingDomain.frame (VV.relabel Q Z) (t, x) = MovingDomain.frame Z (t, Q x) * jac Q x :=
      jacobianWithin_comp (f.place.regAt (m hx)).diff (q.regAt hx).diff
    have knee := f.swivel.knee_cost (one_depth r.bounded t) f.base.2 f.rotor_depth hx
    refine chassis (one_depth r.bounded t) ?_ ?_ a b c h
    · rw [eq, bar_mul]
      trop [a, side, knee]
    · rw [eq, bar_mul, Matrix.mul_inv_rev]
      have unit : ‖(mid D (jac Q x)).det‖ = 1 := by
        rw [det_mid, jac, q.vol _ hx, norm_one]
      trop [b, inv, knee, norm_inverse unit]
  offers x hx := by
    obtain ⟨_, _, _, _, _, u⟩ := (f.wear r.σ r.σ).warp (f.swivel.place.2 hx)
    have pw := (r.view t).1.le
    have hi := (r.heights t).2.2.1.trans f.widths.2.1
    have s : 0 ≤ scan := by tfast
    refine (paid_write f.clock.1 u s (pw.trans hi) (by tfast) le_rfl).relabel ?_
    by_cases h : r = .rough
    · exact f.swivel.maps hx le_rfl (by tfast) pw (by rw [Ride.sight, ite_eq_left h]) hi f.widths.2.2
    · rw [r.bare h]
      exact .id (WindingPlacement.window_zero s (pw.trans hi))
        (WindingPlacement.window_mono le_rfl hi)

wvariable WindingPlacement.ArcOK

lemma writing (hx : x ∈ room) (p : x ∈ WindingPlacement.active ∨ r ≠ .rough ∧ t ∈ J) :
    Written r.y (t, x) fineX (r.height t) := by
  have a := p.resolve_right fun h => f.spur.before h.2
  have pw : 0 ≤ r.height t := by trop [r.heights t]
  have hi := f.widths.2.1
  refine Written.congr ?_ (f.reads ⟨hx, a⟩)
  rcases a with h | h <;>
    exact paid_write f.clock.1 (f.active _ ⟨hx, h⟩) (by tfast) pw (by tfast) hi

end RideSpur

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
