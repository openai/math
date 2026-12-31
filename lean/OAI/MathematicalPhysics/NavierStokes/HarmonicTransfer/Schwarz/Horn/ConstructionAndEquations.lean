module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Widths
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Inflation: construction and equations

Place packet fields on the sky by sampling at boosted coordinates.
Use them as coefficients of the harmonic velocity Taylor series.
This agrees on graphs with the calculations in cylinder packets;
on the rail collar it gives an exact vacuum.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

namespace Horn

open Set Filter ExteriorPotential
open scoped Topology

section
variable [EmissionCurve] [Params] [FarApart] [EmissionCurve.Props] {s : Segment}

abbrev FaceTop := Face × 𝓡
abbrev TopFld (s : Segment) := TrigonometricField s.skin.sky
abbrev TopChord (f : ∀ s, TopFld s) := Chord (Face.ea, 0) f

variable {p : FaceTop}

/-! ## Board -/

def enter (p : FaceTop) : Face :=
  ((p.1.1.1, boost p.1.1.1 p.1.1.2), p.1.2)

abbrev restoreTile (s : Segment) := s.slab.prod Tile.angular

private theorem enter_map {T X} (d : Neck.Shape T X yaw) :
    PositiveOrderJetBound (Neck.box T X yaw ×ˢ Column.heightTile.cap)
      enter p ((ball T ×ˢ ball X) ×ˢ Tile.angular.cap) :=
  ((Neck.up_box d p.1).comp_fst (fun _ h => h.1)).mono fun _ h =>
    ⟨h.1, le_trans h.2 (by tfast : yaw ≤ 1)⟩

theorem enter_wide (hp : p ∈ s.skin.sky.dom) (hx : Core p.1.1.2) :
    PositiveOrderJetBound (slant s p.1) enter p (s.directions (enter p).1 ×ˢ Tile.angular.cap) := by
  rw [slant, arc, stride_core hx]
  exact enter_map (run_shape hp.1.1.1)

theorem pass (s : Segment) : s.skin.sky.Maps (restoreTile s) enter :=
  .of_cjetMap (fun _ h => ⟨⟨h.1.1.1, trivial⟩, trivial⟩)
    ((Neck.regular_up.after RegularOn.id.fst).mono (subset_univ _))
    fun _ _ => enter_map yaw_shape

/-- Play a packet on the air collar. -/
def board : Sheet s.tile →L[𝓒] TopFld s :=
  (TrigonometricField.pull (pass s)).comp Packet.restore

theorem board_apply (f : Sheet s.tile) (hp : p ∈ s.skin.sky.dom) :
    board f p = Packet.eval (enter p).1 (enter p).2 f := by
  rw [board, ContinuousLinearMap.comp_apply, TrigonometricField.pull_apply _ _ hp,
    Packet.restore_apply _ ((pass s).mapsTo hp)]

theorem board_norm (f : Sheet s.tile) : ‖board f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le fun _ hp => by rw [board_apply _ hp]; exact Packet.norm_eval_le ..

theorem board_trig (f : Sheet s.tile) : (board f).Trig (Face.ea, 0) :=
  (Packet.restore_trig f).pull (pass _) (by intros; simp [enter, Face.ea])

omit [FarApart] in
private theorem dirDerivWithin_enter (v p : FaceTop) : dirDerivWithin univ v enter p =
    ((v.1.1.1, dirDerivWithin univ v.1.1.2 EmissionCurve.z p.1.1.2 + U * v.1.1.1), v.1.2) :=
  ((Neck.cdat_up p.1 v.1).comp HasRegularDerivAlongAt.id.fst).eqn

theorem dh_board (f : Sheet s.tile) : s.column.dh (board f) = 0 := by
  change TrigonometricField.pd (0, 1) (TrigonometricField.pull (pass s) (Packet.restore f)) = 0
  rw [TrigonometricField.pd_pull _ _ _ 0, TrigonometricField.pd_zero_dir, map_zero]
  intros; simp [dirDerivWithin_enter, dirDerivWithin_zero_dir]

theorem da_board (f : Sheet s.tile) : s.column.da (board f) = board (Packet.da f) := by
  change TrigonometricField.pd (Face.ea, 0) (TrigonometricField.pull (pass s) (Packet.restore f)) = _
  rw [TrigonometricField.pd_pull _ _ _ (0, 1), ← Packet.restore_da]
  · rfl
  · intros; simp [dirDerivWithin_enter, Face.ea, dirDerivWithin_zero_dir]

/-- Reference axial slope. -/
def slope (s : Segment) : TopFld s := TrigonometricField.fst (TrigonometricField.dz s.surface.Z)

theorem dx_board (f : Sheet s.tile) : s.column.dx (board f) = slope s * board (Packet.dz f) := by
  refine TrigonometricField.ext fun p hp => ?_
  let a := dirDerivWithin univ 1 EmissionCurve.z p.1.1.2
  have hz : slope s p = a := (TrigonometricField.fst_apply _ hp).trans
    ((EmissionCurve.stamp_Z _).dz.apply hp.1)
  have e : dirDerivWithin univ (Face.ex, 0) enter p = a • (((0, 1), 0) : Face) := by
    simp [dirDerivWithin_enter, Face.ex, a]
  change TrigonometricField.pd (Face.ex, 0) (TrigonometricField.pull (pass s) (Packet.restore f)) _ =
    slope s _ * TrigonometricField.pull (pass s) (Packet.restore _) _
  rw [TrigonometricField.pd_pull_apply _ _ _ hp, e,
    TrigonometricField.pd_smul_dir, ← Packet.restore_pd,
    TrigonometricField.smul_apply, hz, TrigonometricField.pull_apply _ _ hp, Algebra.smul_def]
  rfl

/-! ## Padded collar coordinates

Extended radial offset agrees with the actual one in the core;
this is enough to realize fields locally via the harmonic packet
expansion in this collar. -/

abbrev Wide {s : Segment} (f : TopFld s) (M : ℝ) :=
  ∀ p ∈ s.skin.sky.dom, JetBound (slant s p.1) f p M

def shiftH (p : FaceTop) : 𝓒 :=
  ((Neck.shift p.1.1.2 + p.2 : 𝓡) : 𝓒)

def offset (s : Segment) : TopFld s :=
  TrigonometricField.build _ shiftH

private theorem shiftH_jet (hp : p ∈ s.skin.sky.dom) :
    JetBound (slant s p.1) shiftH p Column.reach :=
  have j : JetBound (slant s p.1) (fun y => Neck.shift y.1.1.2) p (scalePowerNorm (-0.65)) :=
    (Neck.shift_jet _).comp_linear Frame.z (fun _ h =>
      le_trans h.1.1.2 ((stride_le hp.1.1.1).trans (by tfast)))
  have k : JetBound (slant s p.1) Prod.snd p Column.reach :=
    (JetBound.id (P := ball Column.reach) (le_of_lt hp.2) (fun _ h => h)).comp_snd
      (fun _ h => le_of_lt (show ‖_‖ < Column.reach from h.2))
  ((j.mono (by tfast)).add_same k).ofReal

theorem offset_at (hp : p ∈ s.skin.sky.dom) : offset s p = shiftH p :=
  TrigonometricField.build_apply
    ⟨(((Neck.regular_shift.after RegularOn.id.fst.fst.snd).add RegularOn.id.snd).ofReal).mono
      (subset_univ _),
      _, fun _ h => (shiftH_jet h).mono_set fun _ hd => ⟨arc_cap h.1.1.1 hd.1, hd.2⟩⟩ hp

private theorem offset_near (hp : p ∈ s.skin.sky.dom) : offset s =ᶠ[𝓝 p] shiftH :=
  (s.skin.sky.isOpen.eventually_mem hp).mono fun _ h => offset_at h

omit [Params] [FarApart] [EmissionCurve.Props] in
private theorem idle (x : FaceTop) (z : 𝓡) :
    shiftH (x + z • (Face.ea, 0)) = shiftH x := by simp [shiftH, Face.ea]

private theorem chord_offset : TopChord offset :=
  Chord.common shiftH (fun _ _ => offset_at) (by simp [shiftH]) (fun x => by
    change ((Neck.shift (x.1.1.2 + EmissionCurve.per • (1 : 𝓡)) +
      (x.2 + EmissionCurve.per • 0) : 𝓡) : 𝓒) = _
    simp [Neck.periodic_shift, shiftH]) idle

private theorem wide_offset : Wide (offset s) Column.reach :=
  fun _ hp => (shiftH_jet hp).congr (offset_near hp)

def rad (s : Segment) : TopFld s := 1 + offset s

/-- Area above half. -/
def liftY (s : Segment) : TopFld s :=
  (2 : 𝓒)⁻¹ • (offset s * (1 + rad s))

theorem chord_rad : TopChord rad := Chord.one.add chord_offset

theorem chord_liftY : TopChord liftY := by
  have e (s : Segment) (f : TopFld s) : (2 : 𝓒)⁻¹ • f = (2 : 𝓡)⁻¹ • f := by
    rw [← algebraMap_smul 𝓒 ((2 : 𝓡)⁻¹), map_inv₀, map_ofNat]
  unfold liftY
  simp_rw [e]
  exact (chord_offset.mul (Chord.one.add chord_rad)).smul _

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem double : 2 * liftY s = rad s * rad s - 1 := by
  rw [liftY, two_mul, ← two_smul 𝓒, smul_inv_smul₀ two_ne_zero, rad]
  ring

theorem wide_rad : Wide (rad s) 1 :=
  fun _ hp => ((JetBound.const _).add (wide_offset _ hp)).mono (max_le norm_one.le (by tfast))

theorem wide_liftY : Wide (liftY s) Column.reach :=
  fun _ hp => ((JetBound.const _).mul ((wide_offset _ hp).mul
    ((JetBound.const 1).add (wide_rad _ hp)))).mono (by simp)

theorem da_rad : s.column.da (rad s) = 0 := by
  have e : TrigonometricField.pd (Face.ea, 0) (1 : TopFld s) = 0 := TrigonometricField.pd_const _ 1
  change TrigonometricField.pd (Face.ea, 0) (1 + _) = _
  rw [map_add, e, zero_add]
  refine TrigonometricField.ext fun p hp => ?_
  rw [TrigonometricField.pd_germ hp (offset_near hp)]
  have d := hasDerivAt_dirDerivWithin_line (shiftH_jet hp).reg.diff (Face.ea, 0)
  simp_rw [idle] at d
  exact d.unique (hasDerivAt_const _ _)

theorem rad_core (hp : p ∈ s.skin.sky.dom) (hx : Core p.1.1.2) :
    rad s p = ((EmissionCurve.r p.1.1.2 + p.2 : 𝓡) : 𝓒) := by
  rw [rad, TrigonometricField.add_apply, TrigonometricField.one_apply, offset_at hp, shiftH,
    Neck.shift_eq hx, map_add, map_sub, map_one, ← add_assoc, add_sub_cancel, map_add]

/-! ## Core cutoff

Wide meridian mask. Needed to kill high modes identically outside,
where one cannot rely on being far in cylinder coordinates. -/

def coat (s : Segment) : TopFld s := 1 - TrigonometricField.fst (s.mask (ns 0.115) 0)

private theorem admissible : Segment.Admissible (ns 0.115) :=
  ⟨EmissionCurve.per_pos, by tfast, by rw [EmissionCurve.norm_per]; tfast⟩

theorem chord_coat : TopChord coat :=
  Chord.one.sub (Segment.chord_mask admissible 0).fst

theorem wide_coat : Wide (coat s) 1 :=
  fun _ hp => ((JetBound.const 1).mono norm_one.le).sub_same
    (TrigonometricField.jet_fst hp (s.cjet_mask admissible 0 hp.1) fun _ h =>
      le_trans h.1.1.2 ((stride_le hp.1.1.1).trans (by tfast)))

theorem coat_one (hp : p ∈ s.skin.sky.dom) (hx : Core p.1.1.2) :
    coat s p = 1 := by
  rw [coat, TrigonometricField.sub_apply,
    TrigonometricField.one_apply, TrigonometricField.fst_apply _ hp,
    s.mask_zero admissible 0 hp.1, sub_zero]
  rw [sub_zero]
  exact lt_of_le_of_lt hx (by tfast)

theorem coat_zero (hp : p ∈ s.skin.sky.dom) (hx : ¬ Shy p.1.1.2) :
    coat s p = 0 := by
  rw [coat, TrigonometricField.sub_apply,
    TrigonometricField.one_apply, TrigonometricField.fst_apply _ hp,
    s.mask_one admissible 0 hp.1, sub_self]
  rw [sub_zero]
  exact lt_of_le_of_lt (by tfast) (not_le.mp hx)

end

/-! ## Inflation series -/
section

variable {s : Segment}

abbrev Pair (s : Segment) := TracePair s.tile

def seed (q : Pair s) := inc (Packet.red q.pot) q.flux

theorem seed_z (q : Pair s) : seed q .z = Packet.dz q.pot := Packet.gz_red _
theorem seed_a (q : Pair s) : seed q .a = Packet.da q.pot := Packet.da_red _

abbrev power (q : Pair s) := max (‖K‖ * ‖Packet.red q.pot‖) ‖q.flux‖

theorem seed_power (q : Pair s) (d : Dir) : ‖seed q d‖ ≤ power q := by
  have ha : ‖Packet.red q.pot‖ ≤ ‖K‖ * ‖Packet.red q.pot‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by trop)
  cases d
  · exact le_max_of_le_left (Packet.gz_bound _)
  · exact le_max_of_le_left ((Packet.da_bound _).trans ha)
  · exact le_max_right ..

theorem seed_le (q : Pair s) : ‖seed q‖ ≤ power q :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (seed_power q .w))).mpr (seed_power q)

theorem seed_bound (q : Pair s) : ‖seed q‖ ≤ ‖K‖ * ‖q‖ := by
  have h := le_mul_of_one_le_left (norm_nonneg q) (by trop : 1 ≤ ‖K‖)
  have hp : ‖q.pot‖ ≤ ‖q‖ := norm_fst_le q
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr ?_
  intro d
  cases d
  · rw [seed_z]
    exact (Packet.dz_bound _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  · rw [seed_a]
    exact (Packet.da_bound _).trans (hp.trans h)
  · exact (norm_snd_le q).trans h

abbrev ratio := Column.reach * ‖K‖

theorem ratio_pos : 0 ≤ ratio := mul_nonneg Column.reach_pos.le (norm_nonneg _)
theorem ratio_lt : ratio < 1 := by trop

variable [EmissionCurve] [Params] [FarApart] [EmissionCurve.Props]

def balconySky (s : Segment) : Balcony s.tile (TopFld s) := ⟨board, board_norm, liftY s⟩

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem Wide.norm {f : TopFld s} {M} (h : Wide f M) : ‖f‖ ≤ M :=
  TrigonometricField.norm_le fun _ hp => (h _ hp).norm

theorem reach (s : Segment) : (balconySky s).Reach :=
  (mul_le_mul_of_nonneg_right wide_liftY.norm (norm_nonneg _)).trans_lt ratio_lt

/-- Neck velocity in area coordinates. -/
def V (q : Pair s) := (balconySky s).val (seed q)

/-- Its primitive in area. -/
def J (q : Pair s) := (balconySky s).prim (seed q)

def pot (q : Pair s) := board q.pot + J q .w

def raw (q : Pair s) : Air (TopFld s) :=
  (pot q, rad s * V q .w, V q .z, rad s * V q .a)

/-- Inflation. We mask to make the air vanish far from the core. -/
def sound (q : Pair s) : Air (TopFld s) :=
  (coat s * pot q, coat s * (rad s * V q .w), coat s * V q .z, coat s * (rad s * V q .a))

/-! ## Linear bounds -/

theorem sound_add (q r : Pair s) : sound (q + r) = sound q + sound r := by
  have e : seed (q + r) = seed q + seed r := by
    simp only [seed, TracePair.pot, Prod.fst_add, map_add, TracePair.flux, Prod.snd_add, inc_add]
  have hp : pot (q + r) = pot q + pot r := by
    simp only [pot, TracePair.pot, Prod.fst_add, map_add, J, e, (reach s).prim_add]
    exact add_add_add_comm ..
  simp only [sound, hp, V, e, (reach s).val_add, mul_add]
  rfl

theorem sound_smul (q : Pair s) (z : 𝓒) : sound (z • q) = z • sound q := by
  have e : seed (z • q) = z • seed q := by
    funext d
    cases d <;> simp [seed, inc, TracePair.pot, TracePair.flux]
  have hp : pot (z • q) = z • pot q := by
    simp only [pot, TracePair.pot, Prod.smul_fst, map_smul, smul_add, J, e, (reach s).prim_smul]
  simp only [sound, hp, V, e, (reach s).val_smul, mul_smul_comm]
  rfl

theorem sound_pot (q : Pair s) : ‖(sound q).φ‖ ≤ ‖q‖ := by
  refine um_mul_left wide_coat.norm (um_add ((board_norm _).trans (norm_fst_le q))
    (((reach s).norm_prim (fun d => (norm_le_pi_norm _ d).trans (seed_bound q)) .w).trans ?_))
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (le_of_lt (reach s))

theorem sound_vel (q : Pair s) : ‖(sound q).v‖ ≤ ‖seed q‖ :=
  let c := (wide_coat (s := s)).norm
  let v := (reach s).norm_val (norm_le_pi_norm (seed q))
  max_le (um_mul_left c (um_mul_left wide_rad.norm (v _)))
    (max_le (um_mul_left c (v _)) (um_mul_left c (um_mul_left wide_rad.norm (v _))))

theorem sound_bound (q : Pair s) : ‖sound q‖ ≤ ‖K‖ * ‖q‖ :=
  max_le ((sound_pot q).trans (le_mul_of_one_le_left (norm_nonneg _) (by trop)))
    ((sound_vel q).trans (seed_bound q))

@[implicit_reducible] def maker : Inflator where
  inflate _ := LinearMap.mkContinuous
    { toFun := sound, map_add' := sound_add, map_smul' := fun z q => sound_smul q z }
    _ sound_bound

/-! ## Evaluation against the cylinder formulas -/

theorem sound_raw (q : Pair s) {p : FaceTop} (hp : p ∈ s.skin.sky.dom)
    (hx : Core p.1.1.2) :
    (sound q).via (fun f => f p) = (raw q).via (fun f => f p) := by
  simp only [sound, raw, Air.via, Air.φ, Air.v, Trip.via, Trip.r, Trip.z, Trip.a,
    TrigonometricField.mul_apply, coat_one hp hx, one_mul]

open Balcony

variable (q : Pair s) {p : FaceTop}

private abbrev replay (p : FaceTop) : Sheet s.tile →ₐ[𝓒] 𝓒 :=
  Packet.eval (enter p).1 (enter p).2

private theorem raw_graph (hp : p ∈ s.skin.sky.dom)
    {y r : Sheet s.tile} (hy : ‖y - half‖ ≤ Column.reach)
    (he : replay p (y - half) = liftY s p)
    (hr : replay p r = rad s p) :
    (raw q).via (fun f => f p) = (q.atY y r).via (replay p) := by
  have c : Continuous (replay (s := s) p) := Packet.continuous_eval ..

  have hw : (balcony y).Reach :=
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans_lt ratio_lt
  have e (n) (f) : ((balconySky s).lift ^ n * (balconySky s).board f) p =
      replay p ((balcony y).lift ^ n * (balcony y).board f) := by
    rw [map_mul, map_pow, balcony_board, balcony_lift, he,
      TrigonometricField.mul_apply, TrigonometricField.pow_apply,
      balconySky]
    exact congrArg _ (board_apply f hp)

  have hv d : V q d p = replay p (q.vel y d) :=
    ((TrigonometricField.evL p).hasSum ((reach s).hasSum_val (seed q) d)).unique
      (((hw.hasSum_val (seed q) d).map _ c).congr_fun fun n => e ..)
  have hj : J q .w p = replay p ((balcony y).prim (seed q) .w) :=
    ((TrigonometricField.evL p).hasSum ((reach s).hasSum_prim (seed q) .w)).unique
      (((hw.hasSum_prim (seed q) .w).map _ c).congr_fun fun n => by
        change (balconySky s).intTerm _ _ _ p = replay p (intTerm ..)
        rw [intTerm, intTerm, TrigonometricField.smul_apply, e, map_smul])

  have hf : pot q p = replay p (q.phi y) := by
    rw [pot, TrigonometricField.add_apply, board_apply _ hp, hj, TracePair.phi, map_add]
    rfl
  simp only [raw, TracePair.atY, Air.via, Air.φ, Air.v, Trip.via, Trip.r, Trip.z, Trip.a,
    TrigonometricField.mul_apply, hv, hf, map_mul, hr]

theorem sound_graph {y r : Sheet s.tile}
    (hy : ‖y - half‖ ≤ Column.reach)
    {t x h : 𝓡} (ht : t ∈ s.tile.dom) (hx : Core x) (hh : ‖h‖ < Column.reach)
    (θ : 𝓡)
    (ey : Packet.eval (t, boost t x) θ y = ((EmissionCurve.r x + h : 𝓡) : 𝓒) ^ 2 / 2)
    (er : Packet.eval (t, boost t x) θ r = (EmissionCurve.r x + h : 𝓡)) :
    (sound q).via (fun f => f (((t, x), θ), h)) =
      (q.atY y r).via (Packet.eval (t, boost t x) θ) := by
  let p := (((t, x), θ), h)
  have hp : p ∈ s.skin.sky.dom := ⟨s.skin_mem.mpr ht, hh⟩
  rw [sound_raw _ hp hx]
  refine raw_graph _ hp hy ?_ (er.trans (rad_core hp hx).symm)
  have e : replay p y = (rad s p) ^ 2 / 2 := by rw [rad_core hp hx]; exact ey
  rw [map_sub, half, map_smul, map_one, smul_eq_mul, mul_one, e]
  have k := congrArg (fun f : TopFld s => f p) (double (s := s))
  rw [two_mul] at k
  change liftY s p + liftY s p = rad s p * rad s p - 1 at k
  linear_combination - k / 2

theorem sound_ring : AtRing (scalePowerNorm 0.105) (sound q) q := by
  have hφ : (q.atY half 1).φ = q.pot := by
    change q.pot + (balcony half).prim (seed q) .w = _
    simp [prim, intTerm, balcony_lift]
  have hr : (q.atY half 1).v.r = q.flux := by
    change 1 * (balcony half).val (seed q) .w = _
    rw [one_mul, val, tsum_eq_single 0, term_zero]
    · rfl
    · intro n hn; simp [term, balcony_lift, hn]
  intro t ht x hx θ
  have hh : ‖ringH x‖ < Column.reach := (Core.offset hx).trans_lt (by trop)
  have e : EmissionCurve.r x + ringH x = 1 := add_sub_cancel _ _
  have h := sound_graph q (y := half) (r := 1)
    (by simpa using Column.reach_pos.le) ht hx hh θ
    (by rw [half, map_smul, map_one, e, map_one]; simp)
    (by rw [map_one, e, map_one])
  exact ⟨(congrArg Prod.fst h).trans (congrArg (Packet.eval _ _) hφ),
    (congrArg (·.2.1) h).trans (congrArg (Packet.eval _ _) hr)⟩

end

section Column
/-!
Inflation lemma over any collar column with radial transversal.
-/

variable {X B C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
    [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E]
    (c : Column X B C E) [c.Sound] [Tube.Sound c.toTube]

private theorem divergence {s f : C} (sa : c.da s = 0) (sh : c.dh s = 0)
    (fh : c.dh f = 0) (z a : C) :
    c.dh (s * f - c.dx z - s * c.da a) + c.dx (c.dh z) + c.da (s * c.dh a) = 0 := by
  have da : Leibniz c.da := c.D_mul .angle
  have dxh : c.dx (c.dh z) = c.dh (c.dx z) := c.D_dh .space _
  have dah : c.da (c.dh a) = c.dh (c.da a) := c.D_dh .angle _
  rw [map_sub, map_sub, c.dh_mul, sh, fh, mul_zero, zero_mul, c.dh_mul, sh, zero_mul,
    da, sa, zero_mul, dah, dxh]
  abel

variable [NormOneClass C] [CompleteSpace C]
    {τ : Tile 𝓡} [FrameCap (τ.prod zTile)]

private theorem chamber (zone) (w : Wall B) (r s : C) (b : Balcony τ C) (hb : b.Reach)
    (nr : (c.wall w).nr = 1) (nz : (c.wall w).nz = 0)
    (radius : (c.wall w).r c.H = r) (slope : c.dx (c.wall w).Z = s)
    (ar : c.da r = 0) (az : c.da (c.wall w).Z = 0)
    (weight : b.weight = r * r)
    (x : ∀ f, c.dx (b.board f) = s * b.board (Packet.dz f))
    (a : ∀ f, c.da (b.board f) = b.board (Packet.da f))
    (h : ∀ f, c.dh (b.board f) = 0)
    (p : Sheet τ) (v : Dir → Sheet τ) (vz : v .z = Packet.dz p) (va : v .a = Packet.da p) :
    let V := b.val v
    let J := b.prim v
    c.Vacuum zone w (b.board p + J .w, r * V .w, V .z, r * V .a) := by
  intro V J
  have lx : Leibniz c.dx := c.D_mul .space
  have la : Leibniz c.da := c.D_mul .angle
  have hr : c.dh r = 1 := by
    rw [← radius, Wall.r, nr, mul_one, map_add, c.dh_H]
    exact (congrArg (· + 1) (c.dh_lift _)).trans (zero_add _)
  have dl (d : C →L[𝓒] C) (ld : Leibniz d) : d b.lift = r * d r := by
    have t := congrArg d weight
    rw [Balcony.weight, two_mul, map_add, ld.one, zero_add, map_add, ld, mul_comm (d r),
      ← two_smul 𝓒, ← two_smul 𝓒] at t
    exact smul_right_injective _ two_ne_zero t
  have dh (d) : c.dh (J d) = r * V d := by
    rw [show J = b.prim v from rfl, hb.vertical v _ (fun _ _ => c.dh_mul ..) h,
      dl _ (fun _ _ => c.dh_mul ..), hr, mul_one]
  obtain ⟨dx, da, flux⟩ := hb.conservation v lx la s x a
  rw [dl _ lx, vz] at dx
  rw [dl _ la, ar, mul_zero, zero_mul, weight, va] at da
  rw [dl _ lx, dl _ la, ar, mul_zero, zero_mul, weight] at flux

  have er : (c.wall w).er c.dx c.H = c.dx r := by
    have t : c.dx c.H = 0 := c.D_H .space
    rw [Wall.er, ← radius, Wall.r, nr, mul_one, map_add, t, lx.one, mul_zero]
  have ez : (c.wall w).ez c.dx c.H = s := by
    rw [Wall.ez, nz, map_zero, mul_zero, add_zero, slope]

  dsimp only [V, J] at *
  constructor
  · apply Column.Over.of_eq
    dsimp only [Air.φ, Air.v, Wall.normal, Trip.r, Trip.z]
    rw [nr, nz, one_mul, zero_mul, add_zero, map_add, h, zero_add, dh]
  · apply Column.Over.of_eq
    dsimp only [Air.φ, Air.v, Trip.r, Trip.z]
    rw [er, ez, map_add, x, dx, mul_sub]
    ring
  · apply Column.Over.of_eq
    dsimp only [Air.φ, Air.v, Trip.a]
    rw [radius, map_add, a, da, zero_add, add_sub_cancel, mul_assoc]
  · have sa : c.da s = 0 := by
      have k : c.da (c.dx (c.wall w).Z) = c.dx (c.da (c.wall w).Z) :=
        c.D_comm .angle .space _
      rw [← slope, k, az, map_zero]
    have sh : c.dh s = 0 := by
      have k : c.dx (c.dh (c.wall w).Z) = c.dh (c.dx (c.wall w).Z) := c.D_dh .space _
      have hz : c.dh (c.wall w).Z = 0 := c.dh_lift _
      rw [← slope, ← k, hz, map_zero]

    have k : r * (s * (r * b.val v .w) - c.dx r * b.val v .z)
        = s * b.board (v .w) - c.dx (b.prim v .z) - s * c.da (b.prim v .a) := by
      linear_combination -flux
    apply Column.Over.of_eq
    dsimp only [Column.fluxX, Wall.fluxX, Column.fluxA, Wall.fluxA, Wall.g,
      Column.fluxH, Wall.fluxH, Air.v, Trip.a, Trip.r, Trip.z]
    simp only [er, ez, radius, nr, nz, one_mul, zero_mul, sub_zero, k]
    rw [← dh .z, ← dh .a]
    exact divergence c sa sh (h _) _ _

end Column

variable [EmissionCurve] [Params] [FarApart] [EmissionCurve.Props] {s : Segment} (q : Pair s)

/-! ## Comparison column -/

private abbrev padded (s : Segment) : Wall (TrigonometricField s.skin) :=
  .mk (s.column.tr (rad s)) s.surface.Z 1 0

private abbrev lifted (s : Segment) := s.column.wall (padded s)

private theorem r : (lifted s).r s.column.H = rad s := by
  rw [Wall.r, show (lifted s).nr = 1 from rfl, mul_one]
  refine TrigonometricField.ext fun p hp => ?_
  have hp' : (p.1, 0) ∈ s.skin.sky.dom := ⟨hp.1, Column.height_zero⟩
  rw [TrigonometricField.add_apply]
  change s.column.lift (s.column.tr (rad s)) _ + _ = _
  rw [Column.fld_lift _ _ _ _ hp, Column.fld_tr _ _ _ _ hp.1]
  simp only [rad, TrigonometricField.add_apply, TrigonometricField.one_apply,
    offset_at hp, offset_at hp', shiftH, add_zero,
    Column.fld_H _ _ _ hp, map_add]
  abel

private theorem raw_vac : s.column.Vacuum (s.zone Core) (padded s) (raw q) := by
  refine chamber s.column _ (padded s) (rad s) (slope s) (balconySky s) (reach s)
    rfl rfl r ?_ da_rad ?_ ?_ dx_board da_board dh_board q.pot (seed q) (seed_z _) (seed_a _)
  · change TrigonometricField.pd (Face.ex, 0) (TrigonometricField.fst _) = _
    rw [TrigonometricField.pd_fst]
    rfl
  · have e := (EmissionCurve.stamp_Z s.skin).pd_eq_zero (v := Face.ea) rfl
    change TrigonometricField.pd (Face.ea, 0) (TrigonometricField.fst s.surface.Z) = _
    rw [TrigonometricField.pd_fst]
    dsimp only
    rw [e, map_zero]
  · change 1 + 2 * liftY s = _
    rw [double, add_sub_cancel]

@[reducible] private def localCap : CellCap s.skin := preCap _
attribute [local instance] localCap

private abbrev leaves (s : Segment) := FiberEquations.fld s.skin Face.et Face.ex Face.ea

private theorem wall :
    (leaves s).WallEq (s.zone Core) (padded s) s.surface where
  R x hx := by
    change s.column.tr (rad s) x = s.surface.R x
    rw [Column.fld_tr _ _ _ _ hx.1, rad_core (p := (x, 0)) ⟨hx.1, Column.height_zero⟩ hx.2,
      (EmissionCurve.stamp_R _).apply hx.1]
    dsimp only
    rw [add_zero]; rfl
  Z _ _ := rfl
  nr x hx := by
    change (1 : TrigonometricField s.skin) x = s.surface.nr x
    rw [TrigonometricField.one_apply, (EmissionCurve.stamp_nr _).apply hx.1]
    change 1 = ((EmissionCurve.nr x.1.2 : 𝓡) : 𝓒)
    rw [hx.2.nr, map_one]
  nz x hx := by
    change (0 : TrigonometricField s.skin) x = s.surface.nz x
    rw [TrigonometricField.zero_apply, (EmissionCurve.stamp_nz _).apply hx.1]
    change 0 = ((EmissionCurve.nz x.1.2 : 𝓡) : 𝓒)
    rw [hx.2.nz, map_zero]

variable [PagesTheory]

theorem sound_vac : s.column.Vacuum (s.zone Core) s.surface (sound q) := by
  have e (x) (hx : x ∈ s.zone Core) (h : 𝓡) (hh : ‖h‖ < Column.reach) :=
    (sound_raw q (p := (x, h)) ⟨hx.1, hh⟩ hx.2).symm
  have p : (leaves s).Patch (s.zone Core) := ⟨broad_core.zone _, fun _ h => h.1⟩
  exact (raw_vac q).congr p wall
    ⟨fun x hx h hh => congrArg Prod.fst (e x hx h hh),
     fun x hx h hh => congrArg (·.2.1) (e x hx h hh),
     fun x hx h hh => congrArg (·.2.2.1) (e x hx h hh),
     fun x hx h hh => congrArg (·.2.2.2) (e x hx h hh)⟩

end Horn

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
