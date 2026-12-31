module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxialFourierMultipliers
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tracking
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Radial amplitudes

We apply the flat cylinder operators in a radial strip including the variable
wall. Estimates are uniform in angular mode. In the outer region the area
coordinate can be very large, so we allow increments of the area in proportion
to its magnitude; then estimates hold in Cartesian coordinates too.

We first build the operator both ways (abstracted with `Axial.Sampler`), then prove
identities on the radial fields.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set Filter TrigonometricField
open scoped Topology FastCol FastPack

variable [Scale]

/-! ## Axial differentiation by multiplier -/

/-- Multiplier symbol for taking `n` axial derivatives after an arbitrary
axial multiplier. -/
def diffSym (n : ℕ) (q : 𝓡 → 𝓒) (k : 𝓡) : 𝓒 :=
  (cI * (k : 𝓒)) ^ n * q k

theorem diffSym_zero (q : 𝓡 → 𝓒) : diffSym 0 q = q :=
  funext fun k => by rw [diffSym, pow_zero, one_mul]

theorem diffSym_succ (n : ℕ) (q : 𝓡 → 𝓒) :
    diffSym (n + 1) q = fun k => cI * k * diffSym n q k :=
  funext fun k => by rw [diffSym, diffSym, pow_succ', mul_assoc]

theorem test_diffSym (n : ℕ) {q : 𝓡 → 𝓒} (hq : Test q) : Test (diffSym n q) := by
  induction n with
  | zero => rwa [diffSym_zero]
  | succ n ih =>
    simp only [diffSym_succ, mul_assoc]
    exact ih.x_mul.const_mul _

theorem cds_cmul_diff (n : ℕ) {q f : 𝓡 → 𝓒} (hq : Test q) (hf : Regular f) :
    cds univ (List.replicate n 1) (cmul q f) = cmul (diffSym n q) f := by
  induction n with
  | zero => rw [diffSym_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ, cds, ih, dirDerivWithin_cmul (test_diffSym n hq) hf,
        cmul_dirDerivWithin (test_diffSym n hq) hf, diffSym_succ]
    simp only [map_one, mul_one]

/-! ## The radial operators -/

open Function
open SpaceNotation

theorem depth_lt_freq : depth < ‖ExteriorPotential.Λ‖⁻¹ := by
  rw [ExteriorPotential.Λ, norm_cpowN, ← Real.exp_neg, depth, Real.exp_lt_exp]
  norm_num

theorem K_lt_freq : ‖K‖ < ‖ExteriorPotential.Λ‖ := by
  rw [K, ExteriorPotential.Λ, norm_cpowN, norm_cpowN, Real.exp_lt_exp]
  norm_num [Ex.K]

/-- Working radial jet radius. -/
def swing (y : 𝓡) : ℝ := depth * max 1 ‖y‖

lemma swing_ge (y : 𝓡) : depth ≤ swing y :=
  le_mul_of_one_le_right depth_pos.le (le_max_left ..)

variable [ExRad]

lemma mem_tube {s : Side} {y : 𝓡} (hy : y ∈ strip s) :
    y ∈ Flat.tube s ExRad.R ExteriorPotential.Λ := by
  have hpos := inv_pos.mpr ExteriorPotential.good.posΛ
  have hd : depth < ‖ExteriorPotential.Λ⁻¹‖ := by rw [norm_inv]; exact depth_lt_freq
  cases s with
  | inner =>
    refine ⟨?_, sub_lt_iff_lt_add'.mp (hy.2.sub_lt hpos hd)⟩
    have h := hy.1.sub_lt (d := 1) zero_lt_one (by rw [norm_one]; exact depth_lt)
    simpa using sub_lt_comm.mp h
  | outer =>
    refine ⟨sub_lt_comm.mp (hy.1.sub_lt hpos hd), lt_of_norm_lt (by positivity) ?_⟩
    simpa using hy.2

abbrev symAmp (s : Side) := Flat.amp s ExRad.R ExteriorPotential.Λ
abbrev symWall (s : Side) := Flat.wall s ExRad.R ExteriorPotential.Λ

section
variable {s : Side}

lemma amp_testOn (s : Side) (m : ℤ) : TestOn (symAmp s m) (areaTile s).dom :=
  (Flat.testOn_amp ExteriorPotential.good s m).comp RegularOn.id (fun _ hy => mem_tube hy)

lemma amp_test (m : ℤ) {y} (hy : y ∈ strip s) : Test (symAmp s m y) :=
  (amp_testOn s m).test hy

lemma amp_joint (m : ℤ) {y} (hy : y ∈ strip s) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ swing y} ×ˢ {v | ‖v‖ ≤ ‖k‖}) (uncurry (symAmp s m)) (y, k) 1 := by
  refine (Flat.cjet_amp_crude ExteriorPotential.good _ m
    (mem_tube hy) k).mono_set fun x hv => ⟨?_, hv.2⟩
  change ‖x.1‖ ≤ max 1 ‖y‖ / ‖ExteriorPotential.Λ‖
  refine le_trans (show ‖x.1‖ ≤ swing y from hv.1) ?_
  rw [swing, mul_comm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left depth_lt_freq.le (by positivity)

lemma amp_jet (m : ℤ) {y} (hy : y ∈ strip s) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖k‖} (symAmp s m y) k 1 :=
  (amp_joint m hy k).right (fun _ hv =>
    ⟨norm_zero.trans_le (depth_pos.le.trans (swing_ge _)), hv⟩)

end

lemma axial_maps (s : Side) : (cartTile s).Maps zTile (fun x => x 2) :=
  .linear (a := cartTile s) (b := zTile) (ContinuousLinearMap.proj 2) (fun _ _ => trivial)
    (fun v hv => (norm_le_pi_norm v 2).trans (le_trans hv depth_le_z))

omit [ExRad] in
lemma area_jet (x : AsymptoticVector3) :
    CJetOffset {v | ‖v‖ ≤ depth} area x (swing (area x)) :=
  area_offset x depth_pos.le (le_max_of_le_left depth_lt.le)
    (coord_le_area x (by decide)) (coord_le_area x (by decide))

lemma area_maps : (cartTile .inner).Maps (areaTile .inner) area :=
  .of_cjetMap (fun _ hx => hx) (Asymptotic.RegOn.area RegularOn.id) (fun x hx =>
    ((area_jet x).mono (by rw [swing, max_eq_left (norm_mem_inner hx), mul_one])).toMap)

variable {s : Side}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {b : Tile E}

/-- Pull back the amplitude along area and z coordinates in a tile. -/
def sampler (m : ℤ) {y z : E → 𝓡}
    (hm : MapsTo y b.dom (strip s)) (hr : RegularOn y b.dom)
    (hj : ∀ x ∈ b.dom, CJetOffset b.cap y x (swing (y x)))
    (hz : b.Maps zTile z) : Axial.Sampler b 1 where
  m x := symAmp s m (y x)
  z := z
  test := (amp_testOn s m).comp hr hm
  maps_z := hz
  kernel x hx := by
    let := b.model
    let := b.finite
    refine cjet_icft_param ((amp_testOn s m).comp hr hm) b.isOpen hx b.zero_mem_cap fun k => ?_
    exact (amp_joint m (hm hx) k).comp (x := (x, k)) (f := fun p => (y p.1, p.2))
      (((hj x hx).toMap.comp_fst (fun _ hv => hv.1)).prod
        (positiveOrderJetBound_snd (by simp) (fun _ hv => hv.2)))

end

def ringSampler (s : Side) (m : ℤ) : Axial.Sampler (ringTile s) 1 :=
  sampler (s := s) m (fun _ hx => hx.2) RegularOn.id.snd
    (fun _ hx =>
      (((Tile.Maps.snd (a := zTile) (b := areaTile s)).cjetMap hx).toOffset depth_pos.le).mono
        (swing_ge _))
    .fst

def cartSampler (s : Side) (m : ℤ) : Axial.Sampler (cartTile s) 1 :=
  sampler (s := s) m (fun _ hx => hx) (Asymptotic.RegOn.area RegularOn.id)
    (fun x _ => area_jet x) (axial_maps s)

/-- Radial amplitude as a field. -/
def amp (s : Side) (m : ℤ) := (ringSampler s m).readout

lemma amp_apply (m : ℤ) (f : TrigonometricField zTile) {y} (hy : y ∈ strip s) (z : 𝓡) :
    amp s m f (z, y) = cmul (symAmp s m y) f z :=
  (ringSampler s m).readout_apply f (x := (z, y)) ⟨trivial, hy⟩

lemma cart_amp (m : ℤ) (f : TrigonometricField zTile) {x} (hx : x ∈ (cartTile s).dom) :
    (cartSampler s m).readout f x = amp s m f (x 2, area x) := by
  rw [amp_apply _ _ hx]
  exact (cartSampler s m).readout_apply f hx

lemma norm_amp (s : Side) (m : ℤ) (f : TrigonometricField zTile) : ‖amp s m f‖ ≤ ‖f‖ :=
  ((ringSampler s m).norm_readout f).trans (one_mul _).le

lemma amp_liftable (s : Side) (m : ℤ) : Liftable (amp s m) := (ringSampler s m).liftable

lemma amp_star (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    amp s (-m) (star f) = star (amp s m f) := by
  refine TrigonometricField.ext fun (z, y) hp => ?_
  have he : (fun k => star (symAmp s (-m) y (-k))) = symAmp s m y := by
    funext k
    rw [symAmp, Flat.amp_symm, Flat.star_amp]
  rw [amp_apply _ _ hp.2, TrigonometricField.star_apply, amp_apply _ _ hp.2, ← he]
  exact congrFun (cmul_star (amp_test _ hp.2) f.reg) z

lemma slice_amp (m : ℤ) (f : TrigonometricField zTile) {y} (hy : y ∈ strip s) :
    ⇑(slice y (amp s m f)) = cmul (symAmp s m y) f := by
  funext z
  rw [slice_apply _ hy (show z ∈ zTile.dom from trivial), amp_apply _ _ hy]

lemma dz_amp (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    Dz (amp s m f) = amp s m (pd 1 f) := by
  refine TrigonometricField.ext fun (z, y) hp => ?_
  rw [← slice_apply _ hp.2 hp.1, ← pd_slice, pd_z_fun, slice_amp _ _ hp.2,
      dirDerivWithin_cmul (amp_test m hp.2) f.reg, amp_apply _ _ hp.2, pd_z_fun]

/-!
## Transfer of equations

We transfer symbol identities to physical fields via linearity of the multiplier.
`Paint f z x q` presents x as evaluation against q (with input axial field f
and evaluation coordinate z). `transfer` is a small calculus for applying this at
both sides of identities. We turn the identity multiplier into a test using a
cutoff which covers the full bandwidth of the working tile.
-/

private structure Paint (f : TrigonometricField zTile) (z : 𝓡) (x : 𝓒) (q : 𝓡 → 𝓒) : Prop where
  test : Test q
  eq : x = cmul q f z

section
omit [ExRad]

variable {f : TrigonometricField zTile} {z : 𝓡} {x y : 𝓒} {p q : 𝓡 → 𝓒}

private lemma Paint.add (hx : Paint f z x p) (hy : Paint f z y q) :
    Paint f z (x + y) (fun k => p k + q k) := by
  refine ⟨hx.test.add hy.test, ?_⟩
  rw [hx.eq, hy.eq]
  exact (congrFun (add_cmul hx.test hy.test f.reg) z).symm

private lemma Paint.mul (hx : Paint f z x p) (c : 𝓒) :
    Paint f z (c * x) (fun k => c * p k) := by
  refine ⟨hx.test.const_mul c, ?_⟩
  rw [hx.eq]
  exact (congrFun (smul_cmul hx.test f.reg c) z).symm

private lemma transfer (hx : Paint f z x p) (hy : Paint f z y q)
    (h : ∀ k, p k = q k) : x = y := by rw [hx.eq, hy.eq, funext h]

end

omit [ExRad] in
private lemma paint_id (f : TrigonometricField zTile) (z : 𝓡) :
    Paint f z (f z) (fun k => (ccut ExteriorPotential.Λ k : 𝓒)) := by
  have hk : 0 < ‖K‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
  have hb : Band f ‖K‖ := by
    refine ⟨‖f‖, fun x => (f.jet (x := x) trivial).mono_set fun v hv => ?_⟩
    change ‖v‖ ≤ ‖K‖⁻¹
    rwa [← one_div, le_div_iff₀ hk]
  have hp : 0 < ExteriorPotential.Λ := cpowN_pos _
  refine ⟨test_ccut hp, ?_⟩
  rw [cmul_eq_self_of_band (test_ccut hp) f.reg hb hk
    (fun k hk => by rw [ccut_eq_one_of_lt hp (hk.trans_lt K_lt_freq), map_one])]

section
variable (m : ℤ) (f : TrigonometricField zTile) {y : 𝓡} (hy : y ∈ strip s) (z : 𝓡)
include hy

private lemma paint_amp : Paint f z (amp s m f (z, y)) (symAmp s m y) :=
  ⟨amp_test m hy, amp_apply _ _ hy _⟩

private lemma paint_zz : Paint f z (Dz (Dz (amp s m f)) (z, y))
    (fun k => -((k : 𝓒) ^ 2) * symAmp s m y k) := by
  have e : (fun k : 𝓡 => -((k : 𝓒) ^ 2) * symAmp s m y k) = diffSym 2 (symAmp s m y) :=
    funext fun k => by rw [diffSym, mul_pow, cI_sq, neg_one_mul]
  rw [e, ← slice_apply _ hy (show z ∈ zTile.dom from trivial), ← pd_slice, ← pd_slice,
    pd_z_fun, pd_z_fun, slice_amp _ _ hy]
  exact ⟨test_diffSym 2 (amp_test m hy), congrFun (cds_cmul_diff 2 (amp_test m hy) f.reg) z⟩

private lemma paint_dρ_aux (vs : List 𝓡) :
    Paint f z (pds vs (lslice z (amp s m f)) y)
      (fun k => cds univ vs (fun r => symAmp s m r k) y) := by
  refine ⟨((amp_testOn s m).cds (areaTile s).isOpen vs).test hy, ?_⟩
  have he : lslice z (amp s m f) =ᶠ[𝓝 y] (fun r => cmul (symAmp s m r) f z) := by
    filter_upwards [(areaTile s).isOpen.mem_nhds hy] with r hr
    rw [lslice_apply _ (show z ∈ zTile.dom from trivial) hr, amp_apply _ _ hr]
  rw [pds_apply _ _ hy, cds_congr_nhds he]
  exact cds_cmul_left (amp_testOn s m) f.reg (areaTile s).isOpen vs hy z

private lemma paint_dρ : Paint f z (Dρ (amp s m f) (z, y))
    (fun k => dirDerivWithin univ 1 (fun r => symAmp s m r k) y) := by
  rw [← lslice_apply _ (show z ∈ zTile.dom from trivial) hy, ← pd_lslice]
  exact paint_dρ_aux m f hy z [1]

lemma dρ_amp :
    Dρ (amp s m f) (z, y) = cmul (fun k => dirDerivWithin univ 1 (fun r => symAmp s m r k) y) f z :=
  (paint_dρ m f hy z).eq

private lemma paint_ρρ : Paint f z (Dρ (Dρ (amp s m f)) (z, y))
    (fun k => cds univ [1, 1] (fun r => symAmp s m r k) y) := by
  rw [← lslice_apply _ (show z ∈ zTile.dom from trivial) hy, ← pd_lslice, ← pd_lslice]
  exact paint_dρ_aux m f hy z [1, 1]

end

lemma amp_pde_inner (m : ℤ) (f : TrigonometricField zTile) :
    let a := amp .inner m f
    2 * rho * Dρ (Dρ a) + 2 * ((Flat.index m : TrigonometricField (ringTile .inner)) + 1) *
      Dρ a + Dz (Dz a) = 0 := by
  dsimp only
  refine TrigonometricField.ext fun (z, y) hp => ?_
  simp only [TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.ofNat_apply, TrigonometricField.one_apply, TrigonometricField.natCast_apply,
    rho_apply hp, TrigonometricField.zero_apply]
  rw [← neg_eq_iff_add_eq_zero, ← neg_one_mul]
  refine transfer ((((paint_ρρ m f hp.2 z).mul _).add ((paint_dρ m f hp.2 z).mul _)).mul _)
    (paint_zz m f hp.2 z) (fun k => ?_)
  rw [symAmp, Flat.ode_amp_inner ExteriorPotential.good m (mem_tube hp.2) k, neg_one_mul, neg_mul]

lemma amp_pde_outer (m : ℤ) (f : TrigonometricField zTile) :
    let a := amp .outer m f
    2 * rho * (2 * rho * Dρ (Dρ a) + 2 * Dρ a + Dz (Dz a)) =
      (m : TrigonometricField (ringTile .outer)) ^ 2 * a := by
  dsimp only
  refine TrigonometricField.ext fun (z, y) hp => ?_
  simp only [TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.ofNat_apply, TrigonometricField.pow_apply, TrigonometricField.intCast_apply,
    rho_apply hp]
  refine transfer
    (((((paint_ρρ m f hp.2 z).mul _).add ((paint_dρ m f hp.2 z).mul _)).add
      (paint_zz m f hp.2 z)).mul _)
    ((paint_amp m f hp.2 z).mul _) (fun k => ?_)
  have hn : 2 * (y : 𝓒) ≠ 0 :=
    mul_ne_zero two_ne_zero ((map_ne_zero _).mpr (half_before_pos hp.2.1).ne')
  rw [symAmp, Flat.ode_amp_outer ExteriorPotential.good m
    (mem_tube hp.2) k, ← add_mul, add_right_comm,
      add_neg_cancel, zero_add, ← mul_assoc, mul_div_cancel₀ _ hn]

lemma amp_normal_inner {m : ℤ} (hm : m ≠ 0) (f : TrigonometricField zTile) (z : 𝓡) :
    Dρ (amp .inner m f) (z, 1 / 2) + (m.natAbs : 𝓒) * amp .inner m f (z, 1 / 2) = f z :=
  transfer ((paint_dρ m f (half_mem_strip _) z).add ((paint_amp m f (half_mem_strip _) z).mul _))
    (paint_id f z) (Flat.normal_amp_inner ExteriorPotential.good hm)

lemma amp_normal_stream (f : TrigonometricField zTile) (z : 𝓡) :
    amp .inner 0 f (z, 1 / 2) = -2 * f z :=
  transfer (paint_amp 0 f (half_mem_strip _) z) ((paint_id f z).mul _)
    (Flat.normal_amp_stream ExteriorPotential.good)

lemma amp_normal_outer (m : ℤ) (f : TrigonometricField zTile) (z : 𝓡) :
    Dρ (amp .outer m f) (z, 1 / 2) = f z :=
  transfer (paint_dρ m f (half_mem_strip _) z) (paint_id f z)
    (Flat.normal_amp_outer ExteriorPotential.good m)

lemma amp_wall_nonzero (s : Side) {m : ℤ} (hm : m ≠ 0) (f : TrigonometricField zTile) (z : 𝓡) :
    amp s m f (z, 1 / 2) = cmul (symWall s m) f z := by
  have he : symWall s m = symAmp s m (1 / 2) := funext
    (Flat.wall_nonzero_mode ExteriorPotential.good s hm)
  rw [he, amp_apply _ _ (half_mem_strip _)]

lemma amp_wall_stream (f : TrigonometricField zTile) (z : 𝓡) :
    amp .inner 0 f (z, 1 / 2) + 1 / 2 * Dρ (amp .inner 0 f) (z, 1 / 2) =
      cmul (symWall .inner 0) f z :=
  transfer ((paint_amp 0 f (half_mem_strip _) z).add ((paint_dρ 0 f (half_mem_strip _) z).mul _))
    ⟨Flat.test_wall ExteriorPotential.good .inner 0, rfl⟩
      (fun k => (Flat.wall_stream ExteriorPotential.good k).symm)

lemma amp_wall_outer (f : TrigonometricField zTile) (z : 𝓡) :
    Dz (Dz (amp .outer 0 f)) (z, 1 / 2) = cmul (symWall .outer 0) f z :=
  transfer (paint_zz 0 f (half_mem_strip _) z) ⟨Flat.test_wall ExteriorPotential.good .outer 0, rfl⟩
    (fun k => (Flat.wall_outer_mean ExteriorPotential.good k).symm)

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
