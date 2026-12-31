module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Packet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Loom

/-!
# Cutting the packet

## Vorticity stencil

Building a through flux on the reference chart. The p-primitive
in the swatch needn't vanish at the far side. We taper it within
the broadening; the resulting divergence spill is cheap, and is
itself some (possibly expensive) divergence.

The sparse certificate is itself built from a through flux.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

local notation "H" => film.ref.place
local notation "Zy" => film.ref.weft
local notation "rho" => film.ref.rise

open Press

variable [Scale] [Setting] [Params] [MovingLoop]

section
variable [Canal]

/-- A through flux of scalar strength `k` in the normalized weft direction. -/
def yarn (k : Plane → 𝓡) (x : Plane) := k x • Zy x

variable [MovingLoop.Wind] [Rich] [Dug]

namespace Pattern

theorem yarn_pattern {k} (hk : Pattern k) : Pattern (yarn k) where
  reg := hk.reg.smul ref_ok.weft_reg
  loops := by
    intro l hl x hx
    rw [yarn, hk.loops hl hx, ref_ok.weft_loops hl hx]; rfl
  zero hx h := by rw [yarn, hk.zero hx h, zero_smul]

variable [Tour]

theorem div_dry {m : Plane → Plane} (hm : Pattern m) {y} (hy : y ∉ fabric) :
    div2 (paste .odd m) y = 0 := by
  rw [Disk.div_congr (hm.empty _ hy)]
  simp [div2]

theorem div_exact {m : Plane → Plane} (hm : Pattern m) :
    Exact (div2 (paste .odd m)) :=
  ⟨_, hm.smooth _, (hm.hue _).signed, rfl⟩

/-- Compute the divergence on-chart via a candidate preimage `g`. -/
theorem chart_flux {m : Plane → Plane} (hm : Pattern m) (g : Plane → Plane)
    (h : ∀ x ∈ strip, dirDerivWithin univ (g x) H x = jac H x • m x)
    {x} (hx : x ∈ strip) :
    div2 (paste .odd m) (H x) = div2 g x / jac H x := by
  have e : back H (paste .odd m) =ᶠ[𝓝 x] g := by
    filter_upwards [strip_nhds hx] with y hy
    refine back_check (ref_ok.jac_ne hy) ?_
    have a : paste .odd m (H y) = m y := hm.stamp _ hy
    rw [a, h y hy]
  rw [← Disk.div_congr e, back_div (ref_ok.place_at hx) (hm.smooth _).atPoint,
    mul_div_cancel_right₀ _ (ref_ok.jac_ne hx)]

theorem div_yarn {k} (hk : Pattern k) {x} (hx : x ∈ strip) :
    div2 (paste .odd (yarn k)) (H x) = dq k x / rho x := by
  let a (t) := -gg t / density
  have ra : Regular a := regular_g.neg.div (RegularOn.const _) (fun _ _ => density_pos.ne')
  let g (y : Plane) : Plane := (0, a y.1 * k y)
  have d v := (HasRegularDerivAlongAt.const (0 : 𝓡)).prod
    ((HasRegularDerivAlongAt.id.fst.after _ ra.atPoint).mul
      ((hk.reg.regAt (strip_nhds hx)).cdat v))
  have e : div2 g x = a x.1 * dq k x := by
    unfold g
    rw [div_dirDerivWithin, (d dx).eqn, (d dy).eqn]
    simp [dirDerivWithin_univ, dq]
  have l y (hy : y ∈ strip) : dirDerivWithin univ (g y) H y = jac H y • yarn k y := by
    rw [dirDerivWithin_split]
    dsimp only [g]
    rw [zero_smul, zero_add, (ref_ok.place_q hy).eqn, ref_ok.place_jac hy, yarn,
      smul_smul, smul_smul, mul_right_comm]
  have ne : a x.1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (g_ne _)) density_pos.ne'
  rw [hk.yarn_pattern.chart_flux g l hx, e, ref_ok.place_jac hx]
  exact mul_div_mul_left _ _ ne

end Pattern
end

/-! ### Taper and spill -/

namespace Swatch
variable (s : Swatch)

def taper (x : Plane) := -density * ((1 - topcoat x.2) * s.p x)
def spill (x : Plane) := -density * (deriv topcoat x.2 * s.p x) / rho x

variable [Canal]

def change (x) := s.place x - H x

/-- Register on the fixed strip and use the taper as through flux. -/
def cut : Packet where
  δ := paste .odd s.change
  a := paste .even s.a
  g := paste .even s.g
  m := paste .odd (yarn s.taper)
  e := paste .even s.spill

end Swatch

namespace Band.OK
variable {s : Swatch}

theorem p_vacuum (hs : film.OK s) {x} (hx : x ∈ strip) (l : x.2 ∉ core) :
    dq s.p x = 0 ∧ Fine x s.p (readout x.1 (-0.98)) := by
  obtain ⟨f, j, e⟩ : ∃ f, JetBound (cap1 x.1) f x.1 (readout x.1 (-0.98)) ∧
      s.p =ᶠ[𝓝 x] (fun y => f y.1) := by
    simp only [core, mem_Icc, not_and_or, not_le] at l
    rcases l with l | l
    · refine ⟨_, (JetBound.const 0).mono (by trop []), ?_⟩
      filter_upwards [strip_nhds hx, continuous_snd.continuousAt.eventually (gt_mem_nhds l)]
        with y hy ly using hs.edge_p0 _ hy ly.le
    · refine ⟨_, hs.jet_j _, ?_⟩
      filter_upwards [strip_nhds hx, continuous_snd.continuousAt.eventually (lt_mem_nhds l)]
        with y hy ly using hs.edge_p1 _ hy ly.le
  refine ⟨(dirDerivWithin_congr_near e dy).trans ?_, (j.comp (film_id x).fst).congr e⟩
  exact (HasRegularDerivAlongAt.id.fst.after _ j.reg).eqn.trans (by simp [dirDerivWithin_univ])

omit [MovingLoop] in
private theorem far_sides {q} (h : q ∉ spine) : q < 0 ∨ film.L + step + step < q := by
  simp only [spine, mem_Icc, not_and_or, not_le] at h
  exact h.imp_left fun l => l.trans ((sub_lt_self _ step_pos).trans (sub_lt_self _ step_pos))

theorem taper_pattern (hs : film.OK s) : Pattern s.taper where
  reg := (RegularOn.const _).mul
    (((RegularOn.const _).sub (topcoat_regular.after RegularOn.id.snd)).mul hs.reg_p)
  loops := by
    intro k hk x hx
    rw [Swatch.taper, loops_of hs.per_p hs.reg_p hk hx, Prod.snd_add, add_zero]; rfl
  zero hx h := by
    rcases far_sides h with l | l
    · rw [Swatch.taper, hs.edge_p0 _ hx l.le, mul_zero, mul_zero]
    · rw [Swatch.taper, (topcoat_far l).self_of_nhds]
      simp

theorem taper_q (hs : film.OK s) {x} (hx : x ∈ strip) :
    dq s.taper x = -density * (dq s.p x - deriv topcoat x.2 * s.p x) := by
  refine ((HasRegularDerivAlongAt.const _).mul (((HasRegularDerivAlongAt.const _).sub (topcoat_cdat x)).mul
    ((hs.reg_p.regAt (strip_nhds hx)).cdat dy))).eqn.trans ?_
  rw [zero_mul, zero_add]
  congr 1
  have k : topcoat x.2 * dq s.p x = 0 := by
    by_cases l : x.2 ∈ core
    · rw [(topcoat_flat (core_narrow l).2).self_of_nhds, zero_mul]
    · rw [(hs.p_vacuum hx l).1, mul_zero]
  change _ + _ * dq s.p x = _
  rw [sub_mul 1, k]
  ring

omit [MovingLoop] in
private theorem top_left {q} (l : q ≤ film.L) : deriv topcoat q = 0 :=
  (deriv_flat (topcoat_flat
    (l.trans (le_add_of_nonneg_right step_pos.le)))).self_of_nhds

variable [MovingLoop.Wind] [Rich]

private theorem far_top {q} (h : q ∉ spine) : deriv topcoat q = 0 := by
  rcases far_sides h with l | l
  · exact top_left (l.le.trans length_nonneg)
  · exact (deriv_flat (topcoat_far l)).self_of_nhds

theorem spill_pattern (hs : film.OK s) : Pattern s.spill where
  reg := ((RegularOn.const _).mul (((regular_deriv topcoat_regular).after RegularOn.id.snd).mul
    hs.reg_p)).div ref_ok.rise_reg (fun _ => ref_ok.rise_ne)
  loops := by
    intro k hk x hx
    rw [Swatch.spill, ref_ok.rise_loops hk hx, loops_of hs.per_p hs.reg_p hk hx,
      Prod.snd_add, add_zero]; rfl
  zero _ h := by rw [Swatch.spill, far_top h, zero_mul, mul_zero, zero_div]

variable [Tour]

omit [MovingLoop.Wind] [Rich] in
theorem taper_fine (hs : film.OK s) {x} (hx : x ∈ strip) : Fine x s.taper 1 :=
  ((JetBound.const _).mul (((JetBound.const _).sub (topcoat_fine x)).mul
    (hs.jet_p x hx))).mono (by simp)

omit [MovingLoop.Wind] [Rich] in
theorem taper_quiet (hs : film.OK s) {x} (hx : x ∈ strip) (l : x.2 ∉ core) :
    ‖s.taper x‖ ≤ scalePowerNorm (-0.95) := by
  rw [Swatch.taper]
  trop [(topcoat_fine x).norm, (hs.p_vacuum hx l).2.norm, g_low x.1, norm_density]

theorem spill_fine (hs : film.OK s) {x} (hx : x ∈ strip) :
    Fine x s.spill (scalePowerNorm (-0.95)) := by
  by_cases w : x.2 ∈ narrow
  · refine (JetBound.zero (by trop [])).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (deriv_flat (topcoat_flat w.2))] with y l
    change deriv topcoat y.2 = 0 at l
    rw [Swatch.spill, l, zero_mul, mul_zero, zero_div]
  · refine (((JetBound.const _).mul
      ((topcoat_deriv x).mul ((hs.p_vacuum hx (fun l => w (core_narrow l))).2))).div
      (ref_ok.rise_fine hx) (ref_ok.rise_ne hx) le_rfl).mono ?_
    rw [ref_ok.rise_wide hx w]
    trop [norm_density, spare_norm x]

/-! ### Stamping -/

variable [Canal] [Dug]

omit [Tour] in
theorem fiber_pattern (hs : film.OK s) : Pattern (yarn s.taper) :=
  hs.taper_pattern.yarn_pattern

omit [Tour] in
theorem signed_m (hs : film.OK s) : Signed s.cut.m :=
  (hs.fiber_pattern.hue _).signed

theorem stamp_spin (hs : film.OK s) {x} (hx : x ∈ strip) :
    s.cut.spin (H x) = -density * dq s.p x / rho x := by
  dsimp only [Packet.spin, Swatch.cut]
  have b : paste .even s.spill (H x) = s.spill x := hs.spill_pattern.stamp _ hx
  rw [hs.taper_pattern.div_yarn hx, hs.taper_q hx, b, Swatch.spill, ← add_div, ← mul_add,
    sub_add_cancel]

theorem stencil_dry (hs : film.OK s) {y} (hy : y ∉ fabric) : s.cut.spin y = 0 := by
  dsimp only [Packet.spin, Swatch.cut]
  rw [hs.fiber_pattern.div_dry hy, hs.spill_pattern.dry _ hy, add_zero]

/-! ### Sparsity

Use the masked original area offset. Its through derivative is
positive until the wide regime (unit ratio on the core), and
negligible relative to the extended density in that regime.
-/

private def test := div2 (paste .odd (yarn film.ref.masked))

omit [Canal] [Dug] [Tour] in
private theorem mask_pattern : Pattern film.ref.masked where
  reg := ref_ok.masked_reg
  loops := ref_ok.masked_loops
  zero _ h := by rw [Swatch.masked, mask_far h, zero_mul]

theorem sparse (hs : film.OK s) : Sparse s.cut.m := by
  have e : Exact test := mask_pattern.yarn_pattern.div_exact
  refine ⟨_, e, fabric_induction ?_ ?_ ?_⟩
  · intro d y h
    rwa [e.fixed d, hs.signed_m d, norm_smul, d.norm_s, one_mul]
  · intro x hx
    rw [test, mask_pattern.div_yarn hx]
    constructor
    · intro l
      by_cases w : x.2 ∈ narrow
      · rw [(ref_ok.narrow_mask hx w).self_of_nhds] at l
        exact (l.not_ge (div_pos (ref_ok.D_pos _ hx) (ref_ok.rise_pos hx)).le).elim
      · rw [norm_div, ref_ok.rise_wide hx w]
        trop [ref_ok.mask_bound hx, spare_norm x]
    · intro l
      have k : x.2 ∈ core := by
        by_contra h
        have b : s.cut.m (H x) = yarn s.taper x := hs.fiber_pattern.stamp _ hx
        rw [b, yarn] at l
        exact l.not_ge (by trop [hs.taper_quiet hx h, (ref_ok.weft_fine hx).norm])
      rw [(ref_ok.narrow_mask hx (core_narrow k)).self_of_nhds,
        ← ref_ok.rise_core k, div_self (ref_ok.rise_ne hx), norm_one]
  · intro y hy
    dsimp only [Swatch.cut]
    rw [test, mask_pattern.yarn_pattern.div_dry hy,
      hs.fiber_pattern.dry _ hy, norm_zero, norm_zero]
    exact ⟨fun _ => by trop [], fun h => (h.not_ge (by trop [])).elim⟩

/-! ### Recovering exactness of the spill

On the support of the derivative of `topcoat` the momentum is the jump.
So we can build a flux from its periodic potential;
in strip coordinates the flux is `(wick φ,0)`, with divergence an
immediate calculation. No conormal bounds required on this flux.
-/

private def wick (φ : 𝓡 → 𝓡) (x : Plane) := φ x.1 * deriv topcoat x.2

private def burnt (φ : 𝓡 → 𝓡) (x) :=
  (wick φ x / jac H x) • dirDerivWithin univ dx H x

variable {φ : 𝓡 → 𝓡}

private theorem burnt_pattern (rφ : Regular φ) (per : Function.Periodic φ 1) :
    Pattern (burnt φ) where
  reg := by
    have r v : RegularOn (dirDerivWithin univ v H) strip := ref_ok.place_reg.cds_univ strip_open.isOpen [v]
    have j : RegularOn (jac H) strip := by rw [funext (jac_dirDerivWithin H)]; exact Asymptotic.RegOn.wedge (r dx) (r dy)
    exact (((rφ.after RegularOn.id.fst).mul ((regular_deriv topcoat_regular).after RegularOn.id.snd)).div
      j (fun _ => ref_ok.jac_ne)).smul (r dx)
  loops := by
    intro k hk x hx
    simp only [burnt, jac_dirDerivWithin, ref_ok.place_dirDerivWithin_loops dx hk hx,
      ref_ok.place_dirDerivWithin_loops dy hk hx, wick, Prod.fst_add, Prod.snd_add, add_zero,
      periodic_cInt_one rφ.ni per hk x.1]
  zero _ h := by rw [burnt, wick, far_top h, mul_zero, zero_div, zero_smul]

private theorem burnt_chart (hs : film.OK s) (rφ : Regular φ) (per : Function.Periodic φ 1)
    (hd : ∀ t, deriv φ t = gg t * s.j t)
    {x} (hx : x ∈ strip) :
    div2 (paste .odd (burnt φ)) (H x) = s.spill x := by
  let g (x) : Plane := (wick φ x, 0)
  have d v := (((HasRegularDerivAlongAt.id (v := v) (x := x)).fst.after _ rφ.atPoint).mul
    (HasRegularDerivAlongAt.id.snd.after _ (regular_deriv topcoat_regular).atPoint)).prod
      (HasRegularDerivAlongAt.const (0 : 𝓡))
  have dg : div2 g x = (gg x.1 * s.j x.1) * deriv topcoat x.2 := by
    unfold g wick
    rw [div_dirDerivWithin, (d dx).eqn, (d dy).eqn]
    simp [dirDerivWithin_as_smul_deriv, hd]
  have l y (hy : y ∈ strip) : dirDerivWithin univ (g y) H y = jac H y • burnt φ y := by
    rw [dirDerivWithin_split, burnt, smul_smul, mul_div_cancel₀ _ (ref_ok.jac_ne hy)]
    dsimp only [g]; rw [zero_smul, add_zero]
  rw [(burnt_pattern rφ per).chart_flux g l hx, dg, ref_ok.place_jac hx,
    Swatch.spill, ← div_div]
  congr 1
  rcases le_total x.2 film.L with l | l
  · rw [top_left l, mul_zero, zero_div, zero_mul, mul_zero]
  rw [hs.edge_p1 _ hx l, div_div_eq_mul_div]
  apply (div_eq_iff (neg_ne_zero.mpr (g_ne _))).mpr
  ring

theorem error_exact (hs : film.OK s) : Exact s.cut.e := by
  obtain ⟨φ, rφ, per, hd⟩ := hs.potential
  have b := burnt_pattern rφ per
  have e : s.cut.e = div2 (paste .odd (burnt φ)) := by
    apply funext
    dsimp only [Swatch.cut]
    refine fabric_induction ?_ (fun _ hx => (hs.spill_pattern.stamp _ hx).trans
      (hs.burnt_chart rφ per hd hx).symm) ?_
    · intro d y h
      rwa [(hs.spill_pattern.hue .even).fixed d, b.div_exact.fixed d]
    · intro y hy
      rw [hs.spill_pattern.dry _ hy, b.div_dry hy]
  rw [e]
  exact b.div_exact

end Band.OK

/-!
## Registering a trial and cutting a packet

We cut the packet via reference templates. This avoids
having to advect any field to set up the initial
registration. We check conormality in a common frame
and analyticity at full parameter scale.

Representation is a pointwise statement on the active part
of the folding plane (above a low score cutoff). The core seats
cover the entire support. Separation is inherited using the
small-Lipschitz registration displacement.
-/

omit [MovingLoop] in
/-- Above the low cutoff, a seat recovers the label modulo deck. -/
theorem Small.identify [Tour] {w δ} (h : Small w δ) {x y}
    (hx : 2 ≤ mark x) (hy : 2 ≤ mark y) {θ ψ}
    (e : seat δ x θ = seat δ y ψ) :
    ∃ d : Shift, d.act x = y := by
  have b : world (layer δ x) = world (layer δ y) := by
    obtain ⟨hz, _, ha⟩ := (polar_eq (base_node.area_pos (xy (layer δ x)))
      (base_node.area_pos (xy (layer δ y)))).mp e
    exact Prod.ext (congrArg Polar.rad ha) hz
  have l : (1 : 𝓡) ≤ 2 := by norm_num
  obtain ⟨d, hd⟩ := world_inj
    (l.trans ((h.marked x).mpr hx)) (l.trans ((h.marked y).mpr hy)) b
  exact ⟨d, h.bij.1 ((h.equiv d x).trans hd)⟩

/-! ### Mask and marker -/

namespace Band.OK
variable {s : Swatch}

theorem pattern_a (hs : film.OK s) : Pattern s.a :=
  ⟨hs.reg_a, loops_of hs.per_a hs.reg_a,
    fun hx h => (hs.edge_ag _ hx (fun l => h (core_sub l))).1⟩

theorem pattern_g (hs : film.OK s) : Pattern s.g :=
  ⟨hs.reg_g, loops_of hs.per_g hs.reg_g,
    fun hx h => (hs.edge_ag _ hx (fun l => h (core_sub l))).2⟩

variable [Canal] [MovingLoop.Wind] [Rich] [Dug]

theorem stamp_a (hs : film.OK s) {x} (hx : x ∈ strip) : s.cut.a (H x) = s.a x :=
  hs.pattern_a.stamp _ hx

theorem stamp_g (hs : film.OK s) {x} (hx : x ∈ strip) : s.cut.g (H x) = s.g x :=
  hs.pattern_g.stamp _ hx

theorem cut_full (hs : film.OK s) :
    ∀ y, s.cut.a y ≠ 0 → s.cut.g y = 1 := by
  refine fabric_induction ?_ ?_ ?_
  · intro d y h
    have a : Fixed s.cut.a := (hs.pattern_a.hue _).fixed
    have b : Fixed s.cut.g := (hs.pattern_g.hue _).fixed
    rwa [a d, b d]
  · intro x hx
    rw [hs.stamp_a hx, hs.stamp_g hx]; exact hs.full x hx
  · exact fun _ hy h => (h (hs.pattern_a.dry _ hy)).elim

/-! ### Registration displacement -/

theorem pattern_change (hs : film.OK s) : Pattern s.change where
  reg := hs.place_reg.sub ref_ok.place_reg
  loops := by
    intro k hk x hx
    obtain ⟨l, _, e⟩ := circuit hk
    rw [Swatch.change, e hs x hx, e ref_ok x hx, add_sub_add_right_eq_sub]; rfl
  zero _ h := by
    simp only [Swatch.change, Swatch.place, Swatch.label, Swatch.out_far _ h, sub_self]

theorem change_stamp (hs : film.OK s) {x} (hx : x ∈ strip) :
    s.cut.δ (H x) = s.change x :=
  hs.pattern_change.stamp _ hx

theorem layer_stamp (hs : film.OK s) {x} (hx : x ∈ strip) :
    layer s.cut.δ (H x) = s.place x := by
  rw [layer, hs.change_stamp hx, Swatch.change, add_sub_cancel]

theorem seat_core (hs : film.OK s) {x : Plane} (hx : x.2 ∈ core) (θ) :
    seat s.cut.δ (H x) θ = s.pos x θ := by
  rw [seat, hs.layer_stamp (core_mem hx), Swatch.place, Dug.place (hs.out_banks (core_mem hx)),
    surface, Swatch.label, s.out_core hx, Swatch.inside, add_sub_cancel]

private theorem mark_two {x : Plane} (hx : x.2 ∈ core) : 2 ≤ mark (H x) :=
  le_trans (by norm_num) (ref_ok.place_high (core_mem hx))

variable [Tour]

/-- Compare insets, and compare through rates using the relative density estimate. -/
theorem change_fee (hs : film.OK s) {x} (hx : x ∈ strip) :
    Fine x s.change σ ∧ ‖dirDerivWithin univ dy s.change x‖ ≤ σ * ‖rho x‖ := by
  have small : ‖spare x‖ ≤ σ := by trop [spare_norm x, g_low x.1, Tour.σ_low]
  unfold Swatch.change
  constructor
  · simpa only [sub_sub_sub_cancel_right] using
      ((hs.place_fine hx).sub (ref_ok.place_fine hx)).mono (max_le small small)
  rw [((hs.place_q hx).sub (ref_ok.place_q hx)).eqn,
    ← sub_add_sub_cancel _ (rho x • s.weft x), ← sub_smul, ← smul_sub]
  have l : ‖s.weft x - Zy x‖ ≤ σ := by
    rw [← sub_sub_sub_cancel_right _ _ (dirDerivWithin univ dy Z (x.1, 0))]
    trop [hs.weft_inset hx, ref_ok.weft_inset hx, small]
  trop [hs.rise_diff hx, (hs.weft_fine hx).norm, l]

theorem change_deriv (hs : film.OK s) {v} (hv : ‖v‖ ≤ 1) :
    ∀ y, ‖dirDerivWithin univ v s.cut.δ y‖ ≤ σ := by
  have r : Regular s.cut.δ := hs.pattern_change.smooth _
  have o : Signed s.cut.δ := (hs.pattern_change.hue _).signed
  refine fabric_induction ?_ ?_ ?_
  · intro d y h
    rwa [o.cd r v d]
  · intro x hx
    have e : (fun z => s.cut.δ (H z)) =ᶠ[𝓝 x] s.change :=
      Eventually.mono (strip_nhds hx) (fun _ => hs.change_stamp)
    refine Loom.target_point r hx ((hs.change_fee hx).1.congr e) ?_ hv
    rw [dirDerivWithin_congr_near e dy]; exact (hs.change_fee hx).2
  · intro y hy
    have e : s.cut.δ =ᶠ[𝓝 y] fun _ => 0 := hs.pattern_change.empty _ hy
    rw [dirDerivWithin_congr_near e v, dirDerivWithin_univ]
    simpa using σ_pos.le

/-! ### Checking the packet -/

theorem cut_dry (hs : film.OK s) {y} (hy : y ∉ fabric) :
    s.cut.spin y = 0 ∧ s.cut.a y = 0 ∧ s.cut.g y = 0 :=
  ⟨hs.stencil_dry hy, hs.pattern_a.dry _ hy, hs.pattern_g.dry _ hy⟩

variable [Stripe] [Striped] [MovingLoop.Room] [FarApart]

theorem cut_small (hs : film.OK s) : Small slope s.cut.δ where
  cheap := hs.pattern_change.cheap _ σ_pos.le (fun _ hx => (hs.change_fee hx).1)
  lip := lip_of_axes (hs.pattern_change.smooth _)
    (hs.change_deriv norm_dx.le) (hs.change_deriv norm_dy.le)
  signed := (hs.pattern_change.hue _).signed
  clear hx := hs.pattern_change.dry _ (low_dry hx)

theorem cut_good (hs : film.OK s) : s.cut.Good slope where
  small := hs.cut_small
  cheap_a := hs.pattern_a.cheap _ zero_le_one hs.jet_a
  cheap_g := hs.pattern_g.cheap _ zero_le_one hs.jet_g
  fixed_a := (hs.pattern_a.hue _).fixed
  fixed_g := (hs.pattern_g.hue _).fixed
  clear hx := hs.cut_dry (low_dry hx)
  full := hs.cut_full
  cheap_m := hs.fiber_pattern.cheap _ zero_le_one (fun _ hx =>
    ((hs.taper_fine hx).smul (ref_ok.weft_fine hx)).mono (one_mul _).le)
  signed := hs.signed_m
  sparse := hs.sparse
  cheap_e := hs.spill_pattern.cheap _ (by trop []) (fun _ => hs.spill_fine)
  exact := hs.error_exact

/-! ### Physical readout -/

theorem rise_layer (hs : film.OK s) {x} (hx : x ∈ strip) :
    rho x * jac (layer s.cut.δ) (H x) = s.rise x := by
  have e : (fun z => layer s.cut.δ (H z)) =ᶠ[𝓝 x] s.place :=
    Eventually.mono (strip_nhds hx) (fun _ => hs.layer_stamp)
  have h := jac_congr e
  rw [jac_comp hs.cut_small.regular.atPoint.diff (ref_ok.place_at hx).diff,
    ref_ok.place_jac hx, hs.place_jac hx, mul_comm, mul_assoc] at h
  exact mul_left_cancel₀ (div_ne_zero (neg_ne_zero.mpr (g_ne _)) density_pos.ne') h

theorem stamp_vort (hs : film.OK s) {x} (hx : x ∈ strip) :
    s.cut.vort (H x) = -dq s.p x / s.rise x := by
  rw [Packet.vort, hs.stamp_spin hx, div_div, mul_left_comm (rho x), hs.rise_layer hx,
    neg_mul, ← mul_neg, mul_div_mul_left _ _ density_pos.ne']

/-- Only seats on the core can matter. -/
theorem core_cases (hs : film.OK s) :
    ∀ y, (∃ x, x.2 ∈ core ∧ ∃ d : Shift, d.act (H x) = y) ∨
    (s.cut.vort y = 0 ∧ s.cut.a y = 0 ∧ s.cut.g y = 0) := by
  refine fabric_induction ?_ ?_ ?_
  · rintro d y (⟨x, hx, b, rfl⟩ | h)
    · exact Or.inl ⟨x, hx, d * b, Shift.mul_act ..⟩
    right
    rwa [hs.cut_good.fixed_vort d, hs.cut_good.fixed_a d, hs.cut_good.fixed_g d]
  · intro x hx
    by_cases l : x.2 ∈ core
    · exact Or.inl ⟨x, l, 1, Shift.one_act _⟩
    right
    rw [hs.stamp_vort hx, hs.stamp_a hx, hs.stamp_g hx, (hs.p_vacuum hx l).1, neg_zero, zero_div]
    exact ⟨rfl, hs.edge_ag _ hx l⟩
  · intro y hy
    right
    have h := hs.cut_dry hy
    rw [Packet.vort, h.1, zero_div]
    exact ⟨rfl, h.2⟩

theorem cut_rep (hs : film.OK s) {f} (hr : film.Represents s f) :
    s.cut.Represents f where
  cover z hz := by
    obtain ⟨x, hx, θ, e⟩ := hr.cover _ hz
    exact ⟨_, mark_two hx, θ, (hs.seat_core hx θ).trans e⟩
  photo y hy θ := by
    by_cases h : ∃ x, x.2 ∈ core ∧ ∃ d : Shift, d.act (H x) = y
    · obtain ⟨x, hx, d, rfl⟩ := h
      have k := core_mem hx
      rw [hs.cut_small.seat_fixed d, hs.seat_core hx θ,
        hs.cut_good.fixed_vort d, hs.cut_good.fixed_a d, hs.cut_good.fixed_g d,
        hs.stamp_vort k, hs.stamp_a k, hs.stamp_g k, hs.rise_core hx]
      exact Prod.ext (hr.vort x hx θ) (Prod.ext (hr.tangent x hx θ) (hr.weight x hx θ))
    · obtain ⟨v, a, g⟩ := (hs.core_cases y).resolve_left h
      rw [v, a, g, zero_smul]
      by_contra hz
      obtain ⟨x, hx, ψ, e⟩ := hr.cover _ hz
      exact h ⟨x, hx, hs.cut_small.identify (mark_two hx) hy ((hs.seat_core hx ψ).trans e)⟩

end Band.OK

/-! ### Plots -/

variable [Canal]

theorem disc_paste {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y]
    {f : 𝓡 → Plane → Y} (h : ∀ x ∈ strip, Disc fun z => f z x)
    (c) (y) : Disc fun z => paste c (f z) y := by
  by_cases hy : y ∈ sheet
  · obtain ⟨d, x, hx, -, eq⟩ := paste_on (Y := Y) c hy
    simp_rw [eq]
    exact (Disc.const _).smul (h x hx)
  simp_rw [paste_off _ _ hy]
  exact Disc.const _

variable [MovingLoop.Wind] [Rich] [Dug]

omit [Params] [Rich] in
private theorem disc_Z (x) {f : 𝓡 → 𝓡} (hf : Disc f)
    (h : ∀ z, ‖z‖ < 1 → ‖f z‖ < 1) : Disc fun z => Z (x, f z) := by
  have o := h 0 (by simp)
  have m : MapsTo (fun t => (x, t)) (Metric.ball (f 0) 1) banks := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at ht
    change ‖t‖ < 1
    trop [ht, o]
  refine hf.compose_cjet zero_lt_one (fun z hz => by trop [o, h z hz])
    (Dug.reg.comp ((RegularOn.const x).prod RegularOn.id) m) (A := max 1 ‖keel x‖) (fun y hy => ?_)
  refine JetBound.comp ?_ ((PositiveOrderJetBound.const x (zero_cap1 x)).prod unit_id)
  refine ((Dug.jet (m hy)).mono ?_).cjet ?_
  · exact fun z h => show ‖z‖ ≤ _ from le_max_of_le_left h
  trop [(Z_height (m hy)).trans (le_of_lt (m hy))]

theorem cut_plot {s} (hs : ∀ z, ‖z‖ < 1 → film.OK (s z)) (hp : film.Plot s) :
    Packet.Plot fun z => (s z).cut where
  δ := by
    refine disc_paste (f := fun z => (s z).change) (fun x hx => ?_) _
    have a : Disc (fun z => (s z).out x) :=
      (Disc.const _).add ((Disc.const _).mul ((hp.y x hx).sub (Disc.const _)))
    exact (disc_Z x.1 a (fun z hz => (hs z hz).out_banks hx)).sub (Disc.const _)
  a := disc_paste hp.a _
  g := disc_paste hp.g _
  m := by
    refine disc_paste (f := fun z => yarn (s z).taper) (fun x hx => ?_) _
    have d : Disc (fun z => (s z).taper x) :=
      (Disc.const _).mul ((Disc.const _).mul (hp.p x hx))
    exact d.smul (Disc.const _)
  e := by
    refine disc_paste (f := fun z => (s z).spill) (fun x hx => ?_) _
    simp only [Swatch.spill, div_eq_mul_inv]
    exact ((Disc.const _).mul ((Disc.const _).mul (hp.p x hx))).mul (Disc.const _)

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
