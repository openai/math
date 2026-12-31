module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Coast
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Local
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.Flow

/-!
# Disk model

We make a disk Hamiltonian at each corner that represents the corresponding
power region of the slowdown. The angular factor in the stream is an odd
cubic in the cosine of the doubled angle, relative to the diagonal frame.

* Inner centers: the positive-order radius powers in the bud expression
  occur with **even** exponents. A quintic polynomial.
* Outer center: in the brim expression, retain the angle factor, and
  a radial factor that is the cube of the depth.

We choose the disk model to follow the cover model on the region Hot,
including in particular the region clear of centers on ordinary scales.
Closer to corners, switch to the autonomous streams (agreement on an
overlap); these give smoothness also at the centers and outer collar.

-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology
open Disk (q Fat)

variable [Scale]

/-! ## Compact extensions of germs -/
section
variable {x y : Plane} {a : 𝓡}

/-- Filter of ordinary collars of the unit circle. -/
def band : Filter Plane := comap (fun x => 1 - rsq x) (aNhd 0)

lemma band_basis : band.HasBasis Above (fun r => {x | |1 - rsq x| < r}) := by
  simpa [band, cmag_real] using mag_basis_zero.comap (fun x => 1 - rsq x)

lemma fat_above (h : Fat a) : Above a := ⟨h.pos, h.unit⟩

/-- Ordinary smoothness with fixed support. -/
structure CompactStream (H : Plane → 𝓡) : Prop where
  av : AvReg H
  outside (y : Plane) : 2 < rad y → H y = 0

variable {H F : Plane → 𝓡}

lemma CompactStream.mul (hH : CompactStream H) (hF : AvReg F) :
    CompactStream (fun y => F y * H y) :=
  ⟨hF.mul hH.av, fun y hy => by rw [hH.outside y hy, mul_zero]⟩

private lemma cut {g : Plane → 𝓡} {l : Filter Plane}
    (hb : l.HasBasis Above (fun r => {y | g y < r}))
    (hp : ∀ y, 0 ≤ g y) (ho : ∀ y, 2 < rad y → 1 ≤ g y)
    (hg : AvReg (fun y => g y ^ 2))
    (h : ∀ᶠ y in l, AvRegAt F y) :
    ∃ H, CompactStream H ∧ H =ᶠ[l] F := by
  obtain ⟨s, hs, h⟩ := hb.eventually_iff.mp h
  let r := min s 1
  have hr := hs.min (fat_above Disk.fat_one)
  let u (y) := 4 / r ^ 2 * (g y) ^ 2 - 2
  have hu : AvReg u := ((AvReg.const (by ptrop [hr.fat])).mul hg).sub (.const (by ptrop))
  let H (y) := cstep (-(u y)) * F y
  have hu' {y} (hy : r ≤ g y) : 2 ≤ u y := by
    have ha := pow_le_pow_left₀ hr.pos.le hy 2
    unfold u
    rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr.pos _)]
    linear_combination 4 * ha
  have hz {y} (hy : 0 ≤ u y) : H y = 0 := by
    unfold H
    rw [cstep_zero_of_nonpos (neg_nonpos.mpr hy), zero_mul]
  refine ⟨H, ⟨?_, fun y hy => hz <| zero_le_two.trans <|
    hu' ((min_le_right ..).trans (ho y hy))⟩, ?_⟩
  · intro y hy
    rcases lt_or_ge (g y) r with h₁ | h₁
    · exact (hu hy).neg.cstep.mul (h (h₁.trans_le (min_le_left ..)))
    · have ha : Above (u y) := ⟨zero_lt_two.trans_le (hu' h₁), by ptrop [hu' h₁]⟩
      exact (AvRegAt.const limited_zero).congr ((ha.along (hu hy).map).mono
        fun _ hz' => hz hz'.pos.le)
  · filter_upwards [hb.mem_of_mem hr.div_two] with y hy
    have ha := pow_le_pow_left₀ (hp y) (show g y < r / 2 from hy).le 2
    unfold H
    rw [cstep_one_of_one_le, one_mul]
    unfold u
    rw [neg_sub, le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hr.pos _)]
    linear_combination 4 * ha

private lemma cut_point (hx : rad x ≤ 1) (hF : AvRegAt F x) :
    ∃ H, CompactStream H ∧ H =ᶠ[aNhd x] F := by
  refine cut (rad_basis x) (fun _ => rad_nonneg _) (fun y hy => ?_) ?_ hF.eventually
  · have e := rad_triangle y x 0
    rw [sub_zero, sub_zero] at e
    linear_combination e + hy + hx
  · simp only [sq_rad]
    fun_prop (disch := ptrop [hx])

lemma cut_band (hF : ∀ᶠ y in band, AvRegAt F y) :
    ∃ H, CompactStream H ∧ H =ᶠ[band] F := by
  refine cut band_basis (fun _ => abs_nonneg _) (fun y hy => ?_) ?_ hF
  · have h := pow_le_pow_left₀ zero_le_two hy.le 2
    rw [sq_rad] at h
    exact le_trans (by linear_combination h) (neg_le_abs (1 - rsq y))
  · simp only [sq_abs]
    fun_prop (disch := exact limited_one)

lemma bud_tendsto : Tendsto bud (aNhd 0) (aNhd 0) := by
  intro S h
  obtain ⟨r, hr, h⟩ := rad_basis_zero.mem_iff.mp h
  rw [mem_map]
  filter_upwards [rad_basis_zero.mem_of_mem hr] with y hy using h ((rad_bud _).trans_lt hy)

namespace Pillow.Good
variable {p : Pillow} (hp : p.Good)
include hp

lemma bud_panel (i) : Panel (p.budChart i) 0 :=
  hp.positive.flower i (by simpa using hp.size_pos)

lemma extend_bud (i) (hF : AvRegAt F 0) :
    ∃ H, CompactStream H ∧ ∀ᶠ y in aNhd 0, H (p.budChart i y) = F y := by
  obtain ⟨g, hg, hl, -⟩ := (hp.bud_panel i).inverse
  have h : rad (p.budChart i 0) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [sq_rad, hp.mark_bud] using (hp.mark_inside i).le
  obtain ⟨H, hH, e⟩ := cut_point h (hg.thenAv (of_aNhd hl ▸ hF))
  refine ⟨H, hH, ?_⟩
  filter_upwards [(hp.bud_panel i).av.tendsto.eventually e, hl] with y e' h'
  exact e'.trans (congrArg F h')

lemma near_size : ∀ᶠ x in aNhd 0, rad x < p.size := rad_basis_zero.mem_of_mem hp.size_above

lemma toward_band {P : Plane → Prop} (h : ∀ᶠ y in band, P y) :
    ∀ᶠ x in aNhd 0, x ≠ 0 → P (p.proj x) := by
  obtain ⟨r, b, h⟩ := band_basis.eventually_iff.mp h
  have a : AvRegAt (fun x => p.ratio * rsq x) 0 :=
    (AvRegAt.const hp.ratio_bdd).mul (Asymptotic.AvRegAt.rsq (AvRegAt.id limited_zero))
  have t := a.tendsto
  simp only [rsq_zero, mul_zero] at t
  filter_upwards [t (mag_basis_zero.mem_of_mem b), hp.near_size] with x l s n
  apply h
  simpa [cmag_real, hp.brim_rsq s n] using l

end Pillow.Good
end

/-! ## Corner Hamiltonians -/

section


def Sound (x : Plane) := mesh ≺ₐ rad x

variable {x : Plane}

lemma Sound.rad_pos (h : Sound x) : 0 < rad x := by unfold Sound at h; ptrop [h]

lemma Sound.ne (h : Sound x) : x ≠ 0 := Meridian.rad_pos.mp h.rad_pos

lemma sound_open : IsOpen {x : Plane | Sound x} := by
  refine isOpen_iff_mem_nhds.mpr fun x (hx : Sound x) => ?_
  filter_upwards [(continuous_rad.continuousAt (x := x)).eventually
    (lt_mem_nhds (half_lt_self hx.rad_pos))] with y (hy : rad x / 2 < rad y)
  unfold Sound at *
  ptrop [hx, hy]

lemma Sound.diag (h : Sound x) : Sound (Long.diag x) := by
  simpa only [Sound, rad_diag]

end

/-- A disk Hamiltonian corresponding to the model near one corner. -/
structure BranchStream (p : Pillow) (i : Corner) (H : Plane → 𝓡) : Prop
    extends CompactStream H where
  pull : ∀ᶠ x in aNhd 0, Sound x →
    H (p.proj (post i + x)) / p.J = i.h (diag x)
  fixed (j) : i = some j → ham H (p.mark j) = 0
  cube : i = none → ∃ K, AvReg K ∧ H = fun x => q x ^ 3 * K x

namespace BranchStream

def glance (x : Plane) := (diag (diag x)).1

def shade (k c b : 𝓡) := c * (b / 2 + k * c ^ 2 / 16)

def face (x : Plane) := (rsq x)⁻¹ * glance (cmul x x)

variable {p : Pillow} {x : Plane}

lemma glance_av : AvReg glance := (diag_av.comp diag_av).fst

lemma glance_smul (r : 𝓡) (x : Plane) : glance (r • x) = r * glance x := by simp [glance]

lemma face_sq (hx : x ≠ 0) :
    Corner.diff (diag x) = rsq x * face x := by
  unfold Corner.diff
  have he : diag (diag (cmul x x)) = cmul (diag x) (diag x) := by
    simp only [diag_eq, cmul_assoc]
    rw [← cmul_assoc x, cmul_comm x (mirror _), cmul_assoc]
  rw [face, mul_inv_cancel_left₀ (rsq_pos.mpr hx).ne', glance, he]
  simp [cmul, sq]

lemma shade_scale (k c r) : shade k (r * c) (r ^ 2) = r ^ 3 * shade k c 1 := by
  unfold shade; ring

lemma power (i : Corner) : ∀ᶠ x in aNhd 0, Sound x →
    i.h (diag x) =
    i.K * rad x ^ degree i * rsq x * shade (degree i) (face x) 1 := by
  have hr := rad_basis_zero.mem_of_mem (fat_above Corner.core_fat)
  filter_upwards [hr] with x hx h
  have hn := h.ne
  obtain ⟨hg, hm⟩ := i.power h.rad_pos h (show rad x < _ from hx).le
  rw [Corner.h, Corner.S, rad_diag, hg, hm, Corner.Z, rsq_diag,
    face_sq hn, mul_div_cancel_left₀ _ (rsq_pos.mpr hn).ne', shade]
  ring

section Bud

def quintic (x) := rsq x * shade 3 (glance x) (rsq x)

lemma bud_identity (x) :
    quintic (bud x) = rsq x * (rad x ^ 3 * shade 3 (face x) 1) := by
  have hg : glance (bud x) = rad x * face x := by
    rw [bud, double, glance_smul, face, div_eq_mul_inv, mul_assoc, ← rad]
  rw [quintic, rsq_bud, hg, ← sq_rad, shade_scale]

lemma quintic_still (c : 𝓡) : ham (fun y => c * quintic y) 0 = 0 := by
  let v (y) := c * shade 3 (glance y) (rsq y)
  have hs : DifferentiableAt 𝓡 v 0 := by
    have : RegularAt v 0 := by unfold v shade glance; fun_prop (disch := norm_num)
    exact this.diff
  have hv : v 0 = 0 := by simp [v, shade, glance]
  rw [show (fun y => c * quintic y) = (fun y => rsq y * v y) from
    funext fun y => mul_left_comm _ _ _, ham,
    fderiv_fun_mul (regular_rsq.regAt univ_mem).diff hs, hv]
  simp

variable (hp : p.Good)
include hp

lemma inner (i) : ∃ H, BranchStream p (some i) H := by
  let a := p.J * Corner.K (some i)
  have ha : Limited a :=
    (limited_real.mpr hp.J_bdd).mul (Corner.K_fat _).limited
  have h : AvRegAt (fun y => a * quintic y) 0 := by
    have := glance_av limited_zero
    unfold quintic shade
    fun_prop (disch := first | assumption | ptrop)
  obtain ⟨H, hH, e⟩ := hp.extend_bud i h
  refine ⟨H, hH, ?_, ?_, by simp⟩
  · filter_upwards [hp.near_size, power (some i), bud_tendsto.eventually e] with x hx h e' hr
    rw [post, hp.bud_chart i hx, e', h hr, bud_identity, div_eq_iff hp.J_pos.ne']
    simp only [degree, a]
    push_cast; ring
  · rintro j hij
    obtain rfl := Option.some.inj hij
    have P := hp.bud_panel i
    have hc := ham_pull (hH.av P.av.limited).reg.diff P.av.reg.diff
    rw [ham_congr (nhds_le_aNhd _ e), quintic_still, map_zero] at hc
    rw [← hp.mark_bud]
    exact (smul_eq_zero.mp hc.symm).resolve_left P.above.pos.ne'

end Bud

section Brim

def echo (y) := shade 4 (glance (mirror y) / rad y) 1

lemma echo_band : ∀ᶠ y in band, AvRegAt echo y := by
  filter_upwards [band_basis.mem_of_mem ((fat_above Disk.fat_one).div_two)] with y hy
  obtain ⟨hi, lo⟩ := abs_lt.mp hy
  have hs : 1 / 2 ≤ rsq y := by linarith
  have hb : rsq y ≤ 2 := by linarith
  have hy' : Limited y := by ptrop [hb]
  have hg : AvRegAt (fun z => glance (mirror z)) y :=
    (Asymptotic.AvRegAt.mirror (AvRegAt.id hy')).after glance_av
  have hc : AvRegAt (fun z => glance (mirror z) / rad z) y :=
    hg.div (by fun_prop (disch := ptrop [hs, hb])) (by ptrop [hs, hb])
  unfold echo shade
  fun_prop (disch := first | assumption | ptrop)

lemma brim_identity {k} (hx : x ≠ 0) (hr : k * rsq x < 1) :
    echo (brim k x) = shade 4 (face x) 1 := by
  unfold echo
  congr 1
  rw [rad, rsq_brim hx hr.le, brim, double, rsq_mirror, ← mirror_cmul,
    mirror_smul, mirror_mirror, glance_smul, face]
  rw [div_eq_iff (csqrt_pos.mpr (sub_pos.mpr hr)).ne']
  ring

lemma outer (hp : p.Good) : ∃ H, BranchStream p none H := by
  let a := p.J * Corner.K none / p.ratio ^ 3
  have ha : Limited a := by
    unfold a
    ptrop [hp.J_bdd, (Corner.K_fat none).limited, hp.ratio_above.fat]
  obtain ⟨K, hK, e⟩ := cut_band
    (echo_band.mono fun _ h => (AvRegAt.const ha.neg).mul h)
  refine ⟨_, hK.mul (Disk.av_q.pow 3), ?_, by simp, fun _ => ⟨K, hK.av, rfl⟩⟩
  filter_upwards [hp.near_size, power none, hp.toward_band e] with x hx h f hr
  have hn := hr.ne
  rw [post, zero_add, f hn, q, hp.brim_rsq hx hn, hp.brim_chart hx hn,
    brim_identity hn (hp.brim_small hx), sub_sub_cancel_left, h hr,
    div_eq_iff hp.J_pos.ne', ← sq_rad]
  simp only [degree, a]
  push_cast
  field_simp [hp.ratio_above.pos.ne']

end Brim

lemma exists_stream (hp : p.Good) (i) : ∃ H, BranchStream p i H := by
  cases i
  · exact outer hp
  · exact inner hp _

end BranchStream

/-! ### Running a compact stream -/

def autonomous (H : Plane → 𝓡) (_ : 𝓡) := ham H
def sail (H : Plane → 𝓡) := cflow (autonomous H) 0
def dock (H : Plane → 𝓡) := sail H duration

lemma sail_zero (H : Plane → 𝓡) (x) : sail H 0 x = x := cflow_self

namespace CompactStream
variable {H : Plane → 𝓡} (h : CompactStream H)
include h

private lemma velocity : Disk.Av2 (autonomous H) := by
  have := h.av
  have : AvReg (ham H) := by fun_prop
  exact this.comp AvReg.id.snd

private lemma grows : GrowsAv (autonomous H) := by
  refine Disk.grows_const h.velocity (r := 2) (by ptrop) limited_zero (fun _ _ x _ hx => ?_)
  have e : H =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono (fun y hy => h.outside y hy)
  simp [autonomous, ham, e.fderiv_eq]

private lemma global :
    CFlowOn (autonomous H) {t | Limited t} {x | Limited x} ∧
      AvReg (Function.uncurry (sail H)) := by
  obtain ⟨w, m⟩ := short_growth h.velocity h.grows
  exact ⟨w, m.comp ((AvReg.const limited_zero).prod AvReg.id)⟩

lemma sail_av : AvReg (Function.uncurry (sail H)) := h.global.2

lemma dock_av : AvReg (dock H) := h.sail_av.comp ((AvReg.const duration_limited).prod AvReg.id)

variable {x : Plane}

lemma deriv {t} (ht : Limited t) (hx : Limited x) :
    HasDerivAt (fun s => sail H s x) (ham H (sail H t x)) t :=
  ((h.global.1.traj limited_zero hx).deriv _ ht).hasDerivAt (nhds_le_aNhd _ ht.eventually)

lemma match_dock (hx : Limited x) {y} (hy : CTraj (autonomous H) y stint)
    (he : y 0 = x) : dock H x = y duration :=
  ((h.global.1.good limited_zero duration_limited hx).eq
    (stint_u.symm ▸ hy) he right_mem_uIcc).symm

private lemma flows : Disk.Flows (autonomous H) (sail H) :=
  ⟨h.velocity, h.sail_av, fun x _ => sail_zero H x, fun _ ht _ hx => (h.deriv ht hx).deriv⟩

lemma dock_fixed (hx : Limited x) (hz : ham H x = 0) : dock H x = x :=
  h.flows.fixed hx (fun _ _ => hz) duration_limited

lemma dock_area (hx : Limited x) : jac (dock H) x = 1 :=
  h.flows.area (fun _ _ _ hy => div2_ham (h.av hy).reg) _ duration_limited _ hx

end CompactStream

namespace BranchStream

variable {p : Pillow} {i : Corner} {H : Plane → 𝓡}
  (hp : p.Good) (h : BranchStream p i H)

def view (p : Pillow) (i : Corner) (z : Plane) := p.proj (post i + world z)

include hp h

private lemma push : ∀ᶠ z in aNhd 0, Sound z →
      ¬ Center (post i + world z) ∧ Limited (view p i z) ∧ RegularAt (view p i) z ∧
      fderiv 𝓡 (view p i) z (i.vel z) = ham H (view p i z) := by
  obtain ⟨s, hs, e⟩ := rad_basis_zero.eventually_iff.mp h.pull
  filter_upwards [rad_basis_zero.mem_of_mem hs, hp.near_size] with z hz₁ hz₂ hr
  have hc : ¬ Center (post i + world z) := by
    rw [add_comm, center_add_iff (post_center _), hp.small_center (by simpa)]
    exact (Sound.ne (by simpa only [Sound, rad_world]))
  have hg := hp.proj_regularAt hc
  have hf : RegularAt (fun y => post i + world y) z := by fun_prop
  have hv : RegularAt (view p i) z := hg.comp (f := fun y => post i + world y) hf
  have hj : jac (view p i) z = p.J := by
    have he : jac (fun y => post i + world y) z = jac world z := by simp [jac]
    exact (jac_comp (f := fun y => post i + world y) hg.diff hf.diff).trans
      (by rw [he, jac_world, hp.area hc, mul_one])
  have hl : Limited (view p i z) := by
    unfold view
    ptrop [hp.inside (fun k => hc k.center)]
  have he : (fun y => H (view p i y) / p.J) =ᶠ[𝓝 z] i.h := by
    filter_upwards [sound_open.mem_nhds (show z ∈ {x | Sound x} from hr),
      continuous_rad.continuousAt.eventually (gt_mem_nhds hz₁)]
      with y hy₁ hy₂
    simpa [view] using e ((rad_world y).trans_lt hy₂) (by simpa [Sound] using hy₁)
  refine ⟨hc, hl, hv, ?_⟩
  rw [Corner.vel, ← ham_congr he]
  exact ham_pull_div (h.av hl).reg.diff hv.diff hj hp.J_pos.ne'

/-- Agreement in a whole ordinary corner neighborhood (as long as
the point is beyond the regularization mesh). -/
lemma overlap : ∀ᶠ x in aNhd 0, Sound x →
    dock H (p.proj (post i + x)) = p.proj (coast (post i + x)) := by
  obtain ⟨r, hr, e⟩ := rad_basis_zero.eventually_iff.mp (push hp h)
  have hl := mul_pos zero_lt_two rate_factor.pos
  have hr' : Above (r / (2 * advance rate)) :=
    ⟨div_pos hr.pos hl, by ptrop [hr.fat, rate_factor.limited, hl]⟩
  filter_upwards [rad_basis_zero.mem_of_mem hr', hp.near_size]
    with x hx₁ hx₂ hmx
  let z t := cflow i.Field 0 t (diag x)
  have hz := i.wind.path stint_l stint_r (diag x)
  rw [stint_u] at hz
  have hb {t} (ht : t ∈ stint) : rad (z t) < r ∧ Sound (z t) := by
    have hu := i.flow_rad stint_l ht (diag x)
    have hd := (i.flow_like stint_l ht (diag x)).2
    rw [rad_diag] at hu hd
    exact ⟨hu.trans_lt ((lt_div_iff₀' hl).mp hx₁), by unfold z; unfold Sound at *; ptrop [hmx, hd]⟩
  have a {t} (ht : t ∈ stint) := e (hb ht).1 (hb ht).2
  have hy : CTraj (autonomous H) (view p i ∘ z) stint := by
    have hn : NearlyInternalOn (fun t => post i + world (z t)) stint :=
      (NearlyInternalOn.const _).add (hz.ni.clm world)
    refine ⟨hp.reg.ni.comp hn (fun _ ht => (a ht).1), fun t ht => ?_⟩
    obtain ⟨hv, he⟩ := (a ht).2.2
    rw [autonomous, Function.comp_apply, ← he]
    exact hv.diff.hasFDerivAt.comp_hasDerivWithinAt t (hz.deriv _ ht)
  have hi : view p i (z 0) = p.proj (post i + x) := by simp [view, z, cflow_self]
  have hm := hi ▸ (a stint_l).2.1
  have hx : rad x < 3 / 8 := (hx₂.trans_le hp.size_bounds.2).trans (by norm_num)
  rw [h.toCompactStream.match_dock hm hy hi, Function.comp_apply, view,
      coast_core (post_site i) hx]
  change p.proj (post i + i.foot x) = _
  rw [← hp.deck (post i + _) (cat_center clock_one cInt.one_mem (post_center i)),
    add_right_comm, add_sub_cancel]

end BranchStream

/-! ## Disk sample -/

variable {p : Pillow} {x y : Plane}

def Pillow.marks (p : Pillow) := List.ofFn p.mark

lemma Pillow.mem_marks : x ∈ p.marks ↔ ∃ i, p.mark i = x := List.mem_ofFn

/-- The disk and cover models are calibrated where needed. -/
def Reflects (p : Pillow) (D : Plane → Plane) :=
  ∀ x, Hot x → D (p.proj x) = p.proj (coast x)

lemma Orb.next (o : Orb x y) : Orb (coast x) (coast y) := by
  have g {z} (e : Deck (x - z)) : Deck (coast x - coast z) := by
    rw [← add_sub_cancel z x, coast_deck z e, add_sub_cancel_left]
    exact cat_deck clock_one cInt.one_mem e
  exact o.imp g (fun k => by simpa [coast_odd] using g (z := -y) (by simpa))

namespace Drawing
open Classical

variable {H : Corner → Plane → 𝓡} (hp : p.Good) (h : ∀ i, BranchStream p i (H i))

def paint (p : Pillow) (H : Corner → Plane → 𝓡) :=
  p.render fun x y => if Hot x then p.proj (coast x) else dock (H (reach x)) y

include hp
lemma lifted (l : p.Lifts y x) :
    paint p H y = if Hot x then p.proj (coast x) else dock (H (reach x)) y := by
  apply hp.positive.render_eq l
  intro w o
  rw [show Hot w = Hot x by rw [Hot, o.weight_eq]; rfl]
  split
  · exact o.next.map hp.toLocal
  · rename_i n
    rw [o.symm.reach (fun a => n (clear_safe a).hot)]

lemma reflects : Reflects p (paint p H) :=
  fun _ b => (lifted hp (.inr ⟨b.not_deck, rfl⟩)).trans (ite_eq_left b)

include h

lemma corner (i) : ∀ᶠ v in aNhd 0, ∀ ⦃z⦄, p.Lifts z (post i + v) →
    paint p H z = dock (H i) z := by
  filter_upwards [(h i).overlap hp, hp.near_size] with v e r z l
  rw [lifted hp l]
  split
  · rename_i b
    rw [← (Pillow.lifts_iff b.not_deck).mp l]
    exact (e (by simpa [Sound] using below_clearance b.below.le (post_center i))).symm
  · rename_i n
    rw [(post_site i).reach (by simpa using (r.trans_le hp.size_bounds.2).trans (by norm_num))
      (fun a => n (clear_safe a).hot)]

lemma collar : ∃ r, Fat r ∧ ∀ y, -r ≤ q y → paint p H y = dock (H none) y := by
  obtain ⟨r, R, e⟩ := rad_basis_zero.eventually_iff.mp (corner hp h none)
  have u := R.min hp.size_above
  have v := hp.ratio_above.mul u.sq
  have t := (fat_above Disk.fat_one).min v.div_two
  refine ⟨_, ⟨t.pos, ?_, t.fat⟩, fun y d => ?_⟩
  · refine ⟨0, ?_⟩
    simpa only [abs_of_pos t.pos, abs_one, pow_zero, mul_one] using min_le_left ..
  rw [q, ← neg_sub (a := 1), neg_le_neg_iff] at d
  obtain ⟨x, a, l⟩ := hp.in_collar ⟨u.pos, min_le_right ..⟩
    ((d.trans (min_le_right ..)).trans_lt (half_lt_self v.pos))
  exact e (a.trans_le (min_le_left ..)) (by simpa [post])

lemma av (l : Limited y) : AvRegAt (paint p H) y ∧ jac (paint p H) y = 1 := by
  rcases hp.positive.focus l with ⟨x, a, rfl⟩ | ⟨i, t⟩
  · have e : (fun y => paint p H (p.proj y)) =ᶠ[aNhd x] fun y => p.proj (coast y) :=
      (clear_eventually a).mono fun _ b => reflects hp _ (clear_safe b).hot
    have f := hp.positive.chart a
    have b := coast_clear a
    have c := coast_av a
    have g := hp.avr b
    have u := f.descend ((c.thenAv g).congr e)
    have j := jac_congr (nhds_le_aNhd _ e)
    rw [jac_comp u.reg.diff f.av.reg.diff, jac_comp g.reg.diff c.reg.diff,
      coast_return.area, mul_one, hp.area a.not_center, hp.area b.not_center] at j
    exact ⟨u, (mul_left_eq_self₀.mp j).resolve_right hp.J_pos.ne'⟩
  · have k := (h i).toCompactStream
    have e := (t (corner hp h i)).mono (fun _ ⟨_, m, s⟩ => m s)
    exact ⟨(k.dock_av l).congr e, (jac_congr (nhds_le_aNhd _ e)).trans (k.dock_area l)⟩

lemma sample : Disk.Sample (paint p H) p.marks where
  avr _ hx := (av hp h hx).1
  area _ hx := (av hp h hx).2
  interior := by
    intro m hm
    obtain ⟨i, rfl⟩ := Pillow.mem_marks.mp hm
    rw [q, neg_sub]
    exact ⟨sub_pos.mpr (hp.mark_inside i), by ptrop [hp.mark_inside i], hp.mark_depth i⟩
  fixed := by
    intro m hm
    obtain ⟨i, rfl⟩ := Pillow.mem_marks.mp hm
    rw [of_aNhd (corner hp h (some i)) (by
      rw [add_zero]; exact .inr ⟨not_deck_pin i, rfl⟩)]
    exact (h _).toCompactStream.dock_fixed (hp.mark_limited i) ((h _).fixed i rfl)
  collar := by
    obtain ⟨r, hr, e⟩ := collar hp h
    obtain ⟨K, hK, he⟩ := (h none).cube rfl
    have h := (h none).toCompactStream
    refine ⟨r, fun x => K x * duration, fun t => sail (H none) (t * duration),
      hr, hK.mul (.const duration_limited), h.sail_av.comp
        ((AvReg.id.fst.mul (.const duration_limited)).prod AvReg.id.snd),
      fun x _ => by simp [sail_zero], ?_, fun x _ hx => by simpa [dock] using e x hx⟩
    intro t ht x hx
    have hl := ht.mul duration_limited
    have hv := h.flows.av.lim hl hx
    rw [show (fun y => q y ^ 3 * (K y * duration)) = (fun y => H none y * duration) by
      rw [he]; simp [mul_assoc], ham_mul_const (h.av hv).reg.diff]
    have ht' : HasDerivAt (fun t => t * duration) duration t := by
      simpa using (hasDerivAt_id' t).mul_const duration
    exact ((h.deriv hl hx).scomp t ht').deriv

end Drawing

lemma sample_exists
    (hp : p.Good) : ∃ D, Disk.Sample D p.marks ∧ Reflects p D := by
  choose H h using BranchStream.exists_stream hp
  exact ⟨_, Drawing.sample hp h, Drawing.reflects hp⟩

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
