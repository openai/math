module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight

/-!
# The change of units at the compact arena

We keep track here of a few important scales of a world, in the
valuation used at a step in the iteration (`Calendar.dw` is the
valuation of d). In particular:

* the cosmological constant in compact units,
* photon width,
* directional aperture width and
* the axial order in the private disks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Stage Calendar

section

variable [Request] [Design] [Block] [Zoom]

/-- World scales and order of symmetry in the arena. -/
structure Hall.Coins (a : Hall K) (dw : ℝ) : Prop where
  d : Stamp dw a.d
  h : Stamp (dw * Block.s 400) a.h
  s : Stamp (dw * (Block.s 400 - (Block.s 300 : ℝ) / 2)) a.s
  m : Stamp (dw * Block.s 800) a.m
  mz : Stamp (if a.lane = .main then 0 else -(dw * Block.s 400 * 1.5)) a.mz
  mz_int : IntK a.mz

theorem Hall.Coins.lam {a : Hall K} {dw : ℝ} (c : a.Coins dw) :
    ExactPrice ((dw * Block.s 800) * 2) a.lam := by
  have pr : ExactPrice 0 (3 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (by norm_num : (3 : ℝ) ≠ 0)
  simpa only [Hall.lam, zero_add, Nat.cast_ofNat] using pr.neg.mul (c.m.pow 2).exactPrice

end

private theorem mz_bound [Request] [Design] [Moment] :
    h ^ (-3 / 2 : ℝ) ≤ T.mz ∧ T.mz ≤ 2 * h ^ (-3 / 2 : ℝ) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have lo : 1 ≤ h ^ (-3 / 2 : ℝ) :=
    (Real.rpow_zero h).ge.trans (Real.rpow_le_rpow_of_exponent_ge
      h_pos (h_lt_d.trans d_lt_one).le (by norm_num))
  rw [two_mul]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans lo)).le.trans (add_le_add le_rfl lo)

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar]

namespace Calendar

private theorem photon :
    Reads (K.of (visit photonWidth)) (visit photonWidth) ∧
    Stamp (dw * (s 400 - (s 300 : ℝ) / 2)) (K.of (visit photonWidth)) := by
  obtain ⟨h,c⟩ := read_power (s 400)
  obtain ⟨r,d⟩ := read_power ((s 300 : ℝ) / 2)
  have e : Reads _ (visit photonWidth) := h.div r d.ne_zero
  rw [e.of_eq, mul_sub]
  exact ⟨e, c.div d⟩

theorem mz :
    Reads (K.of (visit T.mz)) (visit T.mz) ∧
    Stamp (-(dw * s 400 * 1.5)) (K.of (visit T.mz)) := by
  obtain ⟨h,c⟩ := read_power (s 400)
  obtain ⟨r,d⟩ := c.read_rpow h (-3 / 2)
  rw [show dw * s 400 * (-3 / 2) = -(dw * s 400 * 1.5) by ring] at d
  have t : Stamp 0 (2 : K) := Tag.of_exact
    (by simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0)) (by norm_num)
  have u := t.mul d
  rw [zero_add] at u
  exact d.read_between u r ((Reads.ofNat 2).mul r)
    (.of_forall (fun [_] => @mz_bound _ _ (@Scene.moment _ _ _ world)))

theorem mz_int : IntK (K.of (visit T.mz)) := by
  refine ⟨(fun [_] => (⌈visit h ^ (-3 / 2 : ℝ)⌉₊ : ℤ)), mz.1.congr (.of_forall ?_)⟩
  intro i
  rw [Int.cast_natCast]
  rfl

end Calendar

namespace Silo
variable [Aperture] [Vista]
variable (l : Lane) (r : Hy (T.Glide.Ann ℝ))

private theorem arenaOrder :
    let a := arenaK l Calendar.world r
    Reads a.mz (arena l Calendar.world r).mz ∧
    Stamp (if l = .main then 0 else -(dw * s 400 * 1.5)) a.mz ∧
    IntK a.mz := by
  by_cases el : l = .main <;> simp only [arenaK, arena, ite_eq_left, el]
  · exact ⟨.one, Tag.one, .one⟩
  · exact ⟨Calendar.mz.1, Calendar.mz.2, Calendar.mz_int⟩

theorem arenaK_coins : (arenaK l Calendar.world r).Coins dw where
  d := stamp_scale
  h := (read_power _).2
  s := photon.2
  m := (read_power _).2
  mz := (arenaOrder l r).2.1
  mz_int := (arenaOrder l r).2.2

theorem arenaK_link
    (hann : (T.Glide.Ann.shadow r).Link r)
    (hoff : ModelsOn (arenaK l Calendar.world r).off (visit Vista.off) Set.univ)
    (heta : Reads (arenaK l Calendar.world r).eta (arena l Calendar.world r).eta) :
    (arenaK l Calendar.world r).Link (arena l Calendar.world r) where
  lane := .of_forall rfl
  d := scale_read
  h := (read_power (s 400)).1
  s := photon.1
  m := (read_power (s 800)).1
  ann := hann
  off := hoff
  eta := heta
  mz := (arenaOrder l r).1

end Silo
end

/-!
## The directional aperture at a compact step

Geometric input: one can take the aperture a small *standard*
constant; on satellite disks we'll instead allow a slowly shrinking
one, but still paying no valuation cost. Here we do the valuation
accounting at all calendars, including visits to arbitrary worlds
in a late step.
-/

open Ultra ZoomCalc Stage Calendar

private theorem cheap {η p d : ℝ} (he : 0 < η) (hp : 0 < p)
    (hd : 0 < d) (hd' : d < 1) :
    min η p * d ^ p ≤ min η (1 / (-Real.log d)) := by
  have hl : 0 < -Real.log d := neg_pos.mpr (Real.log_neg hd hd')
  have dp := (Real.rpow_pos_of_pos hd p).le
  apply le_min
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) dp).trans
      (mul_le_of_le_one_right he.le (Real.rpow_le_one hd.le hd'.le hp.le))
  apply (mul_le_mul_of_nonneg_right (min_le_right ..) dp).trans
  rw [Real.rpow_def_of_pos hd, ← neg_neg (Real.log d * p), Real.exp_neg,
    ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hl, mul_comm, one_mul, ← neg_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private theorem standard_stamp [Zoom] {p : ℝ} (hp : 0 < p) : Stamp 0 (K.real p) :=
  Tag.of_exact (ExactPrice.real hp.ne')
    (by simpa only [map_zero] using K.real_strictMono hp)

variable [Request] [Design] [Forecast] [Block] [Aperture]

/-- A simple lower bound away from 0, even if we visit arbitrary worlds. -/
class Aperture.Perennial : Prop where
  bounds [UIdx] : min Aperture.eta (1 / (-Real.log d)) ≤ Aperture.slow ∧
    Aperture.slow ≤ Aperture.eta

variable [Aperture.Perennial] [Zoom] [Desk] [Calendar]

theorem Calendar.aperture :
    Reads (K.of (visit Aperture.slow)) (visit Aperture.slow) ∧
    Stamp 0 (K.of (visit Aperture.slow)) := by
  have aux {p : ℝ} (hp : 0 < p) :
      Reads (K.of (visit Aperture.slow)) (visit Aperture.slow) ∧
      Tag 0 p (K.of (visit Aperture.slow)) := by
    obtain ⟨r,c⟩ := read_power p
    have lower := (standard_stamp (lt_min Aperture.pos hp)).mul c
    have b : 0 + dw * p ≤ p := by
      rcases dw_cases with h|⟨h,_⟩
      · rw [h, zero_mul, zero_add]; exact hp.le
      · rw [h, one_mul, zero_add]
    refine (lower.weaken le_rfl b).read_between (standard_stamp Aperture.pos)
      ((Reads.real _).mul r) (.real _) (.of_forall ?_)
    intro u
    have bd := @Aperture.Perennial.bounds _ _ _ _ _ _ world
    exact ⟨(cheap Aperture.pos hp visit_d_pos visit_d_lt).trans bd.1, bd.2⟩
  obtain ⟨r,c⟩ := aux zero_lt_one
  refine ⟨r, c.pos, c.price, ?_⟩
  rintro ⟨p,hp,pr⟩
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  exact (aux hq).2.low (pr.high hqp)

namespace Silo
variable [Vista]

theorem arenaK_eta (l : Lane) (a : Hy (T.Glide.Ann ℝ)) :
    Reads (arenaK l world a).eta (arena l world a).eta ∧
    Stamp 0 (arenaK l world a).eta ∧
    (arenaK l world a).eta ≤ 1e-9 := by
  have tiny : K.real Aperture.eta ≤ (1e-9 : K) := by
    apply (K.real_strictMono Aperture.tiny).le.trans
    norm_num
    rw [map_ofNat, one_div]
  by_cases h : l = .main <;> simp only [arenaK, arena, h, ite_true, ite_false]
  · exact ⟨Reads.real _, standard_stamp Aperture.pos, tiny⟩
  · refine ⟨aperture.1, aperture.2, le_trans ?_ tiny⟩
    exact aperture.1.le (.real _) (.of_forall
      (fun [_] => (@Aperture.Perennial.bounds _ _ _ _ _ _ world).2))

end Silo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
